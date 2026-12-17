// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

import {IERC20} from "@forge-std/interfaces/IERC20.sol";
import {ISignatureTransfer} from "@permit2/interfaces/ISignatureTransfer.sol";
import {SettlerSwapAbstract} from "../SettlerAbstract.sol";
import {SafeTransferLib} from "../vendor/SafeTransferLib.sol";

import {UnsafeMath} from "../utils/UnsafeMath.sol";
import {Ternary} from "../utils/Ternary.sol";
import {FastLogic} from "../utils/FastLogic.sol";

import "./Constants.sol" as Constants;

import {BalanceDelta, IHooks, IPoolManager, UnsafePoolManager, IUnlockCallback} from "./UniswapV4Types.sol";
import {CreditDebt, Encoder, NotePtr, NotesLib, State, Decoder, Take} from "./FlashAccountingCommon.sol";

interface IRebateClaimer {
    function rebateClaimer() external view returns (address);
}

abstract contract UniswapV4 is SettlerSwapAbstract {
    using SafeTransferLib for IERC20;
    using UnsafeMath for uint256;
    using UnsafeMath for int256;
    using Ternary for bool;
    using FastLogic for bool;
    using CreditDebt for int256;
    using UnsafePoolManager for IPoolManager;

    function _uniV4ForkInfo(uint8 forkId) internal view virtual returns (IPoolManager poolManager);

    //// The pool manager requires a callback. Its payload identifies the payer so that all
    //// fills can run before unused tokens are returned and any debt is settled.

    //// `forkId` selects the pool manager of a UniswapV4 deployment. The master list of fork IDs
    //// is `UNISWAPV4_FORKS.md` at the repository root.
    ////
    //// How to generate `fills` for UniV4:
    ////
    //// Linearize your DAG of fills by doing a topological sort on the tokens involved. In the
    //// topological sort of tokens, when there is a choice of the next token, break ties by
    //// preferring a token if it is the lexicographically largest token that is bought among fills
    //// with sell token equal to the previous token in the topological sort. Then sort the fills
    //// belonging to each sell token by their buy token. This technique isn't *quite* optimal, but
    //// it's pretty close. The buy token of the final fill is special-cased. It is the token that
    //// will be transferred to `recipient` and have its slippage checked against `amountOutMin`. In
    //// the event that you are encoding a series of fills with more than one output token, ensure
    //// that at least one of the global buy token's fills is positioned appropriately.
    ////
    //// Now that you have a list of fills, encode each fill as follows.
    //// First encode the `ppm` for the fill as 3 bytes. Remember that this `ppm` is relative to the
    //// running balance at the moment that the fill is settled.
    //// Second, encode the price caps sqrtPriceLimitX96 as 20 bytes.
    //// Third, encode the packing key for that fill as 1 byte. The packing key byte depends on the
    //// tokens involved in the previous fill. The packing key for the first fill must be 1;
    //// i.e. encode only the buy token for the first fill.
    ////   0 -> sell and buy tokens remain unchanged from the previous fill (pure multiplex)
    ////   1 -> sell token remains unchanged from the previous fill, buy token is encoded (diamond multiplex)
    ////   2 -> sell token becomes the buy token from the previous fill, new buy token is encoded (multihop)
    ////   3 -> both sell and buy token are encoded
    //// Obviously, after encoding the packing key, you encode 0, 1, or 2 tokens (each as 20 bytes),
    //// as appropriate.
    //// The remaining fields of the fill are mandatory.
    //// Fourth, encode the pool fee as 3 bytes, and the pool tick spacing as 3 bytes.
    //// Fifth, encode the hook address as 20 bytes.
    //// Sixth, encode the hook data for the fill. Encode the length of the hook data as 3 bytes,
    //// then append the hook data itself.
    ////
    //// Repeat the process for each fill and concatenate the results without padding.

    function sellToUniswapV4(
        address recipient,
        IERC20 sellToken,
        uint256 ppm,
        uint8 forkId,
        bool feeOnTransfer,
        uint256 hashMul,
        uint256 hashMod,
        bytes memory fills,
        uint256 amountOutMin
    ) internal returns (uint256 buyAmount) {
        bytes memory data = Encoder.encode(
            uint32(IPoolManager.unlock.selector),
            recipient,
            sellToken,
            ppm,
            feeOnTransfer,
            hashMul,
            hashMod,
            fills,
            amountOutMin,
            0
        );
        return _unlockUniswapV4(forkId, data);
    }

    function sellToUniswapV4VIP(
        address recipient,
        uint8 forkId,
        bool feeOnTransfer,
        uint256 hashMul,
        uint256 hashMod,
        bytes memory fills,
        ISignatureTransfer.PermitTransferFrom memory permit,
        bytes memory sig,
        uint256 amountOutMin
    ) internal returns (uint256 buyAmount) {
        bytes memory data = Encoder.encodeVIP(
            uint32(IPoolManager.unlock.selector),
            recipient,
            feeOnTransfer,
            hashMul,
            hashMod,
            fills,
            permit,
            sig,
            _isForwarded(),
            amountOutMin,
            0
        );
        return _unlockUniswapV4(forkId, data);
    }

    function _unlockUniswapV4(uint8 forkId, bytes memory data) internal returns (uint256 buyAmount) {
        bytes memory encodedBuyAmount = _setOperatorAndCall(
            address(_uniV4ForkInfo(forkId)), data, uint32(IUnlockCallback.unlockCallback.selector), _poolManagerCallback
        );
        // buyAmount = abi.decode(abi.decode(encodedBuyAmount, (bytes)), (uint256));
        assembly ("memory-safe") {
            // The vault returns the bytes from our callback unchanged, including the encoded buy amount.
            buyAmount := mload(add(0x60, encodedBuyAmount))
        }
    }

    function _poolManagerCallback(bytes calldata data) internal returns (bytes memory) {
        // The Uniswap pool manager and Pancake vault each pass the payload as one ABI encoded bytes argument.
        assembly ("memory-safe") {
            data.length := calldataload(add(0x20, data.offset))
            data.offset := add(0x40, data.offset)
        }
        return _unlockCallback(data);
    }

    // the mandatory fields are
    // 3 - sell ppm
    // 20 - sqrtPriceLimitX96
    // 1 - pool key tokens case
    // 3 - pool fee
    // 3 - pool tick spacing
    // 20 - pool hooks
    // 3 - hook data length
    uint256 private constant _HOP_DATA_LENGTH = 53;

    /// Decode a `PoolKey` from its packed representation in `bytes` and the token information in
    /// `state`. Returns the `zeroForOne` flag and the suffix of the bytes that are not consumed in
    /// the decoding process.
    function _setPoolKey(IPoolManager.PoolKey memory key, State state, bytes calldata data)
        private
        pure
        returns (bool, bytes calldata)
    {
        (IERC20 sellToken, IERC20 buyToken) = (state.sell().token(), state.buy().token());
        bool zeroForOne;
        assembly ("memory-safe") {
            let sellTokenShifted := shl(0x60, sellToken)
            let buyTokenShifted := shl(0x60, buyToken)
            zeroForOne := or(
                eq(0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee000000000000000000000000, sellTokenShifted),
                and(
                    iszero(eq(0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee000000000000000000000000, buyTokenShifted)),
                    lt(sellTokenShifted, buyTokenShifted)
                )
            )
        }
        (key.token0, key.token1) = zeroForOne.maybeSwap(buyToken, sellToken);

        uint256 packed;
        assembly ("memory-safe") {
            packed := shr(0x30, calldataload(data.offset))

            data.offset := add(0x1a, data.offset)
            data.length := sub(data.length, 0x1a)
            // we don't check for array out-of-bounds here; we will check it later in `Decoder.overflowCheck`
        }

        key.fee = uint24(packed >> 184);
        key.tickSpacing = int24(uint24(packed >> 160));
        key.hooks = IHooks.wrap(address(uint160(packed)));

        return (zeroForOne, data);
    }

    function _pay(
        IERC20 sellToken,
        address payer,
        uint256 sellAmount,
        ISignatureTransfer.PermitTransferFrom calldata permit,
        bool isForwarded,
        bytes calldata sig
    ) private returns (uint256) {
        IPoolManager(msg.sender).unsafeSync(sellToken);
        if (payer == address(this)) {
            _checkRecipient(address(this), msg.sender, sellToken);
            sellToken.safeTransfer(msg.sender, sellAmount);
        } else {
            ISignatureTransfer.SignatureTransferDetails memory transferDetails =
                ISignatureTransfer.SignatureTransferDetails({to: msg.sender, requestedAmount: sellAmount});
            _transferFrom(permit, transferDetails, sig, isForwarded);
        }
        return IPoolManager(msg.sender).unsafeSettle();
    }

    function _unlockCallback(bytes calldata data) private returns (bytes memory) {
        // Keep payment and refund logic in sync across BalancerV3, EkuboV3 and UniswapV4.
        // Separate copies let the compiler use direct calls for each venue and save gas.
        address recipient;
        uint256 minBuyAmount;
        uint256 hashMul;
        uint256 hashMod;
        bool feeOnTransfer;
        address payer;
        (data, recipient, minBuyAmount, hashMul, hashMod, feeOnTransfer, payer) = Decoder.decodeHeader(data);

        (
            bytes calldata newData,
            State state,
            NotesLib.Note[] memory notes,
            ISignatureTransfer.PermitTransferFrom calldata permit,
            bool isForwarded,
            bytes calldata sig
        ) = Decoder.initialize(data, hashMul, hashMod, payer);
        {
            NotePtr globalSell = state.globalSell();
            if (payer != address(this)) {
                // A zero owner selects the payer of the current transaction.
                globalSell.setAmount(_permitToSellAmountCalldata(address(0), permit));
            }
            if (feeOnTransfer) {
                globalSell.setAmount(_pay(globalSell.token(), payer, globalSell.amount(), permit, isForwarded, sig));
            }
            state.setGlobalSellAmount(globalSell.amount());
        }
        state.checkZeroSellAmount();
        _poolManagerSwaps(newData, state, notes);

        {
            NotePtr globalSell = state.globalSell();
            (IERC20 globalSellToken, uint256 globalSellAmount) = (globalSell.token(), globalSell.amount());
            _checkRecipient(
                msg.sender, recipient, _recipientCheckNeedsToken() ? state.buy().token() : IERC20(address(0))
            );
            uint256 globalBuyAmount =
                Take.take(state, notes, uint32(IPoolManager.take.selector), recipient, minBuyAmount);
            if (feeOnTransfer) {
                // The payer sent the entire input before the swap. A partial fill leaves a refund.
                if (globalSellAmount != 0) {
                    address refundRecipient = payer == address(this) ? address(this) : _msgSender();
                    _checkRecipient(msg.sender, refundRecipient, globalSellToken);
                    Take._callSelector(
                        uint32(IPoolManager.take.selector), globalSellToken, refundRecipient, globalSellAmount
                    );
                }
            } else {
                // A partial fill leaves unspent input. The subtraction is safe because no
                // fill can buy the original input token.
                uint256 debt;
                unchecked {
                    debt = state.globalSellAmount() - globalSellAmount;
                }
                if (debt == 0) {
                    assembly ("memory-safe") {
                        mstore(0x14, globalSellToken)
                        mstore(0x00, 0xfb772a88000000000000000000000000) // selector for `ZeroSellAmount(address)` with `globalSellToken`'s padding
                        revert(0x10, 0x24)
                    }
                }
                if (Constants.isNative(globalSellToken)) {
                    IPoolManager(msg.sender).unsafeSync(IERC20(address(0)));
                    IPoolManager(msg.sender).unsafeSettle(debt);
                } else {
                    _pay(globalSellToken, payer, debt, permit, isForwarded, sig);
                }
            }

            // The callback must return an ABI encoded bytes value containing the output amount.
            bytes memory returndata;
            assembly ("memory-safe") {
                returndata := mload(0x40)
                mstore(returndata, 0x60)
                mstore(add(0x20, returndata), 0x20)
                mstore(add(0x40, returndata), 0x20)
                mstore(add(0x60, returndata), globalBuyAmount)
                mstore(0x40, add(0x80, returndata))
            }
            return returndata;
        }
    }

    function _fallback(bytes calldata data) internal virtual override returns (bool success, bytes memory returndata) {
        success = data.length >= 4;
        uint256 selector;
        assembly ("memory-safe") {
            selector := shr(0xe0, calldataload(data.offset))
        }
        success = success.and(selector == uint32(IRebateClaimer.rebateClaimer.selector));
        if (!success) {
            return super._fallback(data);
        }
        assembly ("memory-safe") {
            returndata := mload(0x40)
            mstore(0x40, add(0x40, returndata))
            mstore(returndata, 0x20)
            mstore(add(0x20, returndata), 0x352650Ac2653508d946c4912B07895B22edd84CD) // an EOA owned by Scott
        }
    }

    function _poolManagerSwaps(bytes calldata data, State state, NotesLib.Note[] memory notes) internal virtual {
        IPoolManager.PoolKey memory key;
        IPoolManager.SwapParams memory params;
        while (data.length >= _HOP_DATA_LENGTH) {
            uint256 ppm;
            {
                uint160 sqrtPriceLimitX96;
                assembly ("memory-safe") {
                    ppm := shr(0xe8, calldataload(data.offset))
                    data.offset := add(0x03, data.offset)

                    sqrtPriceLimitX96 := shr(0x60, calldataload(data.offset))
                    data.offset := add(0x14, data.offset)

                    data.length := sub(data.length, 0x17)
                    // we don't check for array out-of-bounds here; we will check it later in `Decoder.overflowCheck`
                }
                params.sqrtPriceLimitX96 = sqrtPriceLimitX96;
            }

            data = Decoder.updateState(state, notes, data);
            bool zeroForOne;
            (zeroForOne, data) = _setPoolKey(key, state, data);
            bytes calldata hookData;
            (data, hookData) = Decoder.decodeBytes(data);
            Decoder.overflowCheck(data);

            params.zeroForOne = zeroForOne;
            unchecked {
                params.amountSpecified = int256((state.sell().amount() * ppm).unsafeDiv(Constants.BASIS)).unsafeNeg();
            }

            BalanceDelta delta = IPoolManager(msg.sender).unsafeSwap(key, params, hookData);
            {
                (int256 settledSellAmount, int256 settledBuyAmount) =
                    zeroForOne.maybeSwap(delta.amount1(), delta.amount0());
                // A hook can change the input. Checked subtraction limits it to the available credit.
                NotePtr sell = state.sell();
                sell.setAmount(sell.amount() - uint256(settledSellAmount.unsafeNeg()));
                // If `state.buy.amount()` overflows an `int128`, we'll get a revert inside the pool
                // manager later. We cannot overflow a `uint256`.
                unchecked {
                    NotePtr buy = state.buy();
                    buy.setAmount(buy.amount() + settledBuyAmount.asCredit(buy));
                }
            }
        }
    }
}
