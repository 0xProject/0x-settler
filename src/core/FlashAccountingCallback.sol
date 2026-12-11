// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

import {IERC20} from "@forge-std/interfaces/IERC20.sol";
import {ISignatureTransfer} from "@permit2/interfaces/ISignatureTransfer.sol";
import {SettlerSwapAbstract} from "../SettlerAbstract.sol";
import {SafeTransferLib} from "../vendor/SafeTransferLib.sol";
import {Panic} from "../utils/Panic.sol";
import "./Constants.sol" as Constants;
import {IPoolManager, UnsafePoolManager} from "./UniswapV4Types.sol";
import {NotePtr, NotesLib, State, Decoder, Take, CompactTake} from "./FlashAccountingCommon.sol";

abstract contract FlashAccountingCallback is SettlerSwapAbstract {
    using SafeTransferLib for IERC20;
    using UnsafePoolManager for IPoolManager;

    struct FlashVenue {
        uint32 takeSelector;
        function(bytes calldata, State, NotesLib.Note[] memory) internal swap;
        function(IERC20, address, uint256, ISignatureTransfer.PermitTransferFrom calldata, bool, bytes calldata)
            internal returns (uint256) pay;
    }

    uint32 private constant _EKUBO_WITHDRAW = uint32(bytes4(keccak256("withdraw()")));
    uint32 private constant _BALANCER_SEND_TO = uint32(bytes4(keccak256("sendTo(address,address,uint256)")));

    function _payFlashToken(
        IERC20 sellToken,
        address payer,
        uint256 sellAmount,
        ISignatureTransfer.PermitTransferFrom calldata permit,
        bool isForwarded,
        bytes calldata sig
    ) internal {
        if (payer == address(this)) {
            _checkRecipient(address(this), msg.sender, sellToken);
            sellToken.safeTransfer(msg.sender, sellAmount);
        } else {
            ISignatureTransfer.SignatureTransferDetails memory transferDetails =
                ISignatureTransfer.SignatureTransferDetails({to: msg.sender, requestedAmount: sellAmount});
            _transferFrom(permit, transferDetails, sig, isForwarded);
        }
    }

    function _flashAccountingCallback(bytes calldata data, FlashVenue memory venue) internal returns (bytes memory) {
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
                globalSell.setAmount(
                    venue.pay(globalSell.token(), payer, globalSell.amount(), permit, isForwarded, sig)
                );
            }
            // Ekubo represents an exact input as a positive int128.
            if (venue.takeSelector == _EKUBO_WITHDRAW && globalSell.amount() >> 127 != 0) {
                Panic.panic(Panic.ARITHMETIC_OVERFLOW);
            }
            state.setGlobalSellAmount(globalSell.amount());
        }
        state.checkZeroSellAmount();
        venue.swap(newData, state, notes);
        {
            NotePtr globalSell = state.globalSell();
            (IERC20 globalSellToken, uint256 globalSellAmount) = (globalSell.token(), globalSell.amount());
            _checkRecipient(
                msg.sender, recipient, _recipientCheckNeedsToken() ? state.buy().token() : IERC20(address(0))
            );
            uint256 globalBuyAmount = venue.takeSelector == _EKUBO_WITHDRAW
                ? CompactTake.take(state, notes, venue.takeSelector, recipient, minBuyAmount)
                : Take.take(state, notes, venue.takeSelector, recipient, minBuyAmount);
            if (feeOnTransfer) {
                if (globalSellAmount != 0) {
                    address refundRecipient = payer == address(this) ? address(this) : _msgSender();
                    _checkRecipient(msg.sender, refundRecipient, globalSellToken);
                    if (venue.takeSelector == _EKUBO_WITHDRAW) {
                        CompactTake._callSelector(
                            venue.takeSelector, globalSellToken, refundRecipient, globalSellAmount
                        );
                    } else {
                        Take._callSelector(venue.takeSelector, globalSellToken, refundRecipient, globalSellAmount);
                    }
                }
            } else {
                // A partial fill leaves some of the original sell amount unspent.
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
                // Uniswap V4 and Pancake Infinity share the selectors for taking tokens and settling native currency.
                if (venue.takeSelector == uint32(IPoolManager.take.selector) && Constants.isNative(globalSellToken)) {
                    IPoolManager(msg.sender).unsafeSync(IERC20(address(0)));
                    IPoolManager(msg.sender).unsafeSettle(debt);
                } else {
                    venue.pay(globalSellToken, payer, debt, permit, isForwarded, sig);
                }
            }

            // Balancer expects the amount directly. The other vaults expect an ABI-encoded byte string.
            if (venue.takeSelector == _BALANCER_SEND_TO) {
                return abi.encode(globalBuyAmount);
            }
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
}
