// SPDX-License-Identifier: MIT
pragma solidity =0.8.34;

import {SettlerBase} from "../../SettlerBase.sol";
import {Attest} from "../../core/Attest.sol";

import {IERC20} from "@forge-std/interfaces/IERC20.sol";
import {DodoV2, IDodoV2} from "../../core/DodoV2.sol";
import {MaverickV2, IMaverickV2Pool} from "../../core/MaverickV2.sol";
import {UniswapV4} from "../../core/UniswapV4.sol";
import {IPoolManager} from "../../core/UniswapV4Types.sol";
import {BalancerV3, IBalancerV3Vault, frontierVault} from "../../core/BalancerV3.sol";
import {PancakeInfinity} from "../../core/PancakeInfinity.sol";
import {
    pancakeInfinityVault,
    pancakeInfinityClManager,
    pancakeInfinityBinManager,
    pancakeInfinityForkId
} from "../../core/pancakeInfinityForks/PancakeInfinity.sol";
import {Bebop} from "../../core/Bebop.sol";
import {Hanji} from "../../core/Hanji.sol";
import {FluxPool} from "../../core/FluxPool.sol";

import {IMsgSender} from "../../interfaces/IMsgSender.sol";
import {FreeMemory} from "../../utils/FreeMemory.sol";
import {FastLogic} from "../../utils/FastLogic.sol";

import {ISettlerActions} from "../../ISettlerActions.sol";
import {revertUnknownForkId} from "../../core/SettlerErrors.sol";
import {aeroBaseFactory, aeroInitHash, aeroForkId} from "../../core/univ3forks/Aero.sol";

import {
    uniswapV3BaseFactory,
    uniswapV3InitHash,
    uniswapV3ForkId,
    IUniswapV3Callback
} from "../../core/univ3forks/UniswapV3.sol";
import {
    pancakeSwapV3Factory,
    pancakeSwapV3InitHash,
    pancakeSwapV3ForkId,
    IPancakeSwapV3Callback
} from "../../core/univ3forks/PancakeSwapV3.sol";
import {sushiswapV3Factory, sushiswapV3ForkId} from "../../core/univ3forks/SushiswapV3.sol";
import {
    solidlyV3Factory,
    solidlyV3InitHash,
    solidlyV3ForkId,
    ISolidlyV3Callback
} from "../../core/univ3forks/SolidlyV3.sol";
import {
    aerodromeFactoryV3_0,
    aerodromeFactoryV3_1,
    aerodromeInitHashV3_0,
    aerodromeInitHashV3_1,
    aerodromeForkIdV3_0,
    aerodromeForkIdV3_1
} from "../../core/univ3forks/AerodromeSlipstream.sol";
import {alienBaseV3Factory, alienBaseV3ForkId} from "../../core/univ3forks/AlienBaseV3.sol";
import {swapBasedV3Factory, swapBasedV3ForkId} from "../../core/univ3forks/SwapBasedV3.sol";
import {namiBaseFactory, namiInitHash, namiForkId} from "../../core/univ3forks/Nami.sol";
import {IAlgebraCallback} from "../../core/univ3forks/Algebra.sol";

import {uniswapV4BasePoolManager, uniswapV4ForkId} from "../../core/univ4forks/UniswapV4.sol";

// Solidity inheritance is stupid
import {SettlerSwapAbstract} from "../../SettlerAbstract.sol";
import {Permit2PaymentAbstract} from "../../core/Permit2PaymentAbstract.sol";

abstract contract BaseMixin is
    FreeMemory,
    SettlerBase,
    MaverickV2,
    DodoV2,
    UniswapV4,
    BalancerV3,
    PancakeInfinity,
    Bebop,
    Hanji,
    FluxPool
{
    using FastLogic for bool;

    constructor() {
        assert(block.chainid == _chainId() || block.chainid == 31337);
    }

    function _chainId() internal pure override returns (uint256) {
        return 8453;
    }

    function _pancakeInfinityHandler()
        internal
        pure
        override
        returns (function(bytes calldata) internal returns (bytes memory))
    {
        return _flashSwapCallback;
    }

    function _uniswapV4Handler()
        internal
        pure
        override
        returns (function(bytes calldata) internal returns (bytes memory))
    {
        return _flashSwapCallback;
    }

    function _balancerV3Handler()
        internal
        pure
        override
        returns (function(bytes calldata) internal returns (bytes memory))
    {
        return _flashSwapCallback;
    }

    function _flashSwapCallback(bytes calldata data) private returns (bytes memory) {
        // The fallback has already checked the vault and selector. Using one handler here
        // keeps the compiler from generating a copy of the settlement code for every venue.
        FlashVenue memory venue;
        if (msg.sender == address(_balancerV3Vault())) {
            data = _msgData();
            venue = _balancerV3Venue();
        } else {
            assembly ("memory-safe") {
                data.length := calldataload(add(0x20, data.offset))
                data.offset := add(0x40, data.offset)
            }
            venue = msg.sender == address(uniswapV4BasePoolManager) ? _uniswapV4Venue() : _pancakeInfinityVenue();
        }
        return _flashAccountingCallback(data, venue);
    }

    function _balancerV3Vault() internal pure override returns (IBalancerV3Vault) {
        return frontierVault;
    }

    function _fluxSwap() internal pure override returns (address) {
        return 0x388e0D8f610a80C75e8a049C39DDc5816f56c012;
    }

    function _dispatch(uint256 i, uint256 action, bytes calldata data, AllowedSlippage memory slippage)
        internal
        virtual
        override(SettlerBase, SettlerSwapAbstract)
        DANGEROUS_freeMemory
        returns (bool)
    {
        if (super._dispatch(i, action, data, slippage)) {
            return true;
        } else if ((action == uint32(ISettlerActions.UNISWAPV4.selector))
            .or(action == uint32(ISettlerActions.PANCAKE_INFINITY.selector))) {
            (
                address recipient,
                IERC20 sellToken,
                uint256 ppm,
                uint8 forkId,
                bool feeOnTransfer,
                uint256 hashMul,
                uint256 hashMod,
                bytes memory fills,
                uint256 amountOutMin
            ) = abi.decode(data, (address, IERC20, uint256, uint8, bool, uint256, uint256, bytes, uint256));

            if (action == uint32(ISettlerActions.UNISWAPV4.selector)) {
                sellToUniswapV4(recipient, sellToken, ppm, forkId, feeOnTransfer, hashMul, hashMod, fills, amountOutMin);
            } else { // if (action == uint32(ISettlerActions.PANCAKE_INFINITY.selector))
                sellToPancakeInfinity(
                    recipient, sellToken, ppm, forkId, feeOnTransfer, hashMul, hashMod, fills, amountOutMin
                );
            }
        } else if (action == uint32(ISettlerActions.BALANCERV3.selector)) {
            (
                address recipient,
                IERC20 sellToken,
                uint256 ppm,
                bool feeOnTransfer,
                uint256 hashMul,
                uint256 hashMod,
                bytes memory fills,
                uint256 amountOutMin
            ) = abi.decode(data, (address, IERC20, uint256, bool, uint256, uint256, bytes, uint256));

            sellToBalancerV3(recipient, sellToken, ppm, feeOnTransfer, hashMul, hashMod, fills, amountOutMin);
        } else if (action == uint32(ISettlerActions.MAVERICKV2.selector)) {
            (
                address recipient,
                IERC20 sellToken,
                uint256 ppm,
                IMaverickV2Pool pool,
                bool tokenAIn,
                int32 tickLimit,
                uint256 minBuyAmount
            ) = abi.decode(data, (address, IERC20, uint256, IMaverickV2Pool, bool, int32, uint256));

            sellToMaverickV2(recipient, sellToken, ppm, pool, tokenAIn, tickLimit, minBuyAmount);
        } else if (action == uint32(ISettlerActions.BEBOP.selector)) {
            (
                address recipient,
                IERC20 sellToken,
                ISettlerActions.BebopOrder memory order,
                ISettlerActions.BebopMakerSignature memory makerSignature,
                uint256 amountOutMin
            ) = abi.decode(
                data, (address, IERC20, ISettlerActions.BebopOrder, ISettlerActions.BebopMakerSignature, uint256)
            );

            sellToBebop(payable(recipient), sellToken, order, makerSignature, amountOutMin);
        } else if (action == uint32(ISettlerActions.DODOV2.selector)) {
            (address recipient, IERC20 sellToken, uint256 ppm, IDodoV2 dodo, bool quoteForBase, uint256 minBuyAmount) =
                abi.decode(data, (address, IERC20, uint256, IDodoV2, bool, uint256));

            sellToDodoV2(recipient, sellToken, ppm, dodo, quoteForBase, minBuyAmount);
        } else if (action == uint32(ISettlerActions.HANJI.selector)) {
            (
                IERC20 sellToken,
                uint256 ppm,
                address pool,
                uint256 sellScalingFactor,
                uint256 buyScalingFactor,
                bool isAsk,
                uint256 priceLimit,
                uint256 minBuyAmount
            ) = abi.decode(data, (IERC20, uint256, address, uint256, uint256, bool, uint256, uint256));

            sellToHanji(sellToken, ppm, pool, sellScalingFactor, buyScalingFactor, isAsk, priceLimit, minBuyAmount);
        } else if (action == uint32(ISettlerActions.FLUXPOOL.selector)) {
            (IERC20 sellToken, uint256 ppm, bytes32 poolId, bool zeroForOne, uint256 minBuyAmount) =
                abi.decode(data, (IERC20, uint256, bytes32, bool, uint256));

            sellToFluxPool(sellToken, ppm, poolId, zeroForOne, minBuyAmount);
        } else {
            return false;
        }
        return true;
    }

    function _uniV3ForkInfo(uint8 forkId)
        internal
        pure
        override
        returns (address factory, bytes32 initHash, uint32 callbackSelector)
    {
        initHash = uniswapV3InitHash;
        callbackSelector = uint32(IUniswapV3Callback.uniswapV3SwapCallback.selector);
        if (forkId < aerodromeForkIdV3_0) {
            if (forkId < sushiswapV3ForkId) {
                if (forkId == uniswapV3ForkId) {
                    factory = uniswapV3BaseFactory;
                } else if (forkId == pancakeSwapV3ForkId) {
                    factory = pancakeSwapV3Factory;
                    initHash = pancakeSwapV3InitHash;
                    callbackSelector = uint32(IPancakeSwapV3Callback.pancakeV3SwapCallback.selector);
                } else {
                    revertUnknownForkId(forkId);
                }
            } else {
                if (forkId == sushiswapV3ForkId) {
                    factory = sushiswapV3Factory;
                } else if (forkId == solidlyV3ForkId) {
                    factory = solidlyV3Factory;
                    initHash = solidlyV3InitHash;
                    callbackSelector = uint32(ISolidlyV3Callback.solidlyV3SwapCallback.selector);
                } else {
                    revertUnknownForkId(forkId);
                }
            }
        } else {
            if (forkId < swapBasedV3ForkId) {
                if (forkId == aerodromeForkIdV3_0) {
                    factory = aerodromeFactoryV3_0;
                    initHash = aerodromeInitHashV3_0;
                } else if (forkId == alienBaseV3ForkId) {
                    factory = alienBaseV3Factory;
                } else {
                    revertUnknownForkId(forkId);
                }
            } else {
                if (forkId == swapBasedV3ForkId) {
                    factory = swapBasedV3Factory;
                    initHash = pancakeSwapV3InitHash;
                    callbackSelector = uint32(IPancakeSwapV3Callback.pancakeV3SwapCallback.selector);
                } else if (forkId == aerodromeForkIdV3_1) {
                    factory = aerodromeFactoryV3_1;
                    initHash = aerodromeInitHashV3_1;
                } else if (forkId == namiForkId) {
                    factory = namiBaseFactory;
                    initHash = namiInitHash;
                    callbackSelector = uint32(IAlgebraCallback.algebraSwapCallback.selector);
                } else if (forkId == aeroForkId) {
                    factory = aeroBaseFactory;
                    initHash = aeroInitHash;
                } else {
                    revertUnknownForkId(forkId);
                }
            }
        }
    }

    function _uniV4ForkInfo(uint8 forkId) internal pure override returns (IPoolManager poolManager) {
        if (forkId == uniswapV4ForkId) {
            poolManager = uniswapV4BasePoolManager;
        } else {
            revertUnknownForkId(forkId);
        }
    }

    function _pancakeInfinityForkInfo(uint8 forkId)
        internal
        pure
        override
        returns (address vault, address clManager, address binManager)
    {
        if (forkId == pancakeInfinityForkId) {
            vault = pancakeInfinityVault;
            clManager = pancakeInfinityClManager;
            binManager = pancakeInfinityBinManager;
        } else {
            revertUnknownForkId(forkId);
        }
    }

    function _fallback(bytes calldata data)
        internal
        virtual
        override(Permit2PaymentAbstract, UniswapV4)
        returns (bool success, bytes memory returndata)
    {
        address msgSender = _msgSender();
        uint256 selector;
        assembly ("memory-safe") {
            selector := shr(0xe0, calldataload(data.offset))
        }
        uint256 msgSenderShifted = uint256(uint160(msgSender)) << 96;
        success = (selector == uint32(IMsgSender.msgSender.selector)).and(msgSenderShifted != 0);
        if (!success) {
            return super._fallback(data);
        }
        assembly ("memory-safe") {
            returndata := mload(0x40)
            mstore(0x40, add(0x40, returndata))
            mstore(returndata, 0x20)
            mstore(add(0x20, returndata), shr(0x60, msgSenderShifted))
        }
    }

    // I hate Solidity inheritance
    function _isRestrictedTarget(address target)
        internal
        view
        virtual
        override(Bebop, Permit2PaymentAbstract)
        returns (bool)
    {
        return super._isRestrictedTarget(target);
    }
}

// `Attest` is listed last so that candidate selection sits above the chain actions in the
// linearization; see `Select`.
abstract contract BaseCommon is BaseMixin, Attest {
    function _dispatch(uint256 i, uint256 action, bytes calldata data, AllowedSlippage memory slippage)
        internal
        virtual
        override(BaseMixin, Attest)
        returns (bool)
    {
        return super._dispatch(i, action, data, slippage);
    }

    function _isRestrictedTarget(address target)
        internal
        view
        virtual
        override(BaseMixin, Permit2PaymentAbstract)
        returns (bool)
    {
        return super._isRestrictedTarget(target);
    }

    function _fallback(bytes calldata data)
        internal
        virtual
        override(BaseMixin, Attest)
        returns (bool success, bytes memory returndata)
    {
        return super._fallback(data);
    }
}
