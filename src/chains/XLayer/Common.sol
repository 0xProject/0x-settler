// SPDX-License-Identifier: MIT
pragma solidity =0.8.34;

import {SettlerBase} from "../../SettlerBase.sol";
import {Select} from "../../core/Select.sol";

import {IERC20} from "@forge-std/interfaces/IERC20.sol";
import {UniswapV4} from "../../core/UniswapV4.sol";
import {FreeMemory} from "../../utils/FreeMemory.sol";

import {ISettlerActions} from "../../ISettlerActions.sol";
import {ISignatureTransfer} from "@permit2/interfaces/ISignatureTransfer.sol";
import {revertUnknownForkId} from "../../core/SettlerErrors.sol";

import {
    uniswapV3XLayerFactory,
    uniswapV3InitHash,
    uniswapV3ForkId,
    IUniswapV3Callback
} from "../../core/univ3forks/UniswapV3.sol";
import {pancakeSwapV3InitHash, IPancakeSwapV3Callback} from "../../core/univ3forks/PancakeSwapV3.sol";
import {IAlgebraCallback} from "../../core/univ3forks/Algebra.sol";
import {
    quickSwapV3XLayerFactory,
    quickSwapV3XLayerInitHash,
    quickSwapV3ForkId
} from "../../core/univ3forks/QuickSwapV3.sol";
import {dackieSwapV3XLayerFactory, dackieSwapV3ForkId} from "../../core/univ3forks/DackieSwapV3.sol";
import {
    potatoSwapV3Factory,
    potatoSwapV3InitHash,
    potatoSwapV3ForkId,
    IPotatoSwapV3Callback
} from "../../core/univ3forks/PotatoSwapV3.sol";
import {okieSwapV3Factory, okieSwapV3ForkId} from "../../core/univ3forks/OkieSwapV3.sol";
import {revoSwapV3Factory, revoSwapV3ForkId} from "../../core/univ3forks/RevoSwapV3.sol";
import {stationDexV3Factory, stationDexV3ForkId} from "../../core/univ3forks/StationDexV3.sol";

import {IPoolManager} from "../../core/UniswapV4Types.sol";
import {uniswapV4XLayerPoolManager, uniswapV4ForkId} from "../../core/univ4forks/UniswapV4.sol";

// Solidity inheritance is stupid
import {SettlerSwapAbstract} from "../../SettlerAbstract.sol";
import {Permit2PaymentAbstract} from "../../core/Permit2PaymentAbstract.sol";

abstract contract XLayerMixin is FreeMemory, SettlerBase, UniswapV4 {
    constructor() {
        assert(block.chainid == _chainId() || block.chainid == 31337);
    }

    function _chainId() internal pure override returns (uint256) {
        return 196;
    }

    function _dispatch(uint256 i, uint256 action, bytes calldata data, AllowedSlippage memory slippage)
        internal
        virtual
        override(SettlerSwapAbstract, SettlerBase)
        DANGEROUS_freeMemory
        returns (bool)
    {
        if (super._dispatch(i, action, data, slippage)) {
            return true;
        } else if (action == uint32(ISettlerActions.UNISWAPV4.selector)) {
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

            sellToUniswapV4(recipient, sellToken, ppm, forkId, feeOnTransfer, hashMul, hashMod, fills, amountOutMin);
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
        if (forkId == uniswapV3ForkId) {
            factory = uniswapV3XLayerFactory;
            initHash = uniswapV3InitHash;
            callbackSelector = uint32(IUniswapV3Callback.uniswapV3SwapCallback.selector);
        } else if (forkId == quickSwapV3ForkId) {
            factory = quickSwapV3XLayerFactory;
            initHash = quickSwapV3XLayerInitHash;
            callbackSelector = uint32(IAlgebraCallback.algebraSwapCallback.selector);
        } else if (forkId == dackieSwapV3ForkId) {
            factory = dackieSwapV3XLayerFactory;
            initHash = pancakeSwapV3InitHash;
            callbackSelector = uint32(IPancakeSwapV3Callback.pancakeV3SwapCallback.selector);
        } else if (forkId == potatoSwapV3ForkId) {
            factory = potatoSwapV3Factory;
            initHash = potatoSwapV3InitHash;
            callbackSelector = uint32(IPotatoSwapV3Callback.swapV3SwapCallback.selector);
        } else if (forkId == okieSwapV3ForkId) {
            factory = okieSwapV3Factory;
            initHash = pancakeSwapV3InitHash;
            callbackSelector = uint32(IPancakeSwapV3Callback.pancakeV3SwapCallback.selector);
        } else if (forkId == revoSwapV3ForkId) {
            factory = revoSwapV3Factory;
            initHash = pancakeSwapV3InitHash;
            callbackSelector = uint32(IPancakeSwapV3Callback.pancakeV3SwapCallback.selector);
        } else if (forkId == stationDexV3ForkId) {
            factory = stationDexV3Factory;
            initHash = uniswapV3InitHash;
            callbackSelector = uint32(IUniswapV3Callback.uniswapV3SwapCallback.selector);
        } else {
            revertUnknownForkId(forkId);
        }
    }

    function _uniV4ForkInfo(uint8 forkId) internal pure override returns (IPoolManager poolManager) {
        if (forkId == uniswapV4ForkId) {
            poolManager = uniswapV4XLayerPoolManager;
        } else {
            revertUnknownForkId(forkId);
        }
    }

    // I hate Solidity inheritance
    function _fallback(bytes calldata data)
        internal
        virtual
        override(Permit2PaymentAbstract, UniswapV4)
        returns (bool success, bytes memory returndata)
    {
        return super._fallback(data);
    }
}

// `Select` is listed last so that candidate selection sits above the chain actions in the
// linearization; see `Select`.
abstract contract XLayerCommon is XLayerMixin, Select {
    function _dispatch(uint256 i, uint256 action, bytes calldata data, AllowedSlippage memory slippage)
        internal
        virtual
        override(XLayerMixin, Select)
        returns (bool)
    {
        return super._dispatch(i, action, data, slippage);
    }

    function _fallback(bytes calldata data)
        internal
        virtual
        override(XLayerMixin, Permit2PaymentAbstract)
        returns (bool success, bytes memory returndata)
    {
        return super._fallback(data);
    }
}
