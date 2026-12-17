// SPDX-License-Identifier: MIT
pragma solidity =0.8.34;

import {
    RobinHoodCommon,
    FlashSwap,
    FlashSwapBalancerV3,
    FlashSwapEkuboV3,
    FlashSwapUniswapV4,
    FlashSwapPancakeInfinity
} from "./Common.sol";
import {SettlerMetaTxn} from "../../SettlerMetaTxn.sol";

import {ISettlerActions} from "../../ISettlerActions.sol";

// Solidity inheritance is stupid
import {SettlerBase} from "../../SettlerBase.sol";
import {AbstractContext} from "../../Context.sol";
import {Permit2PaymentAbstract} from "../../core/Permit2PaymentAbstract.sol";
import {Permit2PaymentBase} from "../../core/Permit2Payment.sol";

/// @custom:security-contact security@0x.org
contract RobinHoodSettlerMetaTxn is SettlerMetaTxn, RobinHoodCommon {
    constructor(bytes20 gitCommit) SettlerBase(gitCommit) {}

    function _dispatchVIP(uint256 action, bytes calldata data, bytes calldata sig)
        internal
        virtual
        override
        DANGEROUS_freeMemory
        returns (bool)
    {
        if (super._dispatchVIP(action, data, sig)) {
            return true;
        }

        FlashSwap venue;
        if (action == uint32(ISettlerActions.METATXN_UNISWAPV4_VIP.selector)) {
            venue = FlashSwapUniswapV4;
        } else if (action == uint32(ISettlerActions.METATXN_PANCAKE_INFINITY_VIP.selector)) {
            venue = FlashSwapPancakeInfinity;
        } else if (action == uint32(ISettlerActions.METATXN_BALANCERV3_VIP.selector)) {
            venue = FlashSwapBalancerV3;
        } else if (action == uint32(ISettlerActions.METATXN_EKUBOV3_VIP.selector)) {
            venue = FlashSwapEkuboV3;
        } else {
            return false;
        }
        _swapFlashVIP(venue, data, sig);
        return true;
    }

    // Solidity inheritance is stupid
    function _dispatch(uint256 i, uint256 action, bytes calldata data, AllowedSlippage memory slippage)
        internal
        virtual
        override(SettlerBase, RobinHoodCommon)
        returns (bool)
    {
        return super._dispatch(i, action, data, slippage);
    }

    function _msgSender() internal view virtual override(SettlerMetaTxn, AbstractContext) returns (address) {
        return super._msgSender();
    }

    function _isRestrictedTarget(address target)
        internal
        view
        virtual
        override(SettlerMetaTxn, RobinHoodCommon)
        returns (bool)
    {
        return super._isRestrictedTarget(target);
    }

    function _fallback(bytes calldata data)
        internal
        virtual
        override(Permit2PaymentAbstract, RobinHoodCommon)
        returns (bool, bytes memory)
    {
        return super._fallback(data);
    }
}
