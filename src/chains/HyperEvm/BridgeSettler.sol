// SPDX-License-Identifier: MIT
pragma solidity =0.8.34;

import {IERC20} from "@forge-std/interfaces/IERC20.sol";
import {IBridgeSettlerActions} from "../../bridge/IBridgeSettlerActions.sol";
import {Permit2PaymentAbstract} from "../../core/Permit2PaymentAbstract.sol";
import {BridgeSettler, BridgeSettlerBase} from "../../bridge/BridgeSettler.sol";
import {DeBridge} from "../../core/DeBridge.sol";
import {Across} from "../../core/Across.sol";
import {Mayan} from "../../core/Mayan.sol";
import {XBridge} from "../../core/XBridge.sol";
import {Eco} from "../../core/Eco.sol";

import {BlockHyperEvmSystemContracts} from "./BlockHyperEvmSystemContracts.sol";

// Solidity inheritance is stupid
import {SettlerAbstract} from "../../SettlerAbstract.sol";

contract HyperEvmBridgeSettler is BridgeSettler, BlockHyperEvmSystemContracts, DeBridge, Across, Mayan, XBridge, Eco {
    constructor(bytes20 gitCommit) BridgeSettlerBase(gitCommit) {
        assert(block.chainid == 999 || block.chainid == 31337);
    }

    function _dispatch(uint256 i, uint256 action, bytes calldata data)
        internal
        override(BridgeSettlerBase)
        returns (bool)
    {
        if (super._dispatch(i, action, data)) {
            return true;
        } else if (action == uint32(IBridgeSettlerActions.BRIDGE_TO_DEBRIDGE.selector)) {
            (uint256 globalFee, bytes memory createOrderData) = abi.decode(data, (uint256, bytes));
            bridgeToDeBridge(globalFee, createOrderData);
        } else if (action == uint32(IBridgeSettlerActions.BRIDGE_ERC20_TO_ACROSS.selector)) {
            (address spoke, bytes memory depositData) = abi.decode(data, (address, bytes));
            bridgeERC20ToAcross(spoke, depositData);
        } else if (action == uint32(IBridgeSettlerActions.BRIDGE_NATIVE_TO_ACROSS.selector)) {
            (address spoke, bytes memory depositData) = abi.decode(data, (address, bytes));
            bridgeNativeToAcross(spoke, depositData);
        } else if (action == uint32(IBridgeSettlerActions.BRIDGE_ERC20_TO_MAYAN.selector)) {
            bytes memory protocolAndData = abi.decode(data, (bytes));
            bridgeERC20ToMayan(protocolAndData);
        } else if (action == uint32(IBridgeSettlerActions.BRIDGE_NATIVE_TO_MAYAN.selector)) {
            bytes memory protocolAndData = abi.decode(data, (bytes));
            bridgeNativeToMayan(protocolAndData);
        } else if (action == uint32(IBridgeSettlerActions.BRIDGE_TO_XBRIDGE.selector)) {
            bytes memory sendData = abi.decode(data, (bytes));
            bridgeToXBridge(sendData);
        } else if (action == uint32(IBridgeSettlerActions.BRIDGE_TO_ECO.selector)) {
            bytes memory publishAndFundData = abi.decode(data, (bytes));
            bridgeToEco(publishAndFundData);
        } else {
            return false;
        }
        return true;
    }

    // I hate Solidity inheritance
    function _hasRecipientCheck()
        internal
        pure
        override(SettlerAbstract, BridgeSettlerBase, BlockHyperEvmSystemContracts)
        returns (bool)
    {
        return super._hasRecipientCheck();
    }

    function _checkRecipient(address sender, address recipient, IERC20 buyToken)
        internal
        view
        override(SettlerAbstract, BridgeSettlerBase, BlockHyperEvmSystemContracts)
    {
        super._checkRecipient(sender, recipient, buyToken);
    }

    function _isRestrictedTarget(address target)
        internal
        view
        override(BridgeSettler, BlockHyperEvmSystemContracts, Permit2PaymentAbstract)
        returns (bool)
    {
        return super._isRestrictedTarget(target);
    }
}
