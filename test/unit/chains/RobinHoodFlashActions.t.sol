// SPDX-License-Identifier: MIT
pragma solidity =0.8.34;

import {Test} from "@forge-std/Test.sol";
import {ISignatureTransfer} from "@permit2/interfaces/ISignatureTransfer.sol";
import {ISettlerActions} from "src/ISettlerActions.sol";
import {ISettlerBase} from "src/interfaces/ISettlerBase.sol";
import {RobinHoodSettler} from "src/chains/RobinHood/TakerSubmitted.sol";
import {IBalancerV3Vault} from "src/core/BalancerV3.sol";
import {Encoder} from "src/core/FlashAccountingCommon.sol";
import {CallbackNotSpent} from "src/core/SettlerErrors.sol";

contract RobinHoodFlashActionsTest is Test {
    address private constant BUSH = 0xB055000fbE3cc9bDE7742C583a86cc6283E3fF85;
    RobinHoodSettler private settler;

    function setUp() public {
        settler = new RobinHoodSettler(bytes20(0));
    }

    function testVIPReorderedTails() public {
        address recipient = address(0xbeef);
        ISignatureTransfer.PermitTransferFrom memory permit;
        permit.permitted = ISignatureTransfer.TokenPermissions(address(0x1234), 123);
        permit.nonce = 5;
        permit.deadline = 21;
        bytes memory sig = hex"010203";
        bytes memory fills = hex"deadbeef";
        // Both tails are unaligned. The signature precedes the fills, and the final tail has no right padding.
        uint256 sigOffset = 11 * 32 + 1;
        uint256 fillsOffset = sigOffset + 32 + sig.length + 2;
        bytes[] memory actions = new bytes[](1);
        actions[0] = abi.encodePacked(
            ISettlerActions.BALANCERV3_VIP.selector,
            abi.encode(recipient, permit, false, 1, 2, fillsOffset, sigOffset, 3),
            hex"ff",
            sig.length,
            sig,
            hex"aaaa",
            fills.length,
            fills
        );
        bytes memory expected = Encoder.encodeVIP(
            uint32(IBalancerV3Vault.unlock.selector), recipient, false, 1, 2, fills, permit, sig, false, 3, 0
        );
        ISettlerBase.AllowedSlippage memory slippage;
        vm.expectCall(BUSH, expected);
        // The local address has no code to return the required callback.
        vm.expectPartialRevert(CallbackNotSpent.selector);
        settler.execute(slippage, actions, bytes32(0));
    }

    function testVIPRejectsInvalidFields() public {
        ISignatureTransfer.PermitTransferFrom memory permit;
        bytes[] memory actions = new bytes[](1);
        bytes memory action =
            abi.encodeCall(ISettlerActions.BALANCERV3_VIP, (address(this), permit, false, 1, 2, hex"12", hex"34", 0));
        actions[0] = action;
        ISettlerBase.AllowedSlippage memory slippage;
        assembly ("memory-safe") {
            mstore(add(0x44, action), shl(0xa0, 0x01)) // padding of the permitted token address
        }
        vm.expectRevert(bytes(""));
        settler.execute(slippage, actions, bytes32(0));

        assembly ("memory-safe") {
            mstore(add(0x44, action), 0x00)
            mstore(add(0x124, action), mload(action)) // fills offset beyond the action
        }
        vm.expectRevert(bytes(""));
        settler.execute(slippage, actions, bytes32(0));

        assembly ("memory-safe") {
            mstore(add(0x124, action), 0x160)
            mstore(add(0x184, action), shl(0x40, 0x01)) // fills length above the ABI decoder's allocation limit
        }
        vm.expectRevert(abi.encodeWithSignature("Panic(uint256)", 0x41));
        settler.execute(slippage, actions, bytes32(0));
    }
}
