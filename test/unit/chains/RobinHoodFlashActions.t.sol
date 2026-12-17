// SPDX-License-Identifier: MIT
pragma solidity =0.8.34;

import {Test} from "@forge-std/Test.sol";
import {ISignatureTransfer} from "@permit2/interfaces/ISignatureTransfer.sol";
import {ISettlerActions} from "src/ISettlerActions.sol";
import {ISettlerBase} from "src/interfaces/ISettlerBase.sol";
import {RobinHoodSettler} from "src/chains/RobinHood/TakerSubmitted.sol";
import {IBalancerV3Vault} from "src/core/BalancerV3.sol";
import {CORE, IEkuboCore} from "src/core/EkuboV3.sol";
import {Encoder} from "src/core/FlashAccountingCommon.sol";
import {CallbackNotSpent} from "src/core/SettlerErrors.sol";
import {IPoolManager} from "src/core/UniswapV4Types.sol";
import {uniswapV4ForkId, uniswapV4RobinhoodPoolManager} from "src/core/univ4forks/UniswapV4.sol";

contract RobinHoodFlashActionsTest is Test {
    address private constant BUSH = 0xB055000fbE3cc9bDE7742C583a86cc6283E3fF85;
    RobinHoodSettler private settler;

    function setUp() public {
        settler = new RobinHoodSettler(bytes20(0));
    }

    function testBushWithoutPermit() public {
        address sellToken = address(0x1234);
        address recipient = address(0xbeef);
        bytes[] memory actions = new bytes[](1);
        actions[0] =
            abi.encodeCall(ISettlerActions.BALANCERV3, (recipient, sellToken, 500_000, false, 1, 2, hex"deadbeef", 3));
        // The payer is Settler. Hash parameters count 96-byte records in the callback.
        bytes memory payload = abi.encodePacked(
            recipient,
            uint128(3),
            uint128(96),
            uint128(192),
            false,
            address(settler),
            sellToken,
            uint24(500_000),
            hex"deadbeef"
        );
        bytes memory expected = abi.encodePacked(IBalancerV3Vault.unlock.selector, uint256(32), payload.length, payload);
        ISettlerBase.AllowedSlippage memory slippage;
        vm.expectCall(BUSH, expected);
        vm.expectPartialRevert(CallbackNotSpent.selector);
        settler.execute(slippage, actions, bytes32(0));
    }

    function testVIPUniswapV4AndEkubo() public {
        ISignatureTransfer.PermitTransferFrom memory permit;
        permit.permitted = ISignatureTransfer.TokenPermissions(address(0x1234), 123);
        bytes[] memory actions = new bytes[](1);
        ISettlerBase.AllowedSlippage memory slippage;

        actions[0] = abi.encodeCall(
            ISettlerActions.UNISWAPV4_VIP, (address(this), permit, uniswapV4ForkId, true, 1, 2, hex"12", hex"34", 3)
        );
        bytes memory expected = Encoder.encodeVIP(
            uint32(IPoolManager.unlock.selector), address(this), true, 1, 2, hex"12", permit, hex"34", false, 3, 0
        );
        vm.expectCall(address(uniswapV4RobinhoodPoolManager), expected);
        vm.expectPartialRevert(CallbackNotSpent.selector);
        settler.execute(slippage, actions, bytes32(0));

        actions[0] =
            abi.encodeCall(ISettlerActions.EKUBOV3_VIP, (address(this), permit, true, 1, 2, hex"12", hex"34", 3));
        expected = Encoder.encodeVIP(
            uint32(IEkuboCore.lock.selector), address(this), true, 1, 2, hex"12", permit, hex"34", false, 3, 0
        );
        vm.expectCall(address(CORE), expected);
        vm.expectPartialRevert(CallbackNotSpent.selector);
        settler.execute(slippage, actions, bytes32(0));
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

        // The size limit on fills must take precedence over a malformed signature offset.
        assembly ("memory-safe") {
            mstore(add(0x144, action), mload(action))
        }
        vm.expectRevert(abi.encodeWithSignature("Panic(uint256)", 0x41));
        settler.execute(slippage, actions, bytes32(0));
    }

    function testVIPRejectsDirtyForkId() public {
        ISignatureTransfer.PermitTransferFrom memory permit;
        bytes[] memory actions = new bytes[](1);
        actions[0] = abi.encodeWithSelector(
            ISettlerActions.PANCAKE_INFINITY_VIP.selector,
            address(this),
            permit,
            uint256(0x100),
            false,
            1,
            2,
            hex"12",
            hex"34",
            0
        );
        ISettlerBase.AllowedSlippage memory slippage;
        vm.expectRevert(bytes(""));
        settler.execute(slippage, actions, bytes32(0));
    }
}
