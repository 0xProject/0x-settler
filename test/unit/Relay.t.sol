// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

import {IERC20} from "@forge-std/interfaces/IERC20.sol";
import {ISignatureTransfer} from "@permit2/interfaces/ISignatureTransfer.sol";
import {IBridgeSettlerActions} from "src/bridge/IBridgeSettlerActions.sol";
import {ALLOWANCE_HOLDER} from "src/allowanceholder/IAllowanceHolder.sol";
import {BridgeSettlerUnitTest} from "./BridgeSettler.t.sol";
import {Utils} from "./Utils.sol";
import {Relay} from "src/core/Relay.sol";
import {ActionDataBuilder} from "../utils/ActionDataBuilder.sol";

contract RelayTest is BridgeSettlerUnitTest, Utils {
    function testBridgeNative() public {
        address to = makeAddr("to");
        bytes32 requestId = keccak256("requestId - native transfer");

        bytes[] memory bridgeActions =
            ActionDataBuilder.build(abi.encodeCall(IBridgeSettlerActions.BRIDGE_NATIVE_TO_RELAY, (to, requestId)));

        deal(address(this), 1000);

        vm.expectEmit(true, true, true, true);
        emit Relay.RelayAction(requestId);
        vm.expectCall(to, abi.encode(requestId));
        bridgeSettler.execute{value: 1000}(bridgeActions, bytes32(0));

        assertEq(to.balance, 1000, "Assets were not received");
    }

    function testBridgeERC20() public {
        address to = makeAddr("to");
        bytes32 requestId = keccak256("requestId - ERC20 transfer");
        uint256 amount = 1000;

        bytes[] memory bridgeActions = ActionDataBuilder.build(
            _getDefaultTransferFrom(address(token), amount),
            abi.encodeCall(IBridgeSettlerActions.BRIDGE_ERC20_TO_RELAY, (address(token), to, requestId))
        );

        deal(address(token), address(this), amount);
        token.approve(address(ALLOWANCE_HOLDER), amount);

        vm.expectEmit(true, true, true, true);
        emit Relay.RelayAction(requestId);
        vm.expectCall(address(token), abi.encodePacked(abi.encodeCall(IERC20.transfer, (to, amount - 1)), requestId));
        ALLOWANCE_HOLDER.exec(
            address(bridgeSettler),
            address(token),
            amount,
            payable(address(bridgeSettler)),
            abi.encodeCall(bridgeSettler.execute, (bridgeActions, bytes32(0)))
        );

        assertEq(token.balanceOf(address(bridgeSettler)), 1);
        assertEq(token.balanceOf(to), amount - 1, "Assets were not received");
    }

    function testBridgeERC20PropagatesTransferRevert() public {
        address to = makeAddr("to");
        bytes32 requestId = keccak256("requestId - ERC20 transfer");
        uint256 amount = 1000;
        bytes memory reason = abi.encodeWithSignature("Error(string)", "token transfer refused");
        bytes[] memory bridgeActions = ActionDataBuilder.build(
            abi.encodeCall(IBridgeSettlerActions.BRIDGE_ERC20_TO_RELAY, (address(token), to, requestId))
        );

        deal(address(token), address(bridgeSettler), amount);
        vm.mockCallRevert(
            address(token), abi.encodePacked(abi.encodeCall(IERC20.transfer, (to, amount - 1)), requestId), reason
        );
        vm.expectRevert(reason);
        bridgeSettler.execute(bridgeActions, bytes32(0));
    }
}
