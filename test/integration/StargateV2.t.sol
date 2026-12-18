// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

import {IERC20} from "@forge-std/interfaces/IERC20.sol";
import {Test} from "@forge-std/Test.sol";
import {ISignatureTransfer} from "@permit2/interfaces/ISignatureTransfer.sol";
import {BridgeSettlerIntegrationTest} from "./BridgeSettler.t.sol";
import {ALLOWANCE_HOLDER} from "src/allowanceholder/IAllowanceHolder.sol";
import {IBridgeSettlerActions} from "src/bridge/IBridgeSettlerActions.sol";
import {ArbitrumBridgeSettler} from "src/chains/Arbitrum/BridgeSettler.sol";
import {TempoBridgeSettler} from "src/chains/Tempo/BridgeSettler.sol";
import {IStargateV2, IOFT} from "src/core/StargateV2.sol";
import {ETH_ADDRESS} from "src/core/Constants.sol";
import {ActionDataBuilder} from "../utils/ActionDataBuilder.sol";
import {LibBytes} from "../utils/LibBytes.sol";
import {IReceivePolicyRegistry} from "./tempo/RecipientCheck.t.sol";
import {ReceivePolicyBlocked} from "src/core/SettlerErrors.sol";

contract StargateV2Test is BridgeSettlerIntegrationTest {
    using LibBytes for bytes;

    address pool;

    receive() external payable {}

    function _testBridgeSettler() internal override {
        bridgeSettler = new ArbitrumBridgeSettler(bytes20(0));
    }

    function _prepareSendToken(uint256 amount)
        internal
        returns (IOFT.SendParam memory sendParam, IOFT.MessagingFee memory messagingFee, uint256 fee)
    {
        sendParam = IOFT.SendParam({
            dstEid: uint32(30110), // ARBITRUM
            to: bytes32(uint256(uint160(makeAddr("recipient")))),
            amountLD: amount,
            minAmountLD: amount,
            extraOptions: bytes(""),
            composeMsg: bytes(""),
            oftCmd: bytes("") // TAXI mode
        });

        (,, IOFT.OFTReceipt memory receipt) = IOFT(pool).quoteOFT(sendParam);
        sendParam.minAmountLD = receipt.amountReceivedLD;

        messagingFee = IOFT(pool).quoteSend(sendParam, false);
        fee = messagingFee.nativeFee;
    }

    function testBridgeNative() public {
        // native pool
        pool = 0x77b2043768d28E9C9aB44E1aBfC95944bcE57931;
        uint256 amount = 1 ether;

        (IOFT.SendParam memory sendParam, IOFT.MessagingFee memory messagingFee, uint256 fee) =
            _prepareSendToken(amount);

        sendParam.amountLD = 0; // send 0 to let settler inject the value
        bytes[] memory bridgeActions = ActionDataBuilder.build(
            abi.encodeCall(
                IBridgeSettlerActions.BRIDGE_TO_STARGATE_V2,
                (ETH_ADDRESS, pool, abi.encode(sendParam, messagingFee, address(this)))
            )
        );
        uint256 excess = 10;
        sendParam.amountLD = amount + excess;

        deal(address(bridgeSettler), excess);
        deal(address(this), amount + fee);
        uint256 balanceBefore = address(pool).balance;
        vm.expectCall(
            pool, amount + excess + fee, abi.encodeCall(IStargateV2.sendToken, (sendParam, messagingFee, address(this)))
        );
        bridgeSettler.execute{value: amount + fee}(bridgeActions, bytes32(0));
        uint256 balanceAfter = address(pool).balance;

        assertEq(balanceAfter - balanceBefore, amount, "Assets were not received");
        assertEq(address(this).balance, excess, "Excess was not returned");
    }

    function testBridgeERC20() public {
        // USDC pool
        pool = 0xc026395860Db2d07ee33e05fE50ed7bD583189C7;
        token = IERC20(0xA0b86991c6218b36c1d19D4a2e9Eb0cE3606eB48);
        uint256 amount = 10000;

        deal(address(token), address(this), amount);
        token.approve(address(ALLOWANCE_HOLDER), amount);

        (IOFT.SendParam memory sendParam, IOFT.MessagingFee memory messagingFee, uint256 fee) =
            _prepareSendToken(amount - 1);

        sendParam.amountLD = 0; // send 0 to let settler inject the value
        bytes[] memory bridgeActions = ActionDataBuilder.build(
            _getDefaultTransferFrom(address(token), amount),
            abi.encodeCall(
                IBridgeSettlerActions.BRIDGE_TO_STARGATE_V2,
                (address(token), pool, abi.encode(sendParam, messagingFee, address(this)))
            )
        );
        sendParam.amountLD = amount - 1;

        deal(address(this), fee);
        uint256 balanceBefore = token.balanceOf(pool);
        vm.expectCall(pool, fee, abi.encodeCall(IStargateV2.sendToken, (sendParam, messagingFee, address(this))));
        ALLOWANCE_HOLDER.exec{value: fee}(
            address(bridgeSettler),
            address(token),
            amount,
            payable(address(bridgeSettler)),
            abi.encodeCall(bridgeSettler.execute, (bridgeActions, bytes32(0)))
        );
        uint256 balanceAfter = token.balanceOf(pool);

        assertEq(token.balanceOf(address(bridgeSettler)), 1);
        assertEq(balanceAfter - balanceBefore, amount - 1, "Assets were not received");
    }
}

interface ILZEndpointDollar is IERC20 {
    function wrap(address token, address to, uint256 amount) external;
}

contract TempoStargateV2Sender {
    function verifyBlocked(TempoBridgeSettler bridgeSettler) external {
        IReceivePolicyRegistry(0x403c000000000000000000000000000000000000).setReceivePolicy(1, 0, address(0));
        address token = 0x20C000000000000000000000b9537d11c60E8b50;
        IOFT.SendParam memory sendParam;
        IOFT.MessagingFee memory fee;
        bytes[] memory actions = ActionDataBuilder.build(
            abi.encodeCall(
                IBridgeSettlerActions.BRIDGE_TO_STARGATE_V2,
                (token, address(this), abi.encode(sendParam, fee, address(this)))
            )
        );
        try bridgeSettler.execute(actions, bytes32(0)) {
            revert("blocked pool accepted");
        } catch (bytes memory reason) {
            require(
                keccak256(reason) == keccak256(abi.encodeWithSelector(ReceivePolicyBlocked.selector, address(this))),
                "incorrect rejection"
            );
        }
        require(IERC20(token).allowance(address(bridgeSettler), address(this)) == 0, "blocked pool approved");
    }

    function verify(TempoBridgeSettler bridgeSettler) external {
        IERC20 token = IERC20(0x20C000000000000000000000b9537d11c60E8b50);
        ILZEndpointDollar lzd = ILZEndpointDollar(0x0cEb237E109eE22374a567c6b09F373C73FA4cBb);
        address pool = 0x8c76e2F6C5ceDA9AA7772e7efF30280226c44392;
        uint256 amount = 10_000_000;
        IOFT.SendParam memory sendParam = IOFT.SendParam({
            dstEid: 30101,
            to: bytes32(uint256(uint160(address(this)))),
            amountLD: amount - 1,
            minAmountLD: amount - 1,
            extraOptions: "",
            composeMsg: "",
            oftCmd: ""
        });
        (,, IOFT.OFTReceipt memory receipt) = IOFT(pool).quoteOFT(sendParam);
        sendParam.minAmountLD = receipt.amountReceivedLD;
        IOFT.MessagingFee memory fee = IOFT(pool).quoteSend(sendParam, false);
        require(fee.nativeFee != 0, "zero messaging fee");
        uint256 total = amount + fee.nativeFee;
        uint256 balanceBefore = token.balanceOf(address(this));
        uint256 supplyBefore = token.totalSupply();
        token.approve(address(ALLOWANCE_HOLDER), total);
        sendParam.amountLD = 0;
        bytes[] memory actions = ActionDataBuilder.build(
            abi.encodeCall(
                IBridgeSettlerActions.TRANSFER_FROM,
                (
                    address(bridgeSettler),
                    ISignatureTransfer.PermitTransferFrom({
                        permitted: ISignatureTransfer.TokenPermissions({token: address(token), amount: total}),
                        nonce: 0,
                        deadline: block.timestamp
                    }),
                    bytes("")
                )
            ),
            abi.encodeCall(
                IBridgeSettlerActions.BASIC,
                (address(0), 0, address(token), 0, abi.encodeCall(IERC20.approve, (address(lzd), fee.nativeFee)))
            ),
            abi.encodeCall(
                IBridgeSettlerActions.BASIC,
                (
                    address(0),
                    0,
                    address(lzd),
                    0,
                    abi.encodeCall(ILZEndpointDollar.wrap, (address(token), address(bridgeSettler), fee.nativeFee))
                )
            ),
            abi.encodeCall(
                IBridgeSettlerActions.BRIDGE_TO_STARGATE_V2,
                (address(token), pool, abi.encode(sendParam, fee, address(this)))
            )
        );
        ALLOWANCE_HOLDER.exec(
            address(bridgeSettler),
            address(token),
            total,
            payable(address(bridgeSettler)),
            abi.encodeCall(bridgeSettler.execute, (actions, bytes32(0)))
        );
        require(token.balanceOf(address(this)) == balanceBefore - total, "incorrect payment");
        require(token.totalSupply() == supplyBefore - (amount - 1), "incorrect burn");
        require(token.balanceOf(address(bridgeSettler)) == 1, "unspent bridge token");
        require(lzd.balanceOf(address(bridgeSettler)) == 0, "unspent messaging fee");
    }
}

contract TempoStargateV2Test is Test {
    function testBridgeERC20WithLZD() public {
        _verify(TempoStargateV2Sender.verify.selector);
    }

    function testBridgeERC20BlockedRecipient() public {
        _verify(TempoStargateV2Sender.verifyBlocked.selector);
    }

    function _verify(bytes4 selector) private {
        TempoBridgeSettler bridgeSettler = new TempoBridgeSettler(bytes20(0));
        address sender = 0x306cF24F98fA425b41c3aec2eE369e51Cd177018;
        bytes memory data = abi.encodeWithSelector(selector, bridgeSettler);
        // Tempo's native precompiles require execution on a Tempo node. These overrides
        // change code only for this read-only simulation and preserve the real token state.
        string memory params = string.concat(
            '[{"to":"',
            vm.toString(sender),
            '","data":"',
            vm.toString(data),
            '"},"0x31529ce",{', // Tempo block 51718606
            '"',
            vm.toString(sender),
            '":{"code":"',
            vm.toString(type(TempoStargateV2Sender).runtimeCode),
            '"},"',
            vm.toString(address(bridgeSettler)),
            '":{"code":"',
            vm.toString(address(bridgeSettler).code),
            '"}}]'
        );
        vm.rpc(vm.envOr("TEMPO_RPC_URL", string("https://rpc.tempo.xyz/")), "eth_call", params);
    }
}
