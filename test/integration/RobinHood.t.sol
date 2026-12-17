// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

import {IERC20} from "@forge-std/interfaces/IERC20.sol";

import {ISignatureTransfer} from "@permit2/interfaces/ISignatureTransfer.sol";
import {ISettlerActions} from "src/ISettlerActions.sol";
import {ISettlerBase} from "src/interfaces/ISettlerBase.sol";
import {RobinHoodSettler} from "src/chains/RobinHood/TakerSubmitted.sol";
import {ActionDataBuilder} from "../utils/ActionDataBuilder.sol";

import {BebopPairTest} from "./BebopPairTest.t.sol";
import {BasePairTest} from "./BasePairTest.t.sol";
import {MainnetDefaultFork} from "./BaseForkTest.t.sol";
import {OrvexCLTest} from "./OrvexCL.t.sol";
import {PancakeInfinityTest} from "./PancakeInfinity.t.sol";
import {SettlerBasePairTest} from "./SettlerBasePairTest.t.sol";

contract RobinHoodWETHNVDATest is BebopPairTest, OrvexCLTest {
    function setUp() public override(PancakeInfinityTest, BebopPairTest) {
        super.setUp();
    }

    function _testBlockNumber() internal pure override(MainnetDefaultFork, OrvexCLTest) returns (uint256) {
        return super._testBlockNumber();
    }

    function _testChainId() internal pure override(MainnetDefaultFork, OrvexCLTest) returns (string memory) {
        return super._testChainId();
    }

    function settlerInitCode() internal override(OrvexCLTest, SettlerBasePairTest) returns (bytes memory) {
        return super.settlerInitCode();
    }

    function sqrtPriceLimitX96(IERC20 sellToken, IERC20 buyToken)
        internal
        view
        override(BasePairTest, PancakeInfinityTest)
        returns (uint160)
    {
        return super.sqrtPriceLimitX96(sellToken, buyToken);
    }

    function pancakeInfinityForkName() internal pure override returns (string memory) {
        return "orvex";
    }

    function _testName() internal pure override returns (string memory) {
        return "WETH-NVDA";
    }

    function fromToken() internal pure override returns (IERC20) {
        return IERC20(0x0Bd7D308f8E1639FAb988df18A8011f41EAcAD73); // WETH
    }

    function toToken() internal pure override returns (IERC20) {
        return IERC20(0xd0601CE157Db5bdC3162BbaC2a2C8aF5320D9EEC); // NVDA
    }

    function poolId() internal view virtual override returns (bytes32) {
        return bytes32(0x257df135116403937e4b04b22b796e6746d965090fef574b684c9c294c542490);
    }

    function amount() internal view virtual override returns (uint256) {
        return 0.1 ether;
    }
}

contract RobinHoodBushTest is SettlerBasePairTest {
    function _testChainId() internal pure override returns (string memory) {
        return "robinhood";
    }

    function _testBlockNumber() internal pure override returns (uint256) {
        return 135_564_481;
    }

    function _testName() internal pure override returns (string memory) {
        return "SLV-GLD";
    }

    function fromToken() internal pure override returns (IERC20) {
        return IERC20(0x411eFb0E7f985935DAec3D4C3ebaEa0d0AD7D89f);
    }

    function toToken() internal pure override returns (IERC20) {
        return IERC20(0xC9a981FEE1F9DEc688bb123ccDeCc63D0deBFC4e);
    }

    function amount() internal pure override returns (uint256) {
        return 1_389_383_872_365_268_188;
    }

    function settlerInitCode() internal pure override returns (bytes memory) {
        return bytes.concat(type(RobinHoodSettler).creationCode, abi.encode(bytes20(0)));
    }

    function testBush() public {
        // The shared taker key has delegated code on RobinHood. Permit2 needs an ordinary account for this signature.
        vm.etch(FROM, new bytes(0));
        safeApproveIfBelow(fromToken(), FROM, address(PERMIT2), amount());
        (ISignatureTransfer.PermitTransferFrom memory permit, bytes memory sig) = _getDefaultFromPermit2();
        address pool = 0x69A97375Be3e810cF2b256439c3D3c9eA07b281a;
        bytes memory fills = abi.encodePacked(uint24(1_000_000), uint8(1), toToken(), pool, uint24(0));
        uint256 expectedOut = 160_583_762_567_058_671;
        // The token addresses have opposite parity, so their remainders modulo two are distinct.
        bytes[] memory actions = ActionDataBuilder.build(
            abi.encodeCall(ISettlerActions.BALANCERV3_VIP, (FROM, permit, false, 1, 2, fills, sig, expectedOut))
        );
        ISettlerBase.AllowedSlippage memory slippage;
        uint256 beforeOut = toToken().balanceOf(FROM);

        vm.startPrank(FROM, FROM);
        snapStartName("settler_bushVIP");
        settler.execute(slippage, actions, bytes32(0));
        snapEnd();
        vm.stopPrank();

        assertEq(fromToken().balanceOf(FROM), 0);
        assertEq(toToken().balanceOf(FROM) - beforeOut, expectedOut);
    }
}
