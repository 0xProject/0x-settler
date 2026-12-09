// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

import {IERC20} from "@forge-std/interfaces/IERC20.sol";
import {ArbitrumBridgeSettler} from "src/chains/Arbitrum/BridgeSettler.sol";
import {EcoTestBase} from "../Eco.t.sol";

contract EcoArbitrumTest is EcoTestBase {
    function _testBridgeSettler() internal override {
        bridgeSettler = new ArbitrumBridgeSettler(bytes20(0));
    }

    function _testChainId() internal pure override returns (string memory) {
        return "arbitrum";
    }

    function _testBlockNumber() internal pure override returns (uint256) {
        return 530800000;
    }

    function _token() internal pure override returns (IERC20) {
        return IERC20(0xaf88d065e77c8cC2239327C5EDb3A432268e5831);
    }
}
