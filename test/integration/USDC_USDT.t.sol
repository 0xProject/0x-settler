// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

import {IERC20} from "@forge-std/interfaces/IERC20.sol";
import {IERC4626} from "@forge-std/interfaces/IERC4626.sol";
import {ICurveV2Pool} from "./vendor/ICurveV2Pool.sol";

import {BalancerV3Test} from "./BalancerV3.t.sol";
import {EkuboV2Test} from "./EkuboV2.t.sol";
import {EkuboV3Test} from "./EkuboV3.t.sol";
import {SettlerPairTest} from "./SettlerPairTest.t.sol";

// Solidity inheritance is stupid
import {AllowanceHolderPairTest} from "./AllowanceHolderPairTest.t.sol";

contract USDCUSDTTest is SettlerPairTest, BalancerV3Test, EkuboV2Test, EkuboV3Test {
    function setUp() public override(SettlerPairTest, BalancerV3Test, EkuboV2Test, EkuboV3Test) {
        super.setUp();
        deal(address(toToken()), FROM, amount());
    }

    function balancerV3Pool() internal pure override returns (address) {
        // Aave V4 boosted USDC/USDT
        return 0x19C725761212Db04235B929909530b1AE9e23f69;
    }

    function fromTokenWrapped() internal pure override returns (IERC4626) {
        return IERC4626(0x531E90a2376902DE8915789Fcc1075e3B0c153E7); // waCoreUSDC
    }

    function toTokenWrapped() internal pure override returns (IERC4626) {
        return IERC4626(0x5eC44a70F309854fe04d495cFE1B5dA63DD1cc73); // waCoreUSDT
    }

    function _testName() internal pure override returns (string memory) {
        return "USDC-USDT";
    }

    function fromToken() internal pure override returns (IERC20) {
        return IERC20(0xA0b86991c6218b36c1d19D4a2e9Eb0cE3606eB48); // USDC
    }

    function toToken() internal pure override returns (IERC20) {
        return IERC20(0xdAC17F958D2ee523a2206206994597C13D831ec7); // USDT
    }

    function amount() internal pure override returns (uint256) {
        return 1000e6;
    }

    function uniswapV3Path() internal view override returns (bytes memory) {
        return abi.encodePacked(fromToken(), uint8(0), uint24(100), sqrtPriceLimitX96FromTo(), toToken());
    }

    function uniswapV2Pool() internal pure override(AllowanceHolderPairTest, SettlerPairTest) returns (address) {
        return address(0);
    }

    function ekuboPoolConfig() internal pure override returns (bytes32) {
        return bytes32(0x00000000000000000000000000000000000000000000a7c5ac471b4880000032);
    }

    function ekuboV2PoolConfig() internal pure override returns (bytes32) {
        return bytes32(0x00000000000000000000000000000000000000000000a7c5ac471b4700000032);
    }

    function getCurveV2PoolData() internal pure override returns (ICurveV2Pool.CurveV2PoolData memory) {}
}
