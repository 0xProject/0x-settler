// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

import {IERC20} from "@forge-std/interfaces/IERC20.sol";
import {SettlerSwapAbstract} from "../SettlerAbstract.sol";
import {revertConfusedDeputy} from "./SettlerErrors.sol";
import {SafeTransferLib} from "../vendor/SafeTransferLib.sol";

interface IJITSettler {
    struct Request {
        address tokenIn;
        address tokenOut;
        uint256 amountIn;
        uint256 amountOutMin;
        address recipient;
    }

    function peek(Request calldata req) external view returns (address);
    function swap(Request calldata req, bool callback) external returns (uint256);
    function reportDefault(Request calldata req, uint256 amountOut) external;
}

abstract contract JitSettler is SettlerSwapAbstract {
    using SafeTransferLib for IERC20;

    function sellToJitSettler(
        IJITSettler jitSettler,
        IERC20 sellToken,
        address buyToken,
        uint256 amountIn,
        uint256 minOut,
        address[] memory trustedPosters
    ) internal {
        if (_isRestrictedTarget(address(jitSettler))) revertConfusedDeputy();

        IJITSettler.Request memory req =
            IJITSettler.Request(address(sellToken), buyToken, amountIn, minOut, address(this));

        address poster = jitSettler.peek(req);
        for (uint256 i; i < trustedPosters.length; ++i) {
            if (trustedPosters[i] == poster) {
                sellToken.safeApproveIfBelow(address(jitSettler), amountIn);
                jitSettler.swap(req, false);
                return;
            }
        }
        revert();
    }

    function reportJitDefault(
        IJITSettler jitSettler,
        address sellToken,
        IERC20 buyToken,
        uint256 amountIn,
        uint256 minOut
    ) internal {
        if (_isRestrictedTarget(address(jitSettler))) revertConfusedDeputy();

        jitSettler.reportDefault(
            IJITSettler.Request(sellToken, address(buyToken), amountIn, minOut, address(this)),
            buyToken.fastSpendableBalance()
        );
    }
}
