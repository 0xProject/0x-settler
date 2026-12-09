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
}

abstract contract JitSettler is SettlerSwapAbstract {
    using SafeTransferLib for IERC20;

    function sellToJitSettler(
        IJITSettler jitSettler,
        IERC20 sellToken,
        address buyToken,
        uint256 amountIn,
        uint256 minOut,
        uint256 fallbackGas,
        address[] memory trustedPosters
    ) internal {
        if (_isRestrictedTarget(address(jitSettler))) revertConfusedDeputy();

        IJITSettler.Request memory req =
            IJITSettler.Request(address(sellToken), buyToken, amountIn, minOut, address(this));

        address poster = jitSettler.peek(req);
        if (poster == address(0)) revert();

        for (uint256 i; i < trustedPosters.length;) {
            if (trustedPosters[i] == poster) {
                sellToken.safeApproveIfBelow(address(jitSettler), amountIn);
                uint256 available = gasleft();
                if (available <= fallbackGas) revert();
                unchecked {
                    jitSettler.swap{gas: available - fallbackGas}(req, false);
                }
                return;
            }
            unchecked {
                ++i;
            }
        }
        revert();
    }
}
