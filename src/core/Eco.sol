// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

import {IERC20} from "@forge-std/interfaces/IERC20.sol";
import {SafeTransferLib} from "../vendor/SafeTransferLib.sol";
import {FastLogic} from "../utils/FastLogic.sol";
import {SettlerAbstract} from "../SettlerAbstract.sol";

/// @dev Mirrors the relevant subset of Eco's Portal 2.12.0
/// (https://optimistic.etherscan.io/address/0xEC000769A73b70e16f361a442292500b3BCf4A85#code).
interface IEcoPortal {
    struct TokenAmount {
        address token;
        uint256 amount;
    }

    struct Reward {
        uint64 deadline;
        address creator;
        address prover;
        uint256 nativeAmount;
        TokenAmount[] tokens;
    }

    function publishAndFund(uint64 destination, bytes calldata route, Reward calldata reward, bool allowPartial)
        external
        payable
        returns (bytes32 intentHash, address vault);
}

/// @title Eco
/// @notice BridgeSettler integration for Eco Routes intents
abstract contract Eco is SettlerAbstract {
    using SafeTransferLib for IERC20;
    using FastLogic for bool;

    /// @notice Eco's Portal 2.12.0, the same address on every chain where Eco serves it
    address private constant PORTAL = 0xEC000769A73b70e16f361a442292500b3BCf4A85;

    /// @notice Bridge ERC20 through Eco by publishing and funding one intent whose reward is that
    /// token, then send what this contract has left of it to the intent's creator
    /// @dev The amount is fixed by the signed intent, so it can't be set to this contract's
    /// balance. Without partial funding, the Portal pulls what the intent's vault lacks of the
    /// reward or reverts. It pulls nothing when the intent is already funded or its vault already
    /// holds the reward, and then this reverts so the taker keeps what they sold.
    /// @param publishAndFundData Encoded call to `IEcoPortal.publishAndFund` without selector
    function bridgeToEco(bytes memory publishAndFundData) internal {
        IERC20 token;
        uint256 amount;
        address creator;
        assembly ("memory-safe") {
            // publishAndFundData layout in memory:
            // +0x00: bytes length
            // +0x20: destination
            // +0x40: offset to route
            // +0x60: offset to reward          <- follow
            // +0x80: allowPartial              <- check
            let allowPartial := mload(add(0x80, publishAndFundData))
            let rewardOffset := mload(add(0x60, publishAndFundData))
            let rewardPtr := add(add(0x20, publishAndFundData), rewardOffset)
            // `IEcoPortal.Reward` layout at `rewardPtr`:
            // +0x00: deadline
            // +0x20: creator                   <- read
            // +0x40: prover
            // +0x60: nativeAmount              <- check
            // +0x80: offset to tokens          <- follow
            let nativeAmount := mload(add(0x60, rewardPtr))
            let tokensOffset := mload(add(0x80, rewardPtr))
            let tokensPtr := add(rewardPtr, tokensOffset)
            // `IEcoPortal.TokenAmount[]` layout at `tokensPtr`:
            // +0x00: length                    <- check
            // +0x20: tokens[0].token           <- read
            // +0x40: tokens[0].amount          <- read
            let tokensLength := mload(tokensPtr)
            if or(or(allowPartial, nativeAmount), xor(0x01, tokensLength)) {
                mstore(0x00, 0x68898c24) // selector for `EcoInvalidIntent()`
                revert(0x1c, 0x04)
            }
            // Dirty upper bits in `creator` and `token` and out of bounds offsets aren't checked. The
            // Portal's ABI decoder rejects them.
            creator := mload(add(0x20, rewardPtr))
            token := mload(add(0x20, tokensPtr))
            amount := mload(add(0x40, tokensPtr))
        }

        // The creator receives tokens from this contract as a refund.
        _checkRecipient(address(this), creator, token);
        uint256 before = token.fastBalanceOf(address(this));
        // The Portal sends its native balance to the caller at the end of the call. On chains where the
        // native asset is also the reward token, that can hide what the Portal pulled.
        uint256 nativeBefore = address(this).balance;
        uint256 portalNative = PORTAL.balance;
        token.safeApproveIfBelow(PORTAL, amount);

        assembly ("memory-safe") {
            // Temporarily clobber the bytes length slot with the function selector
            let len := mload(publishAndFundData)
            mstore(publishAndFundData, 0xdf00f8fa) // selector for `publishAndFund(uint64,bytes,(uint64,address,address,uint256,(address,uint256)[]),bool)`

            // `PORTAL` is hardcoded and doesn't clash with restricted targets (AllowanceHolder & Permit2).
            if iszero(call(gas(), PORTAL, 0x00, add(0x1c, publishAndFundData), add(0x04, len), 0x00, 0x00)) {
                let ptr := mload(0x40)
                returndatacopy(ptr, 0x00, returndatasize())
                revert(ptr, returndatasize())
            }

            // Restore clobbered length
            mstore(publishAndFundData, len)
        }

        uint256 left = token.fastBalanceOf(address(this));
        unchecked {
            // Nothing was pulled when this contract holds no less of the token and received all of
            // the Portal's native.
            if ((left >= before).and(address(this).balance == nativeBefore + portalNative)) {
                assembly ("memory-safe") {
                    mstore(0x00, 0x6975eed0) // selector for `EcoIntentAlreadyFunded()`
                    revert(0x1c, 0x04)
                }
            }
            if (left > 1) {
                token.safeTransfer(creator, left - 1);
            }
        }
    }
}
