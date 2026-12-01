// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

import {IERC20} from "@forge-std/interfaces/IERC20.sol";

import {Permit2PaymentAbstract} from "../../core/Permit2PaymentAbstract.sol";
import {SettlerAbstract} from "../../SettlerAbstract.sol";

import {FastLogic} from "../../utils/FastLogic.sol";

import {ReceivePolicyBlocked, ZoneDepositAddress} from "../../core/SettlerErrors.sol";

interface ITempoAddressRegistry {
    function resolveRecipient(address to) external view returns (address);
}

interface ITempoReceivePolicy {
    function validateReceivePolicy(IERC20 token, address sender, address receiver)
        external
        view
        returns (bool authorized, uint8 blockedReason);
}

abstract contract BlockTempoSystemContracts is SettlerAbstract {
    using FastLogic for bool;

    address internal constant _TEMPO_TIP403_REGISTRY = 0x403c000000000000000000000000000000000000;
    address internal constant _TEMPO_RECEIVE_POLICY_GUARD = 0xB10C000000000000000000000000000000000000;
    address internal constant _TEMPO_ADDRESS_REGISTRY = 0xfDC0000000000000000000000000000000000000;
    // Bytes 4 through 12 of every TIP-1094 zone deposit address.
    // https://github.com/tempoxyz/tempo/blob/main/tips/tip-1094.md
    uint72 internal constant _TEMPO_ZONE_DEPOSIT_ADDRESS_MARKER = 0xfcfcfcfcfcfcfcfcfc;
    // Bytes 4 through 13 of every TIP-1022 virtual address.
    // https://github.com/tempoxyz/tempo/blob/main/tips/tip-1022.md
    uint80 internal constant _TEMPO_VIRTUAL_ADDRESS_MARKER = 0xfdfdfdfdfdfdfdfdfdfd;

    function _isRestrictedTarget(address target) internal view virtual override(Permit2PaymentAbstract) returns (bool) {
        return super._isRestrictedTarget(target).or(target == _TEMPO_TIP403_REGISTRY)
            .or(target == _TEMPO_RECEIVE_POLICY_GUARD);
    }

    function _hasRecipientCheck() internal pure virtual override(SettlerAbstract) returns (bool) {
        return true;
    }

    function _recipientCheckNeedsToken() internal pure virtual override(SettlerAbstract) returns (bool) {
        return true;
    }

    // A recipient's TIP-1028 receive policy can send a TIP-20 payout to the ReceivePolicyGuard
    // rather than the recipient. The payout must reach the recipient.
    // This contract cannot configure a receive policy because arbitrary calls to the registry are
    // forbidden.
    function _checkRecipient(address sender, address recipient, IERC20 buyToken)
        internal
        view
        virtual
        override(SettlerAbstract)
    {
        // The early return makes the compiler emit this check once and call it. When the rest is
        // nested in a conditional instead, the compiler copies it into every call site.
        if ((uint160(address(buyToken)) >> 64 != 0x20c000000000000000000000).or(recipient == address(this))) {
            return;
        }
        // A TIP-20 transfer to a zone deposit address is a deposit into that zone. If the zone
        // rejects the deposit, Tempo refunds the account that funded the transfer. For a payout
        // that account is this contract, a pool, or a maker, so the refund would not reach the
        // taker. A transfer that the payer funds would refund the payer, but no route needs one.
        if (uint72(uint160(recipient) >> 56) == _TEMPO_ZONE_DEPOSIT_ADDRESS_MARKER) {
            revert ZoneDepositAddress(recipient);
        }
        // Only a virtual address stands for another account. The registry returns any other
        // address unchanged, and calling it costs a cold account access.
        address resolved = recipient;
        if (uint80(uint160(recipient) >> 48) == _TEMPO_VIRTUAL_ADDRESS_MARKER) {
            resolved = ITempoAddressRegistry(_TEMPO_ADDRESS_REGISTRY).resolveRecipient(recipient);
        }
        (bool authorized,) =
            ITempoReceivePolicy(_TEMPO_TIP403_REGISTRY).validateReceivePolicy(buyToken, sender, resolved);
        if (!authorized) revert ReceivePolicyBlocked(recipient);
    }
}
