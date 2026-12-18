// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

import {BridgeSettlerBase} from "./BridgeSettlerBase.sol";
import {revertActionInvalid} from "../core/SettlerErrors.sol";
import {CalldataDecoder} from "../SettlerBase.sol";
import {UnsafeMath} from "../utils/UnsafeMath.sol";
import {ISignatureTransfer} from "@permit2/interfaces/ISignatureTransfer.sol";
import {IBridgeSettlerActions} from "./IBridgeSettlerActions.sol";
import {Permit2PaymentTakerSubmitted} from "../core/Permit2Payment.sol";
import {Permit2PaymentAbstract} from "../core/Permit2PaymentAbstract.sol";
import {Nonce} from "../deployer/Nonce.sol";

interface IBridgeSettlerTakerSubmitted {
    function execute(bytes[] calldata, bytes32) external payable returns (bool);
}

abstract contract BridgeSettler is IBridgeSettlerTakerSubmitted, Permit2PaymentTakerSubmitted, BridgeSettlerBase {
    using CalldataDecoder for bytes[];
    using UnsafeMath for uint256;

    uint256 private immutable _deployNonce;

    constructor() {
        if (block.chainid != 31337) {
            (, Nonce nonce) = _DEPLOYER.deployInfo(address(this));
            _deployNonce = Nonce.unwrap(nonce);
        }
    }

    function _tokenId() internal pure override returns (uint256) {
        return 5;
    }

    function _dispatchVIP(uint256 action, bytes calldata data) internal virtual returns (bool) {
        if (action == uint32(IBridgeSettlerActions.TRANSFER_FROM.selector)) {
            (address recipient, ISignatureTransfer.PermitTransferFrom memory permit, bytes memory sig) =
                abi.decode(data, (address, ISignatureTransfer.PermitTransferFrom, bytes));
            (ISignatureTransfer.SignatureTransferDetails memory transferDetails,) =
                _permitToTransferDetails(
                    address(0) /* sentinel for `_msgSender()` */,
                    permit,
                    recipient
                );
            _transferFrom(permit, transferDetails, sig);
        } else {
            return false;
        }
        return true;
    }

    function execute(
        bytes[] calldata actions,
        bytes32 /* zid & affiliate */
    )
        public
        payable
        override
        takerSubmitted
        returns (bool)
    {
        if (actions.length != 0) {
            uint256 it;
            assembly ("memory-safe") {
                it := actions.offset
            }
            {
                (uint256 action, bytes calldata data) = actions.decodeCall(it);
                if (!_dispatchVIP(action, data)) {
                    if (!_dispatch(0, action, data)) {
                        revertActionInvalid(0, action, data);
                    }
                }
            }
            it = it.unsafeAdd(32);
            for (uint256 i = 1; i < actions.length; (i, it) = (i.unsafeInc(), it.unsafeAdd(32))) {
                (uint256 action, bytes calldata data) = actions.decodeCall(it);
                if (!_dispatch(i, action, data)) {
                    revertActionInvalid(i, action, data);
                }
            }
        }

        return true;
    }

    function msgSenderAndNonce() external view returns (address, uint256) {
        return (_msgSender(), _deployNonce);
    }

    function _hasMetaTxn() internal pure virtual override returns (bool) {
        return false;
    }

    // Solidity inheritance is stupid
    function _isRestrictedTarget(address target)
        internal
        view
        virtual
        override(Permit2PaymentTakerSubmitted, Permit2PaymentAbstract)
        returns (bool)
    {
        return super._isRestrictedTarget(target);
    }
}
