// SPDX-License-Identifier: MIT
pragma solidity =0.8.34;

import {Test} from "@forge-std/Test.sol";
import {IERC20} from "@forge-std/interfaces/IERC20.sol";
import {ISignatureTransfer} from "@permit2/interfaces/ISignatureTransfer.sol";
import {Encoder} from "src/core/FlashAccountingCommon.sol";

contract FlashAccountingEncoderTest is Test {
    struct Header {
        address recipient;
        bool feeOnTransfer;
        uint96 hashMul;
        uint96 hashMod;
        uint128 minBuyAmount;
        bool isForwarded;
    }

    function testFuzz_encode(
        Header calldata header,
        IERC20 sellToken,
        uint24 ppm,
        bytes calldata fills,
        bytes4 selector,
        bool fork
    ) external view {
        ppm %= 1_000_001;
        uint256 extra = fork ? 1 : 0;
        bytes memory expected = abi.encodePacked(
            header.recipient,
            header.minBuyAmount,
            uint128(header.hashMul) * 96,
            uint128(header.hashMod) * 96,
            header.feeOnTransfer,
            address(this),
            sellToken,
            ppm,
            fork ? abi.encodePacked(bytes1(0xab)) : bytes(""),
            fills
        );
        expected = abi.encodePacked(selector, uint256(32), expected.length, expected);
        bytes memory encoded = Encoder.encode(
            uint32(selector),
            header.recipient,
            sellToken,
            ppm,
            header.feeOnTransfer,
            header.hashMul,
            header.hashMod,
            fills,
            header.minBuyAmount,
            extra
        );
        bytes memory fromCalldata = Encoder.encodeCalldata(
            uint32(selector),
            header.recipient,
            sellToken,
            ppm,
            header.feeOnTransfer,
            header.hashMul,
            header.hashMod,
            fills,
            header.minBuyAmount,
            extra
        );
        _assertPayload(encoded, expected, fork, Encoder.extraData(encoded));
        _assertPayload(fromCalldata, expected, fork, Encoder.extraData(fromCalldata));
    }

    function testFuzz_encodeVIP(
        Header calldata header,
        ISignatureTransfer.PermitTransferFrom calldata permit,
        bytes calldata fills,
        bytes calldata sig,
        bytes4 selector,
        bool fork
    ) external pure {
        uint256 extra = fork ? 1 : 0;
        bytes memory expected = abi.encodePacked(
            header.recipient,
            header.minBuyAmount,
            uint128(header.hashMul) * 96,
            uint128(header.hashMod) * 96,
            header.feeOnTransfer,
            address(0),
            permit.permitted.token,
            permit.permitted.amount,
            permit.nonce,
            permit.deadline,
            header.isForwarded,
            fork ? abi.encodePacked(bytes1(0xab)) : bytes(""),
            fills,
            sig,
            uint24(sig.length)
        );
        expected = abi.encodePacked(selector, uint256(32), expected.length, expected);
        bytes memory encoded = Encoder.encodeVIP(
            uint32(selector),
            header.recipient,
            header.feeOnTransfer,
            header.hashMul,
            header.hashMod,
            fills,
            permit,
            sig,
            header.isForwarded,
            header.minBuyAmount,
            extra
        );
        bytes memory fromCalldata = Encoder.encodeVIPCalldata(
            uint32(selector),
            header.recipient,
            header.feeOnTransfer,
            header.hashMul,
            header.hashMod,
            fills,
            permit,
            sig,
            header.isForwarded,
            header.minBuyAmount,
            extra
        );
        _assertPayload(encoded, expected, fork, Encoder.extraDataVIP(encoded));
        _assertPayload(fromCalldata, expected, fork, Encoder.extraDataVIP(fromCalldata));
    }

    function _assertPayload(bytes memory encoded, bytes memory expected, bool fork, uint256 forkIdPtr) private pure {
        if (fork) {
            assembly ("memory-safe") {
                mstore8(forkIdPtr, 0xab)
            }
        }
        assertEq(encoded, expected);
    }
}
