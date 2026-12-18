// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

address constant potatoSwapV3Factory = 0xa1415fAe79c4B196d087F02b8aD5a622B8A827E5;
bytes32 constant potatoSwapV3InitHash = 0xcd6baa0533c7b094a9d68ab7bf045c4ba175d52fad0f403c7f82d1f5f10bd952;
uint8 constant potatoSwapV3ForkId = 51;

interface IPotatoSwapV3Callback {
    function swapV3SwapCallback(int256 amount0Delta, int256 amount1Delta, bytes calldata data) external;
}
