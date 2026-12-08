// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

// RevoSwap V3 is a PancakeSwap V3 fork on XLayer. `revoSwapV3Factory` is the
// PoolDeployer (the CREATE2 deployer of the pools), not the pool factory. RevoSwap V3
// shares the PancakeSwap V3 pool init code hash and callback (`pancakeV3SwapCallback`).
address constant revoSwapV3Factory = 0xC43472efaC39FAFa8055FbbDB03912759938eA0A;
uint8 constant revoSwapV3ForkId = 53;
