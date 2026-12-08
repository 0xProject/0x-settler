// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

// OkieSwap V3 is a PancakeSwap V3 fork on XLayer. `okieSwapV3Factory` is the
// PoolDeployer (the CREATE2 deployer of the pools), not the pool factory. OkieSwap V3
// shares the PancakeSwap V3 pool init code hash and callback (`pancakeV3SwapCallback`).
address constant okieSwapV3Factory = 0x8a2FD21C69eBe59eEba17C8D6D4bD082c2BE16e0;
uint8 constant okieSwapV3ForkId = 52;
