// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

address constant quickSwapV3Factory = 0x2D98E2FA9da15aa6dC9581AB097Ced7af697CB92;
bytes32 constant quickSwapV3InitHash = 0x6ec6c9c8091d160c0aa74b2b14ba9c1717e95093bd3ac085cee99a49aab294a4;
// QuickSwap V3 on XLayer is Algebra v1.9. `quickSwapV3XLayerFactory` is the Algebra
// pool deployer (the CREATE2 deployer of the pools), not the pool factory.
address constant quickSwapV3XLayerFactory = 0x56c2162254b0E4417288786eE402c2B41d4e181e;
bytes32 constant quickSwapV3XLayerInitHash = 0xbce37a54eab2fcd71913a0d40723e04238970e7fc1159bfd58ad5b79531697e7;
uint8 constant quickSwapV3ForkId = 5;
