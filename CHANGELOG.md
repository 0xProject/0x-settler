## [Unreleased]

### Breaking changes

* Replace `BALANCERV3`, `BALANCERV3_VIP`, and `METATXN_BALANCERV3_VIP` actions
  with `FRONTIER`, `FRONTIER_VIP`, and `METATXN_FRONTIER_VIP` pointing to the
  Frontier Vault (`0xFF00009C1A83Ec25434522ef355b99e9a70000FF`) on:
  * Mainnet
  * Base
  * Monad
* Remove `BALANCERV3`, `BALANCERV3_VIP`, and `METATXN_BALANCERV3_VIP` actions
  from:
  * Arbitrum
  * Avalanche
  * Optimism
  * Plasma
* Remove `DODOV1` action from all chains:
  * Arbitrum
  * Bnb
  * Linea
  * Mainnet
  * Polygon

### Non-breaking changes

* Fix a `metaTx` malleability bug in `CrossChainReceiverFactory`
  (contract is not deployed; no funds at risk) after a report in
  Immunefi bug 78645

## 2026-12-18

### Breaking changes

* Remove support for Abstract, including EraVM contract builds and deployments

### Non-breaking changes

* Add `BRIDGE_TO_ECO` action to BridgeSettler on Mainnet, Arbitrum, Arc, Base,
  HyperEvm, Monad, Optimism, Plasma, Polygon, Unichain, and WorldChain for
  bridging through Eco Routes intents
* The following BridgeSettler actions reserve one base unit when deriving an
  amount from the contract's ERC-20 balance:
  * `BRIDGE_ERC20_TO_ACROSS`
  * `BRIDGE_ERC20_TO_MAYAN`
  * `BRIDGE_ERC20_TO_RELAY`
  * `BRIDGE_TO_DEBRIDGE`
  * `BRIDGE_TO_NUCLEUS_TELLER`
  * `BRIDGE_TO_STARGATE_V2`
  * `DEPOSIT_AND_BRIDGE_TO_NUCLEUS_TELLER`
* The following BridgeSettler actions bridge the amount encoded in their
  calldata or the contract's ERC-20 balance minus one base unit, whichever is
  greater:
  * `BRIDGE_TO_CCIP`
  * `BRIDGE_TO_LAYER_ZERO_OFT`
  * `BRIDGE_TO_XBRIDGE`
* Add `BRIDGE_TO_STARGATE_V2` action to BridgeSettler on Tempo with
  LZD messaging fees

## 2026-12-09

### Non-breaking changes

* Deploy Settler to XLayer chain
  * Add UniswapV3, QuickSwapV3 (Algebra-like), DackieSwapV3,
    PotatoSwap V3 (fork ID 51), OkieSwap V3 (fork ID 52), RevoSwap V3
    (fork ID 53), and StationDEX V3 (fork ID 54) UniV3 forks to XLayer
    chain
  * Add UniswapV4 actions to XLayer chain

## 2026-11-24

### Breaking changes

* Reject `NATIVE_CHECK` and `CHECK_SLIPPAGE` inside `SELECT` with
  `ActionInvalid`

### Non-breaking changes

* Reduce the gas cost of `SELECT` on all chains
* Add `BASIC_PUSH` action on all chains, which transfers the sell amount to
  `pool` instead of approving it
* Add Aero CL UniV3 fork on Elysium chain with fork ID 50
* Add ZyoraV4 UniswapV4 fork on Elysium chain
* Add `BRIDGE_TO_XBRIDGE` action to BridgeSettler on Mainnet, Arbitrum, Bnb,
  Optimism, Ink, Monad, and HyperEvm for bridging xStocks through Backed's
  xBridge

## 2026-11-09 PM

### Non-breaking changes

* Add ElyxaV4 and EleosV4 UniswapV4 forks on Elysium chain

## 2026-11-09 AM

### Non-breaking changes

* Add ElysPumpV4, KleosV4, and BoxaV4 UniswapV4 forks on Elysium chain

## 2026-11-03

### Non-breaking changes

* Add UniswapV3 UniV3 fork on Elysium chain
* Add UniswapV4 actions to Elysium chain

## 2026-10-30

### Breaking changes

* Add a `forkId` argument to `PANCAKE_INFINITY`, `PANCAKE_INFINITY_VIP`, and
  `METATXN_PANCAKE_INFINITY_VIP` that selects the PancakeSwap Infinity fork
  (after `ppm` in `PANCAKE_INFINITY`; after `permit` in the VIP variants). See
  [PANCAKE_INFINITY_FORKS.md](PANCAKE_INFINITY_FORKS.md) for the list of forks.
* Add a `forkId` argument to `UNISWAPV4`, `UNISWAPV4_VIP`, and
  `METATXN_UNISWAPV4_VIP` that selects the UniswapV4 fork (after `ppm` in
  `UNISWAPV4`; after `permit` in the VIP variants). See
  [UNISWAPV4_FORKS.md](UNISWAPV4_FORKS.md) for the list of forks.
* Remove `TSUNAMI`, `TSUNAMI_VIP`, and `METATXN_TSUNAMI_VIP` from Ink; Tsunami
  is UniswapV4 fork `1` on Ink
* Remove `RENEGADE` action from Arbitrum and Base
* Remove Scroll, Sonic, Berachain, and Mantle chains

### Non-breaking changes

* Add PancakeSwap Infinity concentrated liquidity pools to Arc
* Add HyperEVM CoreWriter `0x3333333333333333333333333333333333333333` to the
  list of restricted targets
* On HyperEVM, revert if a payout names a HyperCore system address
  (`0x2222222222222222222222222222222222222222` or
  `0x2000000000000000000000000000000000000000` plus a token index) as
  recipient unless the payer funds the transfer (except in `BASIC`)
* Add Nami UniV3 fork to Mainnet, Base, and RobinHood with fork ID 49
* Add Aero CL UniV3 fork on Base, Optimism, Arbitrum, Mainnet, Ink,
  RobinHood, and Arc with fork ID 50
* Add `ATTEST` action, which verifies a signature over the flow provenance
  metadata. This information is exposed to liquidity sources through `function
  attestation() external view returns (address taker, bytes12 zid, string memory
  appid, address authority, uint40 deadline);`. The EIP-712 type is
  `Attestation(address taker,uint256 deadline,bytes12 zid,string
  appid)`. Available on:
  * Arbitrum
  * Arc
  * Avalanche
  * Base
  * Bnb
  * Elysium
  * HyperEvm
  * Mainnet
  * Monad
  * Polygon
  * RobinHood

## 2026-10-22

### Non-breaking changes

* Deploy Settler to Elysium chain, the HyperEVM L2

## 2026-10-09

### Breaking changes

* Remove the `EULERSWAP` action from Mainnet, BNB, Avalanche, Berachain,
  Plasma, Sonic, and Unichain
* Add a new argument to `POSITIVE_SLIPPAGE`, `surplusPpm`, that controls the
  proportion of surplus transferred

### Non-breaking changes

* Add `SELECT` for JIT routing via ordered, revertible candidate routes
* Add `BRIDGE_TO_STARGATE_V2` to Abstract
* Add `FLUXPOOL` action on Bnb, Base, and RobinHood
* Add `DEEPSTATE` action for the Deepstate order book on RobinHood
  * Deepstate only sizes orders in `token0`. To sell `token1`, pass an
    `inversePriceX128` that matches `tick` (see `ISettlerActions`). Any sell
    token left unspent stays in Settler
* Add Tempo ReceivePolicyGuard `0xB10C000000000000000000000000000000000000` to
  the list of restricted targets
* On Tempo, revert if the recipient's receive policy would block a transfer
  (except in `BASIC`)
* Add SushiSwapV3 UniV3 fork to Arc with fork ID 2
* Add SushiSwapV4 CL as a PancakeInfinity fork to Arc
  * Add `PANCAKE_INFINITY`, `PANCAKE_INFINITY_VIP`, and
    `METATXN_PANCAKE_INFINITY_VIP`
* Fix RFQ maker permits in `SettlerIntent` using the taker's balance for
  proportional sell amounts, reported by Bailsec
* Add Rubicon CLMM UniV3 fork to Mainnet with fork ID 47
* Add AchSwap V3 UniV3 fork to Arc with fork ID 48

## 2026-09-25

### Non-breaking changes

* Add the TIP403 registry `0x403c000000000000000000000000000000000000`
  on Tempo to the list of restricted addresses; Immunefi bug #94068

## 2026-09-14

### Non-breaking changes

* Add `TSUNAMI`, `TSUNAMI_VIP`, and `METATXN_TSUNAMI_VIP` actions to support
  Tsunami UniswapV4 fork on Ink chain

## 2026-09-07

### Non-breaking changes

* Deploy Settler to Arc chain
  * Add UniswapV3 UniV3 fork on Arc chain
  * Add UniswapV4 support on Arc chain
  * Add `BRIDGE_ERC20_TO_ACROSS` and `BRIDGE_NATIVE_TO_ACROSS` to Arc

## 2026-09-03

### Breaking changes

* Update `RENEGADE` signature: replace `target` and `baseForQuote` with
  `recipient`, `buyToken`, `maxSellAmount`, `refundNativeEth`, and
  `maxRefundAmount`
* SolidlyV3 UniV3 fork removed from Sonic
* All proportional-amount action arguments are now denominated in
  parts-per-million (`ppm`; denominator 1_000_000) instead of basis points
  (`bps`; denominator 10_000)
  * Affects the `bps` (now `ppm`) argument of `UNISWAPV3`, `UNISWAPV2`, `BASIC`,
    `VELODROME`, `MAKERPSM`, `DODOV1`, `DODOV2`, `MAVERICKV2`, `EULERSWAP`,
    `HANJI`, `UNISWAPV4`, `BALANCERV3`, `PANCAKE_INFINITY`, `EKUBO`, and
    `EKUBOV3` actions.
  * Affects the `maxBps` (now `maxPpm`) argument of `POSITIVE_SLIPPAGE`
  * Action selectors are unchanged (the arguments are `uint256` at the ABI
    level); only the interpretation of the value changes
  * In the packed `fills` encoding of `UNISWAPV4`, `BALANCERV3`,
    `PANCAKE_INFINITY`, `EKUBO`, and `EKUBOV3`, the leading proportion field of
    each fill (and the corresponding field of the non-VIP header) widens from 2
    bytes to 3 bytes
  * `BALANCERV3` wrap/unwrap flags move from bits 15/14 to bits 23/22 of the
    fill's proportion field
  * The Ekubo forwarding-extension flag moves from bit 15 to bit 23
  * The Permit2 balance-proportional sell amount sentinel widens:
    `permit.permitted.amount > type(uint256).max - 1_000_000` now encodes a
    proportion in `ppm` as `type(uint256).max - (1_000_000 - ppm)`
  * Note that the `UNISWAPV2` action *STILL* contains a basis-point-denominated
    packed field (the swap fee) in the upper 16 bits of `swapInfo`. This
    behavior remains unchanged.
* For the actions `UNISWAPV3_VIP` and `METATXN_UNISWAPV3_VIP`, remove the first
  token (the sell token) from `path`, shortening the encoded length by 20
  bytes. This token is now read from `permit`. Intermediate hop tokens and the
  final buy token are unchanged. The non-VIP `UNISWAPV3` action is
  unchanged. Immunefi bug report 88903

### Non-breaking changes

* Fix several bugs reported by Nethermind
  * SettlerMetaTxn now reverts on short actions
  * Fix wrong `buyToken` in `TooMuchSlippage` revert reason in MaverickV2
  * Fix slippage checking for EkuboV2
* Add Orvex CL PancakeInfinity fork to RobinHood chain
  * Add `PANCAKE_INFINITY`, `PANCAKE_INFINITY_VIP`, and
    `METATXN_PANCAKE_INFINITY_VIP`
* Add Alandale (Algebra-like) UniV3 fork to RobinHood with fork ID 46
* Fix a bug in the BalancerV3 actions that allowed `bps > 10_000` (now `ppm >
  1_000_000`). Immunefi bug 89191
* Add `BRIDGE_ERC20_TO_MAYAN` and `BRIDGE_NATIVE_TO_MAYAN` to Monad
* Add `BEBOP` action on RobinHood chain

## 2026-07-27

### Non-breaking changes

* Add `HANJI` action for the Hanji order book liquidity source on RobinHood
* Add `BRIDGE_ERC20_TO_MAYAN` and `BRIDGE_NATIVE_TO_MAYAN` to HyperEVM

## 2026-07-21

### Breaking changes

* SolidlyV3 UniV3 fork removed from Mainnet

### Non-breaking changes

* Add SushiSwapV3 UniV3 fork to RobinHood
* Add RobinSwap UniV3 fork to RobinHood with fork ID 43
* Add QuickSwap V4 (Algebra-like) UniV3 fork to Polygon with fork ID 44
* Add GigaDEX V3 UniV3 fork to RobinHood with fork ID 45
* Add `BRIDGE_ERC20_TO_ACROSS` and `BRIDGE_NATIVE_TO_ACROSS` to RobinHood

## 2026-07-15

### Non-breaking changes

* Add SquadSwapV3 UniV3 fork to Bnb with fork ID 38
* Add PrjxV3 (Project X) UniV3 fork to HyperEVM with fork ID 39
* Add Up UniV3 fork to RobinHood with fork ID 40
* Add Sheriff (Algebra-like) UniV3 fork to RobinHood with fork ID 41
* Add SwapHood V3 UniV3 fork to RobinHood with fork ID 42
* Add `BRIDGE_ERC20_TO_ACROSS` and `BRIDGE_NATIVE_TO_ACROSS` to Monad

## 2026-06-30

### Non-breaking changes

* Add UniswapV3 UniV3 fork on RobinHood chain
* Add UniswapV4 actions to RobinHood chain
* Add EkuboV3 actions on RobinHood chain
* Add PancakeSwapV3 UniV3 fork on RobinHood chain

## 2026-06-03

### Breaking changes

* Abandon Katana chain (which only had stripped-down Settler anyways)
* `BRIDGE_TO_CCIP` modified to remove the `token` argument that is already included in `ccipSendData`
* `BRIDGE_TO_LAYER_ZERO_OFT` modified to remove the `nativeFee` argument that is already included in `sendData`
* `BRIDGE_ERC20_TO_MAYAN` and `BRIDGE_NATIVE_TO_MAYAN` modified to remove `forwarder` argument. It is now hardcoded.
* Remove `BRIDGE_ERC20_TO_STARGATE_V2` and `BRIDGE_NATIVE_TO_STARGATE_V2` in favor of a unified
  `BRIDGE_TO_STARGATE_V2`.
  * `nativeFee` is taken from `sendData`
  * `token` is used to differentiate between ERC20 and Native flows

### Non-breaking changes

* Deploy Settler to RobinHood chain
* Add `BRIDGE_TO_NUCLEUS_TELLER` (Mainnet and Optimism) and
  `DEPOSIT_AND_BRIDGE_TO_NUCLEUS_TELLER` (Mainnet) actions for bridging WPAXG
  through Nucleus Teller

## 2026-04-10

### Breaking changes

* Abandon Mode chain
  * Remove SupSwapV3, Kim, and SwapMode UniV3 forks

## 2026-04-08

### Breaking changes

* DackieSwap and BaseX UniV3 forks removed from Base
* Remove `LFJTM` action for Let's F***ing Joe Token Mill V2 on Monad mainnet
  chain
* Abandon the following chains:
  * Blast
  * Taiko
  * Gnosis (XDAI)
* Remove `MAVERICKV2_VIP` and `METATXN_MAVERICKV2_VIP` actions from Arbitrum,
  Base, Bnb, Mainnet, Scroll, and Sepolia. The `MAVERICKV2` action remains.
* Update `RENEGADE` signature: add `baseForQuote` direction flag and
  `minBuyAmount` slippage protection

### Non-breaking changes

* Add Thena UniV3 Algebra style fork to Bnb with fork ID 37
* EkuboV2 VIP actions `EKUBO_VIP` and `METATXN_EKUBO_VIP` are not
  supported anymore and were removed from `ISettlerActions.sol`.
* Add new `CHECK_SLIPPAGE` action to taker-submitted Settlers
* Add USDD full PSM support (USDT/USDD pair) to the `MAKERPSM` action on Mainnet
* Update the following chains to the Osaka EVM hardfork:
  * Arbitrum
  * Polygon
  * Monad
  * Scroll
* Add the following liquidity on Tempo
  * RFQ
  * UniswapV2
  * VelodromeV2
  * UniswapV3
  * UniswapV4

## 2026-03-17

### Breaking changes

* Deprecate MonadTestnet chain
* Deprecate Abstract Sepolia testnet

### Non-breaking changes

* Add `BRIDGE_TO_CCIP` action to `BridgeSettlerBase` for Chainlink
  CCIP cross-chain token transfers
* Deploy Settler to Tempo mainnet chain
  * Add `POSITIVE_SLIPPAGE` action on Tempo

## 2026-01-29

### Breaking changes

* Dropped support for `EKUBO_VIP` and `METATXN_EKUBO_VIP` actions on Ethereum Mainnet.
  `EKUBO` action support remains.
* Drop `TRANSFER_FROM_WITH_PERMIT` action in all chains
* Some VIP actions parameters were reordered so them all start with
  `recipient, permit` followed by all the other parameters. This includes
  * `RFQ_VIP`, `METATXN_RFQ_VIP` for the second argument to be `takerPermit`
  * `UNISWAPV4_VIP`, `METATXN_UNISWAPV4_VIP` for the second argument to be `permit`
  * `BALANCERV3_VIP`, `METATXN_BALANCERV3_VIP` for the second argument to be `permit`
  * `PANCAKE_INFINITY_VIP`, `METATXN_PANCAKE_INFINITY_VIP` for the second argument to be `permit`
  * `UNISWAPV3_VIP`, `METATXN_UNISWAPV3_VIP` for the second argument to be `permit`
  * `CURVE_TRICRYPTO_VIP`, `METATXN_CURVE_TRICRYPTO_VIP` for the second argument to be `permit`
  * `MAVERICKV2_VIP`, `METATXN_MAVERICKV2_VIP` for the second argument to be `permit`
  * `EKUBO_VIP`, `METATXN_EKUBO_VIP` for the second argument to be `permit`

### Non-breaking changes

* Added new Ekubo actions for EkuboV3 support
  * `EKUBOV3` same signature as `EKUBO`
  * `EKUBOV3_VIP` same signature as `EKUBO_VIP`
  * `METATXN_EKUBOV3_VIP` same signature as `METATXN_EKUBO_VIP`
* Added EkuboV3 actions `EKUBOV3`, `EKUBOV3_VIP` and `METATXN_EKUBOV3_VIP` to Ethereum
  Mainnet
* Taker submitted Settlers have a new entrypoint.
  ```solidity
  function executeWithPermit(
      AllowedSlippage calldata slippage,
      bytes[] calldata actions,
      bytes32 /* zid & affiliate */,
      bytes memory permitData
  )
  ```
  This new entrypoint allows to execute a permit call before processing the actions.
  * `permitData` contains the data and the type of permit to execute. It is encoded as follow:
    1. 0x00 for ERC2612 or 0x01 for DAIPermit or 0x02 for NativeMetaTransaction
    2. Encoding of:
        1. amount, deadline, r, vs in case of regular ERC2612 permit
        2. nonce, expiry, allowed, r, vs in case of regular DAI permit
        3. amount, r, vs in case of native meta transaction
  * The `owner` used in the permit is always the taker
  * In all cases spender is allways set to be AllowanceHolder.
  * On native meta transactions `approve` function is allways the function called
  * r, vs is a compact signature as specified in [ERC-2098](https://eips.ethereum.org/EIPS/eip-2098)
* Update Settler on Linea to the Osaka hardfork

## 2026-01-16

### Breaking changes

* Remove EulerSwap action `EULERSWAP` from Base as it has no liquidity
* Remove the following UniV3 forks from Base because they do little-to-no volume
  * Thick
  * KinetixV3
* Remove authority from solvers generated by the "old" mnemonics

### Non-breaking changes

* Add `HANJI` action for Hanji order book liquidity source on Base and Monad
  * Note that while it is possible to sell eith ETH (native) or WETH (wrapped
    native) to Hanji pools with the wrapped native asset as one of the tokens,
    attempting to buy WETH (wrapped native) is not possible. You will always get
    raw ETH (native).
* Added new VIP `TRANSFER_FROM_WITH_PERMIT` to TakerSubmitted settlers.
  * It is Similar to `TRANSFER_FROM` action but instead of a signature it
  receives a permit calldata to be executed before transfering the assets.
  Permit calldata is encoded as follow:
    1. 0x00 for ERC2612 or 0x01 for DAIPermit or 0x02 for NativeMetaTransaction
    2. Encoding of:
        1. owner, amount, deadline, v, r, s in case of regular ERC2612 permit
        2. owner, nonce, expiry, allowed, v, r, s in case of regular DAI permit
        3. owner, amount, v, r, s in case of native meta transaction
  * In all cases spender is allways set to be AllowanceHolder.
  * On native meta transactions `approve` function is allways the function called

## 2025-12-29

### Breaking changes

* Update Settler on Ethereum and Base to the Osaka hardfork
* The address `0xbbbbbBB520d69a9775E85b458C58c648259FAD5F` (Bebop) is now on the
  list of restricted targets for the `BASIC` action for the following chains:
  * Arbitrum
  * Avalanche
  * Base
  * Bnb
  * Ethereum mainnet
  * Optimism
  * Polygon
  * HyperEvm

### Non-breaking changes

* Fix bug that was causing bad revert reason for expired `AllowanceHolder`
  trades.
* Add `BEBOP` action for 3rd-party RFQ provider Bebop. This action has special
  functionality that binds the actual taker of the RFQ order (`_msgSender()`) to
  the order itself to allow market makers better opportunity to screen takers as
  well as normalizing the representation of the event emitted for RFQ orders
  between the `RFQ` action and Bebop. This action is added on the following
  chains:
  * Arbitrum
  * Avalanche
  * Base
  * Bnb
  * Ethereum mainnet
  * Optimism
  * Polygon
  * HyperEvm

## 2025-12-17

### Breaking changes

* Update Linea chain to Cancun hardfork (AllowanceHolder is now
  `0x0000000000001fF3684f28c67538d4D072C22734`)

### Non-breaking changes

* Add `BRIDGE_ERC20_TO_ACROSS` and `BRIDGE_NATIVE_TO_ACROSS` to Plasma
* Add `BRIDGE_ERC20_TO_ACROSS` and `BRIDGE_NATIVE_TO_ACROSS` to HyperEVM
* Fix bug that was sending un-settleable native asset dust via OFT,
  causing reverts.
* Fix bug in HyperEvm BridgeSettler that was causing spurious reverts.

## 2025-12-15

### Non-breaking changes

* Deploy Settler and BridgeSettler to Abstract mainnet chain
  * Add UniswapV3 UniswapV3 fork to Abstract chain
  * Add Aborean UniswapV3 fork to Abstract chain

## 2025-12-03

### Breaking changes

* Removed BridgeSettler action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` in favor of
  `BRIDGE_TO_LAYER_ZERO_OFT` that accepts ERC20 and Native tokens.
* Changes for price impact caps on tick-based AMMs
  * Modified `MAVERICKV2` and `MAVERICKV2_VIP` to include `tickLimit` as a parameter
  * Modified fills of UniV4, PancakeInfinity and Ekubo to include `priceSqrt`
  * Modified UniV3 `encodedPath` to include `priceSqrt`

### Non-breaking changes

* Add Aerodrome Slipstream V3.1 UniswapV3 fork to Base
* Add `LFJTM` action for Let's F***ing Joe Token Mill V2 on Monad mainnet chain
* Update the BridgeSettler Across actions `BRIDGE_NATIVE_TO_ACROSS` and
  `BRIDGE_ERC20_TO_ACROSS` to use a different underlying function: `deposit`
  (`0xad5425c6`) instead of `depositV3` (`0x7b939232`)
* Add new Renegade action `RENEGADE` to supported chains:
  * Add action `RENEGADE` to Arbitrum
  * Add action `RENEGADE` to Base
* Added `UNDERPAYMENT_CHECK` action to `BridgeSettlerBase`.
* Added another set of 60 solvers whitelisted on the `SettlerIntent` instances

## 2025-11-24

### Non-breaking changes

* Deploy Settler to Monad mainnet
  * Add BalancerV3 actions (`BALANCERV3`, `BALANCERV3_VIP`, and
    `METATXN_BALANCERV3_VIP`) to Monad mainnet
  * Add UniswapV4 actions to Monad mainnet
  * Add PancakeSwapV3 UniV3 fork to Monad mainnet
  * Add UniswapV3 UniV3 fork on Monad mainnet

## 2025-11-11

### Breaking changes

### Non-breaking changes

* Add support for EraVM chains
* Deploy Settler to Abstract Sepolia chain
  * Add UniswapV3 UniV3 fork to Abstract Sepolia

## 2025-10-02

### Breaking changes

### Non-breaking changes

* Add BalancerV3 actions (`BALANCERV3`, `BALANCERV3_VIP`, and
  `METATXN_BALANCERV3_VIP`) to Sonic

## 2025-09-29

### Breaking changes

* Added `psm` and `dai` as arguments to Settler `MAKERPSM` action to allow
  interacting with `LitePSM/DAI` or `SkyPSM/USDS`.
* `POSITIVE_SLIPPAGE` takes a `maxBps` argument to cap the amount of slippage
  taken as a proportion of the buy amount

### Non-breaking changes

* Add `EULERSWAP` action to Plasma
* Add `NATIVE_CHECK` action to Mainnet

## 2025-09-15

### Breaking changes

### Non-breaking changes

* Deploy Settler to Plasma chain
  * Add UniswapV3 UniV3 fork on Plasma
  * Add BalancerV3 actions (`BALANCERV3`, `BALANCERV3_VIP`, and
    `METATXN_BALANCERV3_VIP`) to Plasma

## 2025-09-03

### Breaking changes

* Update Scroll to the Cancun hardfork

### Non-breaking changes

* Add `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` for remaining supported chains:
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Berachain
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Blast
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to HyperEvm
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Ink
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Katana
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Linea
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Mode
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Scroll
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Sepolia
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Taiko
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Unichain
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to WorldChain
* Add new DeBridge action `BRIDGE_TO_DEBRIDGE` to supported chains:
  * Add action `BRIDGE_TO_DEBRIDGE` to Arbitrum
  * Add action `BRIDGE_TO_DEBRIDGE` to Avalanche
  * Add action `BRIDGE_TO_DEBRIDGE` to Base
  * Add action `BRIDGE_TO_DEBRIDGE` to Berachain
  * Add action `BRIDGE_TO_DEBRIDGE` to Bnb
  * Add action `BRIDGE_TO_DEBRIDGE` to Gnosis
  * Add action `BRIDGE_TO_DEBRIDGE` to HyperEvm
  * Add action `BRIDGE_TO_DEBRIDGE` to Linea
  * Add action `BRIDGE_TO_DEBRIDGE` to Mainnet
  * Add action `BRIDGE_TO_DEBRIDGE` to Mantle
  * Add action `BRIDGE_TO_DEBRIDGE` to Optimism
  * Add action `BRIDGE_TO_DEBRIDGE` to Polygon
  * Add action `BRIDGE_TO_DEBRIDGE` to Sonic
* Added new DeBridge action `BRIDGE_TO_DEBRIDGE`

## 2025-08-18

### Breaking changes

### Non-breaking changes

* Add new LayerZero action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to `BridgeSettlerBase`
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Mainnet
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Base
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Arbitrum
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Avalanche
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Bnb
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Gnosis
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Mantle
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Optimism
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Polygon
  * Add action `BRIDGE_ERC20_TO_LAYER_ZERO_OFT` to Sonic

## 2025-08-11

### Breaking changes

* In metatransactions and intents, it is now an error for `_operator()` (the gas
  payer/solver/relayer) to be `msgSender` (the taker)
* Remove `LimitOrderFeeCollector`

### Non-breaking changes

* Add `NATIVE_CHECK` to taker-submitted Settlers on all chains to correctly
  handle the selling of the chain-native asset
* Add PancakeSwap Infinity actions (`PANCAKE_INFINITY`, `PANCAKE_INFINITY_VIP`,
  and `METATXN_PANCAKE_INFINITY_VIP`) on Base
* Improve gas efficiency and accuracy of `EULERSWAP` action
* Add solvency check for EulerSwap (does not execute on-chain)
* Add `CrossChainReceiverFactory`, a minimal proxy factory inspired by submarine
  transactions for "automatically" swapping any tokens received
* Add `BridgeSettler` to all supported chains except `MonadTestnet`
  * `BridgeSettler` is the settlement contracts for cross-chain operations
    and is heavily implemented following `Settler` design.
  * `BridgeSettlerBase` implements actions for:
    * `BASIC`, same as `Settler`
    * `SETTLER_SWAP`, to execute swaps on `Settler`
    * Relay bridge integration (`BRIDGE_ERC20_TO_RELAY`, `BRIDGE_NATIVE_TO_RELAY`)
    * Those are available in the `BridgeSettler` of every chain
  * Other actions added that are not supported in every chain:
    * Mayan bridge integration (`BRIDGE_ERC20_TO_MAYAN`, `BRIDGE_NATIVE_TO_MAYAN`)
    * Across bridge integration
      (`BRIDGE_ERC20_TO_ACROSS`, `BRIDGE_NATIVE_TO_ACROSS`)
    * StargateV2 bridge integration
      (`BRIDGE_ERC20_TO_STARGATE_V2`, `BRIDGE_NATIVE_TO_STARGATE_V2`)

## 2025-08-01

### Breaking changes

### Non-breaking changes

* Deploy a stripped-down suite of Settlers to Katana network

## 2025-07-07

### Breaking changes

### Non-breaking changes

* Deploy Settler to HyperEVM (Hyperliquid) network
  * Add KittenSwap UniV3 fork to HyperEVM
  * Add Hybra UniV3 fork to HyperEVM
  * Add HyperSwap UniV3 fork to HyperEVM

## 2025-07-02

### Breaking changes

### Non-breaking changes

* Remove Safe{Wallet} API configuration from Blast
* Configure Safe{Wallet} API on Berachain
* Add EulerSwap action `EULERSWAP`
  * Add `EULERSWAP` action to Mainnet
  * Add `EULERSWAP` action to Base
  * Add `EULERSWAP` action to Bnb
  * Add `EULERSWAP` action to Sonic
  * Add `EULERSWAP` action to Avalanche
  * Add `EULERSWAP` action to Unichain
  * Add `EULERSWAP` action to Berachain

## 2025-06-16

### Breaking changes

* `METATXN_RFQ_VIP` action is removed from all chains

### Non-breaking changes

* Add BalancerV3 actions (`BALANCERV3`, `BALANCERV3_VIP`, and
  `METATXN_BALANCERV3_VIP`) to Optimism
* Add support for Ekubo forwarding extensions by setting the top bit of `bps`

## 2025-04-25

### Breaking changes

* `RFQ_VIP` action is removed from all chains
* `CURVE_TRICRYPTO_VIP` and `METATXN_CURVE_TRICRYPTO_VIP` actions are removed
  from Mainnet (they remain available on Arbitrum)
* `VELODROME` action is removed from Mainnet (it remains as default on all other
  chains)
* The Ekubo actions (`EKUBO`, `EKUBO_VIP`, and `METATXN_EKUBO_VIP`) `fills` no
  longer has a `skipAhead` argument. Each fill is 32 bytes shorter. The field is
  now hardcoded to zero.

### Non-breaking changes

* Replace `rebateClaimer()(address)` address (previously the `Deployer` owner
  multisig; varies by chain) with a constant EOA owned by ZeroEx Inc
* Add actions for Ekubo
  * `EKUBO`, `EKUBO_VIP`, and `METATXN_EKUBO_VIP`
  * See comments in [Ekubo.sol](src/core/Ekubo.sol) regarding how to encode
    `fills`
* Fix a bug in the BalancerV3 action resulting in incorrect decoding of callback
  returndata
* Add BalancerV3 actions (`BALANCERV3`, `BALANCERV3_VIP`, and
  `METATXN_BALANCERV3_VIP`) to Avalanche
* Add BalancerV3 actions (`BALANCERV3`, `BALANCERV3_VIP`, and
  `METATXN_BALANCERV3_VIP`) to Gnosis
* Add actions for PancakeSwap Infinity
  * `PANCAKE_INFINITY`, `PANCAKE_INFINITY_VIP`, and `METATXN_PANCAKE_INFINITY_VIP`
  * See comments in [PancakeInfinity.sol](src/core/PancakeInfinity.sol)
    regarding how to encode `fills`. While there are many similarities with
    UniswapV4 and BalancerV3, additional complexity is added because there are 2
    different default/built-in CFAMM schemes in PancakeSwap Infinity.
* Add PancakeSwap Infinity actions (`PANCAKE_INFINITY`, `PANCAKE_INFINITY_VIP`,
  and `METATXN_PANCAKE_INFINITY_VIP`) on Bnb chain

## 2025-03-11

### Breaking changes

### Non-breaking changes

* Create new Settler version for intent-based settlement -- the taker only signs
  the slippage, not the actions
  * This is now `tokenId` 4

## 2025-02-20

### Breaking changes

### Non-breaking changes

* Add UniswapV3 UniV3 fork to Monad Testnet

## 2025-02-12

### Breaking changes

### Non-breaking changes

* Deploy Settler to Unichain network
  * Add UniswapV3 UniV3 fork to Unichain
  * Add UniswapV4 actions to Unichain
* Deploy Settler to Berachain network
  * Add KodiakV3 UniV3 fork to Berachain
  * Add Bulla Exchange UniV3 (Algebra style) fork to Berachain
* Add UniswapV4 actions to Sepolia
* Add UniswapV4 actions to Ink
* Add BalancerV3 actions to Base
* Add BalancerV3 actions to Arbitrum

## 2025-01-23

### Breaking changes

* Remove `gemToken` and `psm` arguments from `MAKERPSM` action
  * This specializes and gas optimizes the action for the Lite PSM
    (0xf6e72Db5454dd049d0788e411b06CfAF16853042)
* `TRANSFER_FROM` is now a "VIP" action. It can only be executed as the first
  action of a swap
* Update Avalanche to the Cancun hardfork
  * This means that the AllowanceHolder address on Avalanche is now 0x0000000000001fF3684f28c67538d4D072C22734

### Non-breaking changes

* Add actions for UniswapV4
  * `UNISWAPV4`, `UNISWAPV4_VIP`, and `METATXN_UNISWAPV4_VIP`
  * See comments in [UniswapV4.sol](src/core/UniswapV4.sol) regarding how to
    encode `fills`
  * See comments in
    [FlashAccountingCommon.sol](src/core/FlashAccountingCommon.sol) regarding
    how to compute a perfect token hash function
* Add UniswapV4 actions to:
  * Mainnet
  * Arbitrum
  * Avalanche
  * Base
  * Blast
  * Bnb
  * Optimism
  * Polygon
  * WorldChain
* Add `msgSender()(address)` accessor on Base to retrieve the current taker
* Improve accuracy, gas, and convergence region coverage in SolidlyV1/VelodromeV2 action (`VELODROME`)
* Add DodoV1 actions to more chains
  * Add `DODOV1` action to Arbitrum
  * Add `DODOV1` action to Bnb
  * Add `DODOV1` action to Linea
  * Add `DODOV1` action to Mantle
  * Add `DODOV1` action to Polygon
  * Add `DODOV1` action to Scroll
* Add `rebateClaimer()(address)` function on Mainnet Settlers for gas rebate program
* Add SolidlyV3 UniV3 fork to Sonic
* Add Wagmi UniV3 fork to Sonic
* Add SwapX UniV3 (Algebra style) fork to Sonic
* Add actions for BalancerV3
  * `BALANCERV3`, `BALANCERV3_VIP`, and `METATXN_BALANCERV3_VIP`
  * See comments in [BalancerV3.sol](src/core/BalancerV3.sol) regarding how to
    encode `fills`
  * See comments in
    [FlashAccountingCommon.sol](src/core/FlashAccountingCommon.sol) regarding
    how to compute a perfect token hash function

## 2025-01-09

### Breaking changes

### Non-breaking changes

* Deploy Settler to Monad testnet chain

## 2024-12-18

### Breaking changes

### Non-breaking changes

* Deploy Settler to Ink chain
  * Add UniswapV3 UniV3 fork to Ink

## 2024-12-14

### Breaking changes

### Non-breaking changes

* Deploy Settler to Fantom Sonic network
  * Add UniswapV3 UniV3 fork to Sonic
  * Add SpookySwap UniV3 fork to Sonic

## 2024-12-12

### Breaking changes

### Non-breaking changes

* Deploy Settler to Taiko network
  * Add UniswapV3 UniV3 fork to Taiko
  * Add Swapsicle UniV3 (Algebra style) fork to Taiko
  * Add Panko UniV3 fork to Taiko
* Deploy Settler to World Chain network
  * Add UniswapV3 UniV3 fork to World Chain
  * Add DackieSwapV3 UniV3 fork to World Chain
* Deploy Settler to Gnosis chain
  * Add UniswapV3 UniV3 fork to Gnosis
  * Add SushiswapV3 UniV3 fork to Gnosis
  * Add Swapr UniV3 (Algebra style) fork to Gnosis

## 2024-10-08

### Breaking changes

### Non-breaking changes

* Add `DODOV2` Dodo V2 action on Mantle
* Deploy Settler to Mode network
  * Add SupSwapV3 UniV3 fork to Mode
  * Add Kim UniV3 (Algebra style) fork to Mode
  * Add SwapModeV3 UniV3 fork to Mode

## 2024-09-09

### Breaking changes

* Upgrade Bnb chain deployment to Cancun (Tycho) hardfork
  * This changes the `AllowanceHolder` address on that chain to
    `0x0000000000001fF3684f28c67538d4D072C22734`

### Non-breaking changes

* Add BlasterV3 UniV3 fork to Blast
* Add MonoSwapV3 UniV3 fork to Blast
* Add RogueXV1 UniV3 fork to Blast
  * This UniV3 fork has unusual integrations with perpetual futures; it may
    revert when a "normal" UniV3 fork wouldn't

## 2024-08-26

### Breaking changes

* Add slippage check parameter to `MAKERPSM` action to gas-optimize the new "lite" PSM
  * Note that for the "normal" PSM ("MCD PSM USDC A",
    0x89B78CfA322F6C5dE0aBcEecab66Aee45393cC5A), `amountOutMin` _**MUST**_ be
    zeroed, otherwise you will get an out-of-gas
* Special case a permitted (sell) amount of `type(uint256).max - 9_999` and
  above -- this introspects the taker's balance of the sell token and attempts
  to sell a proportion of it

### Non-breaking changes

* Added `prev` accessor function to `Deployer`
* Configure yield and gas for Deployer on Blast
* Deploy Settler to Mantle network
* Add `DODOV2` action to Arbitrum
* Add SolidlyV3 UniV3 fork to Arbitrum

## 2024-08-12

### Breaking changes

* Remove DodoV1 from all chains except Mainnet
  * Remove `DODOV1` action from Arbitrum
  * Remove `DODOV1` action from Avalanche
  * Remove `DODOV1` action from Base
  * Remove `DODOV1` action from Blast
  * Remove `DODOV1` action from Bnb
  * Remove `DODOV1` action from Linea
  * Remove `DODOV1` action from Optimism
  * Remove `DODOV1` action from Polygon
  * Remove `DODOV1` action from Scroll
  * Remove `DODOV1` action from Sepolia
  * (`DODOV1` action remains available on Mainnet)

### Non-breaking changes

* Arbiscan's "Cancun" issue has been fixed -- verify Settler on Arbiscan
* Link to 0x's Immunefi bug bounty page from `README.md`
* Add UniswapV3 UniV3 fork to Scroll
* Add new actions `MAVERICKV2`, `MAVERICKV2_VIP`, and `METATXN_MAVERICKV2_VIP`
  * Add MaverickV2 to Mainnet
  * Add MaverickV2 to Base
  * Add MaverickV2 to Arbitrum
  * Add MaverickV2 to Bnb
  * Add MaverickV2 to Scroll
  * Add MaverickV2 to Sepolia
* Add DackieSwapV3 UniV3 fork
  * Add DackieSwapV3 to Arbitrum
  * Add DackieSwapV3 to Base
  * Add DackieSwapV3 to Blast (new inithash)
  * Add DackieSwapV3 to Optimism
* Add Thick UniV3 fork to Base
* Add KinetixV3 UniV3 fork to Base
* Add new action `DODOV2`
  * Add DodoV2 to Avalanche
  * Add DodoV2 to Base
  * Add DodoV2 to Bnb
  * Add DodoV2 to Mainnet
  * Add DodoV2 to Polygon
  * Add DodoV2 to Scroll
* Add MetavaultV3 UniV3 fork to Scroll
* Add SushiswapV3 UniV3 fork to more chains
  * Add SushiswapV3 to Arbitrum
  * Add SushiswapV3 to Mainnet
  * Add SushiswapV3 to Optimism
* Add `prev` view function to `Deployer`

## 2024-07-29

* Configure Blast gas fee claims on Settler deployment
* Change Settler's `AllowanceHolder` integration to use `return` to signal non-ERC20 compliance (rather than `revert`)
  * `AllowanceHolder`'s own signal still uses `revert`, but this will only come up rarely
* Flatten Settler source files before deployment for ease of verification
* All chains redeployed to pick up above changes

## 2024-07-18

* Deployed Settler to Linea
* Added Lynex Algebra-style UniV3 fork to Linea
* Update Velodrome Slipstream factory address (and inithash) to migrated one
* Bug! Fixed wrong slippage actual value in `UNISWAPV2` action

## 2024-07-15

* Deployed Settler to Blast
* Added Thruster UniV3 fork to Blast
* Added BladeSwap Algebra-style UniV3 fork to Blast
* Added Fenix Algebra-style UniV3 fork to Blast
* Deployed Settler to Scroll
* Added ZebraV3 UniV3 fork to Scroll
* Added SolidlyV3 UniV3 fork to Base
* Added SwapBasedV3 UniV3 fork to Base
* Added support for `DODOV1` action to all chains
* Added support for `VELODROME` action to all chains

## 2024-06-27

* Add SushiswapV3 UniV3 fork to Polygon
* Added support for `DODOV1` action on Bnb
* Added support for `DODOV1` action on Polygon

## 2024-06-10

* Added extra anonymous argument to `execute` and `executeMetaTxn` for tracking
  zid and affiliate address
* Add SolidlyV3 UniV3 fork to Optimism
* Added support for `DODOV1` action on Arbitrum

## 2024-06-05

* The actions `MAKERPSM_SELL` and `MAKERPSM_BUY` actions have been combined into
  a single `MAKERPSM` action with a `buyGem` boolean flag
* Add support for AlgebraSwap-style UniV3 forks (single pool per token pair)
  * When using the UniV3 actions for an AlgebraSwap-style pool, the fee
    tier/pool ID must be passed as 0
* Add CamelotV3 AlgebraSwap-style UniV3 fork to Arbitrum
* Add QuickSwapV3 AlebraSwap-style UniV3 fork to Polygon
* Added support for `CURVE_TRICRYPTO_VIP` and `METATXN_CURVE_TRICRYPTO_VIP` on
  Arbitrum
* Bug! Fixed BNB Chain PancakeSwapV3 deployer address (it's the same as on all
  other chains)
* Added PancakeSwapV3 to Arbitrum UniV3 VIP
* Added BaseX to Base UniV3 VIP
