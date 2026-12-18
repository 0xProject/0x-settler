// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

import {IERC20} from "@forge-std/interfaces/IERC20.sol";
import {ISignatureTransfer} from "@permit2/interfaces/ISignatureTransfer.sol";

import {ISettlerActions} from "src/ISettlerActions.sol";
import {ISettlerBase} from "src/interfaces/ISettlerBase.sol";
import {ISettlerTakerSubmitted} from "src/interfaces/ISettlerTakerSubmitted.sol";
import {IBridgeSettlerActions} from "src/bridge/IBridgeSettlerActions.sol";
import {BridgeSettler} from "src/bridge/BridgeSettler.sol";
import {MainnetSettler} from "src/chains/Mainnet/TakerSubmitted.sol";
import {MainnetBridgeSettler} from "src/chains/Mainnet/BridgeSettler.sol";
import {LineaSettler} from "src/chains/Linea/TakerSubmitted.sol";
import {LineaBridgeSettler} from "src/chains/Linea/BridgeSettler.sol";
import {RfqOrderSettlement} from "src/core/RfqOrderSettlement.sol";
import {PERMIT2} from "src/core/Permit2Payment.sol";
import {IAllowanceHolder, ALLOWANCE_HOLDER} from "src/allowanceholder/IAllowanceHolder.sol";
import {DEPLOYER} from "src/deployer/DeployerAddress.sol";
import {IDeployer, IERC721View} from "src/deployer/IDeployer.sol";
import {Feature} from "src/deployer/Feature.sol";
import {Nonce} from "src/deployer/Nonce.sol";
import {ETH_ADDRESS} from "src/core/Constants.sol";
import {Create3} from "src/utils/Create3.sol";

import {Permit2Signature} from "../utils/Permit2Signature.sol";

contract BridgeSettlerRfqCounterpartyTest is Permit2Signature {
    // Permit2 `InvalidSigner()`: the maker signed for a different counterparty
    bytes4 constant INVALID_SIGNER = 0x815e1d64;

    IERC20 constant WETH = IERC20(0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2);
    IERC20 constant USDC = IERC20(0xA0b86991c6218b36c1d19D4a2e9Eb0cE3606eB48);
    // Live Mainnet BridgeSettler, Deployer feature 5 nonce 8; it has no `msgSenderAndNonce()`
    address constant OLD_BRIDGE_SETTLER = 0x0038DFB2bBc353Daa6aD22Cb11Ee1D78f41B59cd;
    // Live Linea BridgeSettler, Deployer feature 5 nonce 7 (London Create3 shim)
    address constant LIVE_LINEA_BRIDGE_SETTLER = 0x6cf7dcaD4EDDC9Bc051d061Aa2F7702544D9A75d;
    uint32 constant NEW_NONCE = 9;
    uint256 constant LINEA = 59144;

    bytes32 constant CONSIDERATION_TYPEHASH =
        keccak256("Consideration(address token,uint256 amount,address counterparty,bool partialFillAllowed)");
    bytes32 constant RFQ_PERMIT2_WITNESS_TYPEHASH = keccak256(
        "PermitWitnessTransferFrom(TokenPermissions permitted,address spender,uint256 nonce,uint256 deadline,Consideration consideration)Consideration(address token,uint256 amount,address counterparty,bool partialFillAllowed)TokenPermissions(address token,uint256 amount)"
    );

    uint256 constant MAKER_KEY = uint256(keccak256("rfq-bridge-counterparty maker"));
    uint256 constant MAKER_NONCE = 0x1234;
    uint256 constant SELL = 1 ether;
    uint256 constant BUY = 2000e6;
    // First fill through a fresh Settler retains 1 wei of the taker token
    uint256 constant FILLED_SELL = SELL - 1;
    uint256 constant FILLED_BUY = (BUY * FILLED_SELL) / SELL;

    ISettlerTakerSubmitted settler;
    BridgeSettler bridgeSettler;
    address maker;
    address user = makeAddr("rfq-bridge-counterparty user");
    address attacker = makeAddr("rfq-bridge-counterparty attacker");

    function _bridgeSalt(uint256 chainId, uint256 nonce) internal pure returns (bytes32) {
        return bytes32(uint256(5) << 128 | chainId << 64 | nonce);
    }

    function _deployBridgeAt(address bs, uint32 nonce, bytes memory creationCode) internal returns (BridgeSettler) {
        vm.mockCall(DEPLOYER, abi.encodeCall(IERC721View.ownerOf, (5)), abi.encode(bs));
        vm.mockCall(DEPLOYER, abi.encodeCall(IDeployer.deployInfo, (bs)), abi.encode(uint128(5), nonce));
        vm.etch(bs, abi.encodePacked(creationCode, abi.encode(bytes20(0))));
        (bool success, bytes memory runtime) = bs.call("");
        require(success);
        vm.etch(bs, runtime);
        return BridgeSettler(payable(bs));
    }

    function setUp() public {
        vm.createSelectFork(vm.rpcUrl("mainnet"), 26242599);
        vm.setEvmVersion("osaka");

        // Settler skips the Deployer registry check on chain 31337
        vm.chainId(31337);
        settler = ISettlerTakerSubmitted(address(new MainnetSettler(bytes20(0))));
        vm.chainId(1);
        vm.mockCall(DEPLOYER, abi.encodeCall(IERC721View.ownerOf, (2)), abi.encode(address(settler)));

        address bs = Create3.predict(_bridgeSalt(1, NEW_NONCE), DEPLOYER);
        bridgeSettler = _deployBridgeAt(bs, NEW_NONCE, type(MainnetBridgeSettler).creationCode);

        maker = vm.addr(MAKER_KEY);
        deal(address(USDC), maker, BUY);
        vm.prank(maker);
        USDC.approve(address(PERMIT2), type(uint256).max);

        deal(address(WETH), user, SELL);
        vm.prank(user);
        WETH.approve(address(ALLOWANCE_HOLDER), type(uint256).max);
    }

    function _rfqFor(address spender, address recipient, address counterparty) internal view returns (bytes memory) {
        ISignatureTransfer.PermitTransferFrom memory permit = ISignatureTransfer.PermitTransferFrom({
            permitted: ISignatureTransfer.TokenPermissions({token: address(USDC), amount: BUY}),
            nonce: MAKER_NONCE,
            deadline: block.timestamp + 60
        });
        bytes32 witness = keccak256(
            abi.encode(
                CONSIDERATION_TYPEHASH,
                RfqOrderSettlement.Consideration({
                    token: WETH, amount: SELL, counterparty: counterparty, partialFillAllowed: true
                })
            )
        );
        bytes memory sig = getPermitWitnessTransferSignature(
            permit, spender, MAKER_KEY, RFQ_PERMIT2_WITNESS_TYPEHASH, witness, PERMIT2.DOMAIN_SEPARATOR()
        );
        return abi.encodeCall(ISettlerActions.RFQ, (recipient, permit, maker, sig, address(WETH), SELL));
    }

    function _rfq(address counterparty) internal view returns (bytes memory) {
        return _rfqFor(address(settler), address(settler), counterparty);
    }

    function _settlerCall(address recipient, uint256 minOut, bytes[] memory actions)
        internal
        pure
        returns (bytes memory)
    {
        return abi.encodeCall(
            ISettlerTakerSubmitted.execute,
            (ISettlerBase.AllowedSlippage(payable(recipient), USDC, minOut), actions, bytes32(0))
        );
    }

    function _swap(address recipient, bytes memory rfq) internal view returns (bytes memory) {
        bytes[] memory actions = new bytes[](2);
        actions[0] = abi.encodeCall(
            ISettlerActions.TRANSFER_FROM,
            (
                address(settler),
                ISignatureTransfer.PermitTransferFrom({
                    permitted: ISignatureTransfer.TokenPermissions({token: address(WETH), amount: SELL}),
                    nonce: 0,
                    deadline: block.timestamp
                }),
                bytes("")
            )
        );
        actions[1] = rfq;
        return _settlerCall(recipient, FILLED_BUY - 1, actions);
    }

    /// The origin transaction of a cross-chain swap: user -> AllowanceHolder -> BridgeSettler ->
    /// AllowanceHolder -> Settler, swapping WETH for USDC that stays in BridgeSettler for bridging
    function _userBridgeSwap(BridgeSettler bs, bytes memory rfq) internal {
        bytes[] memory bridgeActions = new bytes[](2);
        bridgeActions[0] = abi.encodeCall(
            IBridgeSettlerActions.TRANSFER_FROM,
            (
                address(bs),
                ISignatureTransfer.PermitTransferFrom({
                    permitted: ISignatureTransfer.TokenPermissions({token: address(WETH), amount: SELL}),
                    nonce: 0,
                    deadline: block.timestamp
                }),
                bytes("")
            )
        );
        bridgeActions[1] = abi.encodeCall(
            IBridgeSettlerActions.SETTLER_SWAP, (address(WETH), SELL, address(settler), _swap(address(bs), rfq))
        );
        bytes memory data = abi.encodeCall(BridgeSettler.execute, (bridgeActions, bytes32(0)));
        vm.prank(user, user);
        IAllowanceHolder(address(ALLOWANCE_HOLDER)).exec(address(bs), address(WETH), SELL, payable(address(bs)), data);
    }

    /// The report's attack: copy the RFQ action and send it through BridgeSettler with no tokens
    function _attack(bytes memory rfq) internal {
        bytes[] memory settlerActions = new bytes[](1);
        settlerActions[0] = rfq;
        bytes[] memory bridgeActions = new bytes[](1);
        bridgeActions[0] = abi.encodeCall(
            IBridgeSettlerActions.SETTLER_SWAP,
            (ETH_ADDRESS, 0, address(settler), _settlerCall(attacker, 0, settlerActions))
        );
        vm.prank(attacker, attacker);
        bridgeSettler.execute(bridgeActions, bytes32(0));
    }

    function _nonceUsed() internal view returns (bool) {
        return PERMIT2.nonceBitmap(maker, MAKER_NONCE >> 8) & (1 << (MAKER_NONCE & 0xff)) != 0;
    }

    function testDerivationMatchesLiveBridgeSettler() public {
        vm.clearMockedCalls();
        (Feature feature, Nonce nonce) = IDeployer(DEPLOYER).deployInfo(OLD_BRIDGE_SETTLER);
        assertEq(Feature.unwrap(feature), 5);
        assertEq(Create3.predict(_bridgeSalt(1, Nonce.unwrap(nonce)), DEPLOYER), OLD_BRIDGE_SETTLER);
    }

    function testBridgeSettlerReportsNoCallerOutsideExecute() public view {
        (address caller,) = bridgeSettler.msgSenderAndNonce();
        assertEq(caller, address(0));
    }

    function testUserFillsQuoteSignedForUser() public {
        _userBridgeSwap(bridgeSettler, _rfq(user));
        assertEq(USDC.balanceOf(address(bridgeSettler)), FILLED_BUY - 1);
        assertEq(WETH.balanceOf(maker), FILLED_SELL);
        assertTrue(_nonceUsed());
    }

    function testAttackerCannotBurnQuoteSignedForUser() public {
        bytes memory rfq = _rfq(user);
        vm.expectRevert(INVALID_SIGNER);
        _attack(rfq);
        assertFalse(_nonceUsed());

        // Dust variant: spendable dust of the taker token in Settler before the copied fill
        deal(address(WETH), address(settler), 2);
        vm.expectRevert(INVALID_SIGNER);
        _attack(rfq);
        assertFalse(_nonceUsed());

        deal(address(WETH), address(settler), 0);
        _userBridgeSwap(bridgeSettler, rfq);
        assertEq(USDC.balanceOf(address(bridgeSettler)), FILLED_BUY - 1);
    }

    function testQuoteSignedForBridgeSettlerNoLongerFills() public {
        bytes memory rfq = _rfq(address(bridgeSettler));
        vm.expectRevert(INVALID_SIGNER);
        _attack(rfq);
        vm.expectRevert(INVALID_SIGNER);
        _userBridgeSwap(bridgeSettler, rfq);
        assertFalse(_nonceUsed());
    }

    function testFakeBridgeCannotSpeakForUser() public {
        // Even with the real BridgeSettler's nonce, the fake's address doesn't derive from it
        address fake = makeAddr("fake-bridge");
        vm.etch(fake, hex"00");
        vm.mockCall(fake, abi.encodeCall(BridgeSettler.msgSenderAndNonce, ()), abi.encode(user, uint256(NEW_NONCE)));
        bytes[] memory actions = new bytes[](1);
        actions[0] = _rfq(user);
        vm.prank(fake, attacker);
        vm.expectRevert(INVALID_SIGNER);
        settler.execute(ISettlerBase.AllowedSlippage(payable(attacker), USDC, 0), actions, bytes32(0));
        assertFalse(_nonceUsed());
    }

    function testDirectFillUnchanged() public {
        bytes memory data = _swap(user, _rfq(user));
        vm.prank(user, user);
        IAllowanceHolder(address(ALLOWANCE_HOLDER)).exec(
            address(settler), address(WETH), SELL, payable(address(settler)), data
        );
        assertEq(USDC.balanceOf(user), FILLED_BUY - 1);
    }

    /// EIP-7702 accounts have code but no `msgSenderAndNonce()`; they keep their own identity
    function testUserWithCodeFillsDirectly() public {
        vm.etch(user, hex"00");
        bytes memory data = _swap(user, _rfq(user));
        vm.prank(user, user);
        IAllowanceHolder(address(ALLOWANCE_HOLDER)).exec(
            address(settler), address(WETH), SELL, payable(address(settler)), data
        );
        assertEq(USDC.balanceOf(user), FILLED_BUY - 1);
    }

    /// A BridgeSettler without `msgSenderAndNonce()` is treated like any other contract taker
    function testOldBridgeSettlerKeepsOldCounterparty() public {
        _userBridgeSwap(BridgeSettler(payable(OLD_BRIDGE_SETTLER)), _rfq(OLD_BRIDGE_SETTLER));
        assertEq(USDC.balanceOf(OLD_BRIDGE_SETTLER), FILLED_BUY - 1);
    }

    function testLineaDerivationUsesLondonCreate3() public pure {
        bytes32 salt = _bridgeSalt(LINEA, 7);
        assertEq(Create3.predictLondon(salt, DEPLOYER), LIVE_LINEA_BRIDGE_SETTLER);
        assertNotEq(Create3.predict(salt, DEPLOYER), LIVE_LINEA_BRIDGE_SETTLER);
    }

    function testLineaBridgeSettlerUnwrapsRfqCounterparty() public {
        vm.chainId(31337);
        LineaSettler lineaSettler = new LineaSettler(bytes20(0));
        vm.chainId(LINEA);
        vm.mockCall(DEPLOYER, abi.encodeCall(IERC721View.ownerOf, (2)), abi.encode(address(lineaSettler)));

        uint32 nonce = 8;
        bytes32 salt = _bridgeSalt(LINEA, nonce);
        address bsAddr = Create3.predictLondon(salt, DEPLOYER);
        BridgeSettler lineaBs = _deployBridgeAt(bsAddr, nonce, type(LineaBridgeSettler).creationCode);

        deal(address(WETH), address(lineaSettler), SELL + 1);
        bytes[] memory actions = new bytes[](1);
        actions[0] = _rfqFor(address(lineaSettler), bsAddr, user);

        // Shanghai-derived address with the same nonce is rejected on Linea
        address shanghaiAddr = Create3.predict(salt, DEPLOYER);
        vm.etch(shanghaiAddr, hex"00");
        vm.mockCall(shanghaiAddr, abi.encodeCall(BridgeSettler.msgSenderAndNonce, ()), abi.encode(user, uint256(nonce)));
        vm.prank(shanghaiAddr);
        vm.expectRevert(INVALID_SIGNER);
        lineaSettler.execute(ISettlerBase.AllowedSlippage(payable(address(0)), IERC20(address(0)), 0), actions, bytes32(0));

        // London-derived LineaBridgeSettler unwraps to `user`
        bytes memory settlerData = abi.encodeCall(
            ISettlerTakerSubmitted.execute,
            (ISettlerBase.AllowedSlippage(payable(address(0)), IERC20(address(0)), 0), actions, bytes32(0))
        );
        bytes[] memory bridgeActions = new bytes[](1);
        bridgeActions[0] = abi.encodeCall(IBridgeSettlerActions.SETTLER_SWAP, (ETH_ADDRESS, 0, address(lineaSettler), settlerData));
        vm.prank(user);
        lineaBs.execute(bridgeActions, bytes32(0));
        assertEq(USDC.balanceOf(bsAddr), BUY);
        assertEq(WETH.balanceOf(maker), SELL);
    }
}
