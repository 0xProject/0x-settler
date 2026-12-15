// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

import {IERC20} from "@forge-std/interfaces/IERC20.sol";
import {BridgeSettlerIntegrationTest} from "./BridgeSettler.t.sol";
import {ALLOWANCE_HOLDER} from "src/allowanceholder/IAllowanceHolder.sol";
import {IBridgeSettlerActions} from "src/bridge/IBridgeSettlerActions.sol";
import {BaseBridgeSettler} from "src/chains/Base/BridgeSettler.sol";
import {MonadBridgeSettler} from "src/chains/Monad/BridgeSettler.sol";
import {PlasmaBridgeSettler} from "src/chains/Plasma/BridgeSettler.sol";
import {IEcoPortal} from "src/core/Eco.sol";
import {EcoIntentAlreadyFunded, EcoInvalidIntent} from "src/core/SettlerErrors.sol";
import {ActionDataBuilder} from "../utils/ActionDataBuilder.sol";
import {LibBytes} from "../utils/LibBytes.sol";

interface IEcoPortalFull is IEcoPortal {
    enum Status {
        Initial,
        Funded,
        Withdrawn,
        Refunded
    }

    error InsufficientFunds(bytes32 intentHash);
    error IntentAlreadyExists(bytes32 intentHash);

    function getRewardStatus(bytes32 intentHash) external view returns (Status);

    function intentVaultAddress(uint64 destination, bytes calldata route, Reward calldata reward)
        external
        view
        returns (address);

    function publish(uint64 destination, bytes memory route, Reward memory reward)
        external
        returns (bytes32 intentHash, address vault);

    function getIntentHash(uint64 destination, bytes memory route, Reward memory reward)
        external
        pure
        returns (bytes32 intentHash, bytes32 routeHash, bytes32 rewardHash);

    function refund(uint64 destination, bytes32 routeHash, Reward calldata reward) external;
}

abstract contract EcoTestBase is BridgeSettlerIntegrationTest {
    using LibBytes for bytes;

    IEcoPortalFull constant PORTAL = IEcoPortalFull(0xEC000769A73b70e16f361a442292500b3BCf4A85);

    uint64 constant DESTINATION = 10;
    uint256 constant AMOUNT = 1234.567891e6;

    bytes route;
    address prover;
    address creator;

    function _token() internal pure virtual returns (IERC20);

    function setUp() public virtual override {
        super.setUp();
        vm.label(address(PORTAL), "Portal");
        vm.label(address(_token()), "token");
        route = abi.encode(keccak256("route"));
        // A codeless prover never holds a proof, so the intent refunds at the reward deadline.
        prover = makeAddr("prover");
        creator = makeAddr("creator");
        vm.deal(address(bridgeSettler), 0);
        // The test contract's address can hold the token on a fork.
        deal(address(_token()), address(this), 0);
    }

    function _reward(IERC20 token, uint256 amount) internal view returns (IEcoPortal.Reward memory reward) {
        reward.deadline = uint64(block.timestamp + 1 days);
        reward.creator = creator;
        reward.prover = prover;
        reward.tokens = new IEcoPortal.TokenAmount[](1);
        reward.tokens[0] = IEcoPortal.TokenAmount({token: address(token), amount: amount});
    }

    function _intentHash(IEcoPortal.Reward memory reward) internal view returns (bytes32 intentHash) {
        (intentHash,,) = PORTAL.getIntentHash(DESTINATION, route, reward);
    }

    function _vault(IEcoPortal.Reward memory reward) internal view returns (address) {
        return PORTAL.intentVaultAddress(DESTINATION, route, reward);
    }

    function _ecoAction(IEcoPortal.Reward memory reward, bool allowPartial) internal view returns (bytes memory) {
        return abi.encodeCall(
            IBridgeSettlerActions.BRIDGE_TO_ECO,
            (abi.encodeCall(IEcoPortal.publishAndFund, (DESTINATION, route, reward, allowPartial)).popSelector())
        );
    }

    /// @dev Gives the taker exactly `amount` and approves AllowanceHolder for it.
    function _fund(IERC20 token, uint256 amount) internal {
        deal(address(token), address(this), amount);
        _approve(token, address(ALLOWANCE_HOLDER), amount);
    }

    /// @dev Some tokens return nothing from `approve`.
    function _approve(IERC20 token, address spender, uint256 amount) internal {
        (bool ok,) = address(token).call(abi.encodeCall(IERC20.approve, (spender, amount)));
        assertTrue(ok, "approve");
    }

    function _actions(IERC20 token, uint256 amount, bytes memory ecoAction) internal returns (bytes[] memory) {
        return ActionDataBuilder.build(_getDefaultTransferFrom(address(token), amount), ecoAction);
    }

    function _exec(IERC20 token, uint256 amount, bytes[] memory actions) internal {
        ALLOWANCE_HOLDER.exec(
            address(bridgeSettler),
            address(token),
            amount,
            payable(address(bridgeSettler)),
            abi.encodeCall(bridgeSettler.execute, (actions, bytes32(0)))
        );
    }

    function _fundAndExec(IERC20 token, uint256 amount, bytes memory ecoAction) internal {
        _fund(token, amount);
        _exec(token, amount, _actions(token, amount, ecoAction));
    }

    /// @dev `leftover` is what BridgeSettler holds after the Portal pulls. It keeps one base unit of
    /// it and sends the rest to the creator.
    function _assertFunded(IERC20 token, IEcoPortal.Reward memory reward, uint256 leftover) internal view {
        assertEq(uint8(PORTAL.getRewardStatus(_intentHash(reward))), uint8(IEcoPortalFull.Status.Funded), "status");
        assertEq(token.balanceOf(_vault(reward)), reward.tokens[0].amount, "vault balance");
        assertEq(token.balanceOf(address(bridgeSettler)), leftover == 0 ? 0 : 1, "BridgeSettler balance");
        assertEq(token.balanceOf(address(this)), 0, "taker balance");
        assertEq(token.balanceOf(creator), leftover == 0 ? 0 : leftover - 1, "creator balance");
    }

    function testFund() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        vm.expectCall(
            address(PORTAL), 0, abi.encodeCall(IEcoPortal.publishAndFund, (DESTINATION, route, reward, false))
        );
        _fundAndExec(token, AMOUNT, _ecoAction(reward, false));
        _assertFunded(token, reward, 0);
    }

    /// @dev Fee `BASIC`s before the action. Each takes its share of the balance minus 1 wei, and the
    /// reward is what they leave.
    function testFeeThenBridge() public {
        IERC20 token = _token();
        uint256 feePpm0 = 1_500;
        uint256 feePpm1 = 250;
        address feeRecipient0 = makeAddr("feeRecipient0");
        address feeRecipient1 = makeAddr("feeRecipient1");
        uint256 fee0 = (AMOUNT - 1) * feePpm0 / 1_000_000;
        uint256 fee1 = (AMOUNT - fee0 - 1) * feePpm1 / 1_000_000;
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT - fee0 - fee1);

        _fund(token, AMOUNT);
        bytes[] memory actions = ActionDataBuilder.build(
            _getDefaultTransferFrom(address(token), AMOUNT),
            abi.encodeCall(
                IBridgeSettlerActions.BASIC,
                (address(token), feePpm0, address(token), 0x24, abi.encodeCall(IERC20.transfer, (feeRecipient0, 0)))
            ),
            abi.encodeCall(
                IBridgeSettlerActions.BASIC,
                (address(token), feePpm1, address(token), 0x24, abi.encodeCall(IERC20.transfer, (feeRecipient1, 0)))
            ),
            _ecoAction(reward, false)
        );
        vm.expectCall(
            address(PORTAL), 0, abi.encodeCall(IEcoPortal.publishAndFund, (DESTINATION, route, reward, false))
        );
        _exec(token, AMOUNT, actions);

        _assertFunded(token, reward, 0);
        assertEq(token.balanceOf(feeRecipient0), fee0, "fee 0");
        assertEq(token.balanceOf(feeRecipient1), fee1, "fee 1");
    }

    function testRevertFundedTwice() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        _fundAndExec(token, AMOUNT, _ecoAction(reward, false));

        _fund(token, AMOUNT);
        bytes[] memory actions = _actions(token, AMOUNT, _ecoAction(reward, false));
        vm.expectRevert(EcoIntentAlreadyFunded.selector);
        _exec(token, AMOUNT, actions);
    }

    /// @dev Anyone can publish the intent first.
    function testPublishedBeforeFunding() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        PORTAL.publish(DESTINATION, route, reward);
        _fundAndExec(token, AMOUNT, _ecoAction(reward, false));
        _assertFunded(token, reward, 0);
    }

    /// @dev Anyone can send part of the reward to the vault first. The Portal pulls only the rest,
    /// and the part it left goes to the creator.
    function testVaultPartlyPrefunded() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        deal(address(token), _vault(reward), 1);
        _fundAndExec(token, AMOUNT, _ecoAction(reward, false));
        _assertFunded(token, reward, 1);
    }

    function testVaultMostlyPrefunded() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        deal(address(token), _vault(reward), AMOUNT - 1);
        _fundAndExec(token, AMOUNT, _ecoAction(reward, false));
        _assertFunded(token, reward, AMOUNT - 1);
    }

    function testRevertVaultFullyPrefunded() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        deal(address(token), _vault(reward), AMOUNT);
        _fund(token, AMOUNT);
        bytes[] memory actions = _actions(token, AMOUNT, _ecoAction(reward, false));
        vm.expectRevert(EcoIntentAlreadyFunded.selector);
        _exec(token, AMOUNT, actions);
    }

    function testRevertVaultOverfunded() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        deal(address(token), _vault(reward), AMOUNT + 1);
        _fund(token, AMOUNT);
        bytes[] memory actions = _actions(token, AMOUNT, _ecoAction(reward, false));
        vm.expectRevert(EcoIntentAlreadyFunded.selector);
        _exec(token, AMOUNT, actions);
    }

    /// @dev The Portal sends its native balance to this contract, which still detects that it
    /// pulled nothing.
    function testRevertFundedTwicePortalHoldsNative() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        _fundAndExec(token, AMOUNT, _ecoAction(reward, false));

        vm.deal(address(PORTAL), 1);
        _fund(token, AMOUNT);
        bytes[] memory actions = _actions(token, AMOUNT, _ecoAction(reward, false));
        vm.expectRevert(EcoIntentAlreadyFunded.selector);
        _exec(token, AMOUNT, actions);
    }

    /// @dev This contract's balance before the action doesn't count as pulled.
    function testRevertFundedTwiceWithRestingBalance() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        _fundAndExec(token, AMOUNT, _ecoAction(reward, false));

        deal(address(token), address(bridgeSettler), 5);
        _fund(token, AMOUNT);
        bytes[] memory actions = _actions(token, AMOUNT, _ecoAction(reward, false));
        vm.expectRevert(EcoIntentAlreadyFunded.selector);
        _exec(token, AMOUNT, actions);
    }

    /// @dev A call to an address without code succeeds and pulls nothing.
    function testRevertPortalWithoutCode() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        vm.etch(address(PORTAL), "");
        _fund(token, AMOUNT);
        bytes[] memory actions = _actions(token, AMOUNT, _ecoAction(reward, false));
        vm.expectRevert(EcoIntentAlreadyFunded.selector);
        _exec(token, AMOUNT, actions);
    }

    function testRevertNativeReward() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        reward.nativeAmount = 1;
        _fund(token, AMOUNT);
        bytes[] memory actions = _actions(token, AMOUNT, _ecoAction(reward, false));
        vm.expectRevert(EcoInvalidIntent.selector);
        _exec(token, AMOUNT, actions);
    }

    function testRevertTwoTokens() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        IEcoPortal.TokenAmount memory leg = reward.tokens[0];
        reward.tokens = new IEcoPortal.TokenAmount[](2);
        reward.tokens[0] = leg;
        reward.tokens[1] = leg;
        _fund(token, AMOUNT);
        bytes[] memory actions = _actions(token, AMOUNT, _ecoAction(reward, false));
        vm.expectRevert(EcoInvalidIntent.selector);
        _exec(token, AMOUNT, actions);
    }

    function testRevertNoTokens() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        reward.tokens = new IEcoPortal.TokenAmount[](0);
        _fund(token, AMOUNT);
        bytes[] memory actions = _actions(token, AMOUNT, _ecoAction(reward, false));
        vm.expectRevert(EcoInvalidIntent.selector);
        _exec(token, AMOUNT, actions);
    }

    function testRevertShortfall() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        _fund(token, AMOUNT - 1);
        bytes[] memory actions = _actions(token, AMOUNT - 1, _ecoAction(reward, false));
        vm.expectRevert(abi.encodeWithSelector(IEcoPortalFull.InsufficientFunds.selector, _intentHash(reward)));
        _exec(token, AMOUNT - 1, actions);
    }

    function testRevertAllowPartial() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        _fund(token, AMOUNT);
        bytes[] memory actions = _actions(token, AMOUNT, _ecoAction(reward, true));
        vm.expectRevert(EcoInvalidIntent.selector);
        _exec(token, AMOUNT, actions);
    }

    /// @dev What this contract holds above the reward, minus one base unit, goes to the creator.
    function testSurplus() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        _fundAndExec(token, AMOUNT + 7, _ecoAction(reward, false));
        _assertFunded(token, reward, 7);
    }

    function testSurplusVaultPartlyPrefunded() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        deal(address(token), _vault(reward), 3);
        _fundAndExec(token, AMOUNT + 7, _ecoAction(reward, false));
        _assertFunded(token, reward, 10);
    }

    /// @dev This contract holds less than the reward, and what the vault already holds covers the
    /// rest.
    function testShortfallCoveredByVault() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        deal(address(token), _vault(reward), 10);
        _fundAndExec(token, AMOUNT - 10, _ecoAction(reward, false));
        _assertFunded(token, reward, 0);
    }

    function testRefundAfterDeadline() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        _fundAndExec(token, AMOUNT, _ecoAction(reward, false));

        vm.warp(reward.deadline);
        PORTAL.refund(DESTINATION, keccak256(route), reward);
        assertEq(uint8(PORTAL.getRewardStatus(_intentHash(reward))), uint8(IEcoPortalFull.Status.Refunded), "status");
        assertEq(token.balanceOf(creator), AMOUNT, "creator balance");
        assertEq(token.balanceOf(_vault(reward)), 0, "vault balance");
    }

    function testRevertRefunded() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        vm.warp(reward.deadline);
        PORTAL.refund(DESTINATION, keccak256(route), reward);

        _fund(token, AMOUNT);
        bytes[] memory actions = _actions(token, AMOUNT, _ecoAction(reward, false));
        vm.expectRevert(abi.encodeWithSelector(IEcoPortalFull.IntentAlreadyExists.selector, _intentHash(reward)));
        _exec(token, AMOUNT, actions);
    }

    /// @dev An earlier action can leave an allowance to the Portal below the reward.
    function testLeftoverAllowance() public {
        IERC20 token = _token();
        vm.prank(address(bridgeSettler));
        _approve(token, address(PORTAL), 5);
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        _fundAndExec(token, AMOUNT, _ecoAction(reward, false));
        _assertFunded(token, reward, 0);
    }
}

contract EcoMainnetTest is EcoTestBase {
    function _testBlockNumber() internal pure override returns (uint256) {
        return 26571000;
    }

    function _token() internal pure override returns (IERC20) {
        return IERC20(0xA0b86991c6218b36c1d19D4a2e9Eb0cE3606eB48);
    }
}

/// @dev USDT rejects changing a non-zero allowance and returns nothing from `approve`.
contract EcoMainnetUsdtTest is EcoTestBase {
    function _testBlockNumber() internal pure override returns (uint256) {
        return 26571000;
    }

    function _token() internal pure override returns (IERC20) {
        return IERC20(0xdAC17F958D2ee523a2206206994597C13D831ec7);
    }
}

contract EcoBaseTest is EcoTestBase {
    function _testBridgeSettler() internal override {
        bridgeSettler = new BaseBridgeSettler(bytes20(0));
    }

    function _testChainId() internal pure override returns (string memory) {
        return "base";
    }

    function _testBlockNumber() internal pure override returns (uint256) {
        return 66880000;
    }

    function _token() internal pure override returns (IERC20) {
        return IERC20(0x833589fCD6eDb6E08f4c7C32D4f71b54bdA02913);
    }
}

contract EcoPlasmaTest is EcoTestBase {
    function _testBridgeSettler() internal override {
        bridgeSettler = new PlasmaBridgeSettler(bytes20(0));
    }

    function _testChainId() internal pure override returns (string memory) {
        return "plasma";
    }

    function _testBlockNumber() internal pure override returns (uint256) {
        return 39590000;
    }

    function _token() internal pure override returns (IERC20) {
        return IERC20(0xB8CE59FC3717ada4C02eaDF9682A9e934F625ebb);
    }
}

contract EcoMonadTest is EcoTestBase {
    function _testBridgeSettler() internal override {
        bridgeSettler = new MonadBridgeSettler(bytes20(0));
    }

    function _testChainId() internal pure override returns (string memory) {
        return "monad";
    }

    function _testBlockNumber() internal pure override returns (uint256) {
        return 128450000;
    }

    function _token() internal pure override returns (IERC20) {
        return IERC20(0x754704Bc059F8C67012fEd69BC8A327a5aafb603);
    }
}
