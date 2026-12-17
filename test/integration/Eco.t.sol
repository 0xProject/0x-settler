// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

import {IERC20} from "@forge-std/interfaces/IERC20.sol";
import {BridgeSettlerIntegrationTest} from "./BridgeSettler.t.sol";
import {ALLOWANCE_HOLDER} from "src/allowanceholder/IAllowanceHolder.sol";
import {IBridgeSettlerActions} from "src/bridge/IBridgeSettlerActions.sol";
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

    function getRewardStatus(bytes32 intentHash) external view returns (Status);

    function isIntentFunded(uint64 destination, bytes calldata route, Reward calldata reward)
        external
        view
        returns (bool);

    function intentVaultAddress(uint64 destination, bytes calldata route, Reward calldata reward)
        external
        view
        returns (address);

    function getIntentHash(uint64 destination, bytes memory route, Reward memory reward)
        external
        pure
        returns (bytes32 intentHash, bytes32 routeHash, bytes32 rewardHash);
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
        deal(address(_token()), creator, 0);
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
        token.approve(address(ALLOWANCE_HOLDER), amount);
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

    struct Balances {
        uint256 vault;
        uint256 bridgeSettler;
    }

    function _balances(IERC20 token, IEcoPortal.Reward memory reward) internal view returns (Balances memory) {
        return
            Balances({vault: token.balanceOf(_vault(reward)), bridgeSettler: token.balanceOf(address(bridgeSettler))});
    }

    /// @dev The vault grew to the reward, BridgeSettler kept what it held or was sold beyond what
    /// the vault took, and the creator received nothing.
    function _assertFunded(IERC20 token, IEcoPortal.Reward memory reward, Balances memory before, uint256 sold)
        internal
        view
    {
        Balances memory afterwards = _balances(token, reward);
        assertEq(uint8(PORTAL.getRewardStatus(_intentHash(reward))), uint8(IEcoPortalFull.Status.Funded), "status");
        assertEq(afterwards.vault, reward.tokens[0].amount, "vault balance");
        assertEq(
            afterwards.bridgeSettler,
            before.bridgeSettler + sold - (afterwards.vault - before.vault),
            "BridgeSettler balance"
        );
        assertEq(token.balanceOf(creator), 0, "creator balance");
    }

    function testFund() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        Balances memory before = _balances(token, reward);
        // The Portal is asked with `publishAndFund`'s encoding, so only the selector is matched.
        vm.expectCall(address(PORTAL), abi.encodePacked(IEcoPortalFull.isIntentFunded.selector));
        vm.expectCall(
            address(PORTAL), 0, abi.encodeCall(IEcoPortal.publishAndFund, (DESTINATION, route, reward, false))
        );
        _fundAndExec(token, AMOUNT, _ecoAction(reward, false));
        _assertFunded(token, reward, before, AMOUNT);
    }

    /// @dev The Portal sends its native balance to this contract, which doesn't affect funding.
    function testFundPortalHoldsNative() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        vm.deal(address(PORTAL), 1);
        Balances memory before = _balances(token, reward);
        _fundAndExec(token, AMOUNT, _ecoAction(reward, false));
        _assertFunded(token, reward, before, AMOUNT);
        assertEq(address(bridgeSettler).balance, 1, "BridgeSettler native balance");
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

    /// @dev Native held by the Portal doesn't hide that the intent is already funded.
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

    /// @dev A balance resting in BridgeSettler doesn't hide that the intent is already funded.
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

    /// @dev Someone sent the reward straight to the vault, so the Portal would pull nothing.
    function testRevertVaultHoldsReward() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        deal(address(token), _vault(reward), AMOUNT);
        _fund(token, AMOUNT);
        bytes[] memory actions = _actions(token, AMOUNT, _ecoAction(reward, false));
        vm.expectRevert(EcoIntentAlreadyFunded.selector);
        _exec(token, AMOUNT, actions);
    }

    /// @dev The Portal pulls only what the vault lacks, and the rest stays in BridgeSettler.
    function testFundVaultHoldsPart() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        deal(address(token), _vault(reward), AMOUNT - 100);
        Balances memory before = _balances(token, reward);
        _fundAndExec(token, AMOUNT, _ecoAction(reward, false));
        _assertFunded(token, reward, before, AMOUNT);
        assertEq(token.balanceOf(address(bridgeSettler)), AMOUNT - 100, "BridgeSettler balance");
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

    /// @dev What BridgeSettler holds above the reward stays there.
    function testSurplusStays() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        Balances memory before = _balances(token, reward);
        _fundAndExec(token, AMOUNT + 7, _ecoAction(reward, false));
        _assertFunded(token, reward, before, AMOUNT + 7);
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
