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
        uint256 creator;
    }

    function _balances(IERC20 token, IEcoPortal.Reward memory reward) internal view returns (Balances memory) {
        return Balances({
            vault: token.balanceOf(_vault(reward)),
            bridgeSettler: token.balanceOf(address(bridgeSettler)),
            creator: token.balanceOf(creator)
        });
    }

    /// @dev The vault grew, BridgeSettler keeps at most one base unit, and everything BridgeSettler
    /// held or was sold went to the vault or the creator.
    function _assertFunded(IERC20 token, IEcoPortal.Reward memory reward, Balances memory before, uint256 sold)
        internal
        view
    {
        Balances memory afterwards = _balances(token, reward);
        assertEq(uint8(PORTAL.getRewardStatus(_intentHash(reward))), uint8(IEcoPortalFull.Status.Funded), "status");
        assertGt(afterwards.vault, before.vault, "vault balance");
        assertLe(afterwards.bridgeSettler, 1, "BridgeSettler balance");
        assertEq(
            (afterwards.vault - before.vault) + (afterwards.creator - before.creator),
            before.bridgeSettler + sold - afterwards.bridgeSettler,
            "token conservation"
        );
    }

    function testFund() public {
        IERC20 token = _token();
        IEcoPortal.Reward memory reward = _reward(token, AMOUNT);
        Balances memory before = _balances(token, reward);
        vm.expectCall(
            address(PORTAL), 0, abi.encodeCall(IEcoPortal.publishAndFund, (DESTINATION, route, reward, false))
        );
        _fundAndExec(token, AMOUNT, _ecoAction(reward, false));
        _assertFunded(token, reward, before, AMOUNT);
    }

    /// @dev The Portal sends its native balance to this contract, which still detects that it
    /// pulled the reward.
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
