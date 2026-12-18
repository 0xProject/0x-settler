// SPDX-License-Identifier: MIT
pragma solidity =0.8.34;

import {Test} from "@forge-std/Test.sol";
import {IERC20} from "@forge-std/interfaces/IERC20.sol";

import {ISettlerActions} from "src/ISettlerActions.sol";
import {ISettlerBase} from "src/interfaces/ISettlerBase.sol";
import {MainnetSettler} from "src/chains/Mainnet/TakerSubmitted.sol";
import {IJITSettler} from "src/core/JitSettler.sol";
import {Shortfall, ActionInvalid, ConfusedDeputy} from "src/core/SettlerErrors.sol";
import {MockERC20} from "@solmate/test/utils/mocks/MockERC20.sol";

contract MockJitSettler is IJITSettler {
    address public poster;
    uint256 public fillOut;
    uint256 public swapCalls;
    uint256 public reportCalls;
    uint256 public lastReportedOut;
    bool public shouldRevert;

    function peek(Request calldata) external view returns (address) {
        return poster;
    }

    function swap(Request calldata req, bool) external returns (uint256) {
        swapCalls++;
        if (shouldRevert) revert();
        MockERC20(req.tokenIn).transferFrom(msg.sender, address(this), req.amountIn);
        MockERC20(req.tokenOut).mint(req.recipient, fillOut);
        return fillOut;
    }

    function reportDefault(Request calldata, uint256 amountOut) external {
        reportCalls++;
        lastReportedOut = amountOut;
    }

    function set(address p, uint256 out, bool rev) external {
        poster = p;
        fillOut = out;
        shouldRevert = rev;
    }
}

contract MainnetSelectDispatchTest is Test {
    MainnetSettler private settler;

    function setUp() public {
        vm.mockCall(
            0xA0b86991c6218b36c1d19D4a2e9Eb0cE3606eB48, abi.encodeCall(IERC20.decimals, ()), abi.encode(uint8(6))
        );
        vm.mockCall(
            0xdAC17F958D2ee523a2206206994597C13D831ec7, abi.encodeCall(IERC20.decimals, ()), abi.encode(uint8(6))
        );
        vm.mockCall(
            0xdAC17F958D2ee523a2206206994597C13D831ec7, abi.encodeWithSelector(IERC20.balanceOf.selector), abi.encode(0)
        );
        settler = new MainnetSettler(bytes20(0));
    }

    function _select(uint256 target) private pure returns (bytes[] memory actions) {
        return _select(target, new bytes[](0));
    }

    function _select(uint256 target, bytes[] memory candidate) private pure returns (bytes[] memory actions) {
        bytes[][] memory candidates = new bytes[][](1);
        candidates[0] = candidate;
        uint256[] memory targets = new uint256[](1);
        targets[0] = target;

        actions = new bytes[](1);
        actions[0] =
            abi.encodeCall(ISettlerActions.SELECT, (1, 0xdAC17F958D2ee523a2206206994597C13D831ec7, targets, candidates));
    }

    function _execute(bytes[] memory actions) private {
        ISettlerBase.AllowedSlippage memory slippage = ISettlerBase.AllowedSlippage({
            recipient: payable(address(this)), buyToken: IERC20(address(0)), minAmountOut: 0
        });
        settler.execute(slippage, actions, bytes32(0));
    }

    function test_mainnetSelect_emptyCandidate_commits() public {
        bytes[] memory actions = _select(0);

        vm.recordLogs();
        _execute(actions);

        // Success plus silence: an unwired SELECT reverts ActionInvalid, and a commit logs nothing.
        assertEq(vm.getRecordedLogs().length, 0, "no logs");
    }

    function test_mainnetSelect_unmetTarget_revertsShortfall() public {
        bytes[] memory actions = _select(1);

        vm.expectRevert(abi.encodeWithSelector(Shortfall.selector, 0));
        _execute(actions);
    }

    function test_mainnetSelect_nativeCheck_isNotDispatched() public {
        bytes[] memory candidate = new bytes[](1);
        candidate[0] = abi.encodeCall(ISettlerActions.NATIVE_CHECK, (uint256(0), uint256(0)));
        bytes[] memory actions = _select(0, candidate);
        vm.expectRevert(
            abi.encodeWithSelector(
                ActionInvalid.selector, 0, ISettlerActions.NATIVE_CHECK.selector, abi.encode(uint256(0), uint256(0))
            )
        );
        _execute(actions);
    }

    function test_mainnetSelect_attest_isNotDispatched() public {
        bytes[] memory candidate = new bytes[](1);
        candidate[0] = abi.encodeCall(ISettlerActions.ATTEST, (block.timestamp, bytes32(0), bytes32(0)));
        bytes[] memory actions = _select(0, candidate);
        vm.expectPartialRevert(ActionInvalid.selector);
        _execute(actions);
    }

    function _runJitSelect(address livePoster, uint256 jitOut, bool shouldRevert)
        private
        returns (MockERC20 sell, MockERC20 buy, MockJitSettler jit)
    {
        sell = new MockERC20("S", "S", 18);
        buy = new MockERC20("B", "B", 18);
        jit = new MockJitSettler();
        jit.set(livePoster, jitOut, shouldRevert);
        sell.mint(address(settler), 1 ether + 1);
        buy.mint(address(settler), 1);

        address[] memory posters = new address[](1);
        posters[0] = address(0xB01D);

        bytes[][] memory candidates = new bytes[][](2);
        candidates[0] = new bytes[](1);
        candidates[0][0] = abi.encodeCall(
            ISettlerActions.JIT_SETTLER,
            (address(jit), address(sell), address(buy), 1 ether, 90 ether, posters)
        );
        candidates[1] = new bytes[](2);
        candidates[1][0] = abi.encodeCall(
            ISettlerActions.BASIC,
            (address(0), 0, address(buy), 0, abi.encodeCall(MockERC20.mint, (address(settler), 100 ether)))
        );
        candidates[1][1] = abi.encodeCall(
            ISettlerActions.JIT_REPORT_DEFAULT,
            (address(jit), address(sell), address(buy), 1 ether, 90 ether)
        );

        uint256[] memory targets = new uint256[](2);
        targets[0] = 90 ether;
        targets[1] = 90 ether;

        bytes[] memory actions = new bytes[](1);
        actions[0] = abi.encodeCall(ISettlerActions.SELECT, (0, address(buy), targets, candidates));
        _execute(actions);
    }

    function test_jitSettler_missFallsBackAndReportsDefault() public {
        (MockERC20 sell, MockERC20 buy, MockJitSettler jit) = _runJitSelect(address(0), 0, false);
        assertEq(jit.swapCalls(), 0);
        assertEq(jit.reportCalls(), 1);
        assertEq(jit.lastReportedOut(), 100 ether);
        assertEq(sell.allowance(address(settler), address(jit)), 0);
        assertEq(buy.balanceOf(address(settler)), 100 ether + 1);
    }

    function test_jitSettler_untrustedPosterFallsBackWithoutApproval() public {
        (MockERC20 sell, MockERC20 buy, MockJitSettler jit) = _runJitSelect(address(0xBAD), 120 ether, false);
        assertEq(jit.swapCalls(), 0);
        assertEq(jit.reportCalls(), 1);
        assertEq(sell.allowance(address(settler), address(jit)), 0);
        assertEq(buy.balanceOf(address(settler)), 100 ether + 1);
    }

    function test_jitSettler_trustedPosterFills() public {
        (MockERC20 sell, MockERC20 buy, MockJitSettler jit) = _runJitSelect(address(0xB01D), 105 ether, false);
        assertEq(jit.swapCalls(), 1);
        assertEq(jit.reportCalls(), 0);
        assertEq(sell.balanceOf(address(jit)), 1 ether);
        assertEq(buy.balanceOf(address(settler)), 105 ether + 1);
    }

    function test_jitSettler_revertingTrustedRouteFallsBack() public {
        (MockERC20 sell, MockERC20 buy, MockJitSettler jit) = _runJitSelect(address(0xB01D), 0, true);
        assertEq(jit.swapCalls(), 0);
        assertEq(jit.reportCalls(), 1);
        assertEq(sell.allowance(address(settler), address(jit)), 0);
        assertEq(buy.balanceOf(address(settler)), 100 ether + 1);
    }

    function test_jitSettler_rejectsRestrictedTarget() public {
        bytes[] memory actions = new bytes[](1);
        actions[0] = abi.encodeCall(
            ISettlerActions.JIT_SETTLER,
            (0x000000000022D473030F116dDEE9F6B43aC78BA3, address(1), address(2), 0, 0, new address[](0))
        );
        vm.expectRevert(ConfusedDeputy.selector);
        _execute(actions);

        actions[0] = abi.encodeCall(
            ISettlerActions.JIT_REPORT_DEFAULT,
            (0x000000000022D473030F116dDEE9F6B43aC78BA3, address(1), address(2), 0, 0)
        );
        vm.expectRevert(ConfusedDeputy.selector);
        _execute(actions);
    }
}
