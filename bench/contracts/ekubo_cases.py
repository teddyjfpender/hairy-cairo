"""Additional Ekubo Core traces for 195e0c0, based on src/tests/core_test.cairo.

Each trace uses a distinct virtual address in the same ekubo_Core class. They can
run separately or be concatenated after workloads.ekubo(). The VM models the
interior of a lock callback with prefunded saved balances. It executes the real
position, swap and load entries and checks that the debts close. It does not
invoke an external locker, transfer ERC20s or benchmark transaction settlement.
"""
from __future__ import annotations

_SPACING = 9_950
_FEE = "0x28f5c28f5c28f5c28f5c28f5c28f5c2"
_BALANCE = 10_000_000
_Q = 1 << 128
_MIN = 18446748437148339061
_MAX = 6277100250585753475930931601400621808602321654880405518632

# Q128.128 results of tick_to_sqrt_ratio in src/math/ticks.cairo. The two
# multi-crossing tests move the limit one unit inside the outer tick price.
_LIMITS = {
    -19_900: 0xFD7726876AC434EC4D6DCF2A13E80A51,
    19_900: _Q + 0x28F56782A617C7C0715F3590883DC0D,
    -49_750: 0xF9B5E6C3FB5996CD1FD8D99590B0FC72,
    49_750: _Q + 0x672A6EC856FCE6C85FBF4A4920EB890,
}


def _signed(value):
    return [abs(value), int(value < 0)]


def _ratio(value):
    return [str(value % _Q), str(value // _Q)]


def _seed():
    return [[["lock_count"], 1], [0, 11],
            [["saved_balances", 11, 1, 0], _BALANCE], [["saved_balances", 11, 2, 0], _BALANCE]]


def cases(step):
    """Map scenario names to calls accepted by the contract runner."""
    traces = {}

    def record(name, calls):
        # The original workload uses 12345. Distinct addresses keep even
        # constructors, initialized pools and transient locker state separate.
        address = 12346 + len(traces)
        traces["ekubo-" + name] = [dict(call, address=address) for call in calls]

    def trade(name, *, token, amount, liquidity, delta, price, tick, fee_growth,
              limit_tick=None, adjacent=False):
        key = [1, 2, _FEE, _SPACING, 0]
        # At price one the central position requires equal deposits. Deposits
        # round up per range. The two extra ranges are each entirely one token.
        deposit = {100_000: 497, 10_000_000: 49_627, 1_000_000_000: 4_962_643}[liquidity]
        calls = [
            step("constructor", [42], []),
            step("initialize_pool", key + [0, 0], [0, 1]),
            step("update_position", key + [0, _SPACING, 1, _SPACING, 0, liquidity, 0],
                 [deposit, 0, deposit, 0], seed=_seed()),
        ]
        if adjacent:
            # src/tests/core_test.cairo:2003,2084. Equal neighboring ranges
            # leave liquidity unchanged at the first crossing, zero at the next.
            calls += [
                step("update_position", key + [0, 2 * _SPACING, 1, _SPACING, 1, liquidity, 0],
                     [0, 0, 49_381, 0]),
                step("update_position", key + [0, _SPACING, 0, 2 * _SPACING, 0, liquidity, 0],
                     [49_381, 0, 0, 0]),
            ]
            deposit += 49_381

        increasing = delta[1] > 0
        fees = [0, str(fee_growth)] if increasing else [str(fee_growth), 0]
        limit = (_MAX if increasing else _MIN) if limit_tick is None else _LIMITS[limit_tick]
        if adjacent:
            limit += -1 if increasing else 1
        crossed = limit_tick is not None
        edge = (2 if adjacent else 1) * _SPACING * (1 if increasing else -1)
        calls += [
            step("get_pool_liquidity", key, [liquidity]),
            step("swap", key + _signed(amount) + [token] + _ratio(limit) + [0],
                 _signed(delta[0]) + _signed(delta[1])),
            step("get_pool_price", key, _ratio(price) + _signed(tick)),
            step("get_pool_liquidity", key, [0 if crossed else liquidity]),
            step("get_pool_fees_per_liquidity", key, fees),
            step("get_pool_tick_fees_outside", key + _signed(edge), fees if crossed else [0, 0]),
        ]
        # Both debts remain positive even in a partial fill. Check their
        # exact amounts before settling and the number of open deltas after.
        debts = [deposit + change for change in delta]
        for asset, owed in enumerate(debts, 1):
            calls.append(step("get_locker_delta", [0, asset], [owed, 0]))
        calls.append(step("get_locker_state", [0], [11, 2]))
        for asset, owed in enumerate(debts, 1):
            calls.append(step("load", [asset, 0, owed], [_BALANCE - owed]))
        calls.append(step("get_locker_state", [0], [11, 0]))
        record(name, calls)

    # No crossing. The original workload already covers exact token0 input.
    # Lines 1783, 1616, 1837 respectively. Negative amounts request exact output.
    trade("in1", token=1, amount=1000, liquidity=1_000_000_000, delta=(-989, 1000),
          price=_Q + 336879543251729078828740861357450, tick=1, fee_growth=3402823669209384634633746074317)
    trade("out0", token=0, amount=-1000, liquidity=1_000_000_000, delta=(-1000, 1012),
          price=_Q + 0x10C6F8BA2F9812745D280CCA2E8D, tick=2, fee_growth=0x2F3EA0BE6ACE18EBF8FBC39F15)
    trade("out1", token=1, amount=-1000, liquidity=1_000_000_000, delta=(1012, -1000),
          price=0xFFFFEF39085F4A1272C94B380CB6C7A7, tick=-3, fee_growth=0x2F3EA0BE6ACE18EBF8FBC39F15)

    # Single initialized range, partially filled swaps. Lines 1671, 1728, 1890, 1948.
    trade("cross-in0", token=0, amount=1000, liquidity=100_000, delta=(505, -496),
          price=_LIMITS[-19_900], tick=-19_900, limit_tick=-19_900, fee_growth=0x3EEA209AAA3AD18D25EDD052934AC)
    trade("cross-out0", token=0, amount=-1000, liquidity=100_000, delta=(-496, 505),
          price=_LIMITS[19_900], tick=19_900, limit_tick=19_900, fee_growth=0x3EEA209AAA3AD18D25EDD052934AC)
    trade("cross-in1", token=1, amount=1_000_000, liquidity=10_000_000, delta=(-49_626, 50_378),
          price=_LIMITS[49_750], tick=49_750, limit_tick=49_750, fee_growth=0x34D925A0A379166C530F718D0B15D)
    trade("cross-out1", token=1, amount=-10_000_000, liquidity=10_000_000, delta=(50_378, -49_626),
          price=_LIMITS[-49_750], tick=-49_750, limit_tick=-49_750, fee_growth=0x34D925A0A379166C530F718D0B15D)

    trade("multi-in0", token=0, amount=100_000_000, liquidity=10_000_000, delta=(101_008, -99_006),
          price=_LIMITS[-49_750] + 1, tick=-49_750, limit_tick=-49_750, adjacent=True,
          fee_growth=0x6A02D31917283AB1ACB5D610426D5)
    trade("multi-in1", token=1, amount=100_000_000, liquidity=10_000_000, delta=(-99_006, 101_008),
          price=_LIMITS[49_750] - 1, tick=49_749, limit_tick=49_750, adjacent=True,
          fee_growth=0x6A02D31917283AB1ACB5D610426D5)

    def reject(entry, calldata, reason, **context):
        return step(entry, calldata, ["0x" + reason.encode("ascii").hex()], status="panic", **context)

    # Short-string panics from Core, Owned, PoolKey and Bounds. Reads after
    # the failures also constrain the state retained by the testing VM.
    key = [1, 2, _FEE, _SPACING, 0]
    params = [1000, 0, 0] + _ratio(_MIN) + [0]
    record("reverts", [
        step("constructor", [42], []),
        reject("transfer_ownership", [22], "OWNER_ONLY"),
        step("get_owner", [], [42]),
        reject("initialize_pool", [2, 1, _FEE, _SPACING, 0, 0, 0], "TOKEN_ORDER"),
        reject("initialize_pool", [0, 2, _FEE, _SPACING, 0, 0, 0], "TOKEN_NON_ZERO"),
        reject("initialize_pool", [1, 2, _FEE, 0, 0, 0, 0], "TICK_SPACING"),
        reject("initialize_pool", [1, 2, _FEE, 354893, 0, 0, 0], "TICK_SPACING"),
        reject("initialize_pool", key + [88_722_884, 0], "TICK_MAGNITUDE"),
        step("initialize_pool", key + [0, 0], [0, 1]),
        reject("initialize_pool", key + [10, 1], "ALREADY_INITIALIZED"),
        step("maybe_initialize_pool", key + [0, 0], [1]),
        reject("swap", key + params, "NOT_LOCKED"),
        step("get_locker_state", [0], [11, 0], seed=_seed()),
        reject("swap", key + params, "NOT_LOCKER", caller=22),
        reject("swap", [1, 3, _FEE, _SPACING, 0] + params, "NOT_INITIALIZED"),
        reject("swap", key + [1000, 0, 0] + _ratio(_MAX) + [0], "LIMIT_DIRECTION"),
        reject("swap", key + [1000, 0, 0, 0, 0, 0], "LIMIT_MAG"),
        reject("update_position", key + [0, _SPACING + 1, 1, _SPACING, 0, 100, 0], "BOUNDS_TICK_SPACING"),
        reject("load", [1, 0, _BALANCE + 1], "INSUFFICIENT_SAVED_BALANCE"),
        step("get_saved_balance", [11, 1, 0], [_BALANCE]),
        step("get_locker_state", [0], [11, 0]),
        step("get_pool_price", key, [0, 1, 0, 0]),
        step("get_pool_liquidity", key, [0]),
        step("get_pool_fees_per_liquidity", key, [0, 0]),
    ])
    return traces
