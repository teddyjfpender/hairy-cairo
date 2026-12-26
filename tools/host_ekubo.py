"""Independent, bounded reference for the Core v1 challenge.

Only the one-pool, one-swap, prefunded traces described in host-assurance.md
are in scope. All quotes use exact rational arithmetic on virtual inventories.
No expected amount, tick, fee or event data comes from a compiler.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from functools import lru_cache
from math import ceil, floor, isqrt

Q = 1 << 128
RATE = Q // 100
SPACING = 9_950
KEY = [1, 2, RATE, SPACING, 0]
MIN_PRICE = 18446748437148339061
MAX_PRICE = 6277100250585753475930931601400621808602321654880405518632
FUND = 10_000_000
SEED = [[["lock_count"], 1], [0, 11], [["saved_balances", 11, 1, 0], FUND],
        [["saved_balances", 11, 2, 0], FUND]]

# Event key paths and entry statement indices bind the local ABI version.
EVENT = {
    "constructor": [
        51996360812347833230133819663858225085511167671444315167555682732328669086,
        553132481214675521502977957974509639062080100631756862105218886163371506175],
    "initialize_pool": [1068607764598030762586739514581597768075130771184421251059750911035010033137],
    "update_position": [1653201459205670538619725765890364513302126541856407219635220342091629827182],
    "swap": [606811659813332433876493709172014493172264375712319669538606486437773289584],
    "load": [1367148137888609918157396037848256159213251414454651591715754017362113606205],
    "collect_fees": [266077277420047151409374286242499197490860643297791994601228558865059614976],
}
ENTRY = {
    "constructor": 5116, "get_owner": 4881, "initialize_pool": 3703, "get_pool_price": 463,
    "get_pool_liquidity": 611, "get_pool_fees_per_liquidity": 696, "update_position": 3972,
    "swap": 4283, "get_locker_delta": 292, "get_locker_state": 198, "load": 3378,
    "get_pool_tick_fees_outside": 1224, "transfer_ownership": 4954,
    "maybe_initialize_pool": 3523, "get_saved_balance": 1708, "collect_fees": 4121,
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def number(n):
    if isinstance(n, str):
        n = int(n, 0)
    require(type(n) is int and 0 <= n < (1 << 251) + 17 * (1 << 192) + 1, "invalid felt")
    return n


def signed(n):
    return [abs(n), int(n < 0)]


def integer(magnitude, sign):
    require(magnitude < Q and sign in (0, 1), "bad signed magnitude")
    return -magnitude if sign else magnitude


def limbs(n):
    return [n % Q, n // Q]


@lru_cache(None)
def factor(bit):
    """Nearest integer to Q times the inverse tick root for a power-of-two jump."""
    n = 1 << bit
    squared = Fraction(1_000_000, 1_000_001) ** n
    return (isqrt(floor(4 * Q * Q * squared)) + 1) // 2


@lru_cache(None)
def price_at(tick):
    require(abs(tick) <= 50_000, "tick outside challenge")
    p = Q
    for bit in range(abs(tick).bit_length()):
        if abs(tick) & (1 << bit):
            p = p * factor(bit) // Q
    return (Q * Q - 1) // p if tick > 0 else p


def tick_at(price):
    """Greatest representable tick at or below the price in this bounded domain."""
    lo, hi = -50_000, 50_000
    require(price_at(lo) <= price < price_at(hi), "price outside challenge")
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if price_at(mid) <= price:
            lo = mid
        else:
            hi = mid
    return lo


def inventory(s, liquidity):
    return (Fraction(liquidity * Q, s), Fraction(liquidity * s, Q))


def position(s, lo, hi, quantity):
    """Additions round both charges up. Removals round both payouts down."""
    split = max(lo, min(hi, s))
    x, y = inventory(split, quantity)
    return ceil(x - inventory(hi, quantity)[0]), ceil(y - inventory(lo, quantity)[1])


def trade(s, liquidity, edge, up, exact_out, amount):
    """Solve one reserve equation, clamp the price, then value the other reserve."""
    specified = int(up != exact_out)
    funds = Fraction(Q - RATE, Q)
    old = inventory(s, liquidity)
    net = -amount if exact_out else floor(amount * funds)
    requested = old[specified] + net
    if requested <= 0:
        price = edge
    else:
        price = (floor(requested * Q / liquidity) if specified == 1
                 else ceil(liquidity * Q / requested))
    limited = requested <= 0 or (price > edge if up else price <= edge)
    if limited:
        price = edge
    require(price != s, "zero-movement trades outside challenge")
    after = inventory(price, liquidity)
    input_token, output_token = int(up), int(not up)
    spent = ceil(after[input_token] - old[input_token]) if limited or exact_out else net
    paid = ceil(spent / funds) if limited or exact_out else amount
    received = (floor(old[output_token] - after[output_token])
                if limited or not exact_out else amount)
    require(paid >= spent > 0 and received > 0, "inconsistent inventory movement")
    return price, paid, received, paid - spent


class Panic(Exception):
    """A specified contract-level rejection."""


def check(condition, reason):
    if not condition:
        raise Panic(reason)


@dataclass
class Pool:
    price: int = 0
    owner: int | None = None
    locked: bool = False
    positions: dict = field(default_factory=dict)
    debts: list = field(default_factory=lambda: [0, 0])
    saved: list = field(default_factory=lambda: [FUND, FUND])
    principal: list = field(default_factory=lambda: [0, 0])
    fees: list = field(default_factory=lambda: [0, 0])
    growth: list = field(default_factory=lambda: [0, 0])
    outside: dict = field(default_factory=dict)
    collected: bool = False
    traded: bool = False

    def active(self):
        return sum(n for (lo, hi), n in self.positions.items()
                   if price_at(lo) <= self.price < price_at(hi))

    def post(self, token, delta, fee=0):
        self.debts[token] += delta
        self.principal[token] += delta - fee
        self.fees[token] += fee

    def book(self):
        for i in range(2):
            require(self.principal[i] + self.saved[i] + self.fees[i] == FUND + self.debts[i],
                    f"conservation of token {i}")
            require(min(self.saved[i], self.principal[i], self.fees[i], self.debts[i]) >= 0,
                    "negative balance")
        return dict(price=self.price, active=self.active(), growth=sum(self.growth), fees=sum(self.fees),
                    x=self.principal[0], y=self.principal[1], debtX=self.debts[0], debtY=self.debts[1],
                    savedX=self.saved[0], savedY=self.saved[1])

    def swap(self, data):
        quantity, out, token1, low, high, skip = data[5:]
        require(quantity > 0 and out in (0, 1) and token1 in (0, 1) and skip == 0, "swap format")
        up = bool(token1 ^ out)
        limit = low + Q * high
        check((limit > self.price) == up, "LIMIT_DIRECTION")
        check(MIN_PRICE <= limit <= MAX_PRICE, "LIMIT_MAG")
        require(not self.traded and self.price == Q and self.active(), "expected one trade at par")
        self.traded = True
        left, paid, got, fee = quantity, 0, 0, 0
        edges = {t for pair in self.positions for t in pair if (t > 0) == up}
        for tick in sorted(edges, key=abs):
            if left == 0:
                break
            edge = price_at(tick)
            require((edge < limit if up else edge > limit), "limit inside a band")
            liq = sum(n for (lo, hi), n in self.positions.items() if (hi if up else lo) == tick)
            require(liq > 0, "inactive price band")
            self.price, cost, received, charge = trade(self.price, liq, edge, up, bool(out), left)
            paid += cost
            got += received
            fee += charge
            self.growth[int(up)] += charge * Q // liq
            left -= received if out else cost
            require(left >= 0, "overfill")
            if self.price == edge:
                self.outside[tick] = self.growth.copy()
            else:
                require(left == 0, "unexplained partial fill")
        if left:
            self.price = limit
            require(self.active() == 0, "unexplained unfilled quantity")
        self.post(int(up), paid, fee)
        self.post(int(not up), -got)
        return signed(-got) + signed(paid) if up else signed(paid) + signed(-got)

    def position(self, name, data):
        salt, low, ls, high, hs = data[5:10]
        lo, hi = integer(low, ls), integer(high, hs)
        check(lo % SPACING == 0 and hi % SPACING == 0, "BOUNDS_TICK_SPACING")
        require(salt == 0 and (lo, hi) in [(-9950, 9950), (-19900, -9950), (9950, 19900)],
                "position outside challenge")
        size = self.positions.get((lo, hi), 0)
        if name == "collect_fees":
            require(self.traded and not self.collected and len(self.positions) == 1, "collection")
            amounts = [size * g // Q for g in self.growth]
            for i, rebate in enumerate(amounts):
                self.post(i, -rebate, -rebate)
            self.collected = True
            # Core explicitly encodes a withdrawal even for the zero leg.
            return [amounts[0], 1, amounts[1], 1]
        change = integer(*data[10:])
        require(size + change >= 0 and (size == 0 or change < 0), "position change")
        if size + change == 0 and not self.collected:
            check(not any(size * g // Q for g in self.growth), "MUST_COLLECT_FEES")
        self.positions[lo, hi] = size + change
        dx, dy = position(self.price, price_at(lo), price_at(hi), change)
        self.post(0, dx)
        self.post(1, dy)
        return signed(dx) + signed(dy)

    def apply(self, name, data, caller):
        if name == "constructor":
            require(self.owner is None and data == [42], "constructor")
            self.owner = data[0]
            return []
        if name == "transfer_ownership":
            require(len(data) == 1 and data[0] < 2**251, "expected one new owner address")
            require(type(caller) is int and 0 <= caller < 2**251, "invalid caller address")
            check(caller == self.owner, "OWNER_ONLY")
            self.owner = data[0]
            return []
        if name == "get_owner":
            require(self.owner is not None and not data, "unexpected owner query")
            return [self.owner]
        if name == "initialize_pool":
            x, y, _, spacing, _, tick, _ = data
            check(x > 0 and y > 0, "TOKEN_NON_ZERO")
            check(x < y, "TOKEN_ORDER")
            check(0 < spacing <= 354892, "TICK_SPACING")
            check(tick <= 88722883, "TICK_MAGNITUDE")
            check(self.price == 0, "ALREADY_INITIALIZED")
            require(data == KEY + [0, 0], "pool outside challenge")
            self.price = Q
            return limbs(Q)
        if name in ("update_position", "collect_fees", "load", "swap"):
            check(self.locked, "NOT_LOCKED")
            check(caller == 11, "NOT_LOCKER")
        if name == "get_locker_state":
            require(self.locked and data == [0], "unexpected locker")
            return [11, sum(d != 0 for d in self.debts)]
        if name == "get_locker_delta":
            require(self.locked and data in ([0, 1], [0, 2]), "unexpected delta")
            return signed(self.debts[data[1] - 1])
        if name == "get_saved_balance":
            require(data in ([11, 1, 0], [11, 2, 0]), "unexpected account")
            return [self.saved[data[1] - 1]]
        if name == "load":
            token, salt, amount = data
            require(token in (1, 2) and salt == 0, "payment key")
            i = token - 1
            check(amount <= self.saved[i], "INSUFFICIENT_SAVED_BALANCE")
            require(amount == self.debts[i], "payment differs from exact liability")
            self.saved[i] -= amount
            self.debts[i] -= amount
            return [self.saved[i]]
        check(data[:5] == KEY and self.price > 0, "NOT_INITIALIZED")
        if name == "maybe_initialize_pool":
            return [1]
        if name in ("update_position", "collect_fees"):
            return self.position(name, data)
        if name == "swap":
            return self.swap(data)
        if name == "get_pool_price":
            return limbs(self.price) + signed(tick_at(self.price))
        if name == "get_pool_liquidity":
            return [self.active()]
        if name == "get_pool_fees_per_liquidity":
            return self.growth.copy()
        if name == "get_pool_tick_fees_outside":
            return self.outside.get(integer(*data[5:]), [0, 0])
        raise ValueError(f"unsupported entry {name}")

    def event(self, name, data, caller, values):
        if name == "transfer_ownership":
            # A successful call proved the caller was the previous owner.
            return [[EVENT["constructor"], [caller, self.owner]]]
        if name not in EVENT:
            return []
        if name == "constructor":
            payload = [0] + data
        elif name == "initialize_pool":
            payload = data + values
        elif name == "load":
            payload = [caller] + data
        elif name == "collect_fees":
            payload = data[:6] + [caller] + data[6:] + values
        else:
            payload = [caller] + data + values
            if name == "swap":
                payload += limbs(self.price) + signed(tick_at(self.price)) + [self.active()]
        return [[EVENT[name], payload]]


def expand(episodes):
    """Translate Quint actions to ordinary local VM inputs and observation queries."""
    calls = []
    for offset, episode in enumerate(episodes):
        o = episode["order"]
        up, out, multi = o["up"], o["exactOut"], o["multi"]
        limit = price_at(49_750 if up else -49_750) + (-1 if up else 1)
        edge = (2 if multi else 1) * (SPACING if up else -SPACING)
        bounds = [SPACING, 1, SPACING, 0]
        steps = episode["steps"]
        require(steps[0]["phase"] == "constructor" and steps[-1]["phase"] == "settled",
                "incomplete Quint episode")
        for step in steps:
            phase, amount = step["phase"], step["amount"]

            def call(name, data, **kwargs):
                calls.append(dict(address=20_000 + offset, caller=11, name=name, calldata=data,
                                  quint=step["book"], **kwargs))

            if phase == "constructor":
                call("constructor", [42])
            elif phase == "initialize":
                call("initialize_pool", KEY + [0, 0])
            elif phase in ("deposit", "left", "right", "owedFees", "withdraw"):
                interval = {"left": [19900, 1, 9950, 1], "right": [9950, 0, 19900, 0]}.get(phase, bounds)
                withdrawal = int(phase in ("owedFees", "withdraw"))
                call("update_position", KEY + [0] + interval + [amount, withdrawal],
                     **({"seed": SEED} if phase == "deposit" else {}))
                call("get_pool_liquidity", KEY)
            elif phase in ("swap", "exhaust"):
                swap = KEY + [o["quantity"], int(out), int(up != out)] + limbs(limit) + [0]
                if phase == "exhaust":
                    require(amount == (3_550_000 if multi else 750_000), "unexpected exhaustion budget")
                    call("swap", swap, gas=amount)
                    call("get_pool_tick_fees_outside", KEY + signed(edge // 2 if multi else edge))
                    call("get_pool_price", KEY)
                    continue
                require(amount == o["quantity"], "changed Quint request")
                call("swap", swap)
                call("get_pool_price", KEY)
                call("get_pool_liquidity", KEY)
                call("get_pool_fees_per_liquidity", KEY)
                call("get_pool_tick_fees_outside", KEY + signed(edge))
            elif phase == "collect":
                call("collect_fees", KEY + [0] + bounds, rebate=amount)
            elif phase == "failedPayment":
                call("load", [1, 0, amount])
                call("get_saved_balance", [11, 1, 0])
                call("get_locker_delta", [0, 1])
                call("get_locker_delta", [0, 2])
                call("get_locker_state", [0])
            elif phase in ("payX", "payY"):
                call("load", [1 if phase == "payX" else 2, 0, amount])
                call("get_locker_state", [0])
            elif phase == "settled":
                call("get_locker_state", [0])
            else:
                raise ValueError(f"unknown Quint phase {phase}")
    return calls


def reference(calls):
    """Evaluate actions in order, checking the two independent sources of expectations."""
    results = []
    seen = set()
    previous = None
    for i, call in enumerate(calls):
        address, caller = call["address"], call["caller"]
        name = call["name"]
        label = f"address {address} call {i} {name}"
        data = list(map(number, call["calldata"]))
        if previous != address:
            if previous is not None:
                require(pool.debts == [0, 0], f"{previous} has an unsettled lock")
            require(name == "constructor" and address not in seen, f"{label} address reuse")
            seen.add(address)
            pool = Pool()
            previous = address
        if "seed" in call:
            require(not pool.locked and call["seed"] == SEED, f"{label} unexpected seed")
            pool.locked = True
        prior = pool.owner, pool.book()
        try:
            if "gas" in call:
                # A fixture-level expectation at these two budgets. The host
                # checks the observed gas, reads and rollback of attempted writes.
                require(name == "swap" and call["gas"] in (750_000, 3_550_000), "unmodeled gas case")
                raise Panic("Out of gas")
            values = pool.apply(name, data, caller)
            events = pool.event(name, data, caller, values)
            status = "success"
        except Panic as e:
            require((pool.owner, pool.book()) == prior, f"{label} failed to roll back")
            values = [int.from_bytes(str(e).encode("ascii"), "big")]
            events = []
            status = "panic"
        if "quint" in call:
            require(pool.book() == call["quint"], f"{label} Quint balance, liquidity or price")
            if "rebate" in call:
                require(sum(values[::2]) == call["rebate"], f"{label} Quint fee rebate")
        else:
            require(values == list(map(number, call["expect"])) and status == call.get("status", "success"),
                    f"{label} incorrect benchmark expectation")
        results.append(dict(name=name, entry=ENTRY[name], data=data, address=address, caller=caller,
                            seeded="seed" in call, status=status, values=values, events=events,
                            book=pool.book()))
    require(previous is not None and pool.debts == [0, 0], "final lock unsettled")
    return results
