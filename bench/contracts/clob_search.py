"""Public BookManager workloads for hc explore. Run from a clean output directory."""

import argparse
import json
import sys
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import clob_cases as book
from workloads import step, text

# Q96 factors in the pinned Tick implementation, in order of increasing bit.
# Integer truncation after every selected factor is part of the pricing rule.
FACTORS = (
    0xFFF97272373D413259A46990,
    0xFFF2E50F5F656932EF12357C,
    0xFFE5CACA7E10E4E61C3624EA,
    0xFFCB9843D60F6159C9DB5883,
    0xFF973B41FA98C081472E6896,
    0xFF2EA16466C96A3843EC78B3,
    0xFE5DEE046A99A2A811C461F1,
    0xFCBE86C7900A88AEDCFFC83B,
    0xF987A7253AC413176F2B074C,
    0xF3392B0822B70005940C7A39,
    0xE7159475A2C29B7443B29C7F,
    0xD097F3BDFD2022B8845AD8F7,
    0xA9F746462D870FDF8A65DC1F,
    0x70D869A156D2A1B890BB3DF6,
    0x31BE135F97D08FD981231505,
    0x9AA508B5B7A84E1C677DE54,
    0x5D6AF8DEDB81196699C329,
    0x2216E584F5FA1EA92604,
    0x48A170391F7DC42,
)
Q = 1 << 96


def price(tick):
    rate = Q
    for i, factor in enumerate(FACTORS):
        if abs(tick) & (1 << i):
            rate = rate * factor // Q
    return Q * Q // rate if tick > 0 else rate


def start():
    # Seed the same active lock as the original workload, then open one fee-free book.
    return book._manager(step, text)[:10]


def ticks(levels, size):
    """Keep all levels live at once. Exercise bitmap boundaries in both directions."""
    calls = start()
    key = book._FREE
    identity = hex(book._FREE_ID)
    for tick in levels:
        order = book._order(book._FREE_ID, tick, 0)
        calls.append(
            step(
                "make",
                key + [book._tick(tick), size, 0, 0],
                [order, *book._wide(100 * size)],
            )
        )
    ordered = sorted(levels, reverse=True)
    for i, tick in enumerate(ordered):
        encoded = book._tick(tick)
        calls.append(step("get_highest", [identity], [encoded]))
        if i + 1 < len(ordered):
            calls.append(
                step("max_less_than", [identity, encoded], [book._tick(ordered[i + 1])])
            )
        order = book._order(book._FREE_ID, tick, 0)
        quote = 100 * size
        rate = price(tick)
        paid = (quote * Q + rate - 1) // rate
        calls.append(
            step(
                "take",
                key + [encoded, size + 1, 0],
                book._wide(quote) + book._wide(paid),
            )
        )
        calls.append(step("claim", [order, 0], book._wide(quote * Q // rate)))
        calls.append(step("get_depth", [identity, encoded], [0]))
    calls.append(step("is_empty", [identity], [1]))
    return calls


def queue(count):
    """A separate Python FIFO model across packed-word and tree boundaries."""
    calls = start()
    key = book._FREE
    identity = hex(book._FREE_ID)
    quantities = [1 + (i * 37) % 29 for i in range(count)]
    orders = [book._order(book._FREE_ID, 0, i) for i in range(count)]
    for oid, qty in zip(orders, quantities, strict=True):
        calls.append(step("make", key + [0, qty, 0, 0], [oid, 100 * qty, 0]))
    depth = sum(quantities)
    taken = sum(quantities[: count // 2]) + 1
    calls.append(step("take", key + [0, taken, 0], [100 * taken, 0] * 2))
    depth -= taken
    remaining = taken
    for oid, qty in zip(orders, quantities, strict=True):
        filled = min(qty, remaining)
        remaining -= filled
        unfilled = qty - filled
        calls.append(step("get_order", [oid], [oid, 0, unfilled, filled, qty, 0]))
        if filled:
            calls.append(step("claim", [oid, 0], [100 * filled, 0]))
        if unfilled:
            calls.append(step("cancel", [oid, 0, 0], [100 * unfilled, 0]))
            depth -= unfilled
        calls.append(step("get_depth", [identity, 0], [depth]))
    calls.append(step("is_empty", [identity], [1]))
    calls.append(step("balance_of", [11], [0, 0]))
    return calls


def rollback():
    calls = start()
    oid = book._order(book._FREE_ID, 0, 0)
    identity = hex(book._FREE_ID)

    def reject(entry, args, reason):
        calls.append(
            step(
                entry,
                args,
                [hex(int.from_bytes(reason.encode(), "big"))],
                status="panic",
            )
        )

    reject("make", book._FREE + [0, 0, 0, 0], "Zero unit")
    reject("make", book._FREE + [524288, 1, 0, 0], "invalid_tick")
    calls.append(step("make", book._FREE + [0, 17, 0, 0], [oid, 1700, 0]))
    reject("cancel", [oid, 18, 0], "Cancel failed")
    calls.append(step("get_depth", [identity, 0], [17]))
    calls.append(step("get_order", [oid], [oid, 0, 17, 0, 17, 0]))
    calls.append(step("cancel", [oid, 0, 0], [1700, 0]))
    calls.append(step("is_empty", [identity], [1]))
    return calls


@dataclass
class Order:
    oid: str
    initial: int
    open_units: int
    filled: int = 0
    canceled: int = 0


def interleaved():
    """Independent stress workload. Reuse one tick across three empty/refill cycles."""
    calls = start()
    identity = hex(book._FREE_ID)
    tick = -37
    level = book._tick(tick)
    rate = price(tick)
    orders = []
    depth = 0

    def inspect(order):
        calls.append(
            step(
                "get_order",
                [order.oid],
                [
                    order.oid,
                    0,
                    order.open_units,
                    order.filled,
                    order.initial,
                    order.canceled,
                ],
            )
        )

    def fill(request):
        nonlocal depth
        traded = min(depth, request)
        quote = traded * 100
        paid = (quote * Q + rate - 1) // rate
        calls.append(
            step(
                "take",
                book._FREE + [level, request, 0],
                book._wide(quote) + book._wide(paid),
            )
        )
        depth -= traded
        for order in orders:
            units = min(order.open_units, traded)
            order.open_units -= units
            order.filled += units
            traded -= units
            if not traded:
                break
        calls.append(step("get_depth", [identity, level], [depth]))

    def claim(order):
        calls.append(
            step("claim", [order.oid, 0], book._wide(order.filled * 100 * Q // rate))
        )
        order.filled = 0

    def reduce_order(order):
        nonlocal depth
        canceled = (order.open_units + 1) // 2
        order.open_units -= canceled
        order.canceled += canceled
        depth -= canceled
        calls.append(
            step("cancel", [order.oid, order.open_units, 0], book._wide(100 * canceled))
        )
        inspect(order)

    for cycle in range(3):
        for batch in range(4):
            for _ in range(22):
                index = len(orders)
                size = 100 + ((index * 239 + 7) % 997)
                if index % 43 == 21:
                    size += 1 << 34
                oid = book._order(book._FREE_ID, tick, index)
                orders.append(Order(oid, size, size))
                depth += size
                calls.append(
                    step(
                        "make",
                        book._FREE + [level, size, 0, 0],
                        [oid, *book._wide(100 * size)],
                    )
                )
            # Cancel a later order while the head is still live.
            reduce_order(orders[-3])
            fill(1 + depth // 5)
            # Claim a partial fill, then adjust the remaining order.
            partial = next((o for o in orders if o.filled and o.open_units > 1), None)
            if partial:
                inspect(partial)
                claim(partial)
                reduce_order(partial)
            calls.append(step("get_depth", [identity, level], [depth]))
        fill(depth + 1)
        # The fill order is FIFO even when makers claim in reverse order.
        for order in reversed(orders[cycle * 88 :]):
            if order.filled:
                inspect(order)
                claim(order)
        calls.append(step("is_empty", [identity], [1]))
        calls.append(step("balance_of", [11], [0, 0]))
    return calls


def scenarios():
    return {
        "book": book._manager(step, text) + book._fee_book(step),
        "trade": ticks([257, -255, 19900, -80000, 65536, -1], 123),
        "levels": ticks(
            [
                524287,
                -524287,
                524286,
                -524286,
                0,
                127,
                128,
                129,
                -127,
                -128,
                -129,
                255,
                256,
                -256,
                -257,
                65535,
                -65536,
                87381,
                -174762,
                262143,
            ],
            15003,
        ),
        "fifo": queue(69),
        "rollback": rollback(),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument(
        "--stress",
        action="store_true",
        help="also emit the interleaved 264-order sequence",
    )
    args = parser.parse_args()
    args.out.mkdir()
    cases = scenarios()
    if args.stress:
        cases["mixed"] = interleaved()
    for name, calls in cases.items():
        (args.out / f"{name}.json").write_text(
            json.dumps({"calls": calls}, indent=2) + "\n"
        )
        print(name, len(calls))
