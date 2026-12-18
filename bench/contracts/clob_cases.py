"""Prediction market CLOB fixtures for d384afa49c7192906193b10b2f186441116b18b6.

Use the real BookManager entry points inside a simulated lock. Only the lock
stack is seeded. All books, orders, fills, fees, NFTs and deltas arise from the
calls below. No external locker, hook, token transfer or settlement is run.
"""
from __future__ import annotations


_PRIME = 2**251 + 17 * 2**192 + 1

# src/libraries/book_key.cairo hashes the eight flattened fields with the
# Cairo Poseidon sponge, then keeps the low 187 bits. The IDs below were
# calculated from the inputs independently of the VM under measurement.
_FREE = [101, 202, 0, 100, 0, 0, 0, 0]
_FREE_ID = 0x532454AFE2AE0F7EB6C05C539277D42A307D9CD1A1D3307
_FEES = [303, 404, 0, 1000, 1, 10_000, 1, 20_000]
_FEES_ID = 0x58B4D5517B1AE9F49A46950A85213C17CDDE46385A53AFD


def _tick(tick):
    """Cairo i32 wire format. Negative values are field representatives."""
    return hex(tick % _PRIME)


def _order(book, tick, index):
    """src/libraries/order_id.cairo packs a u187, signed i24 and u40."""
    return hex((book << 64) | ((tick & 0xFFFFFF) << 40) | index)


def _wide(number):
    return [hex(number % (1 << 128)), hex(number >> 128)]


def _manager(step, text):
    # src/libraries/{lockers,storage_map}.cairo. A lock record holds the
    # locker and original caller, starting at Poseidon([base, 0]).
    seed = [
        [["lockers"], 1],
        [{"poseidon": ["lockers", 0], "offset": 0}, 11],
        [{"poseidon": ["lockers", 0], "offset": 1}, 11],
    ]
    book = hex(_FREE_ID)
    first = _order(_FREE_ID, 0, 0)
    second = _order(_FREE_ID, 0, 1)
    upper = _order(_FREE_ID, 1, 0)
    return [
        step("constructor", [11, 33] + text("order/") + text("clob"), []),
        step("owner", [], [11]),
        step("default_provider", [], [33]),
        step("get_lock_data", [], [0, 0]),
        step("get_lock", [0], [11, 11], seed=seed),
        step("get_lock_data", [], [1, 0]),
        step("encode_book_key", _FREE, [book]),
        step("is_opened", [book], [0]),
        step("open", _FREE + [0], [book]),
        step("is_opened", [book], [1]),
        step("get_book_key", [book], _FREE),
        step("is_empty", [book], [1]),
        # Two same-price orders share a FIFO queue. A higher tick is
        # indexed separately and has its own order index starting at zero.
        step("make", _FREE + [0, 13, 0, 0], [first, 1300, 0]),
        step("make", _FREE + [0, 7, 0, 0], [second, 700, 0]),
        step("make", _FREE + [1, 4, 0, 0], [upper, 400, 0]),
        step("is_empty", [book], [0]),
        step("get_highest", [book], [1]),
        step("max_less_than", [book, 1], [0]),
        step("get_depth", [book, 0], [20]),
        step("get_depth", [book, 1], [4]),
        step("balance_of", [11], [3, 0]),
        step("owner_of", _wide(int(first, 16)), [11]),
        step("get_currency_delta", [11, 202], [2400, 0, 1]),
        step("cancel", [upper, 0, 0], [400, 0]),
        step("get_highest", [book], [0]),
        step("get_depth", [book, 1], [0]),
        # src/libraries/book.cairo allocates all 13 units of the first order
        # and three of the second. Cancel targets remaining open quantity,
        # so retaining one unfilled unit refunds three and preserves the fill.
        step("take", _FREE + [0, 16, 0], [1600, 0, 1600, 0]),
        step("get_lock_data", [], [1, 2]),
        step("get_depth", [book, 0], [4]),
        step("get_order", [first], [first, 0, 0, 13, 13, 0]),
        step("get_order", [second], [second, 0, 4, 3, 7, 0]),
        step("cancel", [second, 1, 0], [300, 0]),
        step("get_order", [second], [second, 0, 1, 3, 7, 3]),
        step("get_depth", [book, 0], [1]),
        step("claim", [first, 0], [1300, 0]),
        step("claim", [second, 0], [300, 0]),
        step("all_orders_of_owner", [11], [1, second, 0, 1, 0, 7, 3]),
        step("get_currency_delta", [11, 101], [0, 0, 0]),
        step("get_currency_delta", [11, 202], [100, 0, 1]),
        step("get_lock_data", [], [1, 1]),
        step("cancel", [second, 0, 0], [100, 0]),
        step("get_depth", [book, 0], [0]),
        step("is_empty", [book], [1]),
        step("balance_of", [11], [0, 0]),
        step("get_currency_delta", [11, 202], [0, 0, 0]),
        step("get_lock_data", [], [1, 0]),
    ]


def _fee_book(step):
    # Same locker, independent currencies. Each 100,000 quote order posts
    # 101,000 after a 1% maker fee. Each taker receives 98,000 after 2%.
    # Claims credit 3,000 to the explicit and default providers respectively.
    book = hex(_FEES_ID)
    bid = _order(_FEES_ID, 1, 0)
    lower = _order(_FEES_ID, -1, 0)
    negative = _tick(-1)
    return [
        step("whitelist", [44], []),
        step("is_whitelisted", [44], [1]),
        step("open", _FEES + [0], [book]),
        step("get_book_key", [book], _FEES),
        step("make", _FEES + [1, 100, 44, 0], [bid, 101000, 0]),
        step("make", _FEES + [negative, 100, 0, 0], [lower, 101000, 0]),
        step("get_highest", [book], [1]),
        step("max_less_than", [book, 1], [negative]),
        # Book.take caps at available depth. Tick.quote_to_base computes
        # ceil(quote * 2^96 / price) on take and floor on claim.
        step("take", _FEES + [1, 101, 0], [98000, 0, 99991, 0]),
        step("get_order", [bid], [bid, 44, 0, 100, 100, 0]),
        step("get_highest", [book], [negative]),
        step("claim", [bid, 0], [99990, 0]),
        step("token_owed", [44, 404], [3000, 0]),
        step("take", _FEES + [negative, 100, 0], [98000, 0, 100011, 0]),
        step("claim", [lower, 0], [100010, 0]),
        step("token_owed", [33, 404], [3000, 0]),
        step("is_empty", [book], [1]),
        step("all_tokens_of_owner", [11], [0]),
        # Fees and two one-unit rounding differences remain outstanding
        # inside the callback. No external token settlement is simulated.
        step("get_currency_delta", [11, 303], [2, 0, 1]),
        step("get_currency_delta", [11, 404], [6000, 0, 1]),
        step("get_lock_data", [], [1, 2]),
    ]


def _controller(step):
    # Q96 results from src/libraries/tick.cairo, with integer truncation
    # after each selected bit and a final reciprocal for positive ticks.
    # Follow src/tests/tick.cairo around each exact transition, including
    # the end of the range where the price occupies two u128 limbs.
    prices = [
        (-524286, 0x149C43),
        (-19900, 0x22FF5CDD8006EED321E3F11E),
        (-1, 0xFFF97272373D413259A46990),
        (0, 1 << 96),
        (1, 0x100068DB8BAC710CB295E9E1B),
        (19900, 0x750971F71FA12FCFD8CFFB8F3),
        (524287, 0xC6C1313451AAB317FB9B67E11777E9A5A6CCDB2EBAE),
    ]
    calls = [step("constructor", [56789], [])]
    for tick, price in prices:
        calls.extend([
            step("to_price", [_tick(tick)], _wide(price)),
            step("from_price", _wide(price - 1), [_tick(tick - 1)]),
            step("from_price", _wide(price), [_tick(tick)]),
            step("from_price", _wide(price + 1), [_tick(tick)]),
        ])
    return calls


def workloads(step, text):
    """Use fresh state per class and retain state throughout each call list."""
    return {
        "prediction-market-clob": (
            "clober_cairo::book_manager::BookManager",
            _manager(step, text) + _fee_book(step),
        ),
        "prediction-market-controller": (
            "clober_cairo::controller::Controller", _controller(step),
        ),
    }
