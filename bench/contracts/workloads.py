"""Local Starknet calldata. Each scenario starts with fresh state, then retains successful writes."""
from __future__ import annotations


def text(value):
    """Serialize a Cairo ByteArray."""
    raw = value.encode()
    n, tail = divmod(len(raw), 31)
    return [n, *["0x" + raw[i*31:(i+1)*31].hex() for i in range(n)],
            str(int.from_bytes(raw[n*31:], "big")), tail]


def step(name, data, expected, *, caller=11, **extra):
    return dict(name=name, calldata=data, expect=expected, caller=caller, address=12345, **extra)


def ekubo():
    # src/tests/core_test.cairo, token0 exact input with no tick crossing.
    # Start inside a local lock after the public initialization calls.
    key = [1, 2, "0x28f5c28f5c28f5c28f5c28f5c28f5c2", 9950, 0]
    seed = [[["lock_count"], 1], [0, 11],
            [["saved_balances", 11, 1, 0], 10000000], [["saved_balances", 11, 2, 0], 10000000]]
    return [
        step("constructor", [42], []), step("get_owner", [], [42]),
        step("initialize_pool", key + [0, 0], [0, 1]),
        step("get_pool_price", key, [0, 1, 0, 0]),
        step("get_pool_liquidity", key, [0]),
        step("get_pool_fees_per_liquidity", key, [0, 0]),
        step("update_position", key + [0, 9950, 1, 9950, 0, 1000000000, 0],
             [4962643, 0, 4962643, 0], seed=seed),
        step("swap", key + [1000, 0, 0, "18446748437148339061", 0, 0], [1000, 0, 989, 1]),
        step("get_pool_liquidity", key, [1000000000]),
        step("get_pool_price", key, ["340282030041728722151939677011487970083", 0, 2, 1]),
        step("get_pool_fees_per_liquidity", key, ["3402823669209384634633746074317", 0]),
        step("get_locker_delta", [0, 1], [4963643, 0]),
        step("get_locker_delta", [0, 2], [4961654, 0]),
        step("get_locker_state", [0], [11, 2]),
        step("load", [1, 0, 4963643], [5036357]),
        step("load", [2, 0, 4961654], [5038346]),
        step("get_locker_state", [0], [11, 0]),
    ]


def erc20():
    return [
        step("constructor", text("Token") + text("TKN") + [1000, 0, 11, 11], []),
        step("total_supply", [], [1000, 0]), step("balance_of", [11], [1000, 0]),
        step("owner", [], [11]), step("transfer", [22, 125, 0], [1]),
        step("approve", [33, 90, 0], [1]), step("transfer_from", [11, 22, 40, 0], [1], caller=33),
        step("allowance", [11, 33], [50, 0]), step("balance_of", [11], [835, 0]),
        step("balance_of", [22], [165, 0]), step("total_supply", [], [1000, 0]),
    ]


def renderer():
    metadata = ('{"name":"Token #1","description":"A unique NFT with ID 1",'
                '"attributes":[{"trait_type":"Token ID","value":"1"}]}')
    return [
        step("constructor", text("DM") + text("N") + text(""), []),
        step("mint", [11], []), step("owner_of", [1, 0], [11]),
        step("balance_of", [11], [1, 0]), step("token_uri", [1, 0], text(metadata)),
        step("approve", [22, 1, 0], []),
        step("transfer_from", [11, 33, 1, 0], [], caller=22),
        step("owner_of", [1, 0], [33]), step("balance_of", [11], [0, 0]),
    ]


def vesu(v2):
    calls = ([step("constructor", ["0x504f4f4c", 11, 12, 13], []),
              step("pool_name", [], ["0x504f4f4c"]), step("oracle", [], [13])]
             if v2 else [step("constructor", [101, 102, 11], []), step("singleton_v1", [], [101])])
    for high in (0, 400):
        for negative in (0, 1):
            args = [123, high, negative, "1250000000000000000", 0, "1000000000000000000", 0]
            calls += [step("calculate_debt", args, [153 + negative, high * 5 // 4]),
                      step("calculate_nominal_debt", args, [99 - negative, high * 4 // 5])]
    prefix = [] if v2 else [7]
    for flag in (1, 0):
        calls += [step("modify_delegation", prefix + [22, flag], []),
                  step("delegation", prefix + [11, 22], [flag])]
    return calls


# Module names select a unique release class through the pinned ecosystem index.
WORKLOADS = {
    "ekubo": ("ekubo_Core", ekubo()),
    "openzeppelin": ("openzeppelin_presets::erc20::ERC20Upgradeable", erc20()),
    "death-mountain-renderer": ("ls2_renderer::ERC721Upgradeable", renderer()),
    "vesu": ("vesu::singleton_v2::SingletonV2", vesu(False)),
    "vesu-v2": ("vesu::pool::Pool", vesu(True)),
}

# Independent active locks share the class but have distinct storage addresses.
from ekubo_cases import cases as _trade_cases  # noqa: E402
from more import workloads as _extra  # noqa: E402

TRADES = _trade_cases(step)
WORKLOADS["ekubo"][1].extend({**call, "case": name} for name, trace in TRADES.items() for call in trace)
WORKLOADS.update(_extra(step, text))
