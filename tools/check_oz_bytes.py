"""Check concrete ERC20Upgradeable metadata calls against their machine memory.

The original and optimized classes are supplied by check_openzeppelin.py. Each code image is checked once.
For each successful or panicking frame, Lean checks the public words and CPU reads on the
sparse image and recovers the Sierra execution under a checked chain of System replies.
The exact host exchanges, returned data and step count must agree on every memory extension.
It compares the derived result and journal with the typed model, replays the host in order, and
checks the committed storage and events. For the same files and image, the general source
comparison must also accept all 16 ordinary selectors. The three metadata paths have separate
execution-specific checks.
"""
from __future__ import annotations

import copy
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from _common import sha256_file  # noqa: E402
import check_contract_class as host  # noqa: E402
from check_contract_source import OPENZEPPELIN, RECORD, ZEPPELIN_CLASS, zeppelin  # noqa: E402
from check_openzeppelin import pedersen, same, with_names  # noqa: E402
from starknet_host_script import Runner, require, strings, text  # noqa: E402

PRIME = 2**251 + 17 * 2**192 + 1
BOUND = 2**251 - 256
TAG = int(text("ByteArray"))
MAX = 2**128 - 1
ADDRESS = "77"
CALLER = "12"
GAS = 10**8
FIELDS = ("ERC20_name", "ERC20_symbol", "Ownable_pending_owner", "Ownable_owner",
          "ERC20_total_supply", "ERC20_balances")
ENTRIES = ("constructor", "name", "symbol")
ROUND = [int.from_bytes(sha256(f"Hades{i}".encode()).digest(), "big") % PRIME for i in range(3 * 91)]
PRICES = strings([4050, 583, 4085, 491, 230, 604, 3334])


@lru_cache(maxsize=None)
def hades(a: int, b: int, c: int) -> tuple[int, int, int]:
    """Independent test calculation of the three Starknet Poseidon builtin outputs."""
    for i in range(91):
        a, b, c = ((x + k) % PRIME for x, k in zip((a, b, c), ROUND[3 * i:3 * i + 3], strict=True))
        if i < 4 or i >= 87:
            a, b = pow(a, 3, PRIME), pow(b, 3, PRIME)
        c = pow(c, 3, PRIME)
        a, b, c = (3 * a + b + c) % PRIME, (a - b + c) % PRIME, (a + b - 2 * c) % PRIME
    return a, b, c


def pin() -> None:
    """The source snapshot and artifact must be the same as in the source comparison."""
    expected = json.loads(RECORD.read_text())["public"][OPENZEPPELIN]["source_sha256"]
    require({m: sha256_file(path) for m, path in zeppelin().files()} == expected, "OBL-BYTE: source snapshot differs")
    require(sha256_file(ROOT / "conformance/openzeppelin-erc20/class.json") == ZEPPELIN_CLASS,
            "OBL-BYTE: original class differs")


def wire(count: int, width: int, salt: int) -> list[int]:
    """Different adjacent full words make swaps and duplicate words observable."""
    return [count, *((2**248 - 1 - i - salt) for i in range(count)), 256**width - 1, width]


def plans(fields: dict, cells: dict) -> list[tuple]:
    """A prestate and ordered calls. Supply, recipient and owner follow the two variable prefixes."""
    name, symbol, owner, supply = (fields[k] for k in ("ERC20_name", "ERC20_symbol", "Ownable_owner",
                                                       "ERC20_total_supply"))
    balance = cells[12] % BOUND
    getters = [("name", []), ("symbol", [])]
    base = [0, 84, 1, 0, 90, 1, 1000, 0, 12, 99]
    cases = []

    def deploy(label, calldata, seed=(), reads=True):
        cases.append((label, list(seed), [("constructor", calldata)] + (getters if reads else [])))

    deploy("short", base)
    for n, width in ((0, 0), (0, 30), (1, 0), (1, 1), (255, 30), (256, 0), (256, 1), (257, 30), (512, 30)):
        # The symbol also crosses a page, independently of the name.
        second = wire(256, 2, 7) if (n, width) == (1, 1) else wire(1, 0, 7)
        deploy(f"page-{n}-{width}", wire(n, width, 0) + second + [MAX, MAX, 2**251 - 1, 2**251 - 1])
    deploy("pending-zero", [0, 0, 30, 0, 0, 1, 0, 0, 12, 99])
    for k in range(len(base)):
        deploy(f"truncated-{k}", base[:k], reads=False)
    for index, invalid in enumerate((PRIME - 1, 256, 31, PRIME - 1, 256, 31, 2**128, 2**128, 2**251, 2**251)):
        deploy(f"invalid-{index}", base[:index] + [invalid] + base[index + 1:], reads=False)
    deploy("bad-full", [1, 2**248] + base[1:], reads=False)
    deploy("bad-empty", [0, 1, 0] + base[3:], reads=False)
    deploy("extra", base + [0], reads=False)
    deploy("owner-zero", base[:-1] + [0])
    deploy("recipient-zero", base[:-2] + [0, 99])
    deploy("carry", base, [(supply, MAX), (balance, MAX), (owner, 123)])
    deploy("supply-overflow", base, [(supply, MAX), (supply + 1, MAX)])
    deploy("balance-overflow", base, [(balance, MAX), (balance + 1, MAX)])
    deploy("non-address", base, [(owner, 2**251)])
    deploy("non-limb", base, [(balance + 1, 2**128)])
    cases.append(("extra-getters", [], [("name", [0]), ("symbol", [1])]))
    for key, target in ((name, "name"), (symbol, "symbol")):
        first = hades(key, 0, TAG)[0] % BOUND
        for label, length, value in (("length", 2**32, 0), ("full", 31, 2**248), ("pending", 1, 256)):
            cases.append((f"{target}-{label}", [(key, length), (first, value)], [(target, [])]))
        cases.append((f"{target}-stale", [(key, 31), (first, 15), (first + 1, 70)], [(target, [])]))
    return cases


def watched(fields: dict, balances: dict, seed: list, rows: list) -> list[str]:
    """All fixed fields, both limbs, seeded keys and every requested byte-array data cell."""
    supply = fields["ERC20_total_supply"]
    keys = {*fields.values(), supply + 1, *(k for k, _ in seed)}
    for value in balances.values():
        keys.update((value % BOUND, value % BOUND + 1))
    for op, data in rows:
        if op != "constructor":
            continue
        for title in ("ERC20_name", "ERC20_symbol"):
            if not data or data[0] > len(data) - 3:
                break
            n = data[0]
            for i in range(n + 1):
                page = hades(fields[title], i // 256, TAG)[0] % BOUND
                keys.add(page + i % 256)
            data = data[n + 3:]
    return strings(sorted(keys))


def scene(fields: dict, balances: dict, selectors: dict, seed: list, rows: list) -> dict:
    steps = [dict(address=ADDRESS, caller=CALLER, calls=[["StorageWrite", str(GAS), [["0"], [str(k)], [str(x)]]]])
             for k, x in seed]
    steps.extend(dict(address=ADDRESS, caller=CALLER, entry="constructor" if n == "constructor" else selectors[n],
                      calldata=strings(data), gas=GAS, memory=True) for n, data in rows)
    return dict(tx={}, blocks=[], steps=steps,
                watch=dict(addresses=[ADDRESS], keys=watched(fields, balances, seed, rows)))


def table(fields: dict, balances: dict) -> dict:
    """Include the constant-folded first pages as well as live builtin instances."""
    rows = [[fields[title], page, TAG, *hades(fields[title], page, TAG)]
            for title in ("ERC20_name", "ERC20_symbol") for page in range(3)]
    return dict(poseidon=strings(rows),
                pedersen=strings([[fields["ERC20_balances"], recipient, value] for recipient, value in balances.items()]))


def price_address(memory: list) -> int:
    """These two classes use the Starknet price table immediately after their last builtin segment."""
    [at] = [i for i, x in enumerate(memory) if x == PRICES[0] and memory[i:i + len(PRICES)] == PRICES]
    return at


def complete(memory: list, hashes: dict) -> list:
    """Propose a proof memory. The test VM omits the last two unused Poseidon outputs.

    In this layout the price table starts in those two slots. Move the seven price words
    and their pointers to fresh space, completing only a recognized partial record.
    The relocation is a guess. Lean rechecks all public words, executed instructions,
    builtin segments, the price table, the original calls, results and both gas counters.
    """
    at = price_address(memory)
    for row in hashes["poseidon"]:
        if memory[at - 4:at] == row[:4]:
            out = memory.copy()
            for i, x in enumerate(memory[:at]):
                if x == str(at):
                    out[i] = str(len(memory))
            out.extend(PRICES)
            out[at:at + 2] = row[4:]
            return out
    return memory


def observation(witness: dict, scene: dict, seed: list, rows: list, selectors: dict, hashes: dict) -> dict:
    """Retain the actual memories. Seed writes establish the explicitly supplied starting state."""
    steps = witness["steps"]
    require(len(steps) == len(seed) + len(rows), "OBL-BYTE: missing or extra frame")
    for (k, x), step in zip(seed, steps[:len(seed)], strict=True):
        require(step["calls"] == [["StorageWrite", str(GAS), [["0"], [str(k)], [str(x)]], str(GAS - 5000), "done", []]],
                "OBL-BYTE: runner did not set the chosen prestate")
    frames = []
    for (n, data), row in zip(rows, steps[len(seed):], strict=True):
        for kind in ("pedersen", "poseidon"):
            require(all(cell in hashes[kind] for cell in row["hashes"][kind]), f"OBL-BYTE: wrong {kind} result")
        frames.append(dict(row, memory=complete(row["memory"], hashes),
                           kind="constructor" if n == "constructor" else "external", selector=selectors[n],
                           caller=CALLER, address=ADDRESS, calldata=strings(data), gas=str(GAS)))
    world = witness["world"]
    require(world["messages"] == [[ADDRESS, []]], "OBL-BYTE: unexpected L1 message")
    [(address, events)] = world["events"]
    require(address == ADDRESS, "OBL-BYTE: events belong to another contract")
    require([(a, k) for a, k, _ in world["cells"]] == [(ADDRESS, k) for k in scene["watch"]["keys"]],
            "OBL-BYTE: watched storage differs")
    return dict(address=ADDRESS, seed=strings([list(row) for row in seed]), frames=frames,
                cells=[[k, v] for _, k, v in world["cells"]], events=events)


def expected(label: str, case: dict) -> None:
    """Exercise both branches. A runner that never reaches the loop must fail."""
    frames = case["frames"]
    if frames[0]["kind"] == "constructor":
        ok = label in {"short", "carry", "pending-zero"} or label.startswith("page-")
        first = frames[0]
        require(first["ending"] == ("returned" if ok else "panicked"), f"OBL-BYTE: {label} constructor")
        if ok:
            require(first["data"] == [] and len(case["events"]) == 2, f"OBL-BYTE: {label} deployment")
            wire = first["calldata"][:-4]
            stop = int(wire[0]) + 3
            values = [wire[:stop], wire[stop:]]
        else:
            require(not case["events"], f"OBL-BYTE: {label} leaked an event")
            values = [["0", "0", "0"]] * (len(frames) - 1)
        for row, value in zip(frames[1:], values, strict=True):
            require(row["ending"] == "returned" and row["data"] == value, f"OBL-BYTE: {label} metadata")
    elif label.endswith("-stale"):
        [row] = frames
        require(row["ending"] == "returned" and row["data"] == ["1", "15", "0", "0"],
                f"OBL-BYTE: {label} consumed stale bytes")
    else:
        require(all(row["ending"] == "panicked" for row in frames), f"OBL-BYTE: {label} getter")


def controls(cases: dict, hashes: dict) -> dict:
    """Each entry changes one aspect of an accepted witness. Keep all the other evidence."""
    changed = {}

    def change(label, variant="short"):
        changed[label] = copy.deepcopy(cases[variant])
        return changed[label]

    change("calldata")["frames"][0]["calldata"][1] = "85"
    change("selector")["frames"][1]["selector"] = cases["short"]["frames"][2]["selector"]
    change("public code")["frames"][0]["memory"][500] = "12345"
    # Deleting a zero preserves the totalized image. In both pinned
    # layouts the first zero is a code word. The six cells starting at
    # the post-entry gas word precede the initial frame pointer.
    memory = change("missing code zero")["frames"][0]["memory"]
    memory[memory.index("0")] = None
    memory = change("missing stack zero")["frames"][0]["memory"]
    fp = memory.index(str(GAS - 10000)) + 6
    memory[memory.index("0", fp)] = None
    memory = change("unused Poseidon output")["frames"][0]["memory"]
    [at] = [i for i, x in enumerate(memory) if x == hashes["poseidon"][0][0]
            and memory[i:i + 6] == hashes["poseidon"][0]]
    memory[at + 5] = "0"
    memory = change("price")["frames"][1]["memory"]
    memory[price_address(memory)] = "0"
    change("exchange")["frames"][0]["calls"][0][2][2][0] = "1"
    change("reply gas")["frames"][0]["calls"][0][3] = "0"
    change("return gas")["frames"][2]["left"] = "0"
    change("result")["frames"][1]["data"][1] = "85"
    change("ending", "recipient-zero")["frames"][0]["ending"] = "returned"
    change("prestate", "carry")["seed"][0][1] = "0"
    change("poststate")["cells"][0][1] = "9876"
    change("event")["events"][0][3] = "98"
    change("rollback", "recipient-zero")["events"] = cases["short"]["events"][:1]
    # Each getter has a valid standalone machine witness, but its replies
    # were produced on the other deployment's storage.
    change("getter after rollback", "recipient-zero")["frames"][1] = cases["short"]["frames"][1]
    change("getter after commit")["frames"][2] = cases["recipient-zero"]["frames"][2]
    return changed


def source_controls() -> list[list[str]]:
    """Actual files with one edit each. All variants must still parse."""
    preset = "openzeppelin_presets::erc20"
    token = "openzeppelin_token::erc20::erc20"
    owner = "openzeppelin_access::ownable::ownable"
    changes = [
        (preset, "self.erc20.initializer(name, symbol);", "self.erc20.initializer(symbol, name);"),
        (preset, "self.erc20.mint(recipient, fixed_supply);", "self.erc20.mint(owner, fixed_supply);"),
        (preset, "impl ERC20MixinImpl = ERC20Component::ERC20MixinImpl<ContractState>;",
         "impl ERC20MixinImpl = ERC20Component::InternalImpl<ContractState>;"),
        (token, "self.ERC20_symbol.write(symbol);", "self.ERC20_symbol.write(name);"),
        (token, "ERC20Metadata::name(self)", "ERC20Metadata::symbol(self)"),
        (token, "self.ERC20_symbol.read()", "self.ERC20_name.read()"),
        (token, "pub ERC20_symbol: ByteArray,", "pub ERC20_symbol: felt252,"),
        (token, "self.update(Zero::zero(), recipient, amount);", "self.update(recipient, recipient, amount);"),
        (token, "self.ERC20_balances.write(to, to_balance + amount);", "self.ERC20_balances.write(to, to_balance - amount);"),
        (token, "pub const MINT_TO_ZERO: felt252 = 'ERC20: mint to 0';", "pub const MINT_TO_ZERO: felt252 = 'mint failed';"),
        (owner, "self.Ownable_owner.write(new_owner);", "self.Ownable_owner.write(previous_owner);"),
        (owner, "pub struct OwnershipTransferred {\n        #[key]\n        pub previous_owner:",
         "pub struct OwnershipTransferred {\n        pub previous_owner:"),
    ]
    files = dict(zeppelin().files())
    controls = []
    for module, before, after in changes:
        body = files[module].read_text()
        require(body.count(before) == 1, f"OBL-BYTE: expected source text at {module}: {before}")
        controls.append([module, body.replace(before, after)])
    return controls


def check_methods(label: str, ordinary: object) -> None:
    """The class proof and the independent source coverage record must name the same methods."""
    expected = json.loads(RECORD.read_text())["public"][OPENZEPPELIN]
    require(isinstance(ordinary, list) and all(isinstance(n, str) for n in ordinary) and
            len(ordinary) == len(expected["accepted"]) == 16 and sorted(ordinary) == sorted(expected["accepted"]) and
            sorted(expected["refused"]) == sorted(ENTRIES), f"OBL-BYTE: {label} ordinary source comparisons")


def replay(job: dict, label: str, work: Path, cases: dict, hashes: dict) -> None:
    bad = controls(cases, hashes)
    source = zeppelin()
    altered = source_controls()
    payload = dict(job, source=dict(contract=source.contract, files=[[m, str(path)] for m, path in source.files()]),
                   metadata=dict(hashes=hashes, cases=list(cases.values()), controls=list(bad.values()),
                                 sourceControls=altered))
    [(_, answer)] = host.lean([(label, payload)], work, f"bytes-{label}")
    require(answer["ok"], f"OBL-BYTE: {label}: {answer.get('reason')}")
    require(answer["entries"] == len(job["external"]) + len(job["constructor"]) == 19 and
            answer["gasCeiling"] == GAS, f"OBL-BYTE: {label} entry coverage or gas bound")
    check_methods(label, answer.get("ordinary"))
    require(answer["readerControls"] == 59, f"OBL-BYTE: {label} sparse result controls")
    require(answer["sourceControls"] == len(altered), f"OBL-BYTE: {label} altered sources")
    require(len(answer["rejected"]) == len(bad) and all(answer["rejected"]), f"OBL-BYTE: {label} controls")
    reasons = dict(zip(bad, answer["rejected"], strict=True))
    require(reasons["missing code zero"] == "HOST-IMAGE: missing public cell" and
            reasons["missing stack zero"] == "HOST-IMAGE: missing execution word or PC outside code",
            f"OBL-BYTE: {label} sparse execution controls")
    require(all(reasons[k] == "OBL-BYTE-RECEIPT: exchange, ending or host state differs"
                for k in ("getter after rollback", "getter after commit")),
            f"OBL-BYTE: {label} getter replayed in a different state")
    steps = frames = panics = executions = 0
    for (name, case), row in zip(cases.items(), answer["cases"], strict=True):
        require(row["ok"] and type(row["sierra"]) is int and row["sierra"] == len(case["frames"]) and row["steps"] > 0 and
                row["frames"] == len(case["frames"]),
                f"OBL-BYTE: {label} {name} replay")
        executions += row["sierra"]
        steps += row["steps"]
        frames += row["frames"]
        panics += sum(f["ending"] == "panicked" for f in case["frames"])
    print(f"metadata {label}: {len(answer['ordinary'])} ordinary source comparisons, "
          f"{len(cases)} scenarios, {frames} frames, {panics} panics, "
          f"{executions} Sierra executions, {steps} checked machine steps, "
          f"{len(bad)} changed witnesses, {len(altered)} changed sources and "
          f"{answer['readerControls']} missing reader cells refused", flush=True)


def check(runner: Runner, keep: Path, work: Path) -> None:
    pin()
    fields = {s: int(k) for s, k in zip(FIELDS, runner("selectors", *FIELDS), strict=True)}
    selectors = dict(zip(ENTRIES, runner("selectors", *ENTRIES), strict=True))
    balances = {r: pedersen(fields["ERC20_balances"], r) for r in (12, 2**251 - 1)}
    hashes = table(fields, balances)
    plans_ = plans(fields, balances)
    episodes = [scene(fields, balances, selectors, seed, rows) for _, seed, rows in plans_]
    original = {}
    for label, path in (("original", ROOT / "conformance/openzeppelin-erc20/class.json"),
                        ("optimized", keep / "optimized.contract_class.json")):
        folder = keep / label
        names = ("sierra", "casm", "cert", "costs")
        job = {name: str(folder / f"{name}.json") for name in names} | json.loads((folder / "class-entries.json").read_text())
        named = with_names(path, folder / "sierra.json", work / f"bytes-{label}.contract_class.json")
        seen = runner.scenario(named, dict(classes=[], episodes=episodes))
        cases = {}
        for (name, seed, rows), episode, witness in zip(plans_, episodes, seen, strict=True):
            case = observation(witness, episode, seed, rows, selectors, hashes)
            expected(name, case)
            require(name not in cases, f"OBL-BYTE: duplicate plan {name}")
            cases[name] = case
            if label == "original":
                original[name] = witness
            else:
                ref = original[name]
                require(witness["world"] == ref["world"] and
                        all(same(a, b) for a, b in zip(witness["steps"], ref["steps"], strict=True)),
                        f"OBL-BYTE: {name} differs after optimization")
        replay(job, label, work, cases, hashes)
