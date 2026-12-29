"""Test `hc diff`, which lists what changed between two versions of a contract.

Compile a small contract and edited versions of it with the pinned Cairo 2.22.0 compiler, and pack them as
contract classes. An edit has to be found in the entry points that reach it and in no others. Then change
single statements and declarations of the program at random, with the same rule. Another
numbering of the same program has to be equal, and so has a program with the names of operations of older
compilers. Plant changes in the ABI and compare what the command says about them with a table. Last, test
the exit codes, the JSON, the text, the Markdown, two directories and wrong input. Run after building hc
and hc-oracle.
"""

import argparse
import copy
import gzip
import json
from pathlib import Path
import random
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import ERROR, FINDING, FINE, REPO, UNKNOWN, envelope  # noqa: E402
from _groups import Pool, Selection  # noqa: E402
from check_same_command import BASE, ENTRIES, TYPED, Tools, loosen, run  # noqa: E402
from check_sierra_traces import require  # noqa: E402

FELT, U64, U128 = "core::felt252", "core::integer::u64", "core::integer::u128"
ADDRESS = "core::starknet::contract_address::ContractAddress"
# A struct and an enum that code passes on, for changes of their names and parts.
SHAPES = """
#[derive(Drop, Copy)]
struct Order { size: u64, price: u64 }
#[derive(Drop)]
enum Side { Buy: Order, Many: Array<u64>, Sell: u64 }
#[inline(never)]
fn worth(side: @Side) -> felt252 {
    match side {
        Side::Buy(order) => (*order.size).into() * (*order.price).into(),
        Side::Many(list) => list.len().into(),
        Side::Sell(x) => (*x).into(),
    }
}
fn limit(mut data: Span<felt252>) -> Span<felt252> {
    let size = small(1);
    let side = if size == 7 { Side::Sell(size) } else { Side::Buy(Order { size, price: 5 }) };
    array![worth(@side)].span()
}
"""
OLD_LIMIT = BASE[BASE.index("fn limit("):BASE.index("fn set_limit(")]
WITH_SHAPES = BASE.replace(OLD_LIMIT, SHAPES)
# Edits of WITH_SHAPES, the entry points that they change, and what the first difference is, if it matters.
EDITS = {
    "names, order and unused code": ([
        ("let size", "let amount"), ("(size)", "(amount)"), ("Order { size,", "Order { size: amount,"),
        ("size == 7", "amount == 7"), ("\nfn earned(", "\nfn unused(x: u8) -> u8 { x + 1 }\nfn earned(")], set(), None),
    "a constant": ([("price: 5", "price: 6")], {"limit"}, "constant"),
    "another text": ([("'too much'", "'above'")], {"set_limit"}, "constant"),
    "another slot": ([("store(1, value", "store(9, value")], {"set_limit"}, "constant"),
    "a check that is gone": ([("    assert(first < 1000, 'first');\n", "")], {"sum"}, None),
    "two reads swapped": ([("let first = small(4);\n    let second = small(5);",
                            "let second = small(5);\n    let first = small(4);")], {"sum"}, None),
    "the values of an operation": ([("(*order.size).into() * (*order.price).into()", "(*order.size).into() * (*order.size).into()")],
                                   {"limit"}, None),
    "a shared function": ([("    storage_read_syscall(0, key", "    storage_read_syscall(0, (key + 1)")],
                          {"limit", "set_limit", "pay", "sum", "upgrade"}, None),
    "another type": ([("fn left(", "fn wide(x: u128) -> u256 { x.into() }\nfn left("),
                      ("fn small(key: felt252) -> u64 { load(key).try_into().expect('StoreU64 - non u64') }",
                       "fn small(key: felt252) -> u64 { let x: u32 = load(key).try_into().expect('StoreU64 - non u64'); "
                       "x.into() }")], {"limit", "sum"}, None),
}


def interface(*items):
    return [{"type": "interface", "name": "I", "items": list(items)}]


def call(name, inputs=(), outputs=(), kind="function", view="external"):
    return {"type": kind, "name": name, "inputs": [{"name": n, "type": t} for n, t in inputs],
            "outputs": [{"type": t} for t in outputs], "state_mutability": view}


def struct(name, *members):
    return {"type": "struct", "name": name, "members": [{"name": n, "type": t} for n, t in members]}


def enum(name, *variants):
    return {"type": "enum", "name": name, "variants": [{"name": n, "type": t} for n, t in variants]}


def event(name, *members):
    return {"type": "event", "kind": "struct", "name": name,
            "members": [{"name": n, "type": t, "kind": k} for n, t, k in members]}


def events(name, *variants):
    return {"type": "event", "kind": "enum", "name": name,
            "variants": [{"name": n, "type": t, "kind": k} for n, t, k in variants]}


POINT = struct("a::Point", ("x", U64), ("y", U64))
MOVED = struct("a::Point", ("y", U64), ("x", U64))
WIDER = struct("a::Point", ("x", U128), ("y", U64))
KIND = enum("a::Kind", ("A", "()"), ("B", "()"))
MORE = enum("a::Kind", ("A", "()"), ("B", "()"), ("C", "()"))
SWAPPED = enum("a::Kind", ("B", "()"), ("A", "()"))
MOVE = ("from", ADDRESS, "key"), ("amount", U64, "data")


def emits(*members, name="Moved", kind="nested"):
    return [event("a::Moved", *members), events("a::Event", (name, "a::Moved", kind))]


SENT = [events("a::Event", ("Token", "b::Event", "flat")), events("b::Event", ("Moved", "a::Moved", "nested"))]
# The old and the new ABI, and what the command has to say: item, name, what and effect.
ABIS = {
    "an argument that takes more": (interface(call("f", [("x", U64)])), interface(call("f", [("x", U128)])),
                                    [("function", "f", "arguments", "compatible")]),
    "an argument that takes less": (interface(call("f", [("x", U128)])), interface(call("f", [("x", U64)])),
                                    [("function", "f", "arguments", "breaking")]),
    "a result that is wider": (interface(call("f", [], [U64])), interface(call("f", [], [U128])),
                               [("function", "f", "results", "breaking")]),
    "a result that is narrower": (interface(call("f", [], [U128])), interface(call("f", [], [U64])),
                                  [("function", "f", "results", "compatible")]),
    "one more argument": (interface(call("f", [("x", U64)])), interface(call("f", [("x", U64), ("y", U64)])),
                          [("function", "f", "arguments", "breaking")]),
    "arguments that change places": (interface(call("f", [("a", ADDRESS), ("b", ADDRESS)])),
                                     interface(call("f", [("b", ADDRESS), ("a", ADDRESS)])),
                                     [("function", "f", "arguments", "breaking")]),
    "an argument with another name": (interface(call("f", [("a", ADDRESS)])), interface(call("f", [("to", ADDRESS)])),
                                      [("function", "f", "arguments", "renamed")]),
    "a view that is none": (interface(call("f", view="view")), interface(call("f")),
                            [("function", "f", "mutability", "compatible")]),
    "functions that come and go": (interface(call("f")), interface(call("g")),
                                   [("function", "f", "removed", "breaking"), ("function", "g", "added", "compatible")]),
    "another constructor": ([call("constructor", [("x", U64)], kind="constructor")],
                            [call("constructor", [], kind="constructor")],
                            [("constructor", "constructor", "arguments", "breaking")]),
    "a struct as argument": (interface(call("f", [("p", "a::Point")])) + [POINT],
                             interface(call("f", [("p", "a::Point")])) + [WIDER],
                             [("function", "f", "arguments", "compatible")]),
    "a struct as result": (interface(call("f", [], ["core::array::Span::<a::Point>"])) + [POINT],
                           interface(call("f", [], ["core::array::Span::<a::Point>"])) + [WIDER],
                           [("function", "f", "results", "breaking")]),
    "members that change places": (interface(call("f", [("p", "a::Point")])) + [POINT],
                                   interface(call("f", [("p", "a::Point")])) + [MOVED],
                                   [("function", "f", "arguments", "breaking")]),
    "one more variant to send": (interface(call("f", [("k", "a::Kind")])) + [KIND],
                                 interface(call("f", [("k", "a::Kind")])) + [MORE],
                                 [("function", "f", "arguments", "compatible")]),
    "one more variant to read": (interface(call("f", [], ["a::Kind"])) + [KIND],
                                 interface(call("f", [], ["a::Kind"])) + [MORE],
                                 [("function", "f", "results", "breaking")]),
    "variants that change places": (interface(call("f", [("k", "a::Kind")])) + [KIND],
                                    interface(call("f", [("k", "a::Kind")])) + [SWAPPED],
                                    [("function", "f", "arguments", "breaking")]),
    "a type that nobody explains": (interface(call("f", [("p", "a::Point")])) + [POINT],
                                    interface(call("f", [("p", "a::Point")])),
                                    [("function", "f", "arguments", "unknown")]),
    "a key that becomes data": (emits(*MOVE), emits(("from", ADDRESS, "data"), MOVE[1]),
                                [("event", "Moved", "keys", "breaking"), ("event", "Moved", "data", "breaking")]),
    "one more member in an event": (emits(*MOVE), emits(*MOVE, ("fee", U64, "data")),
                                    [("event", "Moved", "data", "breaking")]),
    "an event with another name": (emits(*MOVE), emits(*MOVE, name="Sent"),
                                   [("event", "Moved", "removed", "breaking"), ("event", "Sent", "added", "compatible")]),
    "one key less on the way": (emits(*MOVE)[:1] + [events("a::Event", ("Token", "b::Event", "nested")), SENT[1]],
                                emits(*MOVE)[:1] + SENT,
                                [("event", "Moved", "added", "compatible"),
                                 ("event", "Token.Moved", "removed", "breaking")]),
    "the same events in another component": (emits(*MOVE), emits(*MOVE)[:1] + SENT, []),
    "another order of the items": (interface(call("f"), call("g")) + [POINT], [POINT] + interface(call("g"), call("f")), []),
}


class Diff(Tools):
    def part(self, name):
        return Diff(self.args, self.tmp / name)

    def report(self, *args, expect, more=(), env=()):
        file = self.tmp / "report.json"
        code, out, err = self.command("diff", *args, *more, "--json", "--report", file, env=env)
        require(code == expect, f"exit code {code} and not {expect}: {err or out[:3000]}")
        report = envelope(out, "diff", code, file)
        rows = [row for c in report["classes"] for row in c["entry_points"]]
        for row in rows:
            require(row["basis"] == "compared", f"wrong basis: {row}")
            explained = bool(row.get("differences") or row.get("definitions"))
            require(explained == (row["result"] == "changed"), f"a change without a place: {row}")
            require(("renamed" in row) == (row["result"] == "renamed"), f"no names: {row}")
        return report, {row["name"]: row for row in rows}

    def sierra(self, name, program):
        """A class of a program that is already Sierra."""
        path, out = self.tmp / "edited.json", self.tmp / f"{name}.contract_class.json"
        path.write_text(json.dumps(program))
        options = [part for entry in ENTRIES for part in ("--entry", f"external:c::c::{entry}")]
        abi = self.tmp / "empty-abi.json"
        abi.write_text("[]")
        run(self.oracle, "class-pack", path, *options, "--abi", abi, "-o", out)
        return out


def results(rows):
    return {name: row["result"] for name, row in rows.items()}


def edited(edits):
    text = WITH_SHAPES
    for old, new in edits:
        require(old in text, f"the text of an edit is gone: {old}")
        text = text.replace(old, new)
    return text


def check_edits(tools, base):
    report, rows = tools.report(base, base, expect=FINE)
    require(report["classes"][0]["identical"] and set(results(rows).values()) == {"equal"}, "a class is not itself")
    for name, (edits, changed, what) in EDITS.items():
        report, rows = tools.report(base, tools.pack("new", edited(edits)), expect=FINDING if changed else FINE)
        found = {entry for entry, row in rows.items() if row["result"] == "changed"}
        require(found == changed and set(rows) == set(ENTRIES), f"{name}: {results(rows)}")
        require({row["result"] for row in rows.values()} <= {"changed", "equal"}, f"{name}: {results(rows)}")
        for entry in found:
            kinds = [row["what"] for row in rows[entry]["differences"]]
            require(what is None or what in kinds, f"{name}: {kinds}")
        # The list of functions finds the change too.
        functions = report["classes"][0]["functions"]
        require(bool(functions["changed"] or functions["only_new"]) == bool(edits), f"{name}: {functions}")
        next_step = report["classes"][0]["next"]
        require(next_step is None or report["next"].endswith(next_step), f"{name}: {report['next']}")
        require(bool(next_step) == bool(changed), f"{name}: {next_step}")
        require(next_step is None or all(f"--entry {entry}" in next_step for entry in changed), f"{name}: {next_step}")
    _, rows = tools.report(base, tools.pack("new", edited(EDITS["a constant"][0])), expect=FINDING)
    difference = rows["limit"]["differences"][0]
    require((difference["old"]["text"], difference["new"]["text"]) == ("5", "6"), f"{difference}")
    # Another name for a struct and an enum is not a change of the code.
    new = tools.pack("new", WITH_SHAPES.replace("Order", "Request").replace("Side", "Way"))
    _, rows = tools.report(base, new, expect=FINE)
    names = {(row["old"], row["new"]) for row in rows["limit"]["renamed"]["types"]}
    require(names == {("c::c::Order", "c::c::Request"), ("c::c::Side", "c::c::Way")}, f"other names: {names}")
    require(results(rows) == {**dict.fromkeys(ENTRIES, "equal"), "limit": "renamed"}, f"{results(rows)}")
    # An enum with one name and other parts is a change, and the report names it.
    text = WITH_SHAPES.replace("Sell: u64 }", "Sell: u64, Hold }").replace(
        "(*x).into(),", "(*x).into(),\n        Side::Hold => 0,")
    _, rows = tools.report(base, tools.pack("new", text), expect=FINDING)
    require("Side" in rows["limit"]["definitions"], f"{rows['limit']}")
    texts = [row["new"]["text"] for row in rows["limit"]["differences"]]
    require(any("Side" in text and "4 branches" in text for text in texts), f"{texts}")
    require(results(rows) == {**dict.fromkeys(ENTRIES, "equal"), "limit": "changed"}, f"{results(rows)}")
    # An entry point that is new or gone.
    less = tools.pack("less", WITH_SHAPES, entries=ENTRIES[1:])
    for pair, word in (((base, less), "removed"), ((less, base), "added")):
        _, rows = tools.report(*pair, expect=FINDING)
        require(results(rows) == {**dict.fromkeys(ENTRIES, "equal"), "limit": word}, f"{results(rows)}")


def reached(program):
    """The statements that each entry point leads to."""
    operations = {row["id"]["id"]: row["long_id"] for row in program["libfunc_declarations"]}
    functions = {row["id"]["id"]: row for row in program["funcs"]}
    out = {}
    for entry in ENTRIES:
        first = next(f for f in functions.values() if f["id"]["debug_name"] == f"c::c::{entry}")
        seen, todo = set(), [first["entry_point"]]
        while todo:
            at = todo.pop()
            if at in seen:
                continue
            seen.add(at)
            call = program["statements"][at].get("Invocation")
            if call:
                todo += [at + 1 if b["target"] == "Fallthrough" else b["target"]["Statement"] for b in call["branches"]]
                for arg in operations[call["libfunc_id"]["id"]]["generic_args"]:
                    if "UserFunc" in arg:
                        todo.append(functions[arg["UserFunc"]["id"]]["entry_point"])
        out[entry] = seen
    return out


def swap(rows):
    """Exchange the first and the last item. No answer if that changes nothing."""
    if len(rows) < 2 or rows[0] == rows[-1]:
        return False
    rows[0], rows[-1] = rows[-1], rows[0]
    return True


def mutate(program, at, way, dice):
    """Change one statement, and say whether that is possible. The result can break the rules of Sierra."""
    call = program["statements"][at].get("Invocation")
    if call is None:
        return way == "values of a return" and swap(program["statements"][at]["Return"])
    if way == "arguments":
        return swap(call["args"])
    if way == "results":
        return any(swap(branch["results"]) for branch in call["branches"])
    if way == "targets":
        targets = [branch["target"] for branch in call["branches"]]
        if not swap(targets):
            return False
        for branch, target in zip(call["branches"], targets):
            branch["target"] = target
        return True
    if way == "operation":
        others = [row["id"] for row in program["libfunc_declarations"] if row["id"]["id"] != call["libfunc_id"]["id"]]
        call["libfunc_id"] = dice.choice(others)
        return True
    return False


WAYS = ("operation", "arguments", "results", "targets", "values of a return")


def declared(program, statements):
    """The numbers of the operations and types that a set of statements uses, in all depths."""
    operations = {row["id"]["id"]: row["long_id"] for row in program["libfunc_declarations"]}
    types = {row["id"]["id"]: row["long_id"] for row in program["type_declarations"]}
    calls = [program["statements"][at].get("Invocation") for at in statements]
    used = {call["libfunc_id"]["id"] for call in calls if call}
    starts = [f for f in program["funcs"] if f["entry_point"] in statements]
    todo = [ty["id"] for f in starts for ty in f["signature"]["param_types"] + f["signature"]["ret_types"]]
    todo += [arg["Type"]["id"] for number in used for arg in operations[number]["generic_args"] if "Type" in arg]
    seen = set()
    while todo:
        number = todo.pop()
        if number not in seen:
            seen.add(number)
            todo += [arg["Type"]["id"] for arg in types[number]["generic_args"] if "Type" in arg]
    return {("libfunc_declarations", number) for number in used} | {("type_declarations", number) for number in seen}


def check_declarations(tools, base, program, packed, users, dice, count):
    """Add one to a number in a declaration: the value of a constant, a border or the place of a variant."""
    uses = {entry: declared(program, statements) for entry, statements in users.items()}
    places = [(key, at, position) for key in ("libfunc_declarations", "type_declarations")
              for at, row in enumerate(program[key]) for position, arg in enumerate(row["long_id"]["generic_args"])
              if "Value" in arg and any((key, row["id"]["id"]) in used for used in uses.values())]
    for key, at, position in dice.sample(places, min(count, len(places))):
        changed = copy.deepcopy(program)
        row = changed[key][at]
        sign, digits = row["long_id"]["generic_args"][position]["Value"]
        more = sum(digit << (32 * i) for i, digit in enumerate(digits)) * (-1 if sign < 0 else 1) + 1
        digits = [abs(more) >> shift & 0xffffffff for shift in range(0, abs(more).bit_length(), 32)]
        row["long_id"]["generic_args"][position]["Value"] = [(more > 0) - (more < 0), digits]
        _, rows = tools.report(base, packed("mutant", changed), expect=FINDING)
        want = {entry: "changed" if (key, row["id"]["id"]) in used else "equal" for entry, used in uses.items()}
        require(results(rows) == want, f"{row}: {results(rows)} and not {want}")


def numbered(program, dice):
    """The same program with other numbers and another order of its functions."""
    out = copy.deepcopy(program)
    order = list(range(len(out["libfunc_declarations"])))
    dice.shuffle(order)
    rows = out["libfunc_declarations"]
    new = {rows[at]["id"]["id"]: number for number, at in enumerate(order)}
    out["libfunc_declarations"] = [rows[at] for at in order]
    for row in out["libfunc_declarations"]:
        row["id"]["id"] = new[row["id"]["id"]]
    # The functions follow each other. Give each one another place.
    starts = sorted(f["entry_point"] for f in out["funcs"]) + [len(out["statements"])]
    blocks = list(zip(starts, starts[1:]))
    dice.shuffle(blocks)
    place, statements = {}, []
    for start, end in blocks:
        for at in range(start, end):
            place[at] = len(statements)
            statements.append(out["statements"][at])
    out["statements"] = statements
    shift = dice.randrange(1, 1000)
    for statement in statements:
        call = statement.get("Invocation")
        for var in statement.get("Return", []) if call is None else call["args"]:
            var["id"] += shift
        if call:
            call["libfunc_id"]["id"] = new[call["libfunc_id"]["id"]]
            for branch in call["branches"]:
                for var in branch["results"]:
                    var["id"] += shift
                if branch["target"] != "Fallthrough":
                    branch["target"]["Statement"] = place[branch["target"]["Statement"]]
    for function in out["funcs"]:
        function["entry_point"] = place[function["entry_point"]]
        for param in function["params"]:
            param["id"]["id"] += shift
    return out


def before(program):
    """The same program with the names of operations that compilers before 2.22.0 used, and the statements
    that have another name."""
    out = copy.deepcopy(program)
    types = {row["id"]["id"]: row["long_id"] for row in out["type_declarations"]}
    renamed = {}
    for row in out["libfunc_declarations"]:
        long = row["long_id"]
        if long["generic_id"] != "enum_match_v2":
            continue
        inner = types[long["generic_args"][0]["Type"]["id"]]
        name = {"Snapshot": "enum_snapshot_match", "Box": "enum_boxed_match"}.get(inner["generic_id"])
        long["generic_id"] = name or "enum_match"
        if name:
            long["generic_args"] = [arg for arg in inner["generic_args"] if "Type" in arg]
        renamed[row["id"]["id"]] = long["generic_id"]
    require(set(renamed.values()) >= {"enum_match", "enum_snapshot_match"}, f"operations are missing: {renamed}")
    calls = ((at, row.get("Invocation")) for at, row in enumerate(out["statements"]))
    return out, {at for at, call in calls if call and call["libfunc_id"]["id"] in renamed}


def check_programs(tools, _):
    tools.pack("base", WITH_SHAPES)
    whole = json.loads((tools.tmp / "c.json").read_text())
    base, program = tools.sierra("plain", whole), whole.get("program", whole)

    def packed(name, changed):
        value = {**whole, "program": changed} if "program" in whole else changed
        return tools.sierra(name, value)

    dice = random.Random(1)
    for _ in range(3):
        report, rows = tools.report(base, packed("numbers", numbered(program, dice)), expect=FINE)
        require(set(results(rows).values()) == {"equal"}, f"another numbering: {results(rows)}")
        require(not report["classes"][0]["identical"], "the numbering is the same")
        require(not report["classes"][0]["functions"]["changed"], "a function changed its number only")
    users = reached(program)
    old, renamed = before(program)
    old = packed("before", old)
    want = {entry: "renamed" if users[entry] & renamed else "equal" for entry in ENTRIES}
    for pair in ((old, base), (base, old)):
        _, rows = tools.report(*pair, expect=FINE)
        require(results(rows) == want, f"old names of operations: {results(rows)} and not {want}")
        names = {(r["old"], r["new"]) for row in rows.values() for r in row.get("renamed", {}).get("operations", [])}
        want_names = {("enum_match", "enum_match_v2"), ("enum_snapshot_match", "enum_match_v2")}
        require(names in (want_names, {(b, a) for a, b in want_names}), f"other names: {names}")
    everything = sorted(set().union(*users.values()))
    for number in range(tools.args.mutants):
        way = WAYS[number % len(WAYS)]
        changed, at = copy.deepcopy(program), dice.choice(everything)
        while not mutate(changed, at, way, dice):
            at = dice.choice(everything)
        _, rows = tools.report(base, packed("mutant", changed), expect=FINDING)
        want = {entry: "changed" if at in users[entry] else "equal" for entry in ENTRIES}
        require(results(rows) == want, f"statement {at}, {way}: {results(rows)} and not {want}")
    check_declarations(tools, base, program, packed, users, dice, tools.args.mutants // 3)


def with_abi(tools, base, name, abi):
    data = json.loads(base.read_text())
    data["abi"] = abi
    path = tools.tmp / f"{name}.contract_class.json"
    path.write_text(json.dumps(data))
    return path


def check_abis(tools, base):
    for name, (old, new, want) in ABIS.items():
        pair = with_abi(tools, base, "abi-old", old), with_abi(tools, base, "abi-new", new)
        report, rows = tools.report(*pair, expect=FINDING if want else FINE)
        abi = report["classes"][0]["abi"]
        found = [tuple(row[key] for key in ("item", "name", "what", "effect")) for row in abi.get("changes", [])]
        require(found == want, f"{name}: {found} and not {want}")
        require(set(results(rows).values()) == {"equal"}, f"{name}: the code changed")
        require(all(row["why"] or row["what"] == "added" for row in abi.get("changes", [])), f"{name}: no reason")
        # Nothing differs in the other direction either if nothing differs in this one.
        if not want:
            require(abi["result"] == "equal", f"{name}: {abi}")
    # A struct with other members: who uses it, and that the contract stores it.
    old, new, _ = ABIS["a struct as result"]
    pair = with_abi(tools, base, "abi-old", old), with_abi(tools, base, "abi-new", new)
    data = json.loads(pair[1].read_text())
    data["sierra_program_debug_info"]["type_names"].append([9999, "core::starknet::storage::StoragePath::<a::Point>"])
    pair[1].write_text(json.dumps(data))
    report, _ = tools.report(*pair, expect=FINDING)
    [point] = report["classes"][0]["abi"]["types"]
    require(point["name"] == "a::Point" and point["used_by"] == ["f"] and point["stored"] is True, f"{point}")
    require(point["parts"] == [{"name": "x", "what": "type", "old": "u64", "new": "u128"}], f"{point}")
    # The network gives the ABI as text. An ABI that is not there is unknown and never equal.
    text = with_abi(tools, base, "abi-text", json.dumps(new))
    report, _ = tools.report(with_abi(tools, base, "abi-new", new), text, expect=FINE)
    require(report["classes"][0]["identical"], "an ABI as text is not equal")
    gone = with_abi(tools, base, "abi-none", None)
    report, _ = tools.report(gone, gone, expect=FINE)
    require(report["classes"][0]["identical"], "a class without an ABI is not itself")
    report, _ = tools.report(gone, text, expect=UNKNOWN)
    require("the old class has no" in report["classes"][0]["abi"]["reason"], f"{report['classes'][0]['abi']}")
    for broken in (None, "[broken", {"a": 1}):
        pair = text, with_abi(tools, base, "abi-gone", broken)
        report, _ = tools.report(*pair, expect=UNKNOWN)
        require(report["result"] == "unknown" == report["classes"][0]["abi"]["result"], f"{broken}: {report['result']}")
        code, out, _ = tools.command("diff", *pair, "--allow-unknown")
        require(code == FINE and "ABI: unknown, because the new class" in out, f"unexpected text:\n{out}")


def check_text(tools, base):
    abi = ABIS["a struct as result"]
    old = with_abi(tools, base, "old", abi[0])
    # Hide names that would break a table or call somebody.
    evil = copy.deepcopy(abi[1]) + [struct("a::Point|<b> @me", ("x", U64))]
    evil[0]["items"].append(call("g", [("p", "a::Point|<b> @me")]))
    new = with_abi(tools, tools.pack("new", edited(EDITS["a constant"][0])), "new", evil)
    file, summary = tools.tmp / "r.json", tools.tmp / "s.md"
    code, out, _ = tools.command("diff", old, new, "--report", file, "--markdown", summary)
    for text in (f"{len(ENTRIES)} entry points: {len(ENTRIES) - 1} equal, 1 changed", "changed: limit", "the constant 5 is now 6", "breaking: function f",
                 "struct a::Point: x: u64 is now u128", "hc same ", " --entry limit", "This is a comparison and not a proof",
                 "Scarb.toml", "Size in felts: Sierra "):
        require(code == FINDING and text in out, f"no `{text}` in:\n{out}")
    require(all(len(line) <= 100 for line in out.splitlines() if "/" not in line), f"a long line:\n{out}")
    require(json.loads(file.read_text())["counts"]["changed"] == 1, "--report wrote something else")
    page = summary.read_text()
    require("| limit | changed |" in page and "| breaking |" in page and "&#64;me" in page, f"unexpected:\n{page}")
    require("@me" not in page.replace("&#64;me", "") and "<b>" not in page.replace("\\<b\\>", ""), f"unexpected:\n{page}")
    first = tools.command("diff", old, new, "--json")
    require(first == tools.command("diff", old, new, "--json"), "two runs differ")
    sizes = json.loads(first[1])["classes"][0]["size"]
    require(sizes["casm_felts"]["old"] > sizes["sierra_felts"]["old"] > 100, f"{sizes}")
    # If the official compiler refuses a class, the report gives its reason.
    typed, bad = (tools.pack(name, TYPED, None, ("work",), change=change) for name, change in (("typed", None), ("loose", loosen)))
    sizes = json.loads(tools.command("diff", typed, bad, "--json")[1])["classes"][0]["size"]
    require(sizes["casm_felts"]["old"] > 100 and sizes["casm_felts"]["new"] is None, f"{sizes}")
    require("does not take the class" in sizes["casm_felts"]["reason"], f"{sizes}")
    # One entry point by name and by selector.
    report, rows = tools.report(old, new, "--entry", "sum", expect=FINE)
    require(list(rows) == ["sum"], "--entry does not select")
    tools.report(old, new, "--entry", rows["sum"]["selector"], expect=FINE)
    # The place in the source, if the class has one.
    places = {str(n): [["/x/registry/std/v2.22.0/core/src/lib.cairo", {"start": {"line": 3}}],
                       ["/work/app/src/lib.cairo", {"start": {"line": n}}]] for n in range(5000)}
    lines = [tools.pack(f"lines{i}", text, places=places) for i, text in
             enumerate((WITH_SHAPES, edited(EDITS["a constant"][0])))]
    _, rows = tools.report(*lines, expect=FINDING)
    for side in (rows["limit"]["differences"][0][key] for key in ("old", "new")):
        require(side["line"] == side["statement"] + 1 and side["file"] == "app/src/lib.cairo", f"{side}")
    _, out, _ = tools.command("diff", *lines)
    require("limit (app/src/lib.cairo:" in out and "Scarb.toml" not in out, f"unexpected text:\n{out}")
    # A name in the debug data that has another selector, with a control character for the terminal.
    data = json.loads(base.read_text())
    data["abi"] = []
    index = data["entry_points_by_type"]["EXTERNAL"][0]["function_idx"]
    for row in data["sierra_program_debug_info"]["user_func_names"]:
        if row[0] == index:
            row[1] = "c::c::__wrapper__Impl__harm\x1b[2Jless"
    lie = tools.tmp / "lie.contract_class.json"
    lie.write_text(json.dumps(data))
    code, out, _ = tools.command("diff", with_abi(tools, base, "abi-empty", []), lie)
    require(code == FINE and "\x1b" not in out, f"exit code {code}:\n{out}")
    code, out, _ = tools.command("diff", lie, lie, "--json")
    [row] = [row for row in json.loads(out)["classes"][0]["entry_points"] if row.get("false_name")]
    require(row["name"] == row["selector"] and row["false_name"].startswith("harm"), f"{row}")
    # Two directories.
    for side, text in (("one", WITH_SHAPES), ("two", edited(EDITS["a constant"][0]))):
        tools.pack(f"{side}/app_Limit", text)
        tools.pack(f"{side}/app_Same", WITH_SHAPES)
    tools.pack("one/app_Old", WITH_SHAPES)
    tools.pack("two/app_New", WITH_SHAPES)
    pair = tools.tmp / "one", tools.tmp / "two"
    report, _ = tools.report(*pair, expect=FINDING)
    want = [("app_Limit", "changed"), ("app_New", "added"), ("app_Old", "removed"), ("app_Same", "equal")]
    require([(c["name"], c["result"]) for c in report["classes"]] == want, "unexpected classes")
    _, out, _ = tools.command("diff", *pair, "--markdown", summary)
    require("4 classes: 1 equal, 1 changed, 1 added, 1 removed" in out, f"unexpected text:\n{out}")
    require("The class is removed." in summary.read_text(), f"unexpected:\n{summary.read_text()}")


def check_builds(tools, _):
    """Two versions of a package that Scarb built, with places in the source and a size in CASM."""
    saved = json.loads(gzip.decompress((REPO / "conformance/gas/saved.json.gz").read_bytes()))
    pair = []
    for side in ("old", "new"):
        [data] = saved[side]["classes"].values()
        # The saved builds have no ABI. Names are enough for this test.
        data["abi"] = interface(*(call(name) for name in ("pay", "fee", "repeat", "hash", "relay", "count")))
        pair.append(tools.tmp / f"till-{side}.contract_class.json")
        pair[-1].write_text(json.dumps(data).replace("@ROOT@", f"/work/{side}"))
    report, rows = tools.report(*pair, expect=FINDING)
    require(results(rows) == {"pay": "changed", "fee": "changed", "repeat": "changed", "hash": "equal",
                              "relay": "equal", "count": "equal"}, f"{results(rows)}")
    # The edited lines of conformance/gas/new/src/lib.cairo.
    source = {side: (REPO / f"conformance/gas/{side}/src/lib.cairo").read_text().splitlines() for side in ("old", "new")}
    for name in ("pay", "fee", "repeat"):
        for side in ("old", "new"):
            place = rows[name]["differences"][0][side]
            require(place["file"] and place["file"].endswith("src/lib.cairo"), f"{name}: {place}")
            start = next(n for n, line in enumerate(source[side]) if line.startswith(f"        fn {name}("))
            end = next(n for n in range(start, len(source[side])) if source[side][n] == "        }")
            require(start < place["line"] <= end + 1, f"{name}: line {place['line']} is not in {start + 1} to {end + 1}")
    size = report["classes"][0]["size"]
    require(size["casm_felts"]["new"] > size["casm_felts"]["old"] > size["sierra_felts"]["old"] > 100, f"{size}")
    hashes = [report["classes"][0]["identity"][side]["class_hash"] for side in ("old", "new")]
    require(all(text.startswith("0x") for text in hashes) and hashes[0] != hashes[1], f"{hashes}")
    _, out, _ = tools.command("diff", *pair)
    require("ABI: equal" in out and ", CASM " in out and f"new: class hash {hashes[1]}" in out, f"unexpected text:\n{out}")
    # With a limit the exit code is about the size alone, also for a class that only the new version has.
    felts = size["casm_felts"]["new"]
    for most, code in (felts, FINE), (felts - 1, FINDING), ("98%", FINE), ("1%", FINDING if felts > 819 else FINE):
        report, _ = tools.report(*pair, "--max-casm", most, expect=code)
        require(bool(report["max_casm"]["over"]) == (code == FINDING) and (code == FINE or "smaller" in report["next"]), f"{report['max_casm']}")
    summary = tools.tmp / "large.md"
    _, out, _ = tools.command("diff", *pair, "--max-casm", felts - 1, "--markdown", summary)
    require("TOO LARGE: till-new has" in out and "TOO LARGE: till-new has" in summary.read_text(), f"no word about the size:\n{out}")
    for side in ("lone", "more"):
        (tools.tmp / side).mkdir()
        shutil.copy(pair[0], tools.tmp / side / "till.contract_class.json")
    shutil.copy(pair[1], tools.tmp / "more" / "till2.contract_class.json")
    report, _ = tools.report(tools.tmp / "lone", tools.tmp / "more", "--max-casm", felts - 1, expect=FINDING)
    require([row["name"] for row in report["max_casm"]["over"]] == ["till2"], f"{report['max_casm']}")
    # `--entry` chooses what the report compares. The size is still about all classes.
    code, out, _ = tools.command("diff", tools.tmp / "lone", tools.tmp / "more", "--max-casm", 1, "--entry", "pay")
    require(code == FINDING and out.count("TOO LARGE: ") == 2, f"--max-casm with --entry: exit code {code}\n{out}")
    report, _ = tools.report(*pair, "--max-casm", "98%", expect=UNKNOWN, env={"HC_ORACLE": "/nowhere/hc-oracle"}.items())
    require(report["max_casm"]["unknown"] == ["till-new"], f"{report['max_casm']}")
    code, _, err = tools.command("diff", *pair, "--max-casm", "98.5%")
    require(code == ERROR and "`98%`" in err, f"exit code {code}: {err}")
    # Without the official compiler everything else still works.
    report, again = tools.report(*pair, expect=FINDING, env={"HC_ORACLE": "/nowhere/hc-oracle"}.items())
    size = report["classes"][0]["size"]["casm_felts"]
    require(again == rows and size["old"] is None and "hc-oracle" in size["reason"], f"{size}")
    whole = report["classes"][0]["identity"]["old"]
    require(whole["class_hash"] is None and len(whole["file_sha256"]) == 64 and whole["reason"], f"{whole}")


def check_causes(tools, base):
    """If everything differs, the command says what the two builds have in common least."""
    def causes(pair):
        report, _ = tools.report(*pair, expect=FINDING)
        rows = report["classes"][0]["causes"]
        require(all(row["basis"] == "estimated" and row["evidence"] and row["next"] for row in rows), f"{rows}")
        return [row["cause"] for row in rows]

    require(causes((base, tools.pack("new", edited(EDITS["a constant"][0])))) == [], "a cause for one entry point")
    shared = [("#[feature", "#[inline(never)]\nfn gate(x: felt252) { assert(x != 77, 'gate'); }\n#[feature")]
    text = edited(shared[:1]).replace("(mut data: Span<felt252>) -> Span<felt252> {",
                                      "(mut data: Span<felt252>) -> Span<felt252> {\n    gate(load(3));")
    text = text.replace("fn gate(x: felt252) { assert(x != 77, 'gate'); }\n#[feature", "#[feature", text.count("fn gate(") - 1)
    pair = tools.pack("gate", text), tools.pack("gate2", text.replace("x != 77", "x != 78"))
    require(causes(pair) == ["shared code"], "the shared function is not named")
    # Another version in the first words of the class.
    data = json.loads(pair[1].read_text())
    data["sierra_program"][4] = "0x12"
    pair[1].write_text(json.dumps(data))
    require(causes(pair) == ["compiler version", "shared code"], "the compiler version is not named")


def check_errors(tools, base):
    # The summary of a failed run says so, and does not keep an older one.
    summary = tools.tmp / "failed.md"
    summary.write_text("equal")
    code, _, err = tools.command("diff", base, tools.tmp / "absent", "--markdown", summary)
    require(code == ERROR and "absent does not exist" in err, f"exit code {code}: {err}")
    require("scarb build" in err, f"no way to get the class: {err}")
    require("hc diff: no report" in summary.read_text(), f"unexpected:\n{summary.read_text()}")
    empty = tools.tmp / "empty"
    empty.mkdir()
    (tools.tmp / "bad.contract_class.json").write_text("{}")
    (tools.tmp / "worse.contract_class.json").write_text("{")
    data = json.loads(base.read_text())
    data["sierra_program"] = data["sierra_program"][:-1]
    (tools.tmp / "short.contract_class.json").write_text(json.dumps(data))
    data = json.loads(base.read_text())
    data["entry_points_by_type"]["EXTERNAL"][0]["function_idx"] = 10**6
    (tools.tmp / "lost.contract_class.json").write_text(json.dumps(data))
    broken = [tools.tmp / f"{name}.contract_class.json" for name in ("bad", "worse", "short", "lost")]
    for args in ([base], [base, tools.tmp / "absent"], [base, empty], [empty, empty], [base, base, "--entry", "absent"],
                 [base, base, "--report", base], [base, base, "--markdown", base],
                 [base, base, "--markdown", tools.tmp / "x", "--report", tools.tmp / "x"],
                 *([base, path] for path in broken)):
        kept = base.read_bytes()
        code, out, err = tools.command("diff", *args)
        require(code == ERROR and err and not out, f"exit code {code} for {args}: {out}{err}")
        require(base.read_bytes() == kept, f"{args} replaced an input")
        wrong = args == [base] or empty in args or args[-1] in broken[:2]
        tools.failed("diff", *args, code="usage" if wrong else
                     "unknown-entry-point" if "absent" in args else
                     "missing-file" if tools.tmp / "absent" in args else "other")


GROUPS = {"programs": check_programs, "edits": check_edits, "abi": check_abis, "text": check_text, "builds": check_builds,
          "causes": check_causes, "errors": check_errors}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    selection = Selection(parser, list(GROUPS))
    parser.add_argument("hc", type=Path)
    parser.add_argument("oracle", type=Path)
    parser.add_argument("--mutants", type=int, default=60, help="single statements to change")
    args = parser.parse_args()
    selection.read(args.only)
    args.hc, args.oracle = args.hc.resolve(), args.oracle.resolve()
    args.hc_check = Path("/nowhere/hc-check")  # hc diff must not need it
    with tempfile.TemporaryDirectory(prefix="hc-diff-") as tmp:
        tools, pool = Diff(args, Path(tmp).resolve()), Pool()
        base = tools.pack("base", WITH_SHAPES)
        for group in selection.chosen:
            pool.submit(group, GROUPS[group], tools.part(group), base)
        pool.finish()
    selection.summary(f"hc diff: {len(EDITS) + 3} edits of the source, {args.mutants} of single statements and "
                      f"{args.mutants // 3} of numbers in declarations found where they are, {len(ABIS)} edits of the ABI judged")


if __name__ == "__main__":
    main()
