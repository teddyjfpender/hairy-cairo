"""List everything that stands between a Cairo file and a claim down to CASM, and rank the missing pieces.

Usage: python3 -I tools/source_frontier.py HC_ORACLE HC HC_HS HC_CHECK HC_PARSE_DUMP [--write]

The checks from Cairo source to CASM stop at their first refusal. This tool goes on. For each corpus program, with
and without gas, it collects what the reader of the source does not take (tools/_cairo_needs.py), and what the
tables of the later steps miss (`hc-check source-gaps`). It gives each reason to one piece of work, and ranks the
pieces by the programs that they finish, alone and together with the pieces above them. It does the same for the
examples of the guide and for the sources of the pinned Starknet classes.

`--write` replaces conformance/source-frontier.json and the tables in docs/spec/source-frontier.md. Without it, any
difference from the record is an error. The record holds the reasons. The ranking and the tables follow from it, and
tools/test_source_frontier.py computes them again without any other program.

This is a plan and not evidence. A program that needs nothing more here can still be refused, because a rule also
looks at the values that reach it. So each count of finished programs is an upper bound.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import _cairo_needs as cairo  # noqa: E402
from _common import REPO, UPSTREAM_VERSION, sha256_file  # noqa: E402

RECORD = REPO / "conformance/source-frontier.json"
CLAIMS = REPO / "conformance/certify-coverage.json"
PAGE = REPO / "docs/spec/source-frontier.md"
CORPUS = REPO / "conformance/corpus"
EXAMPLES = REPO / "docs/guide/examples"
FORMAT = "hc-source-frontier/v1"

# The pieces of the reader are in `cairo.PIECES`. These belong to the later steps.
PIECES = cairo.PIECES | {
    "bitwise": "`&`, `|` and `^` on integers: the rule from the source, and the types",
    "layouts": "more types of arguments, results and panic results in the typing gate",
    "no-counter": "programs without a gas counter, compiled with gas",
    "charged": "more shapes of programs with a gas counter in the gas gate",
    "token-costs": "withdrawals that also pay for builtins",
    "loop-prices": "costs for loops and recursion without gas",
    "advice": "advice of the reference prover for locals, casts and division",
    "placement": "runs at every placement of memory, without gas",
}
# The claims that the ranking aims at. They have different strengths, so nothing adds them up.
GOALS = {
    "with-gas": "Compiled with gas. Every accepted run follows the source, at every placement of memory. "
                "A run that ends with `Out of gas` stays open.",
    "without-gas": "Compiled without gas. Every accepted run follows the source, at every placement of memory.",
    "without-gas-honest": "Compiled without gas. A run exists for each call and follows the source, but only for an "
                          "honest placement of memory.",
}
# Where a piece is missing: the reader, the rules from the source to Sierra, the typing gate, the gas gate, the claim.
STEPS = ("source", "rule", "typing", "gas", "claim", "compiler")
MODE = {"with-gas": "with-gas", "without-gas": "without-gas", "without-gas-honest": "without-gas"}

# The order of work that we chose. docs/spec/source-frontier.md gives the reasons. A last step takes the rest.
ORDER = [
    ("One claim for programs without a counter", "placement no-counter"),
    ("Operations on values", "u256 u512 bitwise integers felt-division"),
    ("The gas gate", "charged token-costs loop-prices"),
    ("Arrays and loops over them", "arrays array-arguments for snapshots ref-and-values"),
    ("Hashes and dictionaries", "hashes dictionaries"),
    ("Types with more parts", "layouts strings fixed-arrays boxes"),
    ("Declarations", "modules moves traits generics attributes aliases consts defaults"),
    ("Contracts", "syscalls contracts serde curves"),
]

# ---------------------------------------------------------------------------------------------------------
# From the operations and types of Sierra to pieces. A name without a piece is an error.

OPERATIONS = [(piece, re.compile(rf"(?:{names})$")) for piece, names in (
    ("bitwise", r"bitwise|u\d+_bitwise"),
    ("token-costs", r"withdraw_gas|withdraw_gas_all|redeposit_gas|get_builtin_costs"),
    ("gas", r"get_unspent_gas|gas_reserve_\w+"),
    ("arrays", r"array_(?!snapshot_multi)\w+"),
    ("fixed-arrays", r"array_snapshot_multi_pop_\w+|span_from_tuple|tuple_from_span"),
    ("boxes", r"box_forward_snapshot|struct_boxed_deconstruct|enum_boxed_match|null|match_nullable|nullable_\w+"),
    ("dictionaries", r"felt252_dict_\w+|squashed_felt252_dict_entries"),
    ("curves", r"ec_\w+|secp256\w+_syscall"),
    ("hashes", r"pedersen|hades_permutation|keccak_syscall|sha\d+_\w+|blake2s_\w+|u128_byte_reverse"),
    ("circuits", r"\w*circuit\w*|into_u96_guarantee|u96_\w+"),
    ("qm31", r"q?m31_\w+"),
    ("u512", r"u512_\w+"),
    ("u256", r"u256_\w+"),
    ("integers", r"u\d+_sqrt|felt252_(?:add|sub|mul|div)_const"),
    ("felt-division", r"felt252_div"),
    ("bounded", r"bounded_int_(?:guarantee_verify|is_zero|constrain)|u128_to_u32_guarantees"),
    ("strings", r"enum_from_bounded_int|bytes31_\w+"),
    ("testing", r"cheatcode|print|trace"),
    ("for", r"int_range_\w+"),
    ("syscalls", r"\w+_syscall|storage_(?:base_)?address_\w+|(?:contract_address|class_hash)_\w+"),
    ("extern", r"unsafe_panic"),
)]
# These work on a value of any type, so the type decides.
STRUCTURAL = re.compile(r"(?:alloc_local|store_local|store_temp|drop|dup|rename|snapshot_take|upcast|downcast|"
                        r"struct_(?!boxed)\w+|enum_(?:init|match|match_v2|snapshot_match)|unwrap_non_zero|"
                        r"const_as_immediate|finalize_locals)$")
# The compiler makes boxes for arrays too.
BOXED = {"unbox", "into_box", "const_as_box", "local_into_box"}
TYPES = {
    "dictionaries": "Felt252Dict SquashedFelt252Dict Felt252DictEntry",
    "curves": "EcPoint EcState Secp256k1Point Secp256r1Point",
    "circuits": "Circuit CircuitData CircuitInputAccumulator CircuitModulus CircuitPartialOutputs CircuitOutputs "
                "CircuitDescriptor CircuitFailureGuarantee U96Guarantee U96LimbsLtGuarantee AddModGate MulModGate SubModGate "
                "InverseGate CircuitInput",
    "qm31": "qm31 m31", "for": "IntRange", "strings": "bytes31", "hashes": "Sha256StateHandle Sha512StateHandle Blake2sState",
    "bounded": "BoundedIntGuarantee U128MulGuarantee", "gas": "GasReserve BuiltinCosts",
    "syscalls": "ContractAddress ClassHash StorageAddress StorageBaseAddress",
}
TYPE_OF = {name: piece for piece, names in TYPES.items() for name in names.split()}


def panic_form(op, args):
    """The forms of a panic have rules of their own in the typing gate, which its first table does not know."""
    text = " ".join(args)
    return "PanicResult" in text or "core::panics::Panic>" in text or \
        op in ("array_new", "array_append") and text == "felt252" or op in ("withdraw_gas", "redeposit_gas")


def type_pieces(text, boxes):
    """The pieces for a type, written as `Name<..>`."""
    found = {TYPE_OF[w] for w in re.findall(r"\w+", re.sub(r"[\w@]+(?:::<|::)[^,]*", "", text)) if w in TYPE_OF}
    if re.search(r"\bArray<", text):
        found.add("arrays")
    if re.search(r"\bBox<|\bNullable<", text):
        found.add("boxes" if "Nullable<" in text else boxes)
    if re.search(r"\bSnapshot<(?!Array)", text):
        found.add("snapshots")
    return found or {"layouts"}


def op_pieces(op, args, boxes):
    if op in BOXED:
        return {boxes}
    if STRUCTURAL.match(op):
        return type_pieces(", ".join(args), boxes)
    for piece, names in OPERATIONS:
        if names.match(op):
            return {piece}
    raise ValueError(f"no piece for the Sierra operation {op}. Add it to OPERATIONS")


def spelled(ids, key, inside=False):
    """A type in words."""
    d = ids[key]
    args = []
    for arg in d["generic_args"]:
        [(kind, value)] = arg.items()
        if kind == "Type":
            args.append(spelled(ids, value["id"]))
        elif kind == "UserType":
            args.append(value.get("debug_name") or "user type")
    return d["generic_id"] + (f"<{', '.join(args)}>" if args else "")


# ---------------------------------------------------------------------------------------------------------
# Measuring

class Tools:
    def __init__(self, options):
        self.options = options

    def run(self, *command):
        done = subprocess.run(list(map(str, command)), capture_output=True, text=True, timeout=600)
        if done.returncode:
            raise ValueError(f"{Path(command[0]).name} {command[1]}: {(done.stderr + done.stdout)[-400:]}")
        return done.stdout

    def gaps(self, source, *files):
        return json.loads(self.run(self.options.checker, "source-gaps", source, *files, "--json"))

    def follows(self, source, sierra, *gas):
        """The refusal of the step from the source to Sierra, or `None`."""
        done = subprocess.run([self.options.checker, "source-sierra", str(source), str(sierra), *map(str, gas), "--json"],
                              capture_output=True, text=True, timeout=600)
        answer = json.loads(done.stdout)
        if done.returncode != (0 if answer["result"] == "accepted" else 1):
            raise ValueError(f"source-sierra: exit code {done.returncode}")
        return None if answer["result"] == "accepted" else shortened(answer["reason"])

    def source(self, text, folder):
        """The needs of a file, and the refusal of the reader."""
        dumped = folder / "expanded.cairo"
        dumped.write_text(cairo.expanded(text))
        dump = self.run(self.options.dump, "--batch", dumped).strip()
        if dump == "!":
            raise ValueError("the pinned parser refuses the text")
        file = cairo.File(dump, text)
        if file.unknown:
            raise ValueError(f"no piece for {', '.join(sorted(file.unknown))}. Add it to tools/_cairo_needs.py")
        needs = defaultdict(set)
        for need in file.needs:
            needs[need.piece].add(need.detail)
        original = folder / "original.cairo"
        original.write_text(text)
        refusal = self.gaps(original)["reader"]
        if (refusal is None) != (not needs):
            raise ValueError(f"the reader says {refusal}, and the walk finds {sorted(needs)}")
        clean = file.clean(text)
        if "fn " in clean:
            part = folder / "clean.cairo"
            part.write_text(clean)
            again = self.gaps(part)["reader"]
            if again is not None:
                raise ValueError(f"the reader refuses a part without a known reason: {again}\n{clean}")
        short = refusal and refusal.replace("HairyCairoSpec.Cairo.Refusal.", "")
        return {"reader": short, "ref-and-values": cairo.mixed_functions(text),
                "source": {k: sorted(v) for k, v in sorted(needs.items())}}

    def steps(self, sierra, found, source):
        """The gaps of the later steps by piece."""
        program = json.loads(sierra.read_bytes())
        ops = {x["id"]["id"]: x["long_id"] for x in program["libfunc_declarations"]}
        types = {x["id"]["id"]: x["long_id"] for x in program["type_declarations"]}
        boxes = next((x for x in ("boxes", "fixed-arrays") if x in source), "arrays")
        row = {"counter": any(d["generic_id"] == "GasBuiltin" for d in types.values())}
        without_rule = set(found["rule"])
        for step in ("rule", "typing", "advice"):
            rows = defaultdict(set)
            for key in found[step]:
                op = ops[key]["generic_id"]
                args = [spelled(types, x["Type"]["id"]) for x in ops[key]["generic_args"] if "Type" in x]
                if step == "typing" and panic_form(op, args):
                    continue
                if step == "advice":
                    # An operation without a rule belongs to its own piece.
                    if key not in without_rule:
                        rows["advice"].add(op)
                    continue
                for piece in op_pieces(op, args, boxes):
                    rows[piece].add(op)
            row[step] = {k: sorted(v) for k, v in sorted(rows.items())}
        signature = set()
        for key in found["signature"]:
            text = spelled(types, key)
            if "core::panics::Panic>" not in text:
                pieces = type_pieces(text, boxes)
                signature |= pieces - {"arrays"} | ({"array-arguments"} if "arrays" in pieces else set())
        row["signature"] = sorted(signature)
        return row

    def program(self, path):
        """One row for a program that the front end compiles from one file."""
        options = self.options
        with tempfile.TemporaryDirectory(prefix="hc-frontier-") as name:
            folder = Path(name)
            row = self.source(path.read_text(), folder)
            texts = {}
            for mode in ("with-gas", "without-gas"):
                work = folder / mode
                work.mkdir()
                sierra, casm, cert, costs = (work / f"{x}.json" for x in ("sierra", "casm", "cert", "costs"))
                plain = () if mode == "with-gas" else ("--no-gas",)
                try:
                    self.run(options.hs, "compile-cairo", path, "-o", sierra, *plain)
                except ValueError as error:
                    # The program asks for its gas.
                    if mode == "with-gas" or "gas" not in str(error):
                        raise
                    row[mode] = {"compiled": False}
                    continue
                texts[mode] = sierra.read_bytes()
                if texts["with-gas"] == texts[mode] and mode == "without-gas":
                    row[mode] = "same"
                    continue
                amounts = plain or ("--gas-meta", work / "meta.json", "--target-cairo", UPSTREAM_VERSION)
                self.run(options.hc, "compile", sierra, "-o", casm, "--cert-v1", cert, "--claims", "registry", *amounts)
                try:
                    self.run(options.oracle, "gas-costs", sierra, "-o", costs)
                    files, priced = (sierra, casm, cert, costs), True
                except ValueError as error:
                    if mode == "with-gas" or "unexpected cycle" not in str(error):
                        raise
                    files, priced = (sierra, "--no-gas"), False
                found = self.gaps(path, *files)
                row[mode] = {"priced": priced} | self.steps(sierra, found["steps"], row["source"])
                if row["reader"] is None:
                    counted = mode == "with-gas" and row[mode]["counter"]
                    row[mode]["follows"] = self.follows(path, sierra, *(("--costs", costs) if counted else ("--no-gas",)))
                if priced:
                    row[mode]["gates"] = {gate: answer.get("refused") and shortened(answer["refused"])
                                          for gate, answer in found["gates"].items()}
        return row

    def contract(self, sources, artifact):
        """One row for a contract: its files, and the Sierra of its class."""
        with tempfile.TemporaryDirectory(prefix="hc-frontier-") as name:
            folder = Path(name)
            needs, first, mixed = defaultdict(set), None, set()
            for path in sources:
                part = self.source(path.read_text(), folder)
                first = first or part["reader"]
                mixed |= set(part["ref-and-values"])
                for piece, details in part["source"].items():
                    needs[piece] |= set(details)
            row = {"reader": first, "ref-and-values": sorted(mixed),
                   "source": {k: sorted(v) for k, v in sorted(needs.items())}}
            if artifact:
                self.run(self.options.oracle, "class-inputs", artifact, "-o", folder / "class")
                sierra, entries = folder / "class/input.sierra.json", folder / "class/input.entries.json"
                costs = folder / "costs.json"
                self.run(self.options.oracle, "gas-costs", sierra, "--entry-costs", entries, "-o", costs)
                found = self.gaps(sources[0], sierra, "--costs", costs)
                row["with-gas"] = self.steps(sierra, found["steps"], row["source"])
        return row


def shortened(reason):
    """A refusal without the numbers of statements."""
    return re.sub(r"\d+(?= *[:;/])|(?<=statement )\d+|(?<=entry at )\d+", "N", reason)[:200]


def contract_files():
    """The pinned classes with their sources, in the crate that Cargo.lock pins."""
    from check_class_binding import fixture_root

    root = fixture_root(UPSTREAM_VERSION)
    tests = root.parent / "cairo_level_tests"
    pins = json.loads((REPO / "docs/spec/class-binding-fixtures.json").read_text())[UPSTREAM_VERSION]
    jobs = {}
    for name, pin in sorted(pins.items()):
        artifact = root / f"{name}.contract_class.json"
        if sha256_file(artifact) != pin["original_sha256"]:
            raise ValueError(f"{artifact} is not the pinned class")
        main = tests / "contracts" / f"{name.split('__')[0]}.cairo"
        parts = sorted(set(re.findall(r"\bcomponents::(\w+)", main.read_text())))
        jobs[name.split("__")[0]] = ([main, *(tests / "components" / f"{x}.cairo" for x in parts)], artifact)
    return jobs


def measure(options):
    tools = Tools(options)
    jobs = {("programs", p.parent.name): (tools.program, p) for p in sorted(CORPUS.glob("*/program.cairo"))}
    for path in sorted(EXAMPLES.glob("*/src/lib.cairo")):
        name = path.parents[1].name
        contract = "#[starknet::contract]" in path.read_text()
        jobs["examples", name] = (tools.contract, [path], None) if contract else (tools.program, path)
    for name, job in contract_files().items():
        jobs["contracts", name] = (tools.contract, *job)

    def one(item):
        (group, name), (act, *args) = item
        try:
            return act(*args)
        except (ValueError, KeyError) as error:
            raise ValueError(f"{group}/{name}: {error}") from error

    with ThreadPoolExecutor(max_workers=max(1, int(os.environ.get("HC_CHECK_JOBS", "2")))) as pool:
        rows = dict(zip(jobs, pool.map(one, jobs.items())))
    record = {"cairo": UPSTREAM_VERSION, "format": FORMAT}
    for (group, name), row in rows.items():
        record.setdefault(group, {})[name] = row
    return record


# ---------------------------------------------------------------------------------------------------------
# From the rows to a ranking. Nothing below runs another program.

def general_claims(claims):
    """The programs that have each claim today, because the checker read them. A stored file does not count."""
    def found(mode, honest):
        return {name for name, row in claims[mode].items()
                if any("stored file" not in x for x in row.get("source", ()))
                and ("source-to-casm-honest" in row["claims"]) == honest}
    return {"with-gas": found("with-gas", False), "without-gas": found("without-gas", False),
            "without-gas-honest": found("without-gas", True)}


def needs(row, goal):
    """The pieces that a program needs for a goal, each with the steps that ask for it."""
    found = defaultdict(set)
    for piece in row["source"]:
        found[piece].add("source")
    if row["ref-and-values"]:
        found["ref-and-values"].add("rule")
    if goal != "with-gas":
        if goal == "without-gas":
            found["placement"].add("claim")
    step = row.get(MODE[goal])
    if step == "same":
        step = row["with-gas"]
    if step is None:
        return dict(found)
    if step.get("compiled") is False:
        found["gas"].add("compiler")
        return dict(found)
    for name in ("rule", "typing"):
        for piece in step[name]:
            found[piece].add(name)
    for piece in step["signature"]:
        found[piece].add("typing")
    gates = step.get("gates")
    if goal == "with-gas":
        if not step["counter"]:
            found["no-counter"].add("gas")
        elif gates and gates["metered"]:
            piece = "token-costs" if "nonconstant charges" in gates["metered"] else "charged"
            found[piece].add("gas")
    elif not step["priced"]:
        found["loop-prices"].add("gas")
    if goal == "without-gas-honest" and step["advice"]:
        found["advice"].add("advice")
    if gates and gates["typed"] and not step["typing"] and not step["signature"]:
        found["layouts"].add("typing")
    return dict(found)


def table(record, claims, goal):
    """The open pieces of each program for one goal."""
    done = general_claims(claims)[goal]
    return {name: set() if name in done else set(needs(row, goal)) for name, row in record["programs"].items()}


def rank(open_pieces):
    """A greedy order. Each round takes the open pieces of one program: those that finish the most programs for
    each piece. A round with one piece is a plain greedy step. The answer has one row for each piece."""
    left = {name: frozenset(x) for name, x in open_pieces.items() if x}
    alone = defaultdict(int)
    wanted = defaultdict(int)
    for pieces in left.values():
        for piece in pieces:
            wanted[piece] += 1
        if len(pieces) == 1:
            alone[next(iter(pieces))] += 1
    done, rows, total = set(), [], sum(1 for x in open_pieces.values() if not x)
    while left:
        def gain(bundle):
            return sum(1 for x in left.values() if x <= bundle)
        best = min(set(left.values()), key=lambda b: (-gain(b) / len(b), -gain(b), len(b), sorted(b)))
        rest = set(best)
        while rest:
            piece = min(rest, key=lambda x: (-sum(1 for y in left.values() if y <= {x}), -wanted[x], x))
            rest.discard(piece)
            done.add(piece)
            left = {name: x - {piece} for name, x in left.items()}
            finished = sorted(name for name, x in left.items() if not x)
            left = {name: x for name, x in left.items() if x}
            total += len(finished)
            rows.append({"piece": piece, "needed": wanted[piece], "alone": alone[piece], "new": finished, "total": total})
    return rows


def summary(record, claims):
    """Everything that follows from the rows: the ranking for each goal."""
    return {goal: rank(table(record, claims, goal)) for goal in GOALS}


def checked(record, claims):
    """The rules that every record keeps. An error here means that a reason is missing or wrong."""
    done = general_claims(claims)
    for name, row in record["programs"].items():
        if (row["reader"] is None) != (not row["source"]):
            raise ValueError(f"{name}: the reader and the walk differ")
        for mode in ("with-gas", "without-gas"):
            step = row[mode]
            if step == "same":
                continue
            if "follows" in step and (step["follows"] is None) != (not step["rule"] and not row["ref-and-values"]):
                raise ValueError(f"{name}, {mode}: the step to Sierra says {step['follows']}, and the gaps are {step['rule']}")
            if not step.get("gates"):
                continue
            gates = step["gates"]
            if gates["typed"] is None and (step["typing"] or step["signature"]):
                raise ValueError(f"{name}, {mode}: the typing gate accepts, but {step['typing']} is a gap")
            if gates["runs"] is None and step["advice"]:
                raise ValueError(f"{name}, {mode}: the advice is complete, but {step['advice']} is a gap")
        for goal in GOALS:
            open_ = needs(row, goal)
            if name in done[goal] and (row["source"] or row["ref-and-values"]):
                raise ValueError(f"{name}: a claim for a file that the reader refuses")
            if name not in done[goal] and not open_:
                raise ValueError(f"{name}, {goal}: no claim and no reason")
        honest = needs(row, "without-gas-honest")
        if name in done["without-gas-honest"] and honest:
            raise ValueError(f"{name}: has the claim without gas, but still needs {sorted(honest)}")
        if name in done["with-gas"] and set(needs(row, "with-gas")) - {"no-counter"}:
            raise ValueError(f"{name}: has the claim with gas, but still needs {sorted(needs(row, 'with-gas'))}")
    used = {p for group in ("programs", "examples", "contracts") for row in record[group].values()
            for goal in GOALS for p in needs(row, goal)}
    planned = [x for _, words in ORDER for x in words.split()]
    if len(planned) != len(set(planned)) or set(planned) - used:
        raise ValueError("the order of work names a piece twice, or one that nothing needs")
    if used - set(PIECES):
        raise ValueError(f"no text for {sorted(used - set(PIECES))}")


# ---------------------------------------------------------------------------------------------------------
# The tables of the page

def grid(head, rows):
    return "\n".join(["| " + " | ".join(head) + " |", "|" + " --- |" * len(head),
                      *("| " + " | ".join(str(x).replace("|", "\\|") for x in row) + " |" for row in rows)])


def names(items, most=6):
    items = [f"`{x}`" for x in items]
    return ", ".join(items[:most]) + (f" and {len(items) - most} more" if len(items) > most else "")


def pages(record, claims):
    """The generated parts of the page, by name."""
    parts, ranks = {}, summary(record, claims)
    contracts = {name: set(needs(row, "with-gas")) for name, row in record["contracts"].items()}
    size = len(record["programs"])
    for goal, rows in ranks.items():
        start = size - sum(1 for x in table(record, claims, goal).values() if x)
        parts[f"rank {goal}"] = f"{start} of {size} programs have this claim today.\n\n" + grid(
            ["Order", "Piece", "Needed by", "Finishes alone", "Finished with all above", "New programs"],
            [(k + 1, f"`{r['piece']}`", r["needed"], r["alone"], r["total"], names(r["new"]))
             for k, r in enumerate(rows)])
    rows = []
    for piece, text in PIECES.items():
        steps, wanted = defaultdict(int), []
        for goal in ("with-gas", "without-gas"):
            asked = [needs(row, goal).get(piece, set()) for name, row in record["programs"].items()
                     if name not in general_claims(claims)[goal]]
            wanted.append(sum(1 for x in asked if x))
            for step in {x for found in asked for x in found}:
                steps[step] = max(steps[step], sum(1 for x in asked if step in x))
        where = ", ".join(f"{step} {steps[step]}" for step in STEPS if steps[step])
        rows.append((f"`{piece}`", text, *(x or "" for x in wanted), where,
                     sum(1 for x in contracts.values() if piece in x) or ""))
    parts["pieces"] = grid(["Piece", "What it covers", "With gas", "Without gas", "Steps", f"Contracts (of {len(contracts)})"],
                           sorted(rows, key=lambda r: (-(r[2] or 0) - (r[3] or 0), -(r[5] or 0), r[0])))
    done, rows = set(), []
    open_ = {goal: table(record, claims, goal) for goal in ("with-gas", "without-gas")}
    used = set().union(*contracts.values(), *(x for t in open_.values() for x in t.values()))
    steps = [(name, words.split()) for name, words in ORDER]
    steps.append(("The rest", sorted(used - {x for _, words in steps for x in words})))
    for k, (name, pieces) in enumerate(steps):
        done |= set(pieces)
        rows.append((k + 1, name, names(pieces, 40), *(sum(1 for x in t.values() if x <= done) for t in open_.values()),
                     sum(1 for x in contracts.values() if x <= done)))
    parts["order"] = grid(["Step", "Work", "Pieces", "With gas", "Without gas", f"Contracts (of {len(contracts)})"], rows)
    parts["real code"] = grid(["File", "What it needs"], [
        (f"`{name}`", names(sorted(needs(row, "with-gas")), 40) or "nothing")
        for group in ("examples", "contracts") for name, row in record[group].items()])
    return parts


MARK = re.compile(r"(<!-- frontier: (.*?) -->\n)(.*?)(<!-- end of frontier -->)", re.S)


def filled(text, parts):
    """The page with fresh tables."""
    seen = [m[2] for m in MARK.finditer(text)]
    if sorted(seen) != sorted(parts):
        raise ValueError(f"the page has the tables {sorted(seen)} and not {sorted(parts)}")
    return MARK.sub(lambda m: m[1] + parts[m[2]] + "\n" + m[4], text)


def encoded(record):
    """One line for each list, so that a change is easy to review."""
    text = json.dumps(record, indent=1, sort_keys=True)
    return re.sub(r"\[\s+([^\[\]{}]*?)\s+\]", lambda m: "[" + re.sub(r"\n\s+", " ", m[1]) + "]", text) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    for name in ("oracle", "hc", "hs", "checker", "dump"):
        parser.add_argument(name, type=lambda text: str(Path(text).resolve()))
    parser.add_argument("--write", action="store_true", help="replace the record and the tables of the page")
    args = parser.parse_args()
    claims = json.loads(CLAIMS.read_text())
    record = measure(SimpleNamespace(**vars(args)))
    checked(record, claims)
    if args.write:
        page = filled(PAGE.read_text(encoding="utf-8"), pages(record, claims))
        RECORD.write_text(encoded(record), encoding="utf-8")
        PAGE.write_text(page, encoding="utf-8")
    known = json.loads(RECORD.read_text())
    if record != known:
        changed = [f"{group}/{name}" for group in ("programs", "examples", "contracts")
                   for name in sorted(set(record[group]) | set(known.get(group, {})))
                   if record[group].get(name) != known.get(group, {}).get(name)]
        print(f"error: {RECORD.relative_to(REPO)} is out of date for {', '.join(changed[:8]) or 'its header'}\n"
              "Run this tool with --write and review the change.", file=sys.stderr)
        return 1
    print(f"source frontier: {sum(len(record[g]) for g in ('programs', 'examples', 'contracts'))} rows match the record")
    return 0


if __name__ == "__main__":
    sys.exit(main())
