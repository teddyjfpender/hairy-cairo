"""Measure the December Core update from Starknet RPC. PIE checks are a separate, explicit step."""
import argparse
import base64
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import sys
from typing import NamedTuple
import urllib.request

sys.path.insert(0, str(Path(__file__).resolve().parent))
import os_dispatch  # noqa: E402
import check_os_replay as replay  # noqa: E402
from check_os_snapshot import SNAPSHOT, rpc, same  # noqa: E402

PIN = SNAPSHOT.with_name("os-corpus.json")
BINDING = SNAPSHOT.with_name("os-binding.json")
METHODS = ("starknet_getBlockWithReceipts", "starknet_traceBlockTransactions")
KINDS = ("EXTERNAL", "L1_HANDLER", "CONSTRUCTOR")
# transaction_impls.cairo executes the DEPLOY_ACCOUNT constructor before
# __validate_deploy__. Constructors nested under INVOKE retain their own call order.
PHASES = ("constructor_invocation", "validate_invocation", "execute_invocation",
          "function_invocation", "fee_transfer_invocation")
ACCEPTED = ("ACCEPTED_ON_L1", "ACCEPTED_ON_L2")
PRIME = 2**251 + 17*2**192 + 1
CASM_RET = 0x208b7fff7fff7ffe  # compiled_class.cairo, immediately after the hashed body.
HISTORY = SNAPSHOT.with_name("os-corpus-history.json")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def felt(word):
    n = int(word, 16)
    require(0 <= n < PRIME, "word outside the Cairo field")
    return hex(n)


def batch(url, queries):
    # The RPC can return the results in any order. Only a complete, unique set of IDs is valid.
    data = [dict(jsonrpc="2.0", method=m, params=p, id=i) for i, (m, p) in enumerate(queries)]
    req = urllib.request.Request(url, canonical(data), {"Content-Type": "application/json",
                                                         "User-Agent": "hairy-cairo-os-check/1"})
    with urllib.request.urlopen(req, timeout=90) as stream:
        answers = json.load(stream)
    require(isinstance(answers, list) and len(answers) == len(queries), "incomplete RPC batch")
    ordered = sorted(answers, key=lambda row: row["id"])
    for i, item in enumerate(ordered):
        require(item["id"] == i and item.get("result") is not None and "error" not in item,
                f"missing RPC answer for {queries[i][0]}")
    return [item["result"] for item in ordered]


def capture(url, cache, parent, last):
    cache.mkdir(exist_ok=True, parents=True)
    same("network", felt(rpc(url, "starknet_chainId", [])), hex(int.from_bytes(b"SN_MAIN", "big")))
    initial = rpc(url, "starknet_getBlockWithTxHashes", [{"block_number": parent}])
    (cache / f"{parent}-starknet_getBlockWithTxHashes.json").write_bytes(canonical(initial))
    for start in range(parent+1, last+1, 20):
        jobs = [(n, m) for n in range(start, min(start+20, last+1)) for m in METHODS
                if not (cache / f"{n}-{m}.json").exists()]
        if not jobs:
            continue
        replies = batch(url, [(m, [{"block_number": n}]) for n, m in jobs])
        for (n, m), result in zip(jobs, replies, strict=True):
            (cache / f"{n}-{m}.json").write_bytes(canonical(result))


def code_digest(words):
    digest = hashlib.sha256()
    for word in words:
        require(type(word) is int and 0 <= word < PRIME, "not a bytecode word")
        digest.update(word.to_bytes(32, "big"))
    return digest.hexdigest()


class Code(NamedTuple):
    digest: str
    length: int
    # Store only the boundaries and the original head word of each skippable segment.
    heads: tuple


def class_code(words, lengths):
    """Support the flat RPC segment vectors in this inventory. No inferred split points."""
    heads = []
    if lengths is not None:
        require(isinstance(lengths, list) and lengths and all(type(n) is int for n in lengths),
                "unsupported segment lengths")
        # Some archive responses encode absent segmentation as [0]. Check the entire body.
        if lengths != [0]:
            pos = 0
            for size in lengths:
                require(0 < size <= len(words) - pos, "invalid segment length")
                heads.append((pos, size, int(words[pos], 16)))
                pos += size
            same("segment sum", pos, len(words))
    return Code(code_digest(int(word, 16) for word in words), len(words), tuple(heads))


def class_table(casm):
    """Record the compiler-provided order and bytecode. An RPC result is not a class certificate."""
    points = {}
    legacy = "legacy" in casm
    if legacy:
        casm = casm["legacy"]
        require("program" in casm and "sierra_program" not in casm, "invalid legacy response")
        program = json.loads(gzip.decompress(base64.b64decode(casm["program"], validate=True)))
        code = program["data"]
    else:
        code = casm["bytecode"]
    for mode, key in enumerate(KINDS):
        for row in casm["entry_points_by_type"][key]:
            identity = mode, felt(row["selector"])
            require(identity not in points, "duplicate entry in CASM")
            offset = int(row["offset"], 16) if legacy else row["offset"]
            require(type(offset) is int and 0 <= offset < len(code), "entry offset outside bytecode")
            names = program["builtins"] if legacy else row["builtins"]
            require(isinstance(names, list) and all(isinstance(n, str) for n in names),
                    "invalid CASM builtin names")
            points[identity] = offset, tuple(names)
    return legacy, class_code(code, None if legacy else casm.get("bytecode_segment_lengths")), points


def pull_classes(url, cache, hashes, last):
    """Fetch by class hash. Only count a legacy class after an explicit getClass response."""
    for name in sorted(hashes):
        path = cache / f"{name}.json.gz"
        if path.exists():
            continue
        try:
            casm = rpc(url, "starknet_getCompiledCasm", [name])
        except ValueError:
            source = rpc(url, "starknet_getClass", [{"block_number": last}, name])
            require("program" in source and "sierra_program" not in source, f"missing CASM for {name}")
            casm = {"legacy": source}
        path.write_bytes(gzip.compress(canonical(casm), mtime=0))


def invocation(node, phase, depth, count, entries):
    """A revert-only response neither demonstrates an OS invocation nor proves it was skipped."""
    if "revert_reason" in node:
        require(set(node) == {"revert_reason"} and phase in ("execute_invocation", "function_invocation")
                and depth == 0 and isinstance(node["revert_reason"], str), "invalid revert-only record")
        count["revert_only"] += 1
        return
    mode = KINDS.index(node["entry_point_type"])
    kind = node["call_type"]
    require(kind in ("CALL", "DELEGATE"), "unrecognized invocation kind")
    require(type(node["is_reverted"]) is bool, "missing invocation status")
    count["invocations"] += 1
    count["nested"] += int(depth > 0)
    count["reverted_nodes"] += int(node["is_reverted"])
    count[kind] += 1
    count[KINDS[mode]] += 1
    entries.append((felt(node["class_hash"]), mode, felt(node["entry_point_selector"]),
                    phase, kind, depth, node["is_reverted"], felt(node["contract_address"])))
    for child in node["calls"]:
        invocation(child, phase, depth+1, count, entries)


def block_observations(block, traces, n, parent, seen):
    same("block number", block["block_number"], n)
    same("parent hash", felt(block["parent_hash"]), parent)
    same("protocol version", block["starknet_version"], "0.14.4")
    require(block["status"] in ACCEPTED, "unaccepted block")
    same("receipt count", len(block["transactions"]), block["transaction_count"])
    same("trace count", len(traces), len(block["transactions"]))
    rows, count = [], Counter(blocks=1)
    for pair, trace in zip(block["transactions"], traces, strict=True):
        tx, receipt, root = pair["transaction"], pair["receipt"], trace["trace_root"]
        key = felt(receipt["transaction_hash"])
        require(key not in seen, "repeated transaction")
        seen.add(key)
        same("ordered transaction hash", felt(trace["transaction_hash"]), key)
        if "transaction_hash" in tx:
            same("transaction hash", felt(tx["transaction_hash"]), key)
        same("receipt type", tx["type"], receipt["type"])
        same("trace type", root["type"], receipt["type"])
        require(receipt["finality_status"] in ACCEPTED, "unaccepted receipt")
        status = receipt["execution_status"]
        require(status in ("SUCCEEDED", "REVERTED"), "unknown receipt result")
        count["transactions"] += 1
        count[status] += 1
        count["tx_" + receipt["type"]] += 1
        entries = []
        require(all(k in PHASES for k in root if k.endswith("_invocation")), "unknown trace phase")
        for phase in PHASES:
            if root.get(phase) is None:
                continue
            node = root[phase]
            require(status == "REVERTED" or "revert_reason" not in node, "revert marker on successful transaction")
            if "revert_reason" not in node:
                count[phase] += 1
            invocation(node, phase, 0, count, entries)
        count["class_replacements"] += len(root["state_diff"]["replaced_classes"])
        rows.append((key, receipt["type"], status, entries))
    return count, rows


def inventory(cache, header, *, reverted=None):
    """Match the header of one Core output and all intermediate parent links."""
    before, after, parent, last, old_hash, new_hash = header[:6]
    start = json.loads((cache / f"{parent}-starknet_getBlockWithTxHashes.json").read_bytes())
    same("initial block", start["block_number"], parent)
    same("initial hash", felt(start["block_hash"]), hex(old_hash))
    same("initial root", felt(start["new_root"]), hex(before))
    pointer, count, digest = hex(old_hash), Counter(), hashlib.sha256()
    roots, entries, examples, seen = {parent: hex(before)}, {}, {}, set()
    for n in range(parent+1, last+1):
        block, traces = [json.loads((cache / f"{n}-{m}.json").read_bytes()) for m in METHODS]
        totals, rows = block_observations(block, traces, n, pointer, seen)
        for k, value in totals.items():
            if value:
                examples.setdefault(k, n)
        if reverted is not None and totals["REVERTED"]:
            reverted.add(n)
        count.update(totals)
        pointer, roots[n] = felt(block["block_hash"]), felt(block["new_root"])
        entries[n] = [entry for _, _, _, events in rows for entry in events]
        digest.update(canonical([n, pointer, roots[n], rows]) + b"\n")
    same("final hash", pointer, hex(new_hash))
    same("final root", roots[last], hex(after))
    return dict(schema=2, chain="SN_MAIN", version="0.14.4", first=parent+1, last=last,
                core_output=[hex(w) for w in header[:7]], observations_sha256=digest.hexdigest(),
                rpc_totals=dict(count), first_examples=examples), roots, entries


def read_classes(cache, hashes):
    classes = {}
    for name in sorted(hashes):
        casm = json.loads(gzip.decompress((cache / f"{name}.json.gz").read_bytes()))
        classes[name] = class_table(casm)
    return classes


def entry(table, legacy, mode, selector):
    # Only a legacy first selector of zero is a fallback.
    if legacy and (mode, selector) not in table:
        selector = next((s for k, s in table if k == mode), None)
        require(selector == "0x0", "missing legacy entry and fallback")
    require((mode, selector) in table, "entry missing in class")
    return table[mode, selector]


def class_inventory(entries, classes):
    digest, counts, slots, examples = hashlib.sha256(), Counter(), Counter(), {}
    for name, (legacy, code, table) in sorted(classes.items()):
        digest.update(canonical([name, legacy, code, sorted(table.items())]) + b"\n")
        counts["legacy_classes" if legacy else "casm_classes"] += 1
    for n, events in entries.items():
        for name, mode, selector, *_ in events:
            legacy, _, table = classes[name]
            if legacy:
                examples.setdefault("legacy", n)
            _, names = entry(table, legacy, mode, selector)
            counts["matched_legacy_nodes" if legacy else "matched_casm_nodes"] += 1
            if not names:
                counts["no_builtin_nodes"] += 1
                examples.setdefault("no_builtins", n)
            slots.update(names)
    return dict(classes_sha256=digest.hexdigest(), rpc_classes=dict(counts),
                declared_slots=dict(slots), class_examples=examples)


def operand(memory, pc, ap, fp):
    """The standard op1 address of a VM-accepted instruction, before relocation.

    See cairo-vm 3.2.0, decoding/decoder.rs and context/run_context.rs.
    Both dst and op0 always address the execution segment. Only an immediate
    or dereferenced op0 can point into a separate bytecode segment.
    """
    word = memory[pc]
    require(type(word) is int, "non-integer instruction")
    flags = word >> 48
    source = (flags >> 2) & 7
    off = ((word >> 32) & 65535) - 32768
    if source == 1:
        require(off == 1, "invalid immediate offset")
        return pc+1
    if source in (2, 4):
        return replay.Ptr(1, (fp if source == 2 else ap) + off)
    require(source == 0, "invalid op1 source")
    at = (fp if flags & 2 else ap) + ((word >> 16) & 65535) - 32768
    require(at >= 0, "invalid op0 address")
    base = memory[replay.Ptr(1, at)]
    require(isinstance(base, replay.Ptr) and base.offset+off >= 0, "invalid op1 pointer")
    return base+off


class CheckClass:
    """Bind each entry, its executed PCs and the loaded words to an RPC class."""

    def __init__(self, classes, dispatch=None):
        self.dispatch = dispatch
        self.actual = []
        self.classes = classes
        self.regions = set()
        self.bounds = []
        self.visited = {}
        self.code_operands = 0
        self.steps = 0
        self.markers = 0
        self.calls = 0

    def trace(self, stream, frames, memory):
        """Collect PC bounds and the union of accesses across all calls, before checking a head."""
        if self.dispatch is not None:
            self.actual = [os_dispatch.frame(memory, *row[:3]) for row in frames]
        with memoryview(stream) as view:
            self._trace(view, frames, memory)

    def _trace(self, view, frames, memory):
        size = replay.REGS.size
        self.visited = {start.pc.segment: set() for _, start, *_ in frames}
        require(not ({0, 1} & self.visited.keys()), "class in program or execution segment")
        for _, start, end, *_ in frames:
            lo = hi = start.pc.offset
            seen = self.visited[start.pc.segment]
            for seg, pc, ap, fp in replay.REGS.iter_unpack(view[size*start.index:size*end.index]):
                require(seg == start.pc.segment, "call changed code segment")
                lo, hi = min(lo, pc), max(hi, pc)
                seen.add(pc)
                target = operand(memory, replay.Ptr(seg, pc), ap, fp)
                if target.segment in self.visited:
                    self.visited[target.segment].add(target.offset)
                    self.code_operands += 1
                self.steps += 1
            self.bounds.append((start.pc, lo, hi))

    def words(self, memory, code, expected):
        # In both class-hash implementations the first felt of a skipped segment is -1.
        # Normalize only if no contract PC or standard operand referenced this segment.
        heads = {pos: (size, original) for pos, size, original in expected.heads}
        visited = self.visited[code.segment]
        for i in range(expected.length):
            word = memory[code+i]
            if i in heads and word == PRIME-1:
                size, original = heads[i]
                require(visited.isdisjoint(range(code.offset+i, code.offset+i+size)),
                        "instruction or operand in skipped segment")
                self.markers += 1
                word = original
            yield word

    def __call__(self, memory, key, old, mode, selector, offset, slots, code, length):
        require(hex(key) in self.classes, "OS class absent from RPC inventory")
        legacy, expected, table = self.classes[hex(key)]
        same("VM class format", old, legacy)
        same("VM entry offset and builtin order", (offset, slots), entry(table, legacy, mode, hex(selector)))
        same("VM class length", length, expected.length)
        require(self.calls < len(self.bounds), "missing PC window")
        start, lo, hi = self.bounds[self.calls]
        same("VM entry PC", code+offset, start)
        end = code.offset+length
        require(code.offset <= lo <= hi < end+int(not old), "executed PC outside class")
        if hi == end:
            same("OS-appended ret", memory[code+length], CASM_RET)
            require(isinstance(memory[code+length+1], replay.Ptr), "missing builtin costs pointer")
        region = key, code, length
        if region not in self.regions:
            same("VM class words", code_digest(self.words(memory, code, expected)), expected.digest)
            self.regions.add(region)
        self.calls += 1

    def totals(self, calls, blocks=None):
        same("class checks", self.calls, calls)
        same("PC windows", len(self.bounds), calls)
        result = dict(class_regions=len(self.regions), class_steps=self.steps, skip_markers=self.markers,
                      code_segment_operands=self.code_operands)
        if self.dispatch is not None:
            result["dispatch"] = os_dispatch.compare(self.dispatch, blocks, self.actual)
        return result


def account(summary, identity, roots, entries, covered):
    """Count disjoint windows only. Compare invocation identities independently of outcome."""
    first, last = summary["blocks"]
    require(first <= last and first-1 in roots and last in roots, "PIE outside pinned range")
    window = range(first, last+1)
    require(covered.isdisjoint(window), "overlapping PIE ranges")
    same("first PIE root", summary["initial_root"], roots[first-1])
    same("last PIE root", summary["final_root"], roots[last])
    same("PIE call count", len(identity), summary["calls"])
    same("PIE row count", summary["checks"], len(replay.WIDTH)*len(identity))
    observed = [(hex(key), mode, hex(selector)) for (key, mode, selector, _), *_ in identity]
    reported = [row[:3] for n in window for row in entries[n]]
    # No dropping calls or manufacturing matches for receipt-only events. This conservative
    # comparison may reject a legitimate execution when an RPC trace omits a branch.
    same("VM and RPC invocation counts", len(observed), len(reported))
    for i, (a, b) in enumerate(zip(observed, reported, strict=True)):
        same(f"VM and RPC invocation {i}", a, b)
    covered.update(window)


def bake_plan(entries, roots, count=100):
    """Pick high-volume singleton inputs deterministically. No VM call count is inferred."""
    selected = sorted(entries, key=lambda n: (-len(entries[n]), n))[:count]
    return [dict(block=n, before=roots[n-1], after=roots[n], rpc_nodes=len(entries[n])) for n in selected]


PLAN_MODES = ("dense", "no-reverts", "pilot", "all")


def generation_plan(program, entries, roots, reverted, mode):
    """Derive plan membership from the checked block observations, never a saved list."""
    require(mode in PLAN_MODES, "unknown plan mode")
    candidates = {k: v for k, v in entries.items() if v}
    count = 100
    if mode in ("no-reverts", "pilot"):
        candidates = {k: v for k, v in candidates.items() if k not in reverted}
    require(candidates, "no nonempty candidate blocks")
    if mode == "pilot":
        n = min(candidates, key=lambda k: (len(candidates[k]), len({r[0] for r in candidates[k]}), k))
        candidates = {n: candidates[n]}
    if mode == "all":
        count = len(candidates)
    plan = dict(profile="RPC candidates only", os=hex(program), inputs=bake_plan(candidates, roots, count))
    if mode != "dense":  # Retain byte-for-byte compatibility with existing plans.
        plan["mode"] = mode
    return plan


def historical_classes(args):
    """A separate regression fixture. Never mix historical VM counts into the candidate profile."""
    pin = json.loads(HISTORY.read_text())
    keys = pin["class_hashes"]
    if args.starknet:
        args.cache.mkdir(exist_ok=True, parents=True)
        pull_classes(args.starknet, args.cache, keys, pin["blocks"][1])
    classes = read_classes(args.cache, keys)
    same("historical class inventory", class_inventory({}, classes)["classes_sha256"], pin["classes_sha256"])
    first, last = pin["blocks"]
    heights = range(first, last+1)
    if args.starknet:
        for n in heights:
            path = args.cache / f"{n}-{METHODS[1]}.json"
            if not path.exists():
                path.write_bytes(canonical(rpc(args.starknet, METHODS[1], [{"block_number": n}])))
    dispatch = os_dispatch.inventory(args.cache, heights, PHASES, pin["dispatch"])
    observer = CheckClass(classes, dispatch)
    run = argparse.Namespace(historical=True, runner=args.runner, observe_class=observer,
                             starknet=args.starknet, eth=[])
    summary, identity = replay.audit(args.historical_classes, run)
    summary.update(observer.totals(summary["calls"], summary["blocks"]))
    summary["calls_per_class"] = dict(Counter(hex(row[0][0]) for row in identity))
    for key in ("sha256", "blocks", "calls", "class_steps", "class_regions", "skip_markers",
                "code_segment_operands", "calls_per_class"):
        same("historical " + key, summary[key], pin[key])
    print(json.dumps(summary, sort_keys=True))


def missing_branches(totals, outcomes):
    """Name absent execution cases independently of block and call counts."""
    missing = [key for key in ("returned", "failed", "legacy", "no_slots") if not outcomes.get(key)]
    missing += [key for key in ("contract_syscalls", "library_syscalls", "deployments", "replacements")
                if not totals.get(key)]
    return missing


def remaining(totals, outcomes):
    """Minimum additional distinct blocks and calls, with all still absent cases."""
    return dict(blocks=max(0, 100 - totals["blocks"]), calls=max(0, 10_000 - totals["calls"]),
                cases=missing_branches(totals, outcomes))


def require_branches(totals, outcomes):
    """Demand nonempty evidence for each named observable branch."""
    missing = missing_branches(totals, outcomes)
    require(not missing, "missing VM cases " + ", ".join(missing))


def replay_corpus(args, roots, entries, classes, dispatch):
    for url in args.eth:
        replay.check_core(url, False)
    totals, covered, outcomes = Counter(), set(), Counter()
    for path in args.pie:
        observer = CheckClass(classes, dispatch)
        run = argparse.Namespace(historical=False, runner=args.runner, observe_class=observer,
                                 starknet=args.starknet, eth=args.eth)
        if args.verify:
            import os_evidence
            run.action, run.lean, run.pie = "verify", True, path
            run.finalized, run.require_complete = args.finalized, args.require_complete
            evidence = os_evidence.run(run, lambda obs, calls: account(obs, calls, roots, entries, covered))
            summary = evidence.pop("replay")
            summary["evidence"] = evidence
        else:
            summary, identity = replay.audit(path, run)
            account(summary, identity, roots, entries, covered)
        summary.update(observer.totals(summary["calls"], summary["blocks"]))
        outcomes.update(summary["outcomes"])
        for key in ("calls", "steps", "checks", "contract_syscalls", "library_syscalls",
                    "deployments", "replacements"):
            totals[key] += summary[key]
        totals["changed_observations_rejected"] += sum(summary["rejected"].values())
        print(json.dumps(summary, sort_keys=True))
    totals["blocks"] = len(covered)
    needed = remaining(totals, outcomes)
    print(json.dumps(dict(vm=totals, outcomes=outcomes, remaining=needed), sort_keys=True))
    if args.require_branches:
        require_branches(totals, outcomes)
    if args.require_volume:
        require(needed["blocks"] == needed["calls"] == 0, "below VM sample target")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True, help="local RPC records outside the repository")
    parser.add_argument("--starknet", help="mainnet RPC 0.10 for missing records or PIE boundary checks")
    parser.add_argument("--eth", action="append", default=[], help="Ethereum archive RPC for PIE mode")
    parser.add_argument("--plan", type=Path, help="write candidate singleton inputs for an external producer")
    parser.add_argument("--plan-mode", choices=PLAN_MODES, help="default dense, see docs/spec/os-generate.md")
    parser.add_argument("--runner", type=Path, help="upstream VM runner for PIE mode")
    parser.add_argument("--pie", type=Path, nargs="+", help="check these candidate PIEs after validating the corpus")
    parser.add_argument("--historical-classes", type=Path, help="only check the pinned September class sample")
    parser.add_argument("--require-volume", action="store_true", help="require 100 blocks and 10,000 VM calls")
    parser.add_argument("--require-branches", action="store_true", help="require all observable VM cases")
    parser.add_argument("--verify", action="store_true", help="also run all stages of hc os verify on each PIE")
    parser.add_argument("--finalized", action="store_true", help="compare current finalized Core getters")
    parser.add_argument("--require-complete", action="store_true", help="reject sparse builtin output")
    args = parser.parse_args()
    if (args.verify or args.require_branches) and not args.pie:
        parser.error("verification and branch checks require December PIEs")
    if (args.finalized or args.require_complete) and not args.verify:
        parser.error("--finalized and --require-complete require --verify")
    if args.plan_mode and not args.plan:
        parser.error("--plan-mode requires --plan")
    if args.historical_classes:
        if not args.runner or args.pie or args.require_volume or args.plan or args.eth:
            parser.error("--historical-classes requires --runner and excludes December options")
        historical_classes(args)
        return
    if args.pie and not (args.runner and args.eth and args.starknet):
        parser.error("PIEs require --runner, --eth and --starknet")
    if not args.pie and (args.require_volume or args.runner or args.eth):
        parser.error("VM flags require --pie")
    header = [int(x, 16) for x in json.loads(BINDING.read_text())["output"][:7]]
    same("Core OS", header[6], int(json.loads(SNAPSHOT.read_text())["os"], 16))
    if args.starknet:
        capture(args.starknet, args.cache, header[2], header[3])
    reverted = set()
    manifest, roots, entries = inventory(args.cache, header, reverted=reverted)
    hashes = {row[0] for block in entries.values() for row in block}
    if args.starknet:
        pull_classes(args.starknet, args.cache, hashes, header[3])
    classes = read_classes(args.cache, hashes)
    manifest.update(class_inventory(entries, classes))
    same("December RPC corpus", manifest, json.loads(PIN.read_text()))
    dispatch = os_dispatch.inventory(args.cache, entries, PHASES)
    print(json.dumps(dict(manifest, dispatch=os_dispatch.summary(dispatch)), sort_keys=True))
    if args.plan:
        plan = generation_plan(header[6], entries, roots, reverted, args.plan_mode or "dense")
        with args.plan.open("x", encoding="utf-8") as out:
            json.dump(plan, out, indent=2, sort_keys=True)
            out.write("\n")
    if args.pie:
        replay_corpus(args, roots, entries, classes, dispatch)
    else:
        print("RPC evidence only. No PIE or inner proof checked.")


if __name__ == "__main__":
    main()
