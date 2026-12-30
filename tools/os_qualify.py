"""Recheck December commitments and optionally measure verified OS PIEs against the same inputs."""
import argparse
from collections import Counter
import contextlib
from functools import partial
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import os_block_commitments as blocks  # noqa: E402
import os_class_identity as identity  # noqa: E402
import os_class_state as state  # noqa: E402
import os_corpus as corpus  # noqa: E402
import os_dispatch as dispatch  # noqa: E402
import os_evidence as evidence  # noqa: E402
import os_state_updates as updates  # noqa: E402
from os_class_state import tag, word  # noqa: E402
from os_corpus import canonical, require, same  # noqa: E402


def parse(argv):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("cache", "oracle", "archived-compilers"):
        parser.add_argument("--" + name, type=Path, required=True)
    caches = dict(sierra="sierra", proofs="proofs", addresses="address-proofs", updates="updates", trie="trie")
    for name, folder in caches.items():
        parser.add_argument("--" + name, type=Path, help=f"default CACHE/{folder}")
    parser.add_argument("--pedersen-library", type=Path, help="optional pinned native Pedersen library")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--checkpoint", action="store_true", help="offline public checks only, no VM qualification")
    mode.add_argument("--pie", type=Path, nargs="+", help="verify each December PIE and require both VM gates")
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--starknet", help="archive RPC for live PIE boundaries only")
    parser.add_argument("--eth", action="append", default=[], help="archive RPC for live Core checks")
    parser.add_argument("--bracket-route", action="store_true",
                        help="check the Ethereum route before and after the whole VM sample")
    parser.add_argument("--require-complete", action="store_true", help="reject any missing builtin output")
    parser.add_argument("--report", type=Path, help="new JSON file, including when a gate fails")
    args = parser.parse_args(argv)
    if args.checkpoint and (args.runner or args.starknet or args.eth or args.bracket_route or args.require_complete):
        parser.error("VM options require --pie")
    if args.pie and not (args.runner and args.starknet and args.eth):
        parser.error("--pie requires --runner, --starknet and --eth")
    for name, folder in caches.items():
        if getattr(args, name) is None:
            setattr(args, name, args.cache / folder)
    if args.report and args.report.exists():
        parser.error("choose a new report path")
    return args


def files(args):
    """Only include the ranges of filenames consumed by the public stages."""
    for pin in (corpus.SNAPSHOT, corpus.BINDING, corpus.PIN, dispatch.PIN, corpus.SNAPSHOT.with_name("os-words.json")):
        yield "pins/" + pin.name, pin
    patterns = dict(cache=("*-starknet_*.json", "0x*.json.gz"), sierra=("0x*.json.gz",),
                    proofs=("[0-9]*.json", "proof-*.json"), addresses=("[0-9]*.json.gz",),
                    trie=("[0-9a-f]*.json.gz",),
                    updates=("[0-9]*.json.gz", "facts-*.json", "header-*.json", "slot-*.json.gz"))
    seen = set()
    for name, globs in patterns.items():
        directory = getattr(args, name)
        require(directory.is_dir() and directory.resolve() not in seen, "missing or reused cache directory")
        seen.add(directory.resolve())
        for pattern in globs:
            for path in directory.glob(pattern):
                yield name + "/" + path.name, path
    for release in state.ARCHIVED:
        yield "compiler/" + release, args.archived_compilers / f"starknet-sierra-compile-{release}"
    yield "oracle", args.oracle
    if args.pedersen_library:
        yield "pedersen_library", args.pedersen_library
    if args.runner:
        yield "runner", args.runner
    for i, path in enumerate(args.pie or []):
        yield f"pie/{i}", path


def stamp(path):
    require(path.is_file() and not path.is_symlink(), "expected a regular input file")
    s = path.stat()
    return s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns


class InputsChanged(ValueError):
    """The cache or a trusted executable changed during a run."""


class Inputs:
    """Retain content digests and check for edits or replacements between stages."""

    def __init__(self, args):
        self.args = args
        self.stamps = {}
        self.hashes = {}
        for name, path in files(args):
            self.stamps[name] = stamp(path)
            self.hashes[name] = evidence.digest(path)
        self.check()

    def check(self, *, rehash=False):
        try:
            current = dict(files(self.args))
            require(current.keys() == self.stamps.keys(), "changed input set")
            for name, path in current.items():
                if rehash:
                    require(evidence.digest(path) == self.hashes[name], "input bytes changed")
                require(stamp(path) == self.stamps[name], "input changed between checks")
        except (OSError, ValueError) as error:
            raise InputsChanged(str(error)) from error

    def summary(self):
        return dict(files=len(self.hashes), inputs_sha256=hashlib.sha256(canonical(self.hashes)).hexdigest(),
                    oracle_sha256=self.hashes["oracle"], runner_sha256=self.hashes.get("runner"),
                    pedersen_library_sha256=self.hashes.get("pedersen_library"))


def vm_classes(classes, selected):
    """Never grant the RPC singleton a skip marker when state selects a leaf."""
    result = classes.copy()
    same("state-selected class set", set(selected), {k for k, (old, _, _) in classes.items() if not old})
    for key, choice in selected.items():
        old, code, table = classes[key]
        singleton = len(code.heads) == 1
        same("class segmentation", choice["representation"], "rebuilt_leaf" if singleton else "inventory")
        if singleton:
            result[key] = old, code._replace(heads=()), table
    return result


def check_tx(memory, ptr, digest, tx, account):
    """new_syscalls.cairo TxInfo. Span comparisons include the length and all ordered felts."""
    require(isinstance(ptr, dispatch.Ptr), "invalid TxInfo pointer")
    same("V3 version", word(tx["version"]), 3)
    if tx["type"] == "INVOKE":
        same("authenticated sender", word(tx["sender_address"]), account)
        deployment = blocks.words(tx["account_deployment_data"])
    else:
        same("deployment transaction", tx["type"], "DEPLOY_ACCOUNT")
        # The account is the computed address. Constructor calldata belongs to the call.
        deployment = []
    expected = {0: 3, 1: account, 2: 0, 5: digest, 6: tag("SN_MAIN"),
                7: word(tx["nonce"]), 10: word(tx["tip"])}
    for i, name in ((13, "nonce"), (14, "fee")):
        expected[i] = ("L1", "L2").index(tx[name + "_data_availability_mode"])
    for offset, value in expected.items():
        same(f"TxInfo word {offset}", dispatch.felt(memory[ptr+offset]), value)
    bounds = []
    for name, label in (("l1_gas", "L1_GAS"), ("l2_gas", "L2_GAS"), ("l1_data_gas", "L1_DATA")):
        limit = tx["resource_bounds"][name]
        bounds.extend([tag(label), word(limit["max_amount"]), word(limit["max_price_per_unit"])])
    for offset, values in ((3, blocks.words(tx["signature"])), (8, bounds),
                           (11, blocks.words(tx["paymaster_data"])), (15, deployment),
                           (17, blocks.words(tx.get("proof_facts", [])))):
        start, end = memory[ptr+offset], memory[ptr+offset+1]
        size = dispatch.length(start, end)
        same(f"TxInfo length {offset}", size, len(values))
        for i, value in enumerate(values):
            same(f"TxInfo span {offset} word {i}", dispatch.felt(memory[start+i]), value)


def check_tx_frame(memory, site, digest, selector, transactions):
    ctx = memory[site.fp-3]
    require(isinstance(ctx, dispatch.Ptr), "invalid call context")
    info = memory[ctx+4]
    require(isinstance(info, dispatch.Ptr), "invalid execution info")
    same("context selector", dispatch.felt(memory[info+4]), selector)
    require(digest in transactions, "missing committed transaction")
    check_tx(memory, memory[info+1], digest, *transactions[digest])


class Observer(corpus.CheckClass):
    def __init__(self, classes, contexts, transactions, entries):
        super().__init__(classes, contexts)
        self.transactions, self.entries = transactions, entries
        self.tx_info_frames = 0

    def trace(self, stream, frames, memory):
        # The validated metadata places the first builtin, output, at segment 2.
        self.header = [dispatch.felt(memory[2, i]) for i in range(10)]
        first, last = self.header[2]+1, self.header[3]
        require(first <= last and first in self.entries and last in self.entries, "PIE outside transaction range")
        expected = ((call, entry) for n in range(first, last+1)
                    for call, entry in zip(self.dispatch[n], self.entries[n], strict=True))
        for frame, (call, entry) in zip(frames, expected, strict=True):
            check_tx_frame(memory, frame[0], call.transaction, word(entry[2]), self.transactions)
            self.tx_info_frames += 1
        super().trace(stream, frames, memory)


def checked_header(words, bounds, roots):
    first, last = bounds
    left, right = roots[first - 1], roots[last]
    expected = [state.global_root(left), state.global_root(right), first - 1, last,
                state.word(left["block_hash"]), state.word(right["block_hash"]), 0,
                state.word(json.loads(corpus.BINDING.read_bytes())["output"][7])]
    same("direct OS output", words[:8], expected)
    require(len(words) == 10 and all(x in (0, 1) for x in words[8:]), "invalid DA or full output flag")
    return {first - 1: hex(expected[0]), last: hex(expected[1])}


def read_route(args, previous=None):
    """Fresh observations across every provider. Only accepted in the enclosing qualification."""
    import os_upgrade

    job = argparse.Namespace(action="inspect", historical=False, eth=args.eth, finalized=True, pie=None)
    result = evidence.run(job)
    same("route program snapshot", result["snapshot"], json.loads(corpus.SNAPSHOT.read_bytes()))
    checks = result["core_checks"]
    require(checks and len(checks) == len(args.eth), "missing Ethereum observation")
    head = checks[0]["route"]["head"]
    os_upgrade.canonical_head(head)
    for index, (url, row) in enumerate(zip(args.eth, checks, strict=True)):
        same("common verifier route", row["route"], checks[0]["route"])
        if previous is None:
            continue
        before = previous[index]
        same("archived checkpoint", row["archive"], before["archive"])
        # Each provider must still see its original finalized block and
        # the common opening anchor as canonical, even at a later height.
        require(row["finalized"]["height"] >= before["finalized"]["height"], "finalized height regressed")
        call = partial(evidence.snapshot.rpc, url)
        for first, last in ((before["finalized"], row["finalized"]),
                            (before["route"]["head"], head)):
            require(last["height"] >= first["height"], "route height regressed")
            os_upgrade.common_head([first, last], [call, call])
    return checks


def verify_pie(args, index, inputs, roots, entries, classes, contexts, transactions, covered):
    observer = Observer(classes, contexts, transactions, entries)
    job = argparse.Namespace(action="verify", historical=False, lean=True, finalized=not args.bracket_route,
                             runner=args.runner, starknet=args.starknet, eth=[] if args.bracket_route else args.eth,
                             pie=args.pie[index], require_complete=args.require_complete, observe_class=observer)
    checked, observed = set(), []

    def account(summary, calls):
        require(not observed, "more than one replay for a PIE")
        boundaries = checked_header(observer.header, summary["blocks"], roots)
        corpus.account(summary, calls, boundaries, entries, checked)
        observed.append(summary)

    row = evidence.run(job, account)
    summary = row["replay"]
    require(checked and covered.isdisjoint(checked), "missing or overlapping replay")
    same("accounted replay", summary, observed[0])
    same("program snapshot", row["snapshot"], json.loads(corpus.SNAPSHOT.read_bytes()))
    summary["output_header"] = [hex(x) for x in observer.header]
    same("PIE digest", row["archive"]["sha256"], inputs.hashes[f"pie/{index}"])
    same("runner digest", row["runner_sha256"], inputs.hashes["runner"])
    same("verified program", state.word(summary["program_hash"]), state.word(row["snapshot"]["os"]))
    same("verified steps", summary["lean_steps"], summary["steps"])
    same("TxInfo frame count", observer.tx_info_frames, summary["calls"])
    summary["tx_info_frames"] = observer.tx_info_frames
    summary.update(observer.totals(summary["calls"], summary["blocks"]))
    covered.update(checked)
    return row


def measure(rows, covered):
    totals, outcomes = Counter(), Counter()
    for row in rows:
        replay = row["replay"]
        outcomes.update(replay["outcomes"])
        for key in ("calls", "tx_info_frames", "steps", "checks", "contract_syscalls", "library_syscalls",
                    "deployments", "replacements"):
            totals[key] += replay[key]
    totals["blocks"] = len(covered)
    volume = totals["blocks"] >= 100 and totals["calls"] >= 10_000
    branches = True
    try:
        corpus.require_branches(totals, outcomes)
    except ValueError:
        branches = False
    return dict(totals=totals, outcomes=outcomes, volume=volume, branches=branches)


def run(args):
    gates = dict.fromkeys(("inputs", "inventory", "dispatch", "commitments", "state_updates",
                           "classes", "addresses", "verified_pies", "volume", "branches", "unchanged"), "not_run")
    report = dict(schema="hc.os.qualify.v1", mode="checkpoint" if args.checkpoint else "live",
                  gates=gates, status="failed", vm_qualified=False, deployment_correspondence="open",
                  owner_review="open", modular_contract_coverage="excluded", finished_call_premises="open")
    stage = "inputs"
    try:
        inputs = Inputs(args)
        report["inputs"] = inputs.summary()
        gates[stage] = "passed"

        stage = "inventory"
        checked = identity.checked_inventory(args.cache)
        height, classes, entries = checked
        report[stage] = json.loads(corpus.PIN.read_bytes())
        inputs.check()
        gates[stage] = "passed"

        stage = "dispatch"
        contexts = dispatch.inventory(args.cache, entries, corpus.PHASES)
        report[stage] = dispatch.summary(contexts)
        inputs.check()
        gates[stage] = "passed"

        stage = "commitments"
        diffs, transactions = {}, {} if args.pie else None
        report[stage] = blocks.verify(args.cache, args.updates, None, None, checked=checked,
                                      diffs_out=diffs, txs_out=transactions)
        roots = state.boundaries(args.cache, args.proofs, None)
        same("last authenticated height", max(roots), height)
        inputs.check()
        gates[stage] = "passed"

        stage = "state_updates"
        compress = updates.pedersen(args.pedersen_library)
        report[stage] = updates.transition(args.trie, roots, diffs, compress, None)
        del diffs
        inputs.check()
        gates[stage] = "passed"

        stage = "classes"
        options = argparse.Namespace(cache=args.cache, sierra=args.sierra, oracle=args.oracle,
                                     proofs=args.proofs, archived_compilers=args.archived_compilers,
                                     rebuild_all=True, addresses=None, starknet=None)
        result = state.verify_classes(options, checked, roots)
        report["identity"] = result["inventory"]
        report[stage] = result["summary"]
        selected = vm_classes(classes, result["classes"])
        inputs.check()
        gates[stage] = "passed"

        stage = "addresses"
        report[stage] = dict(legacy_identifiers=state.verify_legacy(args.cache, classes),
                             **state.verify_addresses(args.addresses, entries, classes, roots, None,
                                                      compress=compress))
        inputs.check()
        gates[stage] = "passed"

        if args.pie:
            stage = "verified_pies"
            covered, rows = set(), []
            report["evidence"] = rows
            report["require_complete"] = args.require_complete
            if args.bracket_route:
                report["route"] = {"before": read_route(args)}
                inputs.check()
            for i in range(len(args.pie)):
                rows.append(verify_pie(args, i, inputs, roots, entries, selected, contexts, transactions, covered))
                inputs.check()
            if args.bracket_route:
                report["route"]["after"] = read_route(args, report["route"]["before"])
            gates[stage] = "passed"
            report["vm"] = measure(rows, covered)
            for key in ("volume", "branches"):
                gates[key] = "passed" if report["vm"][key] else "failed"

        stage = "unchanged"
        inputs.check(rehash=True)
        gates[stage] = "passed"
        if args.checkpoint:
            report["status"] = "public_checkpoint"
        elif all(value == "passed" for value in gates.values()):
            report.update(status="vm_sample_passed", vm_qualified=True)
    except Exception as error:
        gates[stage] = "failed"
        if isinstance(error, InputsChanged):
            gates["unchanged"] = "failed"
        # Exceptions from live RPCs may contain endpoint credentials.
        report["error"] = dict(stage=stage, kind=type(error).__name__)
    return report


def main(argv):
    args = parse(argv)
    with contextlib.redirect_stdout(sys.stderr):
        report = run(args)
    data = json.dumps(report, sort_keys=True, indent=2)
    if args.report:
        with args.report.open("x", encoding="utf-8") as out:
            print(data, file=out)
    print(data)
    return int(report["status"] == "failed")


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
