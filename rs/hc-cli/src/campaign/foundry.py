"""Replay complete snforge tests with a replacement class in an unedited test workspace."""

import json
import os
import re
import shlex
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

from history import atomic, digest, require
from measure import ORACLE, SCARB, copy, identity, interface, run

FORGE = os.getenv("HC_SNFORGE", "snforge")


def frames(trace):
    for child in trace["nested_calls"]:
        if "EntryPointCall" in child:
            frame = child["EntryPointCall"]
            yield frame
            yield from frames(frame)


def captured(root, groups, contract, raw, expected_hash):
    """Pair each display with its own trace in preorder, including other contracts."""
    indexed = {}
    for p in root.rglob("snfoundry_trace/*.json"):
        require(p.stem not in indexed, "ambiguous Foundry trace")
        indexed[p.stem] = p
    out = {}
    for name, rows in groups.items():
        k = name.replace("::", "_")
        require(k in indexed, "missing trace for " + name)
        trace = json.loads(indexed[k].read_bytes())
        target = 0
        for row, frame in zip(rows, frames(trace), strict=True):
            ep = frame["entry_point"]
            require(
                row["contract name"] == ep["contract_name"]
                and row["name"] == ep["function_name"]
                and int(row["contract address"], 0) == int(ep["contract_address"], 0),
                "display/trace mismatch",
            )
            if ep["contract_name"] == contract:
                actual = Path(
                    frame["cairo_execution_info"]["source_sierra_path"]
                ).resolve()
                require(
                    actual.is_relative_to(root)
                    and actual.read_bytes() == raw
                    and int(ep["class_hash"], 0) == expected_hash,
                    "replacement class was not executed",
                )
                target += 1
            row["abi_words"] = ep["calldata_len"]
            row["event_sizes"] = ep["events_summary"]
            row["l1"] = frame["used_l1_resources"]
            row["selector"] = ep["entry_point_selector"]
            for key in (
                "events",
                "call result",
                "calldata",
                "caller address",
                "L2 gas",
                "call type",
            ):
                require(key in row, "missing " + key)
        require(target, "no calls to " + contract)
        out[name] = rows
    require(out, "no tests captured")
    return out


class Harness:
    def __init__(self, project, contract):
        require(re.fullmatch(r"[a-zA-Z_]\w*", contract), "invalid contract")
        self.contract = contract
        self.root = project.root.parent / "foundry"
        copy(project.root, self.root)
        self.member = self.root / project.member.relative_to(project.root)
        self.key = [
            project.key,
            identity(FORGE),
            contract,
            digest(Path(__file__).read_bytes()),
        ]
        self.seconds = 0
        self.candidate = self.root.parent / "replacement.json"
        self.wrapper = self.root.parent / "scarb-replay"
        real = shutil.which(SCARB)
        require(real, "missing scarb")
        self.wrapper.write_text(f"""#!/bin/sh
set -eu
{shlex.quote(real)} "$@"
find {shlex.quote(str(self.root))} -name '*_{contract}.test.contract_class.json' -exec cp {shlex.quote(str(self.candidate))} '{{}}' \\;
""")
        self.wrapper.chmod(0o700)

    def replay(self, raw, filter_, exact):
        from discovery import tests

        for p in self.root.rglob("snfoundry_trace/*.json"):
            p.unlink()
        atomic(self.candidate, raw)
        expected = int(run(ORACLE, "class-hash", self.candidate).strip(), 0)
        doc = json.loads(raw)
        if doc.get("sierra_program_debug_info") is None:
            doc["sierra_program_debug_info"] = {
                "type_names": [],
                "libfunc_names": [],
                "user_func_names": [],
            }
            raw = json.dumps(doc).encode()
            atomic(self.candidate, raw)
            require(
                int(run(ORACLE, "class-hash", self.candidate).strip(), 0) == expected,
                "debug names changed class hash",
            )
        args = [
            FORGE,
            "test",
            *([filter_] if filter_ else []),
            *(["--exact"] if exact else []),
            "--trace-verbosity",
            "detailed",
            "--save-trace-data",
            "--color",
            "never",
            "--fuzzer-seed",
            "424242",
        ]
        proc = subprocess.run(
            args,
            cwd=self.member,
            capture_output=True,
            check=False,
            timeout=480,
            env=dict(os.environ, SCARB=str(self.wrapper)),
        )
        text = proc.stdout.decode()
        require(
            proc.returncode == 0,
            "Foundry replay failed " + (text + proc.stderr.decode())[-650:],
        )
        groups = tests(text)
        require(
            len(groups) == text.count("[PASS]")
            and (not exact or set(groups) == {filter_}),
            "incomplete test coverage",
        )
        return captured(self.root, groups, self.contract, raw, expected)

    def measure(self, raw, scenarios):
        start = time.monotonic()
        rows = []
        for sc in scenarios:
            test = sc["foundry_test"]
            observed = self.replay(raw, test, True)[test]
            relocate(sc["calls"], observed)
            require(len(observed) == len(sc["calls"]), "changed call count in " + test)
            for i, (ref, row) in enumerate(zip(sc["calls"], observed, strict=True)):
                gas = int(row["L2 gas"])
                before = int(ref["L2 gas"])
                detail = f"{test} call {i} {row['name']}"
                for k in set(ref) | set(row):
                    if k != "L2 gas" and ref.get(k) != row.get(k):
                        raise ValueError(
                            f"{detail} changed {k} from {str(ref.get(k))[:150]} to {str(row.get(k))[:150]}"
                        )
                require(gas <= before, f"{detail} regressed from {before} to {gas}")
                if not row["nested"]:
                    rows.append(
                        {
                            "name": row["contract name"] + "." + row["name"],
                            "gas": gas,
                            "address": row["contract address"],
                            "status": row["call result"].split(":")[0],
                            "context": test,
                            "values": row["call result"],
                            "syscalls": {},
                            "effects": [],
                        }
                    )
        with tempfile.TemporaryDirectory() as d:
            stock = Path(d) / "class.json"
            atomic(self.candidate, raw)
            run(ORACLE, "class-casm", self.candidate, "-o", stock)
            words = len(json.loads(stock.read_bytes())["bytecode"])
        self.seconds += time.monotonic() - start
        return {
            "interface": interface(raw),
            "calls": rows,
            "words": words,
            "felts": len(json.loads(raw)["sierra_program"]),
            "bytes": len(raw),
        }


def relocate(reference, actual):
    """A Foundry deployment address depends on class hash. Rename only typed addresses."""
    aliases = {}
    for a, b in zip(reference, actual, strict=True):
        if a["name"] != "constructor":
            continue
        require(
            b["name"] == "constructor"
            and a["contract name"] == b["contract name"]
            and a["depth"] == b["depth"],
            "constructor mismatch",
        )
        before, after = a["contract address"], b["contract address"]
        require(
            after not in aliases and before not in aliases.values(),
            "non-bijective deployment identities",
        )
        aliases[after] = before

    def lookup(addr):
        require(
            addr not in aliases.values() or addr in aliases,
            "unbound address aliases original deployment",
        )
        return aliases.get(addr, addr)

    for r in actual:
        for k in ("caller address", "contract address"):
            r[k] = lookup(r[k])
        for k in ("calldata", "events", "call result"):

            def rename(m):
                return "ContractAddress(" + lookup(m[1]) + ")"

            # String literals and untyped felts remain byte-exact.
            r[k] = re.sub(
                r'"(?:[^"\\]|\\.)*"|\bContractAddress\((0x[\da-fA-F]+)\)',
                lambda m: rename(m) if m[1] else m[0],
                r[k],
            )
