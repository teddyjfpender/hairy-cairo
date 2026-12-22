"""Compare reported proof scopes with libfunc metadata and mutate real registry claims.

Run with python3 -I tools/check_proof_scopes.py ORACLE CHECKER [RUST HASKELL] [--legacy LEGACY_ORACLE].
The checks use fresh registry certificates and private copies of the canonical CASM.
Every negative case starts from an accepted triple. Keep the historical forgery recipes fixed.

The release run uses only the Cairo 2.22.0 oracle. It checks the scopes of the
2.22.0 corpus, and replays the fixed Sierra of the historical corpus (whose
mutations target exact jump tables, AP offsets and the original limb verifiers,
which 2.22.0 Cairo no longer emits) through the 2.22.0 oracle's lowering and
registry, as tools/check_sierra.py does for its direct fixtures. --legacy instead
checks the historical corpus as pinned by the legacy 2.19.6 oracle (make
legacy-2.19.6, not the gate).
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
import tempfile
import tomllib
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from copy import deepcopy
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_downcasts import LIMIT, source as field_cast_source  # noqa: E402
from release_corpus import HISTORICAL as CORPUS  # noqa: E402
from check_sierra import CASES, CORPUS as CURRENT, ROOT, casm as read_casm, run  # noqa: E402


def invoked_ids(program: dict) -> list[str]:
    names = {d["id"]["id"]: d["long_id"]["generic_id"] for d in program["libfunc_declarations"]}
    return [
        names[s["Invocation"]["libfunc_id"]["id"]] if "Invocation" in s else ""
        for s in program["statements"]
    ]


def unclaim(row: dict) -> None:
    """Remove only the implementation-specific fields before a semantic test."""
    if row["impl"] == "branch_align":
        del row["align"]
    row.update(impl="uncertified", hints=[])


class Mutations:
    """Exercise the instance, branch, reference and hint checks independently."""

    def __init__(self, checker: Path, source: Path, work: Path, cert: dict, ids: list[str]):
        self.casm = json.loads((source / "program.casm.json").read_bytes())
        self.cert = cert
        self.ids = ids
        self.casmpath, self.certpath = work / "edited.casm.json", work / "edited.cert.json"
        self.command = [checker, "sierra-casm", source / "program.sierra.json",
                        self.casmpath, self.certpath, "--meta", work / "metadata.json"]
        self.count = 0

    def reject(self, name: str, reason: str, *, casm: dict | None = None, cert: dict | None = None):
        self.casmpath.write_text(json.dumps(casm if casm is not None else self.casm))
        self.certpath.write_text(json.dumps(cert if cert is not None else self.cert))
        result = subprocess.run(self.command, capture_output=True)
        if result.returncode != 1 or reason.encode() not in result.stderr:
            raise ValueError(f"{name}: expected {reason}, got {result.returncode} {result.stderr!r}")
        self.count += 1

    def words(self, generic: str, edits: list[tuple[str, int, int]]):
        pc = self.cert["statements"][self.ids.index(generic)]["pc"]
        for name, offset, delta in edits:
            asm = deepcopy(self.casm)
            words = asm["bytecode"]
            words[pc + offset] = str(int(words[pc + offset]) + delta)
            self.reject(name, "OBL-GLUE-INSTANCE", casm=asm)

    def boxed_words(self):
        sites = [i for i, g in enumerate(self.ids) if g == "u128_to_u32_guarantees"]
        if len(sites) != 4 or self.cert["scope"] != "complete":
            raise ValueError("expected four linked split groups and both caller paths")
        for i in sites:
            stmt = self.cert["statements"][i]
            pc = stmt["pc"]
            if stmt["impl"] != "u128_to_u32_guarantees" or len(stmt["hints"]) != 1:
                raise ValueError("missing word-group evidence")
            for off in (3, 6, 9):
                edited = deepcopy(self.casm)
                edited["bytecode"][pc+off] = str(2**32 - 1)
                self.reject(f"alter split radix {i}/{off}", "OBL-GLUE-INSTANCE", casm=edited)
            for limb in range(4):
                edited = deepcopy(self.cert)
                edited["statements"][i]["branches"][0]["refs_out"][limb][0]["deref"]["off"] += 1
                self.reject("change exported word", "certificate branch disagrees", cert=edited)
            edited = deepcopy(self.casm)
            row = next(r for r in edited["instructions"] if r["pc"] == pc)
            row["hints"][0] = row["hints"][0].replace("4294967296", "4294967295")
            self.reject("wrong split hint divisor", "OBL-GLUE-HINT", casm=edited)
        self.words("store_local", [(f"copy incorrect limb {k}", k, 1 << 32) for k in range(16)])
        for index in (9, 10, 11, 12, 20, 26):
            edited = deepcopy(self.cert)
            edited["scope"] = "partial"
            unclaim(edited["statements"][index])
            self.reject("claim an export without the complete kernel", "OBL-GLUE-HINT", cert=edited)

    def blake(self, suffix: str):
        for op, direction in (("compress", 1), ("finalize", -1)):
            generic = f"blake2s_{op}{suffix}"
            self.words(generic, [
                ("toggle the final-block flag", 0, direction << 63),
                ("use an incorrect block counter", 0, -1),
                ("use a different chaining value", 0, 1 << 16),
                ("read another message", 0, 1 << 32),
                ("omit the AP increment", 0, -(1 << 59)),
            ])
            i = self.ids.index(generic)
            pc = self.cert["statements"][i]["pc"]
            for name, old, new in [("short result", "value: 8", "value: 7"),
                                   ("dangling box", "offset: 0", "offset: 1")]:
                asm = deepcopy(self.casm)
                hints = next(r["hints"] for r in asm["instructions"] if r["pc"] == pc)
                hints[0] = hints[0].replace(old, new)
                self.reject(name, "OBL-GLUE-HINT", casm=asm)
            cert = deepcopy(self.cert)
            cert["statements"][i]["branches"][0]["refs_out"][0][0]["deref"]["off"] -= 1
            self.reject("unrelated result pointer", "certificate branch disagrees", cert=cert)

    def packed(self):
        for field in ("m31", "qm31"):
            for op in ("add", "sub", "mul", "div"):
                self.words(f"{field}_{op}", [
                    ("replace the opcode by a Stone instruction", 0, -(3 << 63)),
                    ("change the arithmetic source", 0, 1 << 16),
                    ("change the destination", 0, -1),
                ])
        self.words("m31_div", [("alter the constant divisor", 1, -1)])
        for generic in ("qm31_pack", "qm31_unpack"):
            self.words(generic, [(f"change radix at {i}", i, -1) for i in (1, 4, 7)])
        self.words("qm31_unpack", [
            *((f"substitute a different limb at {i}", i, 1) for i in range(9, 13)),
            ("omit the second limb", 13, -(2 << 32)),
            ("add one partial sum twice", 15, -(1 << 32)),
            ("use a larger bound for the sum", 17, -1),
            ("range check a different sum", 18, -1),
        ])
        i = self.ids.index("qm31_unpack")
        pc = self.cert["statements"][i]["pc"]
        for j in range(3):
            asm = deepcopy(self.casm)
            hints = next(r["hints"] for r in asm["instructions"] if r["pc"] == pc)
            hints[j] = re.sub(r"offset: -?[0-9]+", "offset: 37", hints[j], count=1)
            self.reject(f"change the {j}th input to DivMod", "OBL-GLUE-HINT", casm=asm)
        for j in range(1, 5):
            cert = deepcopy(self.cert)
            cert["statements"][i]["branches"][0]["refs_out"][j][0]["deref"]["off"] -= 1
            self.reject(f"read another offset for limb {j}", "certificate branch disagrees", cert=cert)

    def system(self):
        # sn_storage. The first storage_read has a four-cell request, gas, flag, and payload.
        generic = "storage_read_syscall"
        i = self.ids.index(generic)
        stmt = self.cert["statements"][i]
        if stmt["impl"] != "syscall_frame" or len(stmt["hints"]) != 1:
            raise ValueError("storage_read has no certified System record")
        self.words(generic, [
            ("different selector", 1, 1),
            ("write selector into another segment", 2, 1 << 16),
            ("charge another gas cell", 3, 1),
            ("change the request domain", 4, 1),
            ("alias the request cells", 5, -(1 << 32)),
            ("read data as the failure flag", 6, 1 << 32),
            ("test another cell", 7, -1),
            ("jump past the failure target", 8, 1),
        ])
        for name, branch, slot, limb in [
            ("success gas", 0, 0, 0), ("failure gas", 1, 0, 0),
            ("success payload", 0, 2, 0), ("revert data", 1, 2, 1),
        ]:
            cert = deepcopy(self.cert)
            out = cert["statements"][i]["branches"][branch]["refs_out"]
            out[slot][limb]["double_deref"][1] += 1
            self.reject(name, "certificate branch disagrees", cert=cert)
        for branch in (0, 1):
            cert = deepcopy(self.cert)
            out = cert["statements"][i]["branches"][branch]["refs_out"]
            off = out[1][0]["binop"]["b"]
            off["imm"] = str(int(off["imm"]) + 1)
            self.reject(f"branch {branch} next System record", "certificate branch disagrees", cert=cert)
        hint_pc = stmt["hints"][0]["pc"]
        asm = deepcopy(self.casm)
        hints = next(row["hints"] for row in asm["instructions"] if row["pc"] == hint_pc)
        hints[0] = hints[0].replace("register: FP", "register: AP")
        self.reject("handler reads another segment", "OBL-GLUE-HINT", casm=asm)
        asm = deepcopy(self.casm)
        rows = {row["pc"]: row for row in asm["instructions"]}
        rows[hint_pc + 1]["hints"] = rows[hint_pc]["hints"]
        rows[hint_pc]["hints"] = []
        self.reject("handler runs at the branch", "OBL-GLUE-HINT", casm=asm)
        cert = deepcopy(self.cert)
        cert["statements"][i]["hints"] *= 2
        self.reject("duplicate citation", "OBL-GLUE-HINT", cert=cert)
        cert = deepcopy(self.cert)
        cert["statements"][i + 1]["hints"].append(cert["statements"][i]["hints"].pop())
        self.reject("citation on another statement", "OBL-GLUE-HINT", cert=cert)
        cert = deepcopy(self.cert)
        cert["statements"][i]["hints"][0]["constrained_by"]["lemma"] = "other"
        self.reject("wrong proof", "OBL-GLUE-HINT", cert=cert)

    def circuit(self):
        """Target both the loaded program and the declaration-derived graph."""
        if self.cert["scope"] != "complete":
            raise ValueError("circuit checker must cover both evaluation paths")
        self.words("try_into_circuit_modulus", [
            ("skip the top limb", 1, -2),
            ("accept modulus zero", 9, 1),
            ("accept modulus one", 11, -1),
            ("move the second rejection target", 15, 1),
        ])
        self.words("add_circuit_input", [
            ("store a duplicate input limb", 1, -(1 << 32)),
            ("write five input cells", 5, 1),
            ("compare to a different end", 6, 1),
            ("change accumulator branch", 8, -1),
        ])
        self.words("get_circuit_descriptor", [
            ("call a different descriptor", 1, 1),
            ("point at RET instead of first offset", 3, -1),
            ("wrong addition count", 5, 1),
            ("alias multiplication and addition tables", 7, -6),
            ("wrong multiplication count", 9, -1),
        ])
        for j in range(self.cert["code_size"], len(self.casm["bytecode"])):
            asm = deepcopy(self.casm)
            words = asm["bytecode"]
            words[j] = str(int(words[j]) + 1)
            self.reject(f"alter descriptor word {j}", "OBL-GLUE-INSTANCE", casm=asm)
        self.words("eval_circuit", [
            ("compute a different input start", 1, 4),
            ("write zero as the multiplicative identity", 2, -1),
            ("bind the wrong addition modulus", 6, 1),
            ("change the addition offset table", 11, -1),
            ("change the multiplication values pointer", 17, -1),
            ("load a false executed count", 19, -(1 << 32)),
            ("wrong multiplication stride", 21, -1),
            ("compare another count", 22, -1),
            ("skip the failed evaluation branch", 24, 1),
        ])
        self.words("get_circuit_output", [
            ("read the wrong gate", 1, -4),
            ("duplicate a limb in the output", 5, -(1 << 32)),
        ])
        failure = "circuit_failure_guarantee_verify"
        self.words(failure, [
            ("wrong offset stride", 1, 1),
            ("replace zero output in failed triple", 3, -(1 << 32)),
            ("swap the nullifier and operand", 4, -(1 << 32)),
            ("change output in the new row", 13, 1),
            ("omit the index check", 14, -(1 << 32)),
            ("subtract a different index", 15, 1 << 32),
            ("omit the count difference check", 16, -(1 << 32)),
            ("supply a different values buffer", 21, 1),
            ("point at another row", 22, -1),
            ("use two extra multiplication records", 23, -1),
            ("read another nullifier", 24, 1 << 32),
            ("make the zero nullifier reachable", 37, -1),
        ])
        for generic, branch, slot, cell in [
            ("eval_circuit", 0, 2, 0), ("eval_circuit", 1, 2, 5), ("eval_circuit", 1, 3, 2),
            ("get_circuit_output", 0, 1, 6), (failure, 0, 2, 0), (failure, 0, 2, 7),
        ]:
            edited = deepcopy(self.cert)
            out = edited["statements"][self.ids.index(generic)]["branches"][branch]["refs_out"]
            out[slot][cell]["deref"]["off"] += 1
            self.reject("alter circuit result or token", "certificate branch disagrees", cert=edited)
        for generic, slot, cell in [
            ("init_circuit_data", 0, 0), ("init_circuit_data", 1, 0),
            ("init_circuit_data", 1, 1), (failure, 0, 0), (failure, 1, 0),
        ]:
            edited = deepcopy(self.cert)
            out = edited["statements"][self.ids.index(generic)]["branches"][0]["refs_out"]
            operand = out[slot][cell]["binop"]["b"]
            operand["imm"] = str(int(operand["imm"]) - 1)
            self.reject("alter circuit pointer", "certificate branch disagrees", cert=edited)
        for generic, indices in [("eval_circuit", range(4)), (failure, range(1))]:
            pc = self.cert["statements"][self.ids.index(generic)]["hints"][0]["pc"]
            for index in indices:
                asm = deepcopy(self.casm)
                hints = next(row["hints"] for row in asm["instructions"] if row["pc"] == pc)
                offset = list(re.finditer(r"offset: -?\d+", hints[0]))[index]
                hints[0] = hints[0][:offset.start()] + "offset: 47" + hints[0][offset.end():]
                self.reject("alter circuit hint operand", "OBL-GLUE-HINT", casm=asm)
        source, metadata = self.command[2], self.command[-1]
        try:
            self.command[2] = self.certpath.with_name("graph.json")
            self.command[-1] = self.certpath.with_name("graph.meta.json")
            meta = json.loads(metadata.read_bytes())
            if meta["gas"]:
                raise ValueError("gate tests require an empty gas table")
            for change in ("cycle", "out-of-order inputs", "swapped operation", "tuple tag"):
                data = json.loads(source.read_bytes())
                decls = data["type_declarations"]
                gate = next(d for d in decls if d["long_id"]["generic_id"] == "SubModGate")
                if change == "cycle":
                    gate["long_id"]["generic_args"][0]["Type"] = gate["id"]
                elif change == "out-of-order inputs":
                    d = next(d for d in decls if d["long_id"]["generic_id"] == "CircuitInput")
                    d["long_id"]["generic_args"][0]["Value"] = [1, [5]]
                elif change == "swapped operation":
                    gate["long_id"]["generic_id"] = "AddModGate"
                else:
                    circ = next(d for d in decls if d["long_id"]["generic_id"] == "Circuit")
                    target = circ["long_id"]["generic_args"][0]["Type"]["id"]
                    outputs = next(d for d in decls if d["id"]["id"] == target)
                    outputs["long_id"]["generic_args"][0]["UserType"]["id"][0] += 1
                self.command[2].write_text(json.dumps(data))
                # Bind the empty table to this graph to test layout checking itself.
                meta["sierra_sha256"] = hashlib.sha256(self.command[2].read_bytes()).hexdigest()
                self.command[-1].write_text(json.dumps(meta))
                self.reject(f"alter gate graph, {change}", "OBL-GLUE-INSTANCE")
        finally:
            self.command[2], self.command[-1] = source, metadata

    def comparison(self):
        """V1 has two pending-token forms. V2 rejects equality at every width."""
        first = "u96_limbs_less_than_guarantee_verify"
        if first in self.ids:
            self.words(first, [("wrong high limb", 0, 1), ("skip the lower token", 2, 1)])
            self.words("u96_guarantee_verify", [("different RC96 segment", 0, 1 << 16)])
            for branch in (0, 1):
                edited = deepcopy(self.cert)
                i = self.ids.index(first)
                out = edited["statements"][i]["branches"][branch]["refs_out"][0]
                out[0]["deref"]["off"] += 1
                self.reject("wrong comparison token", "certificate branch disagrees", cert=edited)
            edited = deepcopy(self.cert)
            i = self.ids.index("u96_single_limb_less_than_guarantee_verify")
            final = edited["statements"][i]["branches"][0]["refs_out"][0][0]["binop"]
            final["a"], final["b"]["deref"] = final["b"]["deref"], final["a"]
            self.reject("reverse the final difference", "certificate branch disagrees", cert=edited)
            return

        rows = [i for i, name in enumerate(self.ids) if name == first + "_v2"]
        if len(rows) != 4 or self.cert["scope"] != "complete":
            raise ValueError("expected complete v2 checks at widths 1 to 4")
        for n, i in enumerate(rows, 1):
            start = self.cert["statements"][i]["pc"]
            for name, offset, delta in [
                ("accept equality", 3*n+1, -1),
                ("jump past the first record", 2, 1),
                ("write the wrong difference", 3*n+2, 1),
                ("alter the last RC96 offset", 6*n-1, 1 << 32),
            ]:
                asm = deepcopy(self.casm)
                words = asm["bytecode"]
                words[start + offset] = str(int(words[start + offset]) + delta)
                self.reject(f"v2 width {n} {name}", "OBL-GLUE-INSTANCE", casm=asm)

    def curve(self):
        self.words("ec_state_try_finalize_nz", [
            ("read another offset y", 1, -(1 << 32)),
            ("change the saved x", 2, 1 << 32),
            ("skip the equal-coordinate check", 4, 1),
            ("allow different ordinates", 5, -1),
            ("use the wrong branch for the identity", 7, -1),
            ("corrupt subtraction of the initial point", 8, 1 << 32),
            ("change the secant denominator", 9, 1 << 32),
        ])
        self.words("ec_state_init", [
            ("incorrect point box", 1, -(1 << 32)),
            ("wrong initial curve coefficient", 6, 1),
        ])
        initial = self.cert["statements"][self.ids.index("ec_state_init")]
        for alter in ("swap", "offset", "size"):
            asm = deepcopy(self.casm)
            hints = next(i["hints"] for i in asm["instructions"] if i["pc"] == initial["pc"])
            if alter == "swap":
                hints.reverse()
            elif alter == "offset":
                hints[0] = hints[0].replace("offset: 4", "offset: 5")
            else:
                hints[1] = hints[1].replace("value: 2", "value: 1")
            self.reject(f"alter EC initialization {alter}", "OBL-GLUE-HINT", casm=asm)
        if "ec_state_add_mul" in self.ids:
            self.words("ec_point_try_new_nz", [
                ("change cubic exponent", 2, 1 << 32), ("change curve beta", 4, -1),
                ("test an input instead of the equation", 7, -1),
            ])
            self.words("ec_state_add_mul", [
                ("overwrite an EC-op lane", 1, -(1 << 32)),
                ("change the supplied point", 2, 1),
                ("change the scalar", 4, 1),
            ])
            for slot in ("advance", "output", "box"):
                edited = deepcopy(self.cert)
                i = self.ids.index("ec_state_add_mul")
                out = edited["statements"][i]["branches"][0]["refs_out"]
                if slot == "advance":
                    out[0][0]["binop"]["b"]["imm"] = "6"
                elif slot == "output":
                    out[1][0]["double_deref"][1] += 1
                else:
                    out[1][2]["deref"]["off"] += 1
                self.reject(f"change EC-op {slot}", "certificate branch disagrees", cert=edited)
        else:
            self.words("ec_state_add", [
                ("bypass distinct abscissae", 2, 1),
                ("satisfiable dead equation", 4, -1),
                ("alter slope numerator", 5, 1 << 32),
                ("change result sign", 12, 1 << 32),
            ])
            self.words("ec_point_from_x_nz", [
                ("change the curve polynomial", 3, 1),
                ("choose the wrong branch", 8, -1),
                ("skip the first root assertion", 10, 2),
                ("allow a square multiplier", 12, -2),
                ("different non-residue exit", 14, 1),
                ("weaken the root range split", 16, 1),
                ("allow the upper-half root", 21, -1),
            ])
            for pc in (5, 15):
                asm = deepcopy(self.casm)
                hints = next(i["hints"] for i in asm["instructions"] if i["pc"] == pc)
                hints[0] = re.sub(r"offset: -?\d+", "offset: 7", hints[0], count=1)
                self.reject("different root or split argument", "OBL-GLUE-HINT", casm=asm)

    def cheatcodes(self):
        self.words("cheatcode", [("allocate only one response cell", 1, -1)])
        seen = 0
        for op, stmt in zip(self.ids, self.cert["statements"], strict=True):
            if op != "cheatcode":
                continue
            seen += 1
            if stmt["impl"] != op or len(stmt["hints"]) != 1:
                raise ValueError("missing test host certificate")
            for field in ("selector", "input_start", "input_end", "output_start", "output_end"):
                asm = deepcopy(self.casm)
                hints = next(r["hints"] for r in asm["instructions"] if r["pc"] == stmt["pc"])
                marker = "value: " if field == "selector" else "offset: "
                head, tail = hints[0].split(field + ": ", 1)
                tail = re.sub(marker + r"-?\d+", marker + "27", tail, count=1)
                hints[0] = head + field + ": " + tail
                self.reject(f"change {field}", "OBL-GLUE-HINT", casm=asm)
            for cell in (0, 1):
                cert = deepcopy(self.cert)
                changed = next(s for s in cert["statements"] if s["pc"] == stmt["pc"] and s["impl"] == op)
                changed["branches"][0]["refs_out"][0][cell]["deref"]["off"] -= 1
                self.reject("relocate a response pointer", "certificate branch disagrees", cert=cert)
        if seen != 3:
            raise ValueError("unexpected test host request count")

    def diagnostics(self):
        for op in ("print", "trace"):
            self.words(op, [(f"allocate a cell during {op}", 1, 1)])
            idx = self.ids.index(op)
            base = self.cert["statements"][idx]
            if base["impl"] != "diagnostic" or len(base["hints"]) != 1:
                raise ValueError(f"unverified diagnostic {op}")
            cert = deepcopy(self.cert)
            cert["statements"][idx]["branches"][0]["ap_change"] += 1
            self.reject(f"change {op} allocation", "certificate branch disagrees", cert=cert)
            for name in ("omit", "duplicate", "alter"):
                asm = deepcopy(self.casm)
                row = next(r for r in asm["instructions"] if r["pc"] == base["pc"])
                if name == "alter":
                    row["hints"][0] = (row["hints"][0].replace("value: 17", "value: 18")
                                       .replace("offset: -2", "offset: -1"))
                else:
                    row["hints"] *= 0 if name == "omit" else 2
                self.reject(f"{name} {op} request", "OBL-GLUE-HINT", casm=asm)

    def jump_table(self):
        # Table offsets are read from the artifact. Even a partial certificate
        # must check the destination against each corresponding Sierra edge.
        stmt = next(s for s in self.cert["statements"] if s["impl"] == "enum_match_long")
        cert = deepcopy(self.cert)
        cert["scope"] = "partial"
        pc = stmt["pc"]
        for i in range(1, len(stmt["branches"])):
            asm = deepcopy(self.casm)
            words = asm["bytecode"]
            words[pc + 2*i] = str(int(words[pc + 2*i]) + 1)
            self.reject(f"change table jump {i}", "OBL-GLUE-BRANCH", casm=asm, cert=cert)

    def prices(self, oracle: Path, work: Path):
        """The F-GAS baseline leaves this operation explicitly unchecked.

        An independent amount from either verifier input suffices to reject
        corruption. Altering the builtin counts must fail even when the new
        count would charge the same number of steps as the original.
        """
        checker, _, sierra, _, _, _, meta = self.command
        baseline, costs = work / "base.json", work / "costs.json"
        run(oracle, "cert", sierra, "-o", baseline)
        run(oracle, "gas-costs", sierra, "-o", costs)
        i = self.ids.index("withdraw_gas_all")
        target = self.cert["statements"][i]
        if target["impl"] != "withdraw_gas_all":
            raise ValueError("withdraw_gas_all missing from registry")
        self.words("withdraw_gas_all", [
            ("swap the runtime slot", 0, -(1 << 32)),
            ("change the base price", 2, -1),
            ("invert the affordability branch", 4, -1),
            ("change the failure shift", 7, -1),
            ("ignore a successful charge", 11, 1 << 32),
        ])
        pc = target["pc"] + 2
        asm = deepcopy(self.casm)
        asm["bytecode"][pc] = str(int(asm["bytecode"][pc]) - 1)
        self.casmpath.write_text(json.dumps(asm))
        args = [checker, "sierra-casm", sierra, self.casmpath, baseline]
        result = subprocess.run(args, capture_output=True)
        if result.returncode == 0:
            unpaid = re.search(rb"unchecked gas at statements (\[[^\]]+\])", result.stdout)
            if not unpaid or i not in json.loads(unpaid.group(1)):
                raise ValueError("missing unchecked gas warning on a legacy partial certificate")
        elif result.returncode != 1:
            raise ValueError(f"failed to check legacy gas case: {result.stderr!r}")

        def reject_price(*opts, reason):
            result = subprocess.run([*args, *opts], capture_output=True)
            if result.returncode != 1 or reason.encode() not in result.stderr:
                raise ValueError(f"expected {reason} for gas change, got {result.stderr!r}")
            self.count += 1

        reject_price("--meta", meta, reason="OBL-LF-COST")
        reject_price("--costs", costs, reason="OBL-LF-COST")
        self.casmpath.write_text(json.dumps(self.casm))
        self.certpath.write_text(json.dumps(self.cert))
        args[-1] = self.certpath
        run(*args, "--costs", costs)
        run(*args, "--meta", meta, "--costs", costs)
        supplied = json.loads(meta.read_bytes())
        usage = supplied["token_usages"][0]
        if usage != {"statement": i, "usages": [0, 1, 0, 0, 0, 0, 0]}:
            raise ValueError("unexpected Poseidon charge")
        edited = work / "edited.meta.json"
        for rows, reason in [
            (None, "OBL-META-SOLVE"),
            ([dict(usage, usages=[1, 0, 0, 0, 0, 0, 0])], "OBL-META-SOLVE"),
            ([dict(usage, usages=[0, 1])], "OBL-META-BIND"),
            ([dict(usage, usages=[0]*7)], "OBL-META-BIND"),
            ([dict(usage, statement=0)], "OBL-META-BIND"),
            ([usage, usage], "OBL-META-BIND"),
        ]:
            data = dict(supplied, token_usages=rows)
            if rows is None:
                del data["token_usages"]
            edited.write_text(json.dumps(data))
            reject_price("--meta", edited, "--costs", costs, reason=reason)
            if reason == "OBL-META-SOLVE":
                reject_price("--meta", edited, reason="OBL-GLUE-INSTANCE")

    def runtime(self, name: str):
        """Relocating both the call and the address calculation together
        must still be rejected. Only the bytecode length fixes the target.
        """
        if name == "gas_with_builtins":
            self.words("get_unspent_gas", [
                ("return from another address", 1, 1),
                ("swap the price pointer for its neighbor", 3, 1),
                ("multiply by another count", 7, -1),
                ("change the refund constant", 9, 1),
            ])
            return
        if name == "pedersen_hash":
            for tag, offsets in [
                ("withdraw_gas_priced", [1, 3, 4, 5, 7, 9, 12, 15]),
                ("priced_refund", [1, 3, 4, 5, 7]),
            ]:
                stmt = next(s for s in self.cert["statements"] if s["impl"] == tag)
                for off in offsets:
                    asm = deepcopy(self.casm)
                    words = asm["bytecode"]
                    pos = stmt["pc"] + off
                    delta = (1 << 32) if off in (4, 5) else 1
                    words[pos] = str(int(words[pos]) + delta)
                    self.reject(f"alter {tag} at {off}", "OBL-GLUE-INSTANCE", casm=asm)
            stmt = next(s for s in self.cert["statements"] if s["impl"] == "withdraw_gas_priced")
            asm = deepcopy(self.casm)
            row = next(row for row in asm["instructions"] if row["pc"] == stmt["pc"] + 8)
            row["hints"][0] = row["hints"][0].replace("offset: -1", "offset: -2")
            self.reject("change the comparison operand", "OBL-GLUE-HINT", casm=asm)
            return
        stmt = next(s for s in self.cert["statements"] if s["impl"] == "get_builtin_costs")
        for change in (-1, 1):
            asm = deepcopy(self.casm)
            for offset in (1, 3):
                pos = stmt["pc"] + offset
                asm["bytecode"][pos] = str(int(asm["bytecode"][pos]) + change)
            self.reject("relocate the helper", "OBL-GLUE-INSTANCE", casm=asm)
        self.words("get_builtin_costs", [
            ("read the saved frame instead of pc", 2, -(1 << 16)),
            ("skip the cost-table pointer", 3, 1),
        ])

    def static(self, local: bool):
        """Mutate segment anchors and payloads, including a partial claim."""
        self.words("const_as_box", [
            ("call an adjacent data word", 1, 1),
            ("address the wrong constant", 3, -1),
        ])
        for partial in (False, True):
            cert = deepcopy(self.cert)
            if partial:
                cert["scope"] = "partial"
            for off in range(cert["code_size"], len(self.casm["bytecode"])):
                asm = deepcopy(self.casm)
                words = asm["bytecode"]
                words[off] = str(int(words[off]) + 1)
                self.reject(f"edit static word {off}", "OBL-GLUE-INSTANCE", casm=asm, cert=cert)
        if self.cert["scope"] == "complete":
            asm = deepcopy(self.casm)
            asm["bytecode"].append("0")
            self.reject("unexplained constant after the segment", "OBL-GLUE-INSTANCE", casm=asm)
        if local:
            self.words("local_into_box", [("use a data RET for a local", 1, -1)])
            cert = deepcopy(self.cert)
            stmt = next(s for s in cert["statements"] if s["impl"] == "local_into_box")
            stmt["branches"][0]["refs_out"][0][0]["deref"]["off"] += 1
            self.reject("use saved pc instead of fp", "certificate branch disagrees", cert=cert)
            cert = deepcopy(self.cert)
            stmt = next(s for s in cert["statements"]
                        if s["impl"] == "local_into_box" and "binop" in s["branches"][0]["refs_out"][0][0])
            stmt["branches"][0]["refs_out"][0][0]["binop"]["b"]["imm"] = "6"
            self.reject("invert a negative frame offset", "certificate branch disagrees", cert=cert)

    def storage(self):
        self.words("storage_base_address_from_felt252", [
            ("wrong storage modulus", 3, -1),
            ("wrong split on the high side", 5, 1),
            ("raise the complement bound", 10, 1),
            ("skip the endpoint check", 13, -1),
            ("wrong split on the low side", 16, 1),
            ("wrong endpoint", 24, 1),
            ("jump into the panic", 26, -2),
            ("allow the excluded endpoint", 28, -1),
        ])

    def boxed(self):
        self.words("enum_boxed_match", [
            ("read a payload instead of selector", 0, 1 << 32),
            ("jump using the wrong cell", 1, -(1 << 32)),
        ])
        stmt = next(s for s in self.cert["statements"] if s["impl"] == "enum_boxed_match")
        for i in (3, 5):
            asm = deepcopy(self.casm)
            pos = stmt["pc"] + i
            asm["bytecode"][pos] = str(int(asm["bytecode"][pos]) + 1)
            self.reject("misdirect a boxed match", "OBL-GLUE-BRANCH", casm=asm)
        for i in range(len(stmt["branches"])):
            cert = deepcopy(self.cert)
            branch = cert["statements"][0]["branches"][i]
            branch["refs_out"][0][0]["binop"]["b"]["imm"] = "4"
            self.reject("shift the variant payload", "certificate branch disagrees", cert=cert)

    def dictionary(self):
        self.words("array_len", [
            ("subtract the wrong start", 0, -(1 << 32)),
            ("subtract from another end", 0, -1),
        ])
        cert = deepcopy(self.cert)
        i = self.ids.index("array_len")
        ref = cert["statements"][i]["branches"][0]["refs_out"][0][0]["binop"]
        if ref["op"] != "div" or ref["b"]["imm"] != "3":
            raise ValueError("dict_entries lost its three-cell element")
        ref["b"]["imm"] = "1"
        self.reject("count cells as entries", "certificate branch disagrees", cert=cert)
        new = "felt252_dict_new"
        read = "felt252_dict_entry_get"
        close = "felt252_dict_entry_finalize"
        self.words(new, [
            ("use wrong previous info address", 0, 1 << 32),
            ("swap segment counters", 1, 1 << 32),
            ("copy the wrong arena pointer", 3, 1 << 16),
            ("skip an arena slot", 5, 1),
            ("overwrite finalization count", 6, 1 << 32),
            ("change arena record stride", 9, -1),
            ("return another info slot", 10, 1 << 32),
        ])
        self.words(read, [("switch key", 0, 1), ("read another record", 0, 3 << 32)])
        self.words(close, [("write over the previous value", 0, -(1 << 32)),
                           ("use another update", 0, -1)])
        for name in (new, read, close):
            i = self.ids.index(name)
            stmt = self.cert["statements"][i]
            for repeat in (0, 2):
                asm = deepcopy(self.casm)
                row = next(r for r in asm["instructions"] if r["pc"] == stmt["pc"])
                if len(row["hints"]) != 1:
                    raise ValueError("missing dictionary hint fixture")
                row["hints"] *= repeat
                self.reject(f"repeat dictionary hint {name} {repeat} times", "OBL-GLUE-HINT",
                            casm=asm)
            cert = deepcopy(self.cert)
            out = cert["statements"][i]["branches"][0]["refs_out"]
            imm = out[0][0]["binop"]["b"]
            imm["imm"] = str(int(imm["imm"]) + 3)
            self.reject(f"skip a record in {name}", "certificate branch disagrees", cert=cert)
        for name in (read, close):
            first = self.ids.index(name)
            second = self.ids.index(name, first+1)
            a, b = (self.cert["statements"][i]["pc"] for i in (first, second))
            asm = deepcopy(self.casm)
            rows = {r["pc"]: r for r in asm["instructions"]}
            rows[b]["hints"] = rows[a]["hints"]
            self.reject(f"repeat first {name} instead of accessing second", "OBL-GLUE-HINT", casm=asm)
            asm = deepcopy(self.casm)
            asm["bytecode"][b] = asm["bytecode"][a]
            self.reject(f"copy earlier {name} instruction", "OBL-GLUE-INSTANCE", casm=asm)
        for name in (new, read):
            cert = deepcopy(self.cert)
            out = cert["statements"][self.ids.index(name)]["branches"][0]["refs_out"]
            out[1][0]["double_deref"][1] += 1
            self.reject(f"return wrong {name} heap cell", "certificate branch disagrees", cert=cert)
        self.squash()

    def squash(self):
        generic = "felt252_dict_squash"
        i = self.ids.index(generic)
        stmt = self.cert["statements"][i]
        if stmt["impl"] != "dict_squash" or len(stmt["hints"]) != 11:
            raise ValueError("missing recursive dictionary proof")
        self.words(generic, [
            ("push incorrect RC pointer", 0, 1 << 32),
            ("push incorrect arena", 2, -(1 << 32)),
            ("skip the arena update", 5, 38),
            ("jump into the body on return", 7, -1),
            ("reuse previous arena index", 11, 1 << 32),
            ("wrong dictionary segment stride", 17, 1),
            ("wrong finalization count", 19, -(1 << 32)),
            ("read the wrong last position", 20, -(1 << 32)),
            ("skip an arena finalization", 24, 1),
            ("change the input start", 28, 1 << 32),
            ("call the wrong procedure", 32, 1),
            ("miscount refunded entries", 36, -1),
            ("inflate gas refund", 38, 1),
            ("charge a different wallet", 40, 1 << 16),
            ("treat nonempty as empty", 50, -4),
            ("count partial records", 56, 1),
            ("omit first-key bound", 59, 1 << 32),
            ("skip first access", 73, 1),
            ("incorrect first access stride", 78, -1),
            ("substitute the first key", 84, -1),
            ("omit first previous value", 85, 1 << 32),
            ("allow a nonzero initial value", 88, 1),
            ("omit repeated accesses", 90, 1),
            ("duplicate one position", 93, -1),
            ("skip a position", 93, 1),
            ("incorrect delta stride", 95, 1),
            ("reuse stale previous value", 97, -1),
            ("switch key during repeated accesses", 99, 1),
            ("bypass delta check", 103, 1),
            ("check another slack", 105, 1 << 32),
            ("use a different access count", 106, 1 << 32),
            ("return the wrong final value", 107, -1),
            ("ignore remaining accesses", 108, 1 << 32),
            ("return prematurely", 110, -5),
            ("lose one summary field", 114, -1),
            ("omit strict small-key order", 119, -1),
            ("range check a different key gap", 121, 1 << 32),
            ("permit an equal large key", 134, -1),
            ("alter the first arc bound", 138, 1),
            ("alter the second arc bound", 143, 1),
            ("repeat one arc in the product", 146, -(4 << 32)),
            ("lose an arc product constraint", 156, 1),
            ("change the excluded region", 162, 1),
            ("substitute the wrong upper arc", 169, 1),
            ("incorrect large-key RC advance", 173, -1),
            ("overlap two summary records", 179, -1),
            ("skip an index in recursion", 182, 1),
            ("alter the recursive RET", 183, -1),
        ])
        for hint in stmt["hints"]:
            pc = hint["pc"]
            for change in ("omit", "duplicate", "offset"):
                asm = deepcopy(self.casm)
                row = next(r for r in asm["instructions"] if r["pc"] == pc)
                if change == "offset":
                    row["hints"][0] = re.sub(r"offset: -?[0-9]+", "offset: 41", row["hints"][0])
                else:
                    row["hints"] *= 0 if change == "omit" else 2
                self.reject(f"{change} squash hint at {pc}", "OBL-GLUE-HINT", casm=asm)
        for slot, cell in ((0, 0), (1, 0), (2, 0), (3, 0), (3, 1)):
            cert = deepcopy(self.cert)
            outs = cert["statements"][i]["branches"][0]["refs_out"]
            outs[slot][cell]["deref"]["off"] -= 1
            self.reject("wrong squash result cell", "certificate branch disagrees", cert=cert)
        for fixed in (0, 37, 45):
            cert = deepcopy(self.cert)
            cert["statements"][i]["branches"][0]["ap_change"] = fixed
            self.reject("invent a fixed squash AP change", "certificate branch disagrees", cert=cert)

    def reversal(self):
        self.words("u128_byte_reverse", [
            ("reverse with a damaged mask", 2, -1),
            ("use XOR instead of AND", 4, 1 << 32),
            ("shift a halfword by the wrong distance", 14, 1),
            ("write a mask in a different record", 19, -(1 << 32)),
            ("read the previous AND", 28, -(5 << 32)),
            ("truncate a 128-bit shift", 30, -1),
        ])
        cert = deepcopy(self.cert)
        stmt = next(s for s in cert["statements"] if s["impl"] == "u128_byte_reverse")
        stmt["branches"][0]["refs_out"][1][0]["binop"]["b"]["imm"] = "1"
        self.reject("omit the final inverse", "certificate branch disagrees", cert=cert)

    def signed(self):
        generic = "i8_overflowing_add_impl"
        i = self.ids.index(generic)
        self.words(generic, [
            ("move the first overflow jump", 9, 1),
            ("weaken the signed lower check", 6, 1),
            ("weaken the signed upper check", 11, 1),
            ("skip the second success check", 2, 3),
        ])
        asm = deepcopy(self.casm)
        stmt = self.cert["statements"][i]
        words = asm["bytecode"]
        pos = stmt["pc"] + 14
        words[pos] = str(int(words[pos]) + 1)
        self.reject("move the second overflow jump", "OBL-GLUE-BRANCH", casm=asm)
        self.words("downcast", [
            ("change the negative bound", 15, -1),
            ("change a common failure jump", 13, 1),
        ])

    def product(self):
        self.words("u128_mul_guarantee_verify", [
            ("allow an extra low bit", 1, -1),
            ("incorrect upper scaling", 16, 1),
            ("incorrect carry bound", 22, 1),
            ("incorrect product radix", 27, 1),
            ("ignore the carry", 29, -(1 << 32)),
        ])
        i = self.ids.index("u128_guarantee_mul")
        cert = deepcopy(self.cert)
        cert["scope"] = "partial"
        unclaim(cert["statements"][i + 1])
        self.reject("remove the required consumer", "OBL-GLUE-HINT", cert=cert)

    def arithmetic(self):
        self.words("u128s_from_felt252", [
            ("incorrect high limb multiplier", 5, 1),
            ("wrong high limb limit", 8, 1),
            ("skip the endpoint test", 10, 2),
            ("allow a zero high limb", 21, -1),
        ])
        self.words("u128_safe_divmod", [
            ("change the bound on the divisor", 9, 1),
            ("change the bound on the quotient", 13, 1),
            ("use the wrong final remainder", 16, -(1 << 32)),
        ])


def replay_case(oracle: Path, historical: Path, work: Path) -> Path:
    """The historical Sierra as the 2.22.0 oracle lowers it, under the historical case name."""
    folder = work / historical.name
    folder.mkdir(parents=True)
    sierra = folder / "program.sierra.json"
    sierra.write_bytes((historical / "program.sierra.json").read_bytes())
    run(oracle, "casm", sierra, "-o", folder / "program.casm.json")
    return folder


def check_case(oracle: Path, checker: Path, source: Path, work: Path, scopes: dict[str, str],
               mutate: bool | None = None):
    work.mkdir()
    sierra, casm = source / "program.sierra.json", source / "program.casm.json"
    meta, certificate = work / "metadata.json", work / "cert.json"
    run(oracle, "gas-meta", sierra, "-o", meta)
    run(oracle, "cert", sierra, "--claims", "registry", "-o", certificate)
    report = run(checker, "sierra-casm", sierra, casm, certificate, "--meta", meta).decode()
    cert = json.loads(certificate.read_bytes())
    ids = invoked_ids(json.loads(sierra.read_bytes()))
    checked = [g for g, stmt in zip(ids, cert["statements"], strict=True)
               if stmt["impl"] != "uncertified"]
    expected = Counter(scopes[g] for g in checked if g in scopes)
    if source.name == "blake_guarantees":
        expected["external_boxed_guarantee"] = 4
    for stmt in cert["statements"]:
        if stmt["impl"] in {"get_builtin_costs", "withdraw_gas_priced", "priced_refund"}:
            expected["runtime_return"] += 1
    match = re.search(r"proof scopes \[([^\]]+)\]", report)
    rows = match.group(1).split(", ") if match else []
    counts = {k: int(n) for k, n in (row.split("=") for row in rows)}
    # Range checks are a shared VM premise, counted separately for each actual implementation.
    counts.pop("range_check", None)
    if counts != expected:
        raise ValueError(f"{source.name}: proof scopes {counts} disagree with metadata {expected}")
    # The mutations below target fixed jump tables, AP offsets, and the
    # original three limb-verifier forms. Keep their exact source fixtures.
    # Current enum trees have a separate threshold and path mutation suite.
    if not (source.parent != CURRENT if mutate is None else mutate):
        return set(checked), 0
    trials = Mutations(checker, source, work, cert, ids)
    if source.name == "sn_storage":
        trials.system()
        trials.storage()
    elif source.name == "circuit_shared":
        trials.circuit()
    elif source.name in ("limbs", "circuit_failure"):
        trials.comparison()
    elif source.name in ("ec_points", "ec_ops"):
        trials.curve()
    elif source.name == "sn_cheatcode":
        trials.cheatcodes()
    elif source.name == "debug_branch":
        trials.diagnostics()
    elif source.name == "bounded_guarantees":
        trials.words("u128_to_u32_guarantees", [
            ("truncate the low word", 3, -1),
            ("swap the middle words", 7, -(1 << 32)),
            ("shift the high word by a different radix", 9, 1),
        ])
        i = ids.index("u128_to_u32_guarantees")
        for j in range(1, 5):
            cert = deepcopy(trials.cert)
            cert["scope"] = "partial"
            unclaim(cert["statements"][i+j])
            trials.reject(f"omit consumer {j} of four", "OBL-GLUE-HINT", cert=cert)
    elif source.name == "blake_blocks":
        trials.blake("")
    elif source.name == "blake_guarantees":
        trials.blake("_guarantees")
        trials.boxed_words()
    elif source.name == "qm31_ops":
        trials.packed()
    elif source.name == "integer_sqrt":
        trials.words("u256_sqrt", [
            ("weaken the root digit bound", 4, -1),
            ("omit high remainder bit check", 7, 1 << 32),
            ("divide the signed carry by an incorrect radix", 12, 1),
            ("alter the signed carry bias", 14, 1),
            ("drop a cross term", 18, -(1 << 32)),
            ("reconstruct the wrong high digit", 24, 1 << 32),
            ("return a truncated root", 26, -1),
            ("use the wrong remainder weight", 29, 1),
            ("jump past the last check", 34, 3),
            ("use an incorrect correction on the second arm", 39, -1),
        ])
    elif source.name == "dict_entries":
        trials.dictionary()
    elif source.name == "keccak_u256":
        trials.reversal()
    elif source.name == "boxed_enum_gas":
        trials.boxed()
    elif source.name == "amm_swap":
        trials.words("u256_is_zero", [("change the low exit", 1, 1), ("change the high exit", 3, 1)])
        trials.words("u256_safe_divmod", [
            ("compare the wrong limb", 4, -(1 << 32)),
            ("skip the comparison when high words agree", 6, 2),
            ("allow equality of divisor and remainder", 9, -1),
            ("misalign the second arm", 14, 1),
            ("offset the low multiplication", 16, 1 << 32),
            ("change the carry radix", 19, -1),
            ("disable the carry bit check", 20, 1 << 32),
            ("skip the zero high divisor check", 22, 2),
            ("use the same operand twice", 26, -(1 << 32)),
            ("jump past the small-factor bound", 28, 2),
            ("force a nonzero high divisor", 34, 1),
            ("weaken the cross-term bound", 44, -1),
            ("reconstruct the wrong dividend", 49, 1 << 32),
        ])
        i = ids.index("u256_safe_divmod")
        for j in (1, 2):
            cert = deepcopy(trials.cert)
            cert["scope"] = "partial"
            unclaim(cert["statements"][i+j])
            trials.reject(f"omit division obligation {j}", "OBL-GLUE-HINT", cert=cert)
    elif source.name == "u256_inv_mod":
        name = "u256_guarantee_inv_mod_n"
        trials.words(name, [
            ("swap inverse and factorization paths", 1, 1),
            ("omit a residue limb bound", 2, 1),
            ("shrink the reserved product workspace", 8, -1),
            ("bypass strict residue comparison", 10, 1),
            ("permit equality to the modulus", 13, -1),
            ("remove the inverse identity constant", 19, -1),
            ("alter lowest radix", 22, 1),
            ("remove low carry bit check", 23, -(1 << 32)),
            ("wrong middle product", 26, 1 << 32),
            ("shift first carry lower bound", 33, 1),
            ("shift first carry upper bound", 36, -1),
            ("omit a high product", 42, 1 << 32),
            ("change second carry radix", 45, 1),
            ("change second carry width", 50, -1),
            ("wrong highest product", 52, 1 << 32),
            ("wrong success jump", 54, -1),
            ("bind failure factor to another cell", 55, 1),
            ("permit trivial common divisor", 64, -1),
            ("constrain modulus to two on exceptional path", 70, 1),
            ("skip a failure cross term", 72, 1),
            ("ignore high factor limb", 85, 1 << 32),
            ("weaken common-factor bound", 96, -1),
            ("alter reconstructed modulus", 99, 1 << 32),
            ("wrong failure jump", 101, 1),
        ])
        i = ids.index(name)
        for edge in (0, 1):
            outputs = trials.cert["statements"][i]["branches"][edge]["refs_out"]
            for j in range(len(outputs)):
                edited = deepcopy(trials.cert)
                cell = edited["statements"][i]["branches"][edge]["refs_out"][j][-1]
                if j:
                    cell["deref"]["off"] -= 1
                else:
                    cell["binop"]["b"]["imm"] = str(7 if edge == 0 else 9)
                trials.reject("change inversion result", "certificate branch disagrees", cert=edited)
        for site, generic in enumerate(ids):
            if generic != name:
                continue
            invocation = json.loads(sierra.read_bytes())["statements"][site]["Invocation"]
            failure = invocation["branches"][1]["target"]["Statement"]
            for start, count in ((site + 1, 8), (failure, 2)):
                j = start + 1
                while ids[j] == "drop":
                    j += 1
                if ids[start] != "branch_align" or ids[j:j+count] != ["u128_mul_guarantee_verify"] * count:
                    raise ValueError("unexpected inversion verification path")
                # Leaving the old alignment on an unclaimed statement is
                # malformed. Test that separately from the valid omission
                # below, which must reach the inversion hint obligations.
                malformed = deepcopy(trials.cert)
                malformed["scope"] = "partial"
                claim = malformed["statements"][start]
                if claim["impl"] != "branch_align" or "align" not in claim:
                    raise ValueError("missing genuine inversion alignment")
                claim.update(impl="uncertified", hints=[])
                trials.reject(f"stale inversion alignment {start}",
                              "OBL-CERT-SHAPE: unexpected or missing statement field", cert=malformed)
                for index in range(start, j + count):
                    edited = deepcopy(trials.cert)
                    edited["scope"] = "partial"
                    unclaim(edited["statements"][index])
                    trials.reject(f"omit inversion obligation {index}", "OBL-GLUE-HINT", cert=edited)
        pc = trials.cert["statements"][i]["pc"]
        for offset in (0, 18, 71, 75, 89):
            row = next(r for r in trials.casm["instructions"] if r["pc"] == pc + offset)
            for j in range(len(row["hints"])):
                asm = deepcopy(trials.casm)
                hints = next(r for r in asm["instructions"] if r["pc"] == pc + offset)["hints"]
                hints[j] = re.sub(r"offset: -?\d+", "offset: 37", hints[j], count=1)
                trials.reject("wrong inversion hint input", "OBL-GLUE-HINT", casm=asm)
    elif source.name == "u512_divmod":
        name = "u512_safe_divmod_by_u256"
        trials.words(name, [
            ("allocate fewer product cells", 8, -1),
            ("ignore high remainder", 10, 1),
            ("weaken strict low remainder", 13, -1),
            ("unconstrain the low carry", 22, -(1 << 32)),
            ("omit a low product", 25, 1 << 32),
            ("change first middle radix", 29, 1),
            ("allow four in the first middle carry", 32, -1),
            ("duplicate a middle term", 36, 1 << 32),
            ("change second middle radix", 40, 1),
            ("allow four in the second middle carry", 43, -1),
            ("skip a final cross term", 46, 2),
            ("weaken top factor constraint", 68, -1),
            ("reconstruct wrong top product", 72, 1 << 32),
        ])
        i = ids.index(name)
        if ids[i + 1:i + 7] != ["drop", *["u128_mul_guarantee_verify"] * 5]:
            raise ValueError("unexpected u512_divmod structure")
        for j in range(1, 7):
            cert = deepcopy(trials.cert)
            cert["scope"] = "partial"
            unclaim(cert["statements"][i+j])
            trials.reject(f"omit long division obligation {j}", "OBL-GLUE-HINT", cert=cert)
    elif source.name == "u128_math":
        trials.product()
    elif source.name == "byte_array":
        trials.arithmetic()
    elif source.name == "boxes_spans":
        trials.jump_table()
        trials.static(True)
    elif source.name == "nullable_box":
        trials.static(False)
    elif source.name == "i8_math":
        trials.signed()
    elif source.name in ("hash_mix", "poseidon_hash"):
        trials.prices(oracle, work)
        trials.runtime(source.name)
    elif source.name in ("gas_with_builtins", "pedersen_hash"):
        trials.runtime(source.name)
    return set(checked), trials.count


def boxed_variant(oracle: Path, checker: Path, compilers: tuple[Path, ...],
                  work: Path, variant: str) -> int:
    """Legitimate Sierra variants of the returning guarantee helper.

    Each invalid transport must cause all producers to decline all four
    exported groups. Replacing the omitted claims must still fail in the
    complete kernel, even with exact CASM, hint strings and citations.
    """
    work.mkdir()
    program = json.loads((CORPUS / "blake_guarantees/program.sierra.json").read_bytes())
    stmts, funcs = program["statements"], program["funcs"]
    ids = invoked_ids(program)
    splits = [i for i, name in enumerate(ids) if name == "u128_to_u32_guarantees"]
    calls = [i for i, name in enumerate(ids) if name == "function_call"]
    if splits != [3, 5, 7, 8] or calls != [16, 23] or funcs[1]["entry_point"] != 14:
        raise ValueError("unexpected guarantee helper structure")
    if variant.startswith("swap_"):
        first = int(variant[5:])
        words = stmts[9]["Invocation"]["args"]
        words[first], words[first+1] = words[first+1], words[first]
    elif variant == "unused":
        # No in-program recipient verifies any block.
        del stmts[14:]
        del funcs[1:]
    elif variant == "unconsumed":
        # A third caller simply re-exports the pending result.
        extra = deepcopy(funcs[0])
        extra["entry_point"] = len(stmts)
        extra["id"]["id"] += 1000
        extra["id"]["debug_name"] = "unsettled"
        funcs.append(extra)
        temp, call = deepcopy(stmts[15:17])
        temp["Invocation"]["args"][0]["id"] = 0
        stmts.extend([temp, call, {"Return": call["Invocation"]["branches"][0]["results"]}])
    elif variant in {"interleaved", "other_message"}:
        # The first block is held live across the next call.
        program["statements"] = stmts[:17] + stmts[21:24] + stmts[17:21] + stmts[24:]
        if variant == "other_message":
            # Both messages are valid. Neither has its expected consumer.
            stmts[20]["Invocation"]["args"][2]["id"] = 7
            stmts[26]["Invocation"]["args"][2]["id"] = 2
    elif variant == "extra_counter_store":
        # A transparent extra store leaves the pending message untouched.
        stmts.insert(26, deepcopy(stmts[25]))
    else:
        raise ValueError(variant)
    sierra, casm = work / "program.sierra.json", work / "program.casm.json"
    cert, meta = work / "cert.json", work / "metadata.json"
    sierra.write_text(json.dumps(program))
    run(oracle, "cert", sierra, "--claims", "registry", "-o", cert)
    run(oracle, "casm", sierra, "-o", casm)
    run(oracle, "gas-meta", sierra, "-o", meta)
    for compiler in compilers:
        generated = work / "compiled.json"
        run(compiler, "compile", sierra, "-o", work / "compiled.casm",
            "--cert-v1", generated, "--claims", "registry")
        if generated.read_bytes() != cert.read_bytes():
            raise ValueError(f"{compiler}: different handling of {variant}")
    report = run(checker, "sierra-casm", sierra, casm, cert, "--meta", meta)
    data = json.loads(cert.read_bytes())
    scope = b"external_boxed_guarantee="
    if variant == "extra_counter_store":
        if data["scope"] != "complete" or scope + b"4" not in report:
            raise ValueError(f"legitimate message path lost: {report!r}")
        return 0
    if (data["scope"] != "partial" or scope in report
            or any(data["statements"][i]["impl"] != "uncertified" for i in splits)):
        raise ValueError(f"{variant}: unverified message claim: {report!r}")
    trial = Mutations(checker, work, work, data, invoked_ids(program))
    data["scope"] = "complete"
    for i in splits:
        stmt = data["statements"][i]
        stmt.update(impl="u128_to_u32_guarantees", hints=[{
            "pc": stmt["pc"],
            "constrained_by": {"lemma": "HairyCairoSpec.Refine.wordWitnessImpl_sound"},
        }])
    trial.reject(f"force settlement on {variant}", "OBL-SOUND", cert=data)
    return trial.count


def singleton(name: str) -> str:
    return f"""type felt252 = felt252 [storable: true, drop: true, dup: true, zero_sized: false];
type E = Enum<ut@E, felt252> [storable: true, drop: true, dup: true, zero_sized: false];

libfunc unwrap = {name}<E>;
libfunc store = store_temp<felt252>;

unwrap(arg) -> (x);
store(x) -> (out);
return(out);

demo::main@0(arg: E) -> (felt252);
"""


def discard_product_limb(dropped: str) -> str:
    kept = "high" if dropped == "low" else "low"
    return f"""type u128 = u128 [storable: true, drop: true, dup: true, zero_sized: false];
type U128MulGuarantee = U128MulGuarantee [storable: true, drop: false, dup: false, zero_sized: false];
type RangeCheck = RangeCheck [storable: true, drop: false, dup: false, zero_sized: false];

libfunc mul = u128_guarantee_mul;
libfunc discard = drop<u128>;
libfunc verify = u128_mul_guarantee_verify;
libfunc store_rc = store_temp<RangeCheck>;
libfunc store_limb = store_temp<u128>;

mul(a, b) -> (high, low, token);
discard({dropped}) -> ();
verify(rc, token) -> (next);
store_rc(next) -> (end);
store_limb({kept}) -> (value);
return(end, value);

demo::main@0(rc: RangeCheck, a: u128, b: u128) -> (RangeCheck, u128);
"""


def positive_cast() -> str:
    domain = "type A = BoundedInt<1, 4294967295> [storable: true, drop: true, dup: true, zero_sized: false];"
    return (field_cast_source(1, 31)
            .replace("type B =", domain + "\ntype B =")
            .replace("downcast<felt252, B>", "downcast<A, B>").replace("arg: felt252", "arg: A"))


def checked_sample(oracle: Path, checker: Path, compilers: tuple[Path, ...], work: Path,
                   program: str, *, partial: bool = False) -> tuple[Mutations, bytes]:
    """Compare all three producers and check the metered proof before mutation."""
    work.mkdir()
    text, sierra = work / "program.sierra", work / "program.sierra.json"
    asm, cert = work / "program.casm.json", work / "cert.json"
    meta, costs = work / "metadata.json", work / "costs.json"
    text.write_text(program)
    run(oracle, "assemble", text, "-o", sierra)
    run(oracle, "casm", sierra, "-o", asm)
    run(oracle, "cert", sierra, "--claims", "registry", "-o", cert)
    run(oracle, "gas-meta", sierra, "-o", meta)
    run(oracle, "gas-costs", sierra, "-o", costs)
    data = json.loads(cert.read_bytes())
    for compiler in compilers:
        compiled, generated = work / "compiled.casm", work / "compiled.json"
        run(compiler, "compile", sierra, "-o", compiled, "--cert-v1", generated, "--claims", "registry",
            "--target-cairo", data["upstream"].removeprefix("cairo-lang-"))
        if generated.read_bytes() != cert.read_bytes() or read_casm(compiled) != read_casm(asm):
            raise ValueError(f"{compiler}: different claims or CASM for {work.name}")
    mode = "sierra-casm" if partial else "sierra-casm-complete"
    report = run(checker, mode, sierra, asm, cert, "--meta", meta, "--costs", costs)
    expected = "partial" if partial else "complete"
    if data["scope"] != expected or (b"check_sound applies" in report) == partial:
        raise ValueError(f"unverified {work.name}: {report!r}")
    ids = invoked_ids(json.loads(sierra.read_bytes()))
    return Mutations(checker, work, work, data, ids), report


def declared_type(name: str, body: str, *, linear: bool = False) -> str:
    can_copy = str(not linear).lower()
    return (f"type {name} = {body} [storable: true, drop: {can_copy}, dup: {can_copy}, "
            "zero_sized: false];\n")


def bounded_division(n: int, d: int, lo: int = 1) -> str:
    """Sierra ranges are inclusive. Reuse a name if two output types coincide."""
    types = declared_type("RangeCheck", "RangeCheck", linear=True)
    names = {}
    for ty, bounds in (("A", (0, n-1)), ("B", (lo, d-1)), ("Q", (0, (n-1)//max(lo, 1))),
                       ("R", (0, d-2))):
        if bounds not in names:
            types += declared_type(ty, f"BoundedInt<{bounds[0]}, {bounds[1]}>")
            names[bounds] = ty
    types += declared_type("NZ", "NonZero<B>")
    return types + f"""
libfunc div = bounded_int_div_rem<A, B>;
libfunc discard_q = drop<{names[0, (n-1)//max(lo, 1)]}>;
libfunc discard_r = drop<{names[0, d-2]}>;
libfunc store = store_temp<RangeCheck>;

div(rc, a, b) -> (next, q, r);
discard_q(q) -> ();
discard_r(r) -> ();
store(next) -> (end);
return(end);

demo::main@0(rc: RangeCheck, a: A, b: NZ) -> (RangeCheck);
"""


def split_number(nonzero: bool) -> str:
    types = declared_type("RangeCheck", "RangeCheck", linear=True)
    if nonzero:
        for name, ty in (("i8", "i8"), ("A", "NonZero<i8>"), ("L", "BoundedInt<-128, -1>"),
                         ("H", "BoundedInt<0, 127>"), ("Low", "NonZero<L>"), ("High", "NonZero<H>")):
            types += declared_type(name, ty)
        op = "bounded_int_constrain<A, 0>"
    else:
        types += declared_type("A", "u16") + declared_type("Low", "i8")
        op = "downcast<A, Low>"
    return types + f"""
libfunc split = {op};
libfunc discard = drop<Low>;
{"libfunc other = drop<High>;" if nonzero else ""}
libfunc align = branch_align;
libfunc store = store_temp<RangeCheck>;

split(rc, x) {{ fallthrough(r, low) miss(s{", high" if nonzero else ""}) }};
align() -> ();
discard(low) -> ();
store(r) -> (out);
return(out);
miss:
align() -> ();
{"other(high) -> ();" if nonzero else ""}
store(s) -> (end);
return(end);

demo::main@0(rc: RangeCheck, x: A) -> (RangeCheck);
"""


def delayed_inverse() -> str:
    types = "".join(declared_type(name, name, linear=True)
                    for name in ("RangeCheck", "GasBuiltin", "U128MulGuarantee"))
    types += declared_type("u128", "u128")
    types += declared_type("U", "Struct<ut@core::integer::u256, u128, u128>")
    types += declared_type("NZ", "NonZero<U>")
    verified = "\n".join(f"verify(rc{i}, g{i}) -> (rc{i+1});" for i in range(8))
    return types + f"""
libfunc inv = u256_guarantee_inv_mod_n;
libfunc discard = drop<NZ>;
libfunc verify = u128_mul_guarantee_verify;
libfunc align = branch_align;
libfunc store = store_temp<RangeCheck>;
libfunc store_gas = store_temp<GasBuiltin>;
libfunc refund = redeposit_gas;

inv(rc, a, b) {{ fallthrough(rc0, answer, g0, g1, g2, g3, g4, g5, g6, g7) miss(r0, h0, h1) }};
align() -> ();
discard(answer) -> ();
store_gas(gas) -> (saved);
refund(saved) -> (balance);
{verified}
store(rc8) -> (out);
store_gas(balance) -> (ok);
return(out, ok);
miss:
align() -> ();
store_gas(gas) -> (saved2);
refund(saved2) -> (balance2);
verify(r0, h1) -> (r1);
verify(r1, h0) -> (r2);
store(r2) -> (end);
store_gas(balance2) -> (err);
return(end, err);

demo::main@0(rc: RangeCheck, gas: GasBuiltin, a: U, b: NZ) -> (RangeCheck, GasBuiltin);
"""


def empty_match() -> str:
    """A dead branch has a typed uninhabited payload and no legacy CASM trap."""
    return """type felt252 = felt252 [storable: true, drop: true, dup: true, zero_sized: false];
type Never = Enum<ut@Never> [storable: true, drop: true, dup: true, zero_sized: false];
type E = Enum<ut@E, felt252, Never> [storable: true, drop: true, dup: true, zero_sized: false];

libfunc unwrap = enum_match<E>;
libfunc align = branch_align;
libfunc store = store_temp<felt252>;
libfunc absurd = enum_match<Never>;

unwrap(arg) { fallthrough(x) dead(y) };
align() -> ();
store(x) -> (out);
return(out);
dead:
align() -> ();
absurd(y) { };

demo::main@0(arg: E) -> (felt252);
"""


def reject_source(trial: Mutations, program: dict, label: str, reason: str):
    """Rebind metadata so only the changed Sierra obligation explains refusal."""
    source, meta = trial.command[2], trial.command[-1]
    try:
        changed, metadata = source.with_name("altered.json"), meta.with_name("altered.meta")
        changed.write_text(json.dumps(program))
        data = json.loads(meta.read_bytes())
        data["sierra_sha256"] = hashlib.sha256(changed.read_bytes()).hexdigest()
        metadata.write_text(json.dumps(data))
        trial.command[2], trial.command[-1] = changed, metadata
        trial.reject(label, reason)
    finally:
        trial.command[2], trial.command[-1] = source, meta


def call_products(generic: str, *, discard: bool = False) -> str:
    """Make the verifier a separate function, writing each argument back to its own name."""
    types = "".join(declared_type(name, name, linear=True) for name in ("RangeCheck", "U128MulGuarantee"))
    types += declared_type("u128", "u128")
    if generic == "u128_guarantee_mul":
        lhs, rhs, first, second, count = "u128", "u128", "u128", "u128", 1
        args, prefix = "a, b", ""
    else:
        types += declared_type("U", "Struct<ut@core::integer::u256, u128, u128>")
        types += declared_type("NZ", "NonZero<U>")
        if generic == "u512_safe_divmod_by_u256":
            types += declared_type("W", "Struct<ut@core::integer::u512, u128, u128, u128, u128>")
            lhs, rhs, first, second, count = "W", "NZ", "W", "U", 5
        else:
            lhs, rhs, first, second, count = "U", "NZ", "U", "U", 1
        args, prefix = "rc0, a, b", "rc, "
    tokens = ", ".join(f"t{i}" for i in range(count))
    checks = []
    for i in range(count):
        token = f"t{count-1-i}"
        pointer = f"r{i}" if i else "rc"
        checks.extend([f"save({token}) -> ({token});", f"apply({pointer}, {token}) -> (r{i+1});"])
    sequence = "\n".join(checks)
    if discard:
        stores, results, tail = "drop", "", "return(end);"
        # Both orders of deletion occur independently of token order.
        drops = ("first(x) -> ();", "second(y) -> ();")
        lead = "\n".join(drops if first == second else reversed(drops)) + "\n"
    else:
        stores, results, lead = "store_temp", f", {first}, {second}", ""
        tail = "first(x) -> (lo);\nsecond(y) -> (hi);\nreturn(end, lo, hi);"
    return types + f"""
libfunc op = {generic};
libfunc verify = u128_mul_guarantee_verify;
libfunc store = store_temp<RangeCheck>;
libfunc save = store_temp<U128MulGuarantee>;
libfunc first = {stores}<{first}>;
libfunc second = {stores}<{second}>;
libfunc apply = function_call<user@demo::verify>;

op({args}) -> ({prefix}x, y, {tokens});
{lead}store(rc) -> (rc);
{sequence}
store(r{count}) -> (end);
{tail}
helper:
verify(source, token) -> (out);
store(out) -> (saved);
return(saved);

demo::main@0({"rc" if not prefix else "rc0"}: RangeCheck, a: {lhs}, b: {rhs}) -> (RangeCheck{results});
demo::verify@helper(source: RangeCheck, token: U128MulGuarantee) -> (RangeCheck);
"""


def check_both_drops(oracle: Path, checker: Path, compilers: tuple[Path, ...], root: Path) -> int:
    """Every intervening drop must be both eligible and certified."""
    count = 0
    for name in ("u128_guarantee_mul", "u256_safe_divmod", "u512_safe_divmod_by_u256"):
        trial, report = checked_sample(oracle, checker, compilers, root / ("discard_" + name),
                                       call_products(name, discard=True))
        if b"deferred=1" not in report or trial.ids[1:3] != ["drop", "drop"]:
            raise ValueError(f"missing deferred proof of both discarded outputs of {name}")
        for site in (1, 2, trial.ids.index("function_call") - 1):
            edited = deepcopy(trial.cert)
            edited["scope"] = "partial"
            unclaim(edited["statements"][site])
            trial.reject("omit a drop or a verifier argument", "OBL-GLUE-HINT", cert=edited)
        original = json.loads(trial.command[2].read_bytes())
        rows = original["statements"]
        outputs = rows[0]["Invocation"]["branches"][0]["results"]
        bad = {"drop twice": rows[1]["Invocation"]["args"][0], "drop token": outputs[-1]}
        if name != "u128_guarantee_mul":
            bad["drop pointer"] = outputs[0]
        for label, value in bad.items():
            source = deepcopy(original)
            source["statements"][2]["Invocation"]["args"] = [value]
            reject_source(trial, source, label, "OBL-GLUE-HINT")
        count += trial.count
    return count


def check_call_products(oracle: Path, checker: Path, compilers: tuple[Path, ...], root: Path) -> int:
    count = 0
    for name in ("u128_guarantee_mul", "u256_safe_divmod", "u512_safe_divmod_by_u256"):
        work = root / ("out_of_line_" + name)
        trial, report = checked_sample(oracle, checker, compilers, work, call_products(name))
        if b"deferred=1" not in report or trial.cert["statements"][0]["impl"] != name:
            raise ValueError(f"missing deferred proof of {name}")
        calls = [i for i, g in enumerate(trial.ids) if g == "function_call"]
        verifier = trial.ids.index("u128_mul_guarantee_verify")
        if len(calls) != (5 if name.startswith("u512") else 1):
            raise ValueError(f"unexpected number of calls in {name}")
        for site in (1, *(i-1 for i in calls), verifier, verifier+1):
            edited = deepcopy(trial.cert)
            edited["scope"] = "partial"
            unclaim(edited["statements"][site])
            trial.reject("omit a caller or callee obligation", "OBL-GLUE-HINT", cert=edited)
        for attack in ("store", "order", "return", "type"):
            source = json.loads(trial.command[2].read_bytes())
            stmts = source["statements"]
            if attack == "store":
                stmts[2]["Invocation"]["branches"][0]["results"] = stmts[1]["Invocation"]["args"]
            elif attack == "order":
                stmts[verifier]["Invocation"]["args"].reverse()
            elif attack == "return":
                stmts[-1]["Return"] = stmts[verifier+1]["Invocation"]["args"]
            else:
                func = source["funcs"][-1]
                # Same width as the returned RangeCheck. The dedicated
                # verifier guard must still require the actual type.
                func["signature"]["ret_types"][0] = source["type_declarations"][2]["id"]
            reject_source(trial, source, f"change verifier {attack}", "OBL-GLUE-HINT")
        if len(calls) > 1:
            source = json.loads(trial.command[2].read_bytes())
            stmts = source["statements"]
            first = stmts[calls[0]]["Invocation"]
            second = stmts[calls[1]]["Invocation"]
            second["args"][1] = first["args"][1]
            reject_source(trial, source, "verify the same product twice", "OBL-GLUE-HINT")
        count += trial.count
    return count


def tuple_inverse(extra_stores: int = 0) -> str:
    """Pack both failure products into one tuple. Each split lives in its own helper."""
    types = "".join(declared_type(name, name, linear=True)
                    for name in ("RangeCheck", "U128MulGuarantee"))
    types += declared_type("u128", "u128")
    types += declared_type("U", "Struct<ut@core::integer::u256, u128, u128>")
    types += declared_type("NZ", "NonZero<U>")
    types += "type Unit = Struct<ut@Tuple> [storable: true, drop: true, dup: true, zero_sized: true];\n"
    for name, fields in (("Pair", "U128MulGuarantee, U128MulGuarantee"),
                         ("One", "U128MulGuarantee"), ("Head", "U128MulGuarantee, One"),
                         ("Tail", "U128MulGuarantee, Unit")):
        types += declared_type(name, f"Struct<ut@Tuple, {fields}>", linear=True)
    verified = "\n".join(f"verify(rc{i}, g{i}) -> (rc{i+1});" for i in range(8))
    padding = "save_pair(pair) -> (pair);\n" * extra_stores
    return types + f"""
libfunc inv = u256_guarantee_inv_mod_n;
libfunc discard = drop<NZ>;
libfunc verify = u128_mul_guarantee_verify;
libfunc align = branch_align;
libfunc store = store_temp<RangeCheck>;
libfunc save = store_temp<U128MulGuarantee>;
libfunc save_pair = store_temp<Pair>;
libfunc save_one = store_temp<One>;
libfunc save_head = store_temp<Head>;
libfunc save_tail = store_temp<Tail>;
libfunc pair_up = struct_construct<Pair>;
libfunc wrap = struct_construct<One>;
libfunc cons_h = struct_construct<Head>;
libfunc cons_t = struct_construct<Tail>;
libfunc empty = struct_construct<Unit>;
libfunc unpair = struct_deconstruct<Pair>;
libfunc unwrap = struct_deconstruct<One>;
libfunc head = struct_deconstruct<Head>;
libfunc tail = struct_deconstruct<Tail>;
libfunc skip = drop<Unit>;
libfunc check_pair = function_call<user@demo::pair>;
libfunc split_pair = function_call<user@demo::split_pair>;
libfunc check_one = function_call<user@demo::one>;
libfunc split_one = function_call<user@demo::split_one>;
libfunc check_unit = function_call<user@demo::unit>;
libfunc check_token = function_call<user@demo::token>;

inv(rc, a, b) {{ fallthrough(rc0, answer, g0, g1, g2, g3, g4, g5, g6, g7) miss(r0, h0, h1) }};
align() -> ();
discard(answer) -> ();
{verified}
store(rc8) -> (out);
return(out);
miss:
align() -> ();
pair_up(h0, h1) -> (packed);
store(r0) -> (r0);
save_pair(packed) -> (packed);
check_pair(r0, packed) -> (r1);
store(r1) -> (end);
return(end);
pair_entry:
{padding}save_pair(pair) -> (pair);
split_pair(pair) -> (view);
head(view) -> (left, next);
store(ptr) -> (ptr);
save_one(next) -> (next);
check_one(ptr, next) -> (ptr1);
save(left) -> (left);
check_token(ptr1, left) -> (ptr2);
return(ptr2);
split_pair_entry:
unpair(both) -> (fst, snd);
wrap(snd) -> (right);
cons_h(fst, right) -> (list);
save_head(list) -> (list);
return(list);
one_entry:
save_one(one) -> (one);
split_one(one) -> (last);
tail(last) -> (item, unit);
check_unit(unit) -> ();
store(raw) -> (raw);
save(item) -> (item);
check_token(raw, item) -> (result);
return(result);
split_one_entry:
unwrap(single) -> (value);
empty() -> (nil);
cons_t(value, nil) -> (singleton);
save_tail(singleton) -> (singleton);
return(singleton);
unit_entry:
skip(nothing) -> ();
return();
token_entry:
verify(source, token) -> (updated);
store(updated) -> (saved);
return(saved);

demo::main@0(rc: RangeCheck, a: U, b: NZ) -> (RangeCheck);
demo::pair@pair_entry(ptr: RangeCheck, pair: Pair) -> (RangeCheck);
demo::split_pair@split_pair_entry(both: Pair) -> (Head);
demo::one@one_entry(raw: RangeCheck, one: One) -> (RangeCheck);
demo::split_one@split_one_entry(single: One) -> (Tail);
demo::unit@unit_entry(nothing: Unit) -> ();
demo::token@token_entry(source: RangeCheck, token: U128MulGuarantee) -> (RangeCheck);
"""


def check_tuple_inverse(oracle: Path, checker: Path, compilers: tuple[Path, ...], root: Path) -> int:
    def trial_for(name: str, extra: int = 0, partial: bool = False) -> Mutations:
        trial, report = checked_sample(oracle, checker, compilers, root / name,
                                       tuple_inverse(extra), partial=partial)
        impl = "uncertified" if partial else "u256_guarantee_inv_mod_n"
        if trial.cert["statements"][0]["impl"] != impl or (b"deferred=1" in report) == partial:
            raise ValueError(f"unexpected verification of {name}: {report!r}")
        return trial

    trial = trial_for("tuple_inverse")
    if len(trial.ids) != 52 or trial.ids[14] != "struct_construct" or trial.ids[49] != "u128_mul_guarantee_verify":
        raise ValueError("tuple inversion test changed layout")
    # No intermediate helper step is optional, including the drop of a zero-cell unit.
    for site in [14, 15, 16, *(i for i in range(20, 52) if trial.ids[i] not in ("", "function_call"))]:
        edited = deepcopy(trial.cert)
        edited["scope"] = "partial"
        unclaim(edited["statements"][site])
        trial.reject(f"omit tuple-helper step {site}", "OBL-GLUE-HINT", cert=edited)

    for attack in ("duplicate", "wrong pointer", "renamed pair", "alias input", "wrong pair width",
                   "wrong pair type",
                   "wrong result type", "bad split", "duplicate field", "recursive split", "lost return",
                   "lost product", "wrong unit", "wrong verifier", "repeated parameter", "unit width"):
        source = json.loads(trial.command[2].read_bytes())
        stmts, funcs = source["statements"], source["funcs"]

        def step(i: int) -> dict:
            return stmts[i]["Invocation"]

        if attack == "duplicate":
            step(14)["args"][1] = step(14)["args"][0]
        elif attack == "wrong pointer":
            step(17)["args"].reverse()
        elif attack == "renamed pair":
            step(16)["branches"][0]["results"] = step(15)["args"]
        elif attack == "alias input":
            step(25)["args"][1] = step(25)["args"][0]
        elif attack in ("wrong pair width", "wrong pair type"):
            # One holds a single guarantee. Head and Pair both hold two
            # guarantees, but Head nests the second in One. An unchanged
            # parameter layout is needed to reach the helper type check.
            one = funcs[3]["params"][1]["ty"]
            head = funcs[2]["signature"]["ret_types"][0]
            ty = one if attack == "wrong pair width" else head
            funcs[1]["params"][1]["ty"] = funcs[1]["signature"]["param_types"][1] = ty
        elif attack == "wrong result type":
            funcs[1]["signature"]["ret_types"][0] = source["type_declarations"][2]["id"]
        elif attack == "bad split":
            step(29)["libfunc_id"] = step(42)["libfunc_id"]
        elif attack == "duplicate field":
            step(31)["args"][1] = step(31)["args"][0]
        elif attack == "recursive split":
            step(29)["libfunc_id"] = step(21)["libfunc_id"]
        elif attack == "lost return":
            stmts[33]["Return"] = step(29)["args"]
        elif attack == "lost product":
            step(27)["args"][1] = step(25)["args"][1]
        elif attack == "wrong unit":
            step(37)["args"] = step(39)["args"]
        elif attack == "wrong verifier":
            step(49)["args"].reverse()
        elif attack == "repeated parameter":
            funcs[3]["params"][1]["id"] = funcs[3]["params"][0]["id"]
        else:
            # Replace the unit member in Tail by another product.
            fields = source["type_declarations"][-1]["long_id"]["generic_args"]
            fields[2] = fields[1]
        reason = "OBL-GLUE-HINT"
        if attack == "wrong pair width":
            reason = "OBL-GLUE-ENTRY"
        elif attack == "repeated parameter":
            # Building the entry environment fails before helper traversal.
            reason = f"variable {funcs[3]['params'][0]['id']['id']} defined twice"
        reject_source(trial, source, "tuple helper " + attack, reason)

    # This helper executes 35 steps, counting both calls to the leaf verifier.
    # All producers agree on the limit. Over it, a forged complete claim fails.
    at_limit = trial_for("tuple_inverse_limit", 29)
    over_limit = trial_for("tuple_inverse_over", 30, partial=True)
    edited = deepcopy(over_limit.cert)
    edited["scope"] = "complete"
    edited["statements"][0] = at_limit.cert["statements"][0]
    over_limit.reject("over-budget tuple helper", "OBL-GLUE-HINT", cert=edited)
    return trial.count + over_limit.count


def check_boundaries(oracle: Path, checker: Path, compilers: tuple[Path, ...], root: Path) -> int:
    """Reach both sides of each bounded division rule, and the largest legal denominator."""
    def check(name: str, program: str) -> tuple[Mutations, bytes]:
        return checked_sample(oracle, checker, compilers, root / name, program)

    factor = 2**123 + 17 * 2**64
    cases = [
        ("small_rhs", bounded_division(2**128, factor), "bounded_div_rem", (2,)),
        ("small_q", bounded_division(factor, factor+1), "bounded_div_rem_four", (3, 7)),
        ("split", bounded_division(factor+1, factor+1), "bounded_div_rem_four", (3, 7, 9, 13)),
        ("split_max", bounded_division(2**128, 2**128+1), "bounded_div_rem_four", (3, 7, 9, 13)),
        ("split_nz", split_number(True), "bounded_int_constrain", (1, 6)),
        ("cast_signed", split_number(False), "downcast", (3, 8)),
    ]
    for name, target, offsets in (("unsigned", "u32", (5, 10, 16)),
                                  ("positive", "BoundedInt<1, 63>", (5, 10, 15, 18)),
                                  ("signed", "BoundedInt<-10, 19>", (5, 10, 15, 18))):
        program = split_number(False).replace("u16", "i64").replace("i8", target)
        cases.append(("two_sided_" + name, program, "downcast_both", offsets))
    count = check_call_products(oracle, checker, compilers, root)
    count += check_both_drops(oracle, checker, compilers, root)
    count += check_tuple_inverse(oracle, checker, compilers, root)
    for name, program, impl, offsets in cases:
        trial, _ = check(name, program)
        first = trial.cert["statements"][0]
        hints = 2 if impl == "downcast_both" or len(offsets) == 4 else 1
        if first["impl"] != impl or len(first["hints"]) != hints:
            raise ValueError(f"{name}: unexpected layout")
        trial.words(trial.ids[0], [(f"alter bound or split jump at word {i}", i, -1) for i in offsets])
        for hint in first["hints"]:
            asm = deepcopy(trial.casm)
            row = next(r for r in asm["instructions"] if r["pc"] == hint["pc"])
            row["hints"][0] = re.sub(r"offset: -?\d+", "offset: 37", row["hints"][0], count=1)
            trial.reject("change arithmetic hint input", "OBL-GLUE-HINT", casm=asm)
        edited = deepcopy(trial.cert)
        edited["statements"][0]["branches"][0]["refs_out"][0][0]["binop"]["b"]["imm"] = "0"
        trial.reject("omit range-check consumption", "certificate branch disagrees", cert=edited)
        count += trial.count

    trial, report = check("dead_arm", empty_match())
    if (trial.cert["statements"][-1]["impl"] != "enum_match_empty"
            or b"external_empty_enum=1" not in report):
        raise ValueError("unlabelled reliance on an uninhabited enum")
    for site in (0, 4):
        edited = deepcopy(trial.cert)
        edited["scope"] = "partial"
        unclaim(edited["statements"][site])
        trial.reject("omit the carrier or its alignment", "OBL-GLUE-EMPTY", cert=edited)
    program = json.loads(trial.command[2].read_bytes())
    fields = program["type_declarations"][-1]["long_id"]["generic_args"]
    fields[2] = fields[1]
    reject_source(trial, program, "substitute an inhabited one-cell payload", "OBL-GLUE-EMPTY")
    count += trial.count

    snapshot = (empty_match().replace("= enum_match<E>", "= enum_snapshot_match<E>")
                .replace("libfunc align", "libfunc disable = disable_ap_tracking;\nlibfunc align")
                .replace("align() -> ();", "align() -> ();\ndisable() -> ();"))
    trial, report = check("snapshot_arm", snapshot)
    if b"external_empty_enum=1" not in report:
        raise ValueError("unlabelled empty snapshot arm")
    edited = deepcopy(trial.cert)
    edited["scope"] = "partial"
    unclaim(edited["statements"][-2])
    trial.reject("omit the disjoint path certificate", "OBL-GLUE-EMPTY", cert=edited)
    count += trial.count

    entry = (empty_match().replace("libfunc align", "libfunc save = store_temp<Never>;\n"
                                   "libfunc impossible = function_call<user@demo::dead>;\nlibfunc align")
             .replace("absurd(y) { };", "save(y) -> (stored);\nimpossible(stored) -> (z);\n"
                      "return(z);\nentry:\nabsurd(n) { };")
             + "demo::dead@entry(n: Never) -> (felt252);\n")
    trial, report = check("dead_helper", entry)
    if b"external_empty_enum=1" not in report:
        raise ValueError("unlabelled empty parameter")
    edited = deepcopy(trial.cert)
    call = edited["statements"][trial.ids.index("function_call")]
    if call["branches"][0]["ap_change"] != 2:
        raise ValueError("a standalone empty match must allocate no cells")
    call["branches"][0]["ap_change"] = 3
    trial.reject("invent AP growth for the empty callee", "OBL-GLUE-AP", cert=edited)
    program = json.loads(trial.command[2].read_bytes())
    func = program["funcs"][-1]
    inhabited = program["type_declarations"][0]["id"]
    func["params"][0]["ty"] = func["signature"]["param_types"][0] = inhabited
    reject_source(trial, program, "replace uninhabited parameter by a felt", "OBL-GLUE-EMPTY")
    count += trial.count

    trial, report = check("postpone_inverse", delayed_inverse())
    if b"deferred=1" not in report:
        raise ValueError("missing verification for deferred inversion")
    for site in (3, 4, 17, 18):
        if trial.ids[site] not in {"store_temp", "redeposit_gas"}:
            raise ValueError("missing expected store or refund before verification")
        edited = deepcopy(trial.cert)
        edited["scope"] = "partial"
        unclaim(edited["statements"][site])
        trial.reject("omit a necessary intervening consumer", "OBL-GLUE-HINT", cert=edited)
        for overwrite in (False, True):
            program = json.loads(trial.command[2].read_bytes())
            stmts = program["statements"]
            token = stmts[0]["Invocation"]["branches"][int(site > 4)]["results"][-1]
            step = stmts[site]["Invocation"]
            if overwrite:
                step["branches"][0]["results"][0] = token
            else:
                step["args"][0] = token
            reject_source(trial, program, "use or shadow a live product token", "OBL-GLUE-HINT")
    return count + trial.count


def narrow_shapes(oracle: Path, checker: Path, compilers: tuple[Path, ...], work: Path,
                  program: str, impl: str) -> int:
    """Check the exact witness before perturbing otherwise valid singleton, cast or product claims."""
    trial, report = checked_sample(oracle, checker, compilers, work, program)
    data = trial.cert
    if data["statements"][0]["impl"] != impl:
        raise ValueError(f"unverified {work.name}: {report!r}")
    if impl == "enum_match_single":
        edited = deepcopy(data)
        edited["statements"][0]["branches"][0]["refs_out"][0][0]["deref"]["off"] -= 1
        trial.reject("return the tag in place of the payload", "certificate branch disagrees", cert=edited)
        edited = deepcopy(data)
        edited["statements"][0]["impl"] = "enum_match"
        trial.reject("claim a two-variant match", "expected", cert=edited)
    elif impl == "downcast_positive":
        if b"range_check=1" not in report:
            raise ValueError("missing positive cast proof scope")
        trial.words("downcast", [
            ("wrong comparison destination", 1, 1),
            ("wrong lower bound of the rejection arm", 3, -1),
            ("wrong upper bound of the acceptance arm", 8, 1),
        ])
        edited = deepcopy(trial.casm)
        hints = edited["instructions"][0]["hints"]
        hints[0] = hints[0].replace("value: -32", "value: -31")
        trial.reject("weaken the comparison hint", "OBL-GLUE-HINT", casm=edited)
        for pc in (len(trial.casm["bytecode"]), 2**64 + 7):
            # Neither a one-past-end hint nor an unbounded address can be
            # allowed to enter or size the per-word citation index.
            edited = deepcopy(trial.casm)
            edited["instructions"].append(dict(edited["instructions"][0], pc=pc))
            trial.reject("hint outside the code", "OBL-GLUE-HINT", casm=edited)
        for branch in (0, 1):
            edited = deepcopy(data)
            out = edited["statements"][0]["branches"][branch]["refs_out"]
            out[0][0]["binop"]["b"]["imm"] = "2"
            trial.reject("wrong range-check consumption", "certificate branch disagrees", cert=edited)
    else:
        if b"deferred=1" not in report or b"range_check=1" not in report:
            raise ValueError("missing deferred verification or range-check proof scope")
        for i in (1, 2):
            edited = deepcopy(data)
            edited["scope"] = "partial"
            unclaim(edited["statements"][i])
            trial.reject("omit a necessary drop or guarantee verifier", "OBL-GLUE-HINT", cert=edited)
        edited = deepcopy(data)
        values = edited["statements"][0]["branches"][0]["refs_out"][2]
        values[2], values[3] = values[3], values[2]
        trial.reject("swap high and low in the token", "certificate branch disagrees", cert=edited)
    return trial.count


def check_narrow_shapes(oracle: Path, checker: Path, compilers: tuple[Path, ...], work: Path) -> int:
    examples = [
        ("single", singleton("enum_match"), "enum_match_single"),
        ("single_snapshot", singleton("enum_snapshot_match"), "enum_match_single"),
        ("positive", positive_cast(), "downcast_positive"),
        ("drop_high", discard_product_limb("high"), "u128_guarantee_mul"),
        ("drop_low", discard_product_limb("low"), "u128_guarantee_mul"),
    ]
    return sum(narrow_shapes(oracle, checker, compilers, work / name, source, impl)
               for name, source, impl in examples)


def delayed_consumer(oracle: Path, checker: Path, compilers: tuple[Path, ...], work: Path):
    """A valid Sierra program with a use of the product before verification.

    The original zero-cost conversion commutes with verification in this
    example. Neither the bytes of the verifier nor its presence later in the
    program justify the stronger relation at the producing instruction.
    """
    program = json.loads((CORPUS / "u128_math/program.sierra.json").read_bytes())
    ids = invoked_ids(program)
    i = ids.index("u128_guarantee_mul")
    if ids[i + 1:i + 3] != ["u128_mul_guarantee_verify", "u128_to_felt252"]:
        raise ValueError("unexpected u128_math structure")
    stmts = program["statements"]
    stmts[i + 1], stmts[i + 2] = stmts[i + 2], stmts[i + 1]
    sierra, casm = work / "program.sierra.json", work / "program.casm.json"
    cert, meta = work / "cert.json", work / "metadata.json"
    sierra.write_text(json.dumps(program))
    run(oracle, "cert", sierra, "--claims", "registry", "-o", cert)
    run(oracle, "casm", sierra, "-o", casm)
    run(oracle, "gas-meta", sierra, "-o", meta)
    for compiler in compilers:
        generated = work / "compiled.json"
        run(compiler, "compile", sierra, "-o", work / "compiled.casm",
            "--cert-v1", generated, "--claims", "registry")
        if generated.read_bytes() != cert.read_bytes():
            raise ValueError(f"{compiler}: different handling of the unpaired product")
    report = run(checker, "sierra-casm", sierra, casm, cert, "--meta", meta)
    data = json.loads(cert.read_bytes())
    if (data["statements"][i]["impl"] != "uncertified" or data["scope"] != "partial"
            or b"deferred=" in report or b"left unclaimed" in report):
        raise ValueError(f"unpaired product treated as certifiable: {report!r}")
    trial = Mutations(checker, work, work, data, ids)
    witness = data["statements"][i]
    witness.update(impl="u128_guarantee_mul", hints=[{
        "pc": witness["pc"], "constrained_by": {"lemma": "HairyCairoSpec.Refine.mulWitnessImpl_sound"},
    }])
    trial.reject("claim a product with a delayed consumer", "OBL-GLUE-HINT", cert=data)
    return trial.count


def reordered_checks(oracle: Path, checker: Path, compilers: tuple[Path, ...], work: Path,
                     case: str, branch: int, *, forward: bool = False):
    """Accept a full reversal, and refuse a partial transposition.

    The two product branches of an inversion are checked separately.
    With only two tokens a transposition already reverses the full path.
    """
    program = json.loads((CORPUS / case / "program.sierra.json").read_bytes())
    ids = invoked_ids(program)
    name = "u512_safe_divmod_by_u256" if case == "u512_divmod" else "u256_guarantee_inv_mod_n"
    i = ids.index(name)
    start = i + 2 if branch == 0 else (
        program["statements"][i]["Invocation"]["branches"][1]["target"]["Statement"] + 1
    )
    count = 5 if case == "u512_divmod" else (2 if branch else 8)
    if ids[start:start+count] != ["u128_mul_guarantee_verify"] * count:
        raise ValueError(f"unexpected product sequence on {case}/{branch}")
    inputs = [program["statements"][start+j]["Invocation"]["args"] for j in range(count)]
    if forward:
        changed = [args[1] for args in reversed(inputs)]
        for args, token in zip(inputs, changed, strict=True):
            args[1] = token
    else:
        inputs[0][1], inputs[1][1] = inputs[1][1], inputs[0][1]
    sierra, casm = work / "program.sierra.json", work / "program.casm.json"
    cert, meta = work / "cert.json", work / "metadata.json"
    sierra.write_text(json.dumps(program))
    run(oracle, "cert", sierra, "--claims", "registry", "-o", cert)
    run(oracle, "casm", sierra, "-o", casm)
    run(oracle, "gas-meta", sierra, "-o", meta)
    for compiler in compilers:
        generated = work / "compiled.json"
        run(compiler, "compile", sierra, "-o", work / "compiled.casm",
            "--cert-v1", generated, "--claims", "registry")
        if generated.read_bytes() != cert.read_bytes():
            raise ValueError(f"{compiler}: different handling of the reordered checks")
    report = run(checker, "sierra-casm", sierra, casm, cert, "--meta", meta)
    data = json.loads(cert.read_bytes())
    if forward:
        if data["scope"] != "complete" or b"check_sound applies" not in report:
            raise ValueError(f"unverified forward {case} path {branch}: {report!r}")
        trial = Mutations(checker, work, work, data, ids)
        for j in range(count):
            edited = deepcopy(data)
            edited["scope"] = "partial"
            unclaim(edited["statements"][start+j])
            trial.reject("omit a forward product check", "OBL-GLUE-HINT", cert=edited)
        return trial.count
    if (data["statements"][i]["impl"] != "uncertified" or data["scope"] != "partial"
            or b"left unclaimed" in report):
        raise ValueError(f"reordered {case} path {branch} treated as certifiable: {report!r}")
    trial = Mutations(checker, work, work, data, ids)
    data["statements"][i]["impl"] = name
    trial.reject("claim reordered products", "OBL-GLUE-HINT", cert=data)
    return trial.count


def specialized_call(oracle: Path, checker: Path, compilers: tuple[Path, ...], work: Path, name: str):
    """Check real coupon and estimation calls. Reject even size-compatible type mismatches."""
    work.mkdir()
    text, sierra = work / "program.sierra", work / "program.sierra.json"
    casm, cert = work / "program.casm.json", work / "cert.json"
    meta, costs = work / "metadata.json", work / "costs.json"
    case = "estimate_signature" if name.startswith("wrong_") else name
    source = (CASES / f"{case}.sierra").read_text()
    if name == "wrong_types":
        source = source.replace("libfunc estimate", (
            "type u128 = u128 [storable: true, drop: true, dup: true, zero_sized: false];\n"
            "libfunc save = store_temp<u128>;\nlibfunc estimate"
        )).replace("copy@stub(x: felt252) -> (felt252)", "copy@stub(x: u128) -> (u128)")
        source = source.replace("stub:\nstore(x)", "stub:\nsave(x)")
    elif name == "wrong_ap":
        source = source.replace("copy, 1,", "copy, 0,")
    text.write_text(source)
    run(oracle, "assemble", text, "-o", sierra)
    run(oracle, "casm", sierra, "-o", casm)
    run(oracle, "cert", sierra, "--claims", "registry", "-o", cert)
    run(oracle, "gas-meta", sierra, "-o", meta)
    run(oracle, "gas-costs", sierra, "-o", costs)
    data = json.loads(cert.read_bytes())
    for compiler in compilers:
        generated = work / "compiled.json"
        run(compiler, "compile", sierra, "-o", work / "compiled.casm",
            "--cert-v1", generated, "--claims", "registry")
        if generated.read_bytes() != cert.read_bytes():
            raise ValueError(f"{compiler}: different call claims on {name}")
    program = json.loads(sierra.read_bytes())
    ids = invoked_ids(program)
    trial = Mutations(checker, work, work, data, ids)
    generic = "coupon_call" if name.startswith("coupon") else "dummy_function_call"
    index = ids.index(generic)
    claim = data["statements"][index]
    if name.startswith("wrong_"):
        run(checker, "sierra-casm", sierra, casm, cert, "--meta", meta)
        if claim["impl"] != "uncertified" or data["scope"] != "partial":
            raise ValueError(f"claimed incompatible target on {name}")
        edited = deepcopy(data)
        edited["scope"] = "complete"
        edited["statements"][index]["impl"] = generic
        reason = "OBL-GLUE-AP" if name == "wrong_ap" else "invalid call target or signature"
        trial.reject(name, reason, cert=edited)
        return trial.count
    report = run(checker, "sierra-casm-complete", sierra, casm, cert, "--meta", meta, "--costs", costs)
    if claim["impl"] != generic or b"check_sound applies" not in report:
        raise ValueError(f"unverified call on {name}")
    trial.words(generic, [("wrong call opcode", 0, 1), ("wrong callee", 1, 1)])
    edited = deepcopy(data)
    edited["statements"][index]["branches"][0]["ap_change"] = 1
    trial.reject("wrong call AP", "OBL-GLUE-AP", cert=edited)
    if claim["branches"][0]["refs_out"]:
        edited = deepcopy(data)
        edited["statements"][index]["branches"][0]["refs_out"][0][0]["deref"]["off"] -= 1
        trial.reject("wrong call result", "OBL-GLUE-STACK", cert=edited)

    def reject_program(label: str, reason: str, bad: dict):
        sierra.write_text(json.dumps(bad))
        metadata = json.loads(meta.read_bytes())
        metadata["sierra_sha256"] = hashlib.sha256(sierra.read_bytes()).hexdigest()
        meta.write_text(json.dumps(metadata))
        trial.reject(label, reason)

    edited = deepcopy(program)
    edited["statements"][index]["Invocation"]["branches"][0]["target"] = {"Statement": index + 1}
    reject_program("explicit call branch", "call must fall through", edited)
    if generic == "coupon_call":
        edited = deepcopy(program)
        edited["statements"][index]["Invocation"]["args"].reverse()
        reject_program("ticket in argument slot", "OBL-GLUE-STACK", edited)
        edited = deepcopy(program)
        ticket = next(d["long_id"] for d in edited["type_declarations"]
                      if d["long_id"]["generic_id"] == "Coupon")
        ticket["generic_args"][0]["UserFunc"]["id"] += 1
        reject_program("ticket for another function", "invalid call target or signature", edited)
    else:
        edited = deepcopy(program)
        call = next(d["long_id"] for d in edited["libfunc_declarations"]
                    if d["long_id"]["generic_id"] == generic)
        call["generic_args"][2] = {"Value": [1, [7]]}
        reject_program("wrong declared arity", "invalid call target or signature", edited)
        if name == "estimate_signature":
            edited = deepcopy(program)
            edited["funcs"][1]["signature"]["param_types"][0]["id"] += 1
            reject_program("wrong callee parameter", "signature and parameter types differ", edited)
    return trial.count


def field_cast(oracle: Path, checker: Path, compilers: tuple[Path, ...], work: Path,
               lower: int, upper: int) -> int:
    """Check offsets, complement split and both branch references for the field case."""
    work.mkdir()
    text, sierra = work / "program.sierra", work / "program.sierra.json"
    casm, cert = work / "program.casm.json", work / "cert.json"
    meta, costs = work / "metadata.json", work / "costs.json"
    text.write_text(field_cast_source(lower, upper))
    run(oracle, "assemble", text, "-o", sierra)
    run(oracle, "casm", sierra, "-o", casm)
    run(oracle, "cert", sierra, "--claims", "registry", "-o", cert)
    run(oracle, "gas-meta", sierra, "-o", meta)
    run(oracle, "gas-costs", sierra, "-o", costs)
    data = json.loads(cert.read_bytes())
    for compiler in compilers:
        generated = work / "compiled.json"
        run(compiler, "compile", sierra, "-o", work / "compiled.casm",
            "--cert-v1", generated, "--claims", "registry")
        if generated.read_bytes() != cert.read_bytes():
            raise ValueError(f"{compiler}: different field downcast claims on {lower}..{upper}")
    report = run(checker, "sierra-casm-complete", sierra, casm, cert, "--meta", meta, "--costs", costs)
    if (data["statements"][0]["impl"] != "downcast_field"
            or b"check_sound applies" not in report or b"range_check=1" not in report):
        raise ValueError(f"unverified downcast on {lower}..{upper}: {report!r}")
    ids = invoked_ids(json.loads(sierra.read_bytes()))
    trial = Mutations(checker, work, work, data, ids)
    if (lower, upper) == (11, 17):
        trial.words("downcast", [
            ("wrong range success target", 1, 1),
            ("wrong complement translation", 3, 1),
            ("different split scalar", 5, 1),
            ("wrong remainder bound", 9, -1),
            ("wrong maximum quotient", 13, -1),
            ("skip rejection guard", 15, 2),
            ("make unreachable guard satisfiable", 17, -1),
            ("wrong lower endpoint", 19, 1),
            ("wrong upper endpoint", 22, -1),
        ])
        for branch in (0, 1):
            edited = deepcopy(data)
            out = edited["statements"][0]["branches"][branch]["refs_out"]
            out[0][0]["binop"]["b"]["imm"] = str(3 - branch)
            trial.reject("wrong range-check consumption", "certificate branch disagrees", cert=edited)
        edited = deepcopy(data)
        edited["statements"][0]["branches"][0]["refs_out"][1][0]["deref"]["off"] -= 1
        trial.reject("different returned felt", "certificate branch disagrees", cert=edited)
    if upper == -1 or lower == 11:
        for pc in (0, 2 if upper == -1 else 4):
            edited = deepcopy(trial.casm)
            row = next(i for i in edited["instructions"] if i["pc"] == pc)
            row["hints"][0] = re.sub(r"offset: -?\d+", "offset: 7", row["hints"][0], count=1)
            trial.reject("different comparison or split arguments", "OBL-GLUE-HINT", casm=edited)
    return trial.count


def squash_offsets(oracle: Path, checker: Path, compilers: tuple[Path, ...], work: Path) -> int:
    """Keep the arena and dictionary as buffer expressions on the call to squash."""
    work.mkdir()
    source = (CORPUS / "dict_entries/program.sierra").read_text()
    text, sierra = work / "program.sierra", work / "program.sierra.json"
    casm, cert = work / "program.casm.json", work / "cert.json"
    meta, costs = work / "metadata.json", work / "costs.json"
    text.write_text(source[:source.index("store_temp<RangeCheck>([0])")]
                    + "felt252_dict_squash<felt252>([0], [2], [3], [19]) -> ([20], [22], [21], [23]);\n"
                    + source[source.index("squashed_felt252_dict_entries<felt252>([23])"):])
    run(oracle, "assemble", text, "-o", sierra)
    run(oracle, "casm", sierra, "-o", casm)
    run(oracle, "cert", sierra, "--claims", "registry", "-o", cert)
    run(oracle, "gas-meta", sierra, "-o", meta)
    run(oracle, "gas-costs", sierra, "-o", costs)
    data = json.loads(cert.read_bytes())
    ids = invoked_ids(json.loads(sierra.read_bytes()))
    trial = Mutations(checker, work, work, data, ids)
    for compiler in compilers:
        generated, output = work / "compiled.json", work / "compiled.casm.json"
        run(compiler, "compile", sierra, "-o", output, "--cert-v1", generated, "--claims", "registry")
        asm = json.loads(output.read_bytes())
        if (generated.read_bytes() != cert.read_bytes()
                or any(asm[k] != trial.casm[k] for k in ("bytecode", "instructions"))):
            raise ValueError(f"{compiler}: different squash output on nonzero buffer offsets")
    report = run(checker, "sierra-casm-complete", sierra, casm, cert, "--meta", meta, "--costs", costs)
    if b"check_sound applies" not in report or b"external_squash=2" not in report:
        raise ValueError(f"unverified squash with offsets: {report!r}")
    generic = "felt252_dict_squash"
    pc = data["statements"][ids.index(generic)]["pc"]
    words = trial.casm["bytecode"]
    if (words[pc + 3], words[pc + 5]) != ("3", "9"):
        raise ValueError("expected nonzero arena and dictionary offsets")
    trial.words(generic, [
        ("read prior arena record", 3, -3),
        ("omit last access", 5, -3),
        ("invent one more access", 5, 3),
        ("misplace inner call after immediate words", 7, -2),
    ])
    return trial.count


def main(oracle: Path, checker: Path, *compilers: Path, legacy_oracle: Path | None = None):
    metadata = [tomllib.loads(p.read_text()) for p in (ROOT / "libfuncs").glob("*/libfunc.toml")]
    scopes = {m["id"]: m["proof_scope"] for m in metadata if "proof_scope" in m}
    cases = sorted(f.parent for root in (CORPUS, CURRENT) for f in root.glob("*/program.sierra.json"))
    if {p.name for p in cases if p.parent == CURRENT} != {p.name for p in cases if p.parent == CORPUS}:
        raise ValueError("both release profiles must contain the same source cases")
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(int(os.getenv("HC_CHECK_JOBS", "4"))) as pool:
        if legacy_oracle:
            # Legacy: the historical corpus as the 2.19.6 oracle pinned it.
            jobs = [(legacy_oracle if case.parent == CORPUS else oracle, case, case.parent == CORPUS)
                    for case in cases]
        else:
            # Release: the historical Sierra through the 2.22.0 oracle only.
            replayed = list(pool.map(lambda c: replay_case(oracle, c, Path(tmp) / "replayed"),
                                     [c for c in cases if c.parent == CORPUS]))
            jobs = [(oracle, case, False) for case in cases if case.parent == CURRENT]
            jobs += [(oracle, case, True) for case in replayed]
        futures = [pool.submit(check_case, profile_oracle, checker, case, Path(tmp) / f"case_{i}", scopes, mutate)
                   for i, (profile_oracle, case, mutate) in enumerate(jobs)]
        claimed, mutations = zip(*(f.result() for f in futures))
        # V2 is a direct Sierra fixture with four entry points.
        direct = Path(tmp) / "limbs"
        direct.mkdir()
        program = direct / "program.sierra.json"
        run(oracle, "assemble", CASES / "limbs.sierra", "-o", program)
        run(oracle, "casm", program, "-o", direct / "program.casm.json")
        direct_ids, direct_count = check_case(oracle, checker, direct, Path(tmp) / "widths", scopes)
        delayed = delayed_consumer(oracle, checker, compilers, Path(tmp))
        delayed += check_narrow_shapes(oracle, checker, compilers, Path(tmp))
        delayed += check_boundaries(oracle, checker, compilers, Path(tmp))
        for case, branch in (("u512_divmod", 0), ("u256_inv_mod", 0), ("u256_inv_mod", 1)):
            delayed += reordered_checks(oracle, checker, compilers, Path(tmp), case, branch, forward=True)
            if not branch:
                delayed += reordered_checks(oracle, checker, compilers, Path(tmp), case, branch)
        # Inclusive bounds. Cover each omitted adjustment, signed encodings,
        # both sides far from zero and the largest width upstream accepts.
        intervals = [(0, 12), (-23, -1), (-19, 33), (11, 17), (2**128 - 13, 2**128 - 1),
                     (0, LIMIT - 2), (-2**248, -2**248 + 6), (2**248, 2**248 + 6)]
        casts = [pool.submit(field_cast, oracle, checker, compilers, Path(tmp) / f"cast_{i}", lo, hi)
                 for i, (lo, hi) in enumerate(intervals)]
        delayed += sum(f.result() for f in casts)
        calls = [pool.submit(specialized_call, oracle, checker, compilers, Path(tmp) / name, name)
                 for name in ("coupons", "coupon_gas", "estimation", "estimate_signature",
                              "wrong_types", "wrong_ap")]
        delayed += sum(f.result() for f in calls)
        delayed += squash_offsets(oracle, checker, compilers, Path(tmp) / "offsets")
        boxes = [pool.submit(boxed_variant, oracle, checker, compilers, Path(tmp) / v, v)
                 for v in ("swap_0", "swap_4", "swap_8", "swap_12", "unused", "unconsumed",
                           "interleaved", "other_message", "extra_counter_store")]
        delayed += sum(f.result() for f in boxes)
    missing = set(scopes).difference(*claimed, direct_ids)
    if missing:
        raise ValueError(f"no claimed invocation of restricted IDs {sorted(missing)}")
    if not sum(mutations):
        raise ValueError("no negative cases ran")
    route = "legacy 2.19.6 oracle" if legacy_oracle else "Cairo 2.22.0 oracle only"
    print(f"proof scopes ({route}): {len(scopes)} IDs matched across {len(jobs)} programs and 4 limb widths, "
          f"4 specialized calls, {len(intervals)} complete field downcasts, {sum(mutations) + direct_count + delayed} altered registry claims rejected")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("oracle", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("compilers", type=Path, nargs="*")
    parser.add_argument("--legacy", type=Path, help="legacy 2.19.6 oracle for the historical corpus (not a release check)")
    options = parser.parse_args()
    main(options.oracle, options.checker, *options.compilers, legacy_oracle=options.legacy)
