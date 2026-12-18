"""Observed Sierra specializations for the D-GEN and D-SIERRA-SIM report.

No certificate producer supplies the signature data. The oracle resolves it
from the input Sierra through its linked upstream program registry. Widths
also have to agree with the independent Lean type-size function.
"""

from __future__ import annotations

from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / "checker/HairyCairoChecker/Registry.lean"


def relation_index():
    """Point reviewers at the exact executable relation and its precondition.

    The constructor is chosen by the compiled Lean `sourceAt` function. These
    snippets are only source links. They never select or prove a relation.
    """
    source = REGISTRY.read_bytes()
    code = source.decode().splitlines()
    start = code.index("def Impl.sem : Impl → ExecSem") + 1
    clauses = {}
    for line, clause in enumerate(code[start:], start + 1):
        if not clause.strip():
            break
        match = re.fullmatch(r"  \| \.(\w+)\b.* => .+", clause)
        require(match and match[1] not in clauses, f"review Impl.sem line {line}: {clause}")
        clauses[match[1]] = {"line": line, "rule": clause.strip()}
    return {
        "source": REGISTRY.relative_to(ROOT).as_posix(),
        "source_sha256": sha256(source).hexdigest(),
        "precondition": "(HairyCairoChecker.Impl.sem implementation runContext).pre inputs",
        "postcondition": "(HairyCairoChecker.Impl.sem implementation runContext).rel branch inputs outputs",
        "context": "V1.sourceAt uses verified gas amounts and counts. Sierra.implFor_sem removes layout dependence.",
        "by_constructor": clauses,
    }


def require(condition, message):
    if not condition:
        raise ValueError(message)


def by_id(rows):
    table = {r["id"]["id"]: r for r in rows}
    require(len(table) == len(rows), "duplicate declaration")
    return table


def check_linear_flow(statements, funcs, signatures, types):
    """Check exact live type maps at every join, independently of cell widths.

    Every function is a root. Calls use their actual upstream signature and
    the callee's declarations. This enforces nominal typing and linearity
    over the sampled graph. It cannot by itself discharge a deferred product
    or strengthen the conditional return theorem.
    """
    tokens = {k for k, d in types.items() if "Guarantee" in d["long_id"]["generic_id"]}
    candidates = {k: [arg["Type"]["id"] for arg in d["long_id"]["generic_args"] if "Type" in arg]
                  for k, d in types.items() if k not in tokens}
    # Conservatively flag a type referring to a token, including through
    # tuples, snapshots and boxes. Constants and phantom uses may count too.
    while more := {k for k, refs in candidates.items() if k not in tokens and tokens.intersection(refs)}:
        tokens.update(more)
    visited, joins, calls, returns = set(), set(), set(), set()
    transport = set()

    def bind(env, names, expected, pc):
        for var, ty in zip(names, expected, strict=True):
            key = var["id"]
            require(ty in types and key not in env, f"{pc}: invalid type or live overwrite {key}")
            env[key] = ty

    def consume(env, names, expected, pc):
        for var, ty in zip(names, expected, strict=True):
            key = var["id"]
            require(env.pop(key, None) == ty, f"{pc}: consumed absent or wrong-typed variable {key}")

    for function in funcs.values():
        start = function["entry_point"]
        params = function["params"]
        declared = function["signature"]
        expected = [t["id"] for t in declared["param_types"]]
        require([p["ty"]["id"] for p in params] == expected, f"{start}: parameter types")
        initial = {}
        bind(initial, [p["id"] for p in params], expected, start)
        incoming = {}
        todo = [(start, initial)]
        while todo:
            pc, env = todo.pop()
            require(type(pc) is int and 0 <= pc < len(statements), f"bad target {pc}")
            if pc in incoming:
                require(env == incoming[pc], f"{pc}: live types differ at join")
                joins.add(pc)
                if tokens.intersection(env.values()):
                    transport.add((pc, "join"))
                continue
            incoming[pc] = env.copy()
            visited.add(pc)
            stmt = statements[pc]
            if "Return" in stmt:
                returns.add(pc)
                result = [r["id"] for r in declared["ret_types"]]
                if tokens.intersection(result):
                    transport.add((pc, "return"))
                consume(env, stmt["Return"], result, pc)
                require(not env, f"{pc}: live variables left at return")
                continue
            inv = stmt["Invocation"]
            sig = signatures[inv["libfunc_id"]["id"]]
            inputs = [p["type"] for p in sig["params"]]
            consume(env, inv["args"], inputs, pc)
            if sig["generic"] == "function_call":
                calls.add(pc)
                callee = funcs[sig["arguments"][0]["UserFunc"]["id"]]["signature"]
                outputs = [r["type"] for r in sig["branches"][0]["results"]]
                require(inputs == [p["id"] for p in callee["param_types"]]
                        and outputs == [r["id"] for r in callee["ret_types"]], f"{pc}: callee ABI")
                if tokens.intersection(inputs + outputs):
                    transport.add((pc, "call"))
            if sig["generic"] in ("struct_construct", "struct_deconstruct", "into_box", "unbox"):
                if tokens.intersection(inputs):
                    transport.add((pc, sig["generic"]))
            for edge, branch in zip(inv["branches"], sig["branches"], strict=True):
                out = env.copy()
                bind(out, edge["results"], [r["type"] for r in branch["results"]], pc)
                target = edge["target"]
                todo.append((pc + 1 if target == "Fallthrough" else target["Statement"], out))
    require(visited == set(range(len(statements))), "unreachable statement outside linear check")
    return {"statements": len(visited), "joins": sorted(joins), "calls": sorted(calls),
            "returns": sorted(returns), "guarantee_type_transports": sorted(transport)}


def unsupported_origin(name):
    """Only label explicitly unimplemented operations as upstream gaps.

    The fallback includes implemented operations outside our comparison
    domain. This avoids treating an adapter limit as a simulator defect.
    """
    if name == "array_pop_front_consume":
        return "upstream-result-arity"
    if (name in {"upcast", "downcast", "const_as_immediate", "const_as_box",
                 "withdraw_gas_all", "get_builtin_costs", "get_unspent_gas",
                 "pedersen", "hades_permutation", "cheatcode", "unsafe_panic",
                 "tuple_from_span", "enum_from_bounded_int", "u128_byte_reverse",
                 "u128_to_u32_guarantees",
                 "coupon_buy", "coupon_refund", "dummy_function_call", "trace",
                 "match_nullable", "null", "squashed_felt252_dict_entries"}
            or name.startswith(("bounded_int_", "bytes31_", "int_range_", "u256_", "u512_",
                                "blake", "qm31_", "m31_", "gas_reserve_", "array_snapshot_",
                                "felt252_dict_entry_", "nullable_", "class_hash_",
                                "contract_address_", "storage_address_", "storage_base_address_"))
            or (name.startswith("ec_") and name not in {"ec_point_try_new_nz", "ec_point_unwrap"})
            or name.endswith("_syscall")
            or re.fullmatch(r"i(?:8|16|32|64|128)_.+", name)
            or re.fullmatch(r"u(?:8|16|32|64)_(?:is_zero|safe_divmod|bitwise)", name)):
        return "upstream-unimplemented"
    return "outside-adapter-domain"


def family(name):
    meta = ROOT / "libfuncs" / name / "libfunc.toml"
    require(meta.is_file(), f"{name}: missing registry metadata")
    data = tomllib.loads(meta.read_text())
    require(data["id"] == name, f"{name}: wrong registry metadata")
    # The per-ID restriction is descriptive. The actual conditions of any
    # concrete profile or layout come from its checked receipt and relation.
    return {
        "metadata_profile": data["upstream"]["version"],
        "metadata_status": data["status"],
        "lean_module": data.get("lean_module"),
        "notes": data.get("notes", ""),
        "metadata_scope": data.get("proof_scope"),
        "declared_specializations": 0,
        "invoked_specializations": 0,
        "three_way_specializations": 0,
        "lean_vm_only_specializations": 0,
        "unvisited_specializations": 0,
        "certified_statements": 0,
        "visited_statements": 0,
        "visited_branches": 0,
        "static_branches": 0,
        "evaluations": 0,
        "lean_vm_only_evaluations": 0,
        "lean_vm_only_branches": 0,
        "implementations": set(),
        "origins": set(),
    }


class Catalogue:
    """One release. An identity is local to a source, never a naked ID."""

    def __init__(self, ids):
        self.families = {name: family(name) for name in ids}
        require(len(self.families) == len(ids) and ids, "empty or ambiguous generic inventory")

    def record(self, origin, rows, visited, three_way):
        for row in rows:
            stats = self.families[row["generic"]]
            stats["declared_specializations"] += 1
            if not row["sites"]:
                row["dynamic_evidence"] = "declaration_only"
                continue
            stats["invoked_specializations"] += 1
            stats["origins"].add(origin)
            for site in row["sites"]:
                pc = site["statement"]
                stats["implementations"].add(site["impl"])
                if site["impl"] != "uncertified":
                    stats["certified_statements"] += 1
                stats["static_branches"] += len(site["branches"])
                hits = [visited[pc, b] for b in range(len(site["branches"]))]
                site["executions"] = hits
                if not three_way:
                    stats["lean_vm_only_evaluations"] += sum(hits)
                    stats["lean_vm_only_branches"] += sum(int(n > 0) for n in hits)
                    continue
                stats["visited_statements"] += int(any(hits))
                stats["visited_branches"] += sum(int(n > 0) for n in hits)
                stats["evaluations"] += sum(hits)
            ran = any(any(site["executions"]) for site in row["sites"])
            evidence = ("three_way" if three_way else "lean_vm_only") if ran else "unvisited"
            row["dynamic_evidence"] = evidence
            stats[evidence + "_specializations"] += 1

    def summary(self):
        totals = Counter()
        rows = {}
        partition = {k: [] for k in ("three_way", "lean_vm_only", "unvisited", "no_invocation")}
        missing = {}
        for generic, data in sorted(self.families.items()):
            rows[generic] = {k: sorted(v) if isinstance(v, set) else v for k, v in data.items()}
            participants = ("three_way" if data["evaluations"] else
                            "lean_vm_only" if data["lean_vm_only_evaluations"] else
                            "unvisited" if data["invoked_specializations"] else "no_invocation")
            partition[participants].append(generic)
            if participants != "three_way":
                reason = unsupported_origin(generic)
                if generic == "bitwise":
                    reason = "upstream-result-order"
                if reason == "outside-adapter-domain":
                    reason = "needs-independent-case-or-adapter-review"
                missing.setdefault(reason, []).append(generic)
            require(data["invoked_specializations"] == sum(
                data[k + "_specializations"] for k in ("three_way", "lean_vm_only", "unvisited")),
                f"{generic}: incomplete specialization partition")
            totals["supported_ids"] += 1
            totals["invoked_ids"] += int(data["invoked_specializations"] > 0)
            totals["executed_ids"] += int(data["evaluations"] > 0)
            for k in ("declared_specializations", "invoked_specializations", "certified_statements",
                      "visited_statements", "visited_branches", "static_branches", "evaluations",
                      "lean_vm_only_evaluations", "lean_vm_only_branches",
                      "three_way_specializations", "lean_vm_only_specializations",
                      "unvisited_specializations"):
                totals[k] += data[k]
        for group, names in partition.items():
            totals[group + "_ids"] = len(names)
        require(sum(map(len, partition.values())) == totals["supported_ids"]
                and sum(map(len, missing.values())) + totals["executed_ids"] == totals["supported_ids"],
                "incomplete generic ID partition")
        return {"totals": dict(totals), "families": rows, "generic_partition": partition,
                "remaining_generic_ids": missing,
                "partition_scope": "Highest participant count at any executed call site. "
                                   "Specializations are counted separately per source declaration. "
                                   "This does not establish coverage of unseen concrete types or branches."}


class Specializations:
    """Check the registry proof and the dynamic trace against upstream signatures."""

    def __init__(self, version, program, cert, signatures, sizes, withheld=(), scalar_gas=False):
        self.program = program
        self.statements = program["statements"]
        self.types = by_id(program["type_declarations"])
        self.funcs = by_id(program["funcs"])
        self.sizes = sizes
        decls = by_id(program["libfunc_declarations"])
        self.rows = {row["id"]: row for row in signatures["signatures"]}
        require(version == signatures["upstream"] and self.rows.keys() == decls.keys()
                and len(self.rows) == len(signatures["signatures"]), "specialization table mismatch")
        require(cert["scope"] == ("partial" if withheld else "complete")
                and len(cert["statements"]) == len(self.statements),
                "unexpected statement proof scope")
        self.edges = set()
        self.visited = Counter()
        self.unsupported = set()
        for key, row in self.rows.items():
            d = decls[key]["long_id"]
            row.update(generic=d["generic_id"], arguments=d["generic_args"], sites=[])
            for port in row["params"] + [o for b in row["branches"] for o in b["results"]]:
                ty = port["type"]
                require(ty in self.types and port["cells"] == sizes[str(ty)]
                        and type(port["cells"]) is int and port["cells"] >= 0,
                        f"{d}: inconsistent type width {port}")
        for pc, (stmt, proof) in enumerate(zip(self.statements, cert["statements"], strict=True)):
            require((proof["impl"] == "uncertified") == (pc in withheld), f"{pc}: unexpected proof gap")
            if "Return" in stmt:
                self.edges.add((pc, 0))
                continue
            inv = stmt["Invocation"]
            row = self.rows[inv["libfunc_id"]["id"]]
            if not row["comparison_domain"] and not (scalar_gas and row.get("requires_scalar_gas")):
                self.unsupported.add(row["generic"])
            require(len(inv["args"]) == len(row["params"]), f"{pc}: signature arity")
            site = {"statement": pc, "impl": proof["impl"], "pc": proof["pc"],
                    "hints": proof["hints"], "branches": []}
            row["sites"].append(site)
            edges = zip(inv["branches"], row["branches"], proof["branches"], strict=True)
            for b, (edge, sig, witness) in enumerate(edges):
                self.edges.add((pc, b))
                widths = [x["cells"] for x in sig["results"]]
                require(len(edge["results"]) == len(widths)
                        and [len(ref) for ref in witness["refs_out"]] == widths,
                        f"{pc}/{b}: certificate and upstream output layouts differ")
                require((edge["target"] == "Fallthrough") == (row["fallthrough"] == b),
                        f"{pc}/{b}: incompatible fallthrough")
                site["branches"].append({"target": edge["target"], "ap_change": witness["ap_change"]})
        self.linear = check_linear_flow(self.statements, self.funcs, self.rows, self.types)

    def bind_relations(self, clauses, relations, casm, receipt):
        """Match independently derived proof names, scope counts and actual hint operands."""
        require(len(relations) == len(self.statements), "relation inventory length")
        hints = {op["pc"]: op["hints"] for op in casm["instructions"] if op["hints"]}
        counts = Counter()
        for row in self.rows.values():
            for site in row["sites"]:
                i = site["statement"]
                relation = relations[i]
                if row["generic"] in {"function_call", "coupon_call", "dummy_function_call"}:
                    require(site["impl"] == row["generic"] and relation is None and not site["hints"],
                            f"{i}: local instead of whole-program call proof")
                    site["call_rule"] = "HairyCairoChecker.V1.check_sound"
                    continue
                require(relation, f"{i}: no implementation for {row['generic']}")
                constructor = relation["implementation"].split()[0].split(".")[-1]
                require(constructor in clauses, f"unknown registry constructor {constructor}")
                relation["constructor"] = constructor
                site["registry"] = relation
                if site["impl"] == "uncertified":
                    require(receipt is None and not site["hints"], f"{i}: unsupported claim")
                    continue
                require(relation["claim"] == site["impl"], f"{i}: mismatched Lean relation")
                for h in site["hints"]:
                    require(h["constrained_by"]["lemma"] == relation["lemma"],
                            f"{i}: mismatched lemma citation")
                    h["operations"] = hints.pop(h["pc"])
                if scope := relation["scope"]:
                    counts[scope] += 1
                if relation["runtime_return"]:
                    counts["runtime_return"] += 1
                if relation["exported_word_guarantee"]:
                    counts["external_boxed_guarantee"] += 1
        if receipt is not None:
            require(not hints, f"unbound hint operations at {sorted(hints)}")
            # rcUses comes from actual layout, omitted by the source-only
            # projection. Its count stays in the original strict receipt.
            scopes = {k: n for k, n in receipt["proof_scopes"].items() if k != "range_check"}
            require(scopes == counts, f"receipt scope mismatch {scopes} vs {counts}")

    def inspect(self, entry, trace):
        """Check dynamic call, return, and edge continuity and every cell count."""
        require(trace, "empty execution")
        func = self.funcs[entry]
        pc = func["entry_point"]
        stack, path = [], []
        for event in trace:
            b = event["branch"]
            require(pc == event["index"] and (pc, b) in self.edges, f"unexpected edge {event}")
            self.visited[pc, b] += 1
            stmt = self.statements[pc]
            if "Return" in stmt:
                widths = [self.sizes[str(t["id"])] for t in func["signature"]["ret_types"]]
                require(len(stmt["Return"]) == len(widths) and event["inputs"] == widths
                        and not event["outputs"], f"wrong return widths at {pc}")
                if stack:
                    func, pc = stack.pop()
                else:
                    pc = None
                continue
            inv = stmt["Invocation"]
            row = self.rows[inv["libfunc_id"]["id"]]
            require(event["inputs"] == [p["cells"] for p in row["params"]]
                    and event["outputs"] == [r["cells"] for r in row["branches"][b]["results"]],
                    f"Lean and upstream layouts differ at {pc}/{b}: {event} vs {row}")
            if len(inv["branches"]) > 1:
                path.append(b)
            target = inv["branches"][b]["target"]
            pc = pc + 1 if target == "Fallthrough" else target["Statement"]
            if row["generic"] == "function_call":
                stack.append((func, pc))
                func = self.funcs[row["arguments"][0]["UserFunc"]["id"]]
                pc = func["entry_point"]
        require(pc is None and not stack, "incomplete trace")
        return path

    def export(self, catalogue, origin, three_way):
        catalogue.record(origin, self.rows.values(), self.visited, three_way)
        return {
            "signature_table": list(self.rows.values()),
            "linear": self.linear,
            "type_table": [{"id": ty, **decl["long_id"], "cells": self.sizes.get(str(ty))}
                           for ty, decl in self.types.items()],
            "branches_with_returns": len(self.edges),
            "visited_with_returns": len(self.visited),
            "missing_operations": {name: unsupported_origin(name) for name in sorted(self.unsupported)},
        }
