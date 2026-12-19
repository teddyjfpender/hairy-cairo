"""Locate differences in two already validated Sierra v1 documents.

The caller applies the comparison policy. This only explains a mismatch. Source
anchors identify unambiguous function declarations, never speculative expression
spans. A generated function can be traced to the first source caller.
The optional placement map reports where native Lowered binding ranges came
from, including synthetic operations that have no source range.
"""
from __future__ import annotations

from collections import deque
from itertools import zip_longest
from pathlib import Path
import re


SECTIONS = ("type_declarations", "libfunc_declarations", "statements", "funcs")
ABSENT = object()


def difference(left, right, path=""):
    """Return a JSON pointer and both leaves. Distinguish null and a missing key."""
    if type(left) is type(right):
        if isinstance(left, dict):
            for key in sorted(left.keys() | right.keys()):
                a, b = left.get(key, ABSENT), right.get(key, ABSENT)
                if a != b or type(a) is not type(b):
                    token = key.replace("~", "~0").replace("/", "~1")
                    return difference(a, b, path + "/" + token)
        elif isinstance(left, list):
            for i, (a, b) in enumerate(zip_longest(left, right, fillvalue=ABSENT)):
                if a != b or type(a) is not type(b):
                    return difference(a, b, f"{path}/{i}")
    return {"pointer": path, **{k: v for k, v in (("native", left), ("reference", right)) if v is not ABSENT}}


def functions(source: Path):
    # Exclude strings and comments, preserving absolute UTF-8 byte offsets.
    data = source.read_bytes()
    names = {}
    for match in re.finditer(rb"""//[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|\bfn\s+([A-Za-z_]\w*)""", data):
        if not match[1]:
            continue
        start, end = match.span(1)
        name = match[1].decode("ascii")
        names[name] = None if name in names else {
            "bytes": [start, end], "line": data.count(b"\n", 0, start) + 1,
        }
    return names


def anchor(program, section, index, names):
    """Use first site referencing the mismatched declaration or its enclosing type."""
    if index >= len(program[section]):
        return None
    funcs = program["funcs"]
    libs = program["libfunc_declarations"]
    labels = [f["id"].get("debug_name", "") for f in funcs]
    typ = {index} if section == "type_declarations" else set()
    if typ:
        parents = {}
        for i, row in enumerate(program["type_declarations"]):
            for arg in row["long_id"]["generic_args"]:
                if "Type" in arg:
                    parents.setdefault(arg["Type"]["id"], []).append(i)
        todo = list(typ)
        while todo:
            for parent in parents.get(todo.pop(), []):
                if parent not in typ:
                    typ.add(parent)
                    todo.append(parent)
    lib = {index} if section == "libfunc_declarations" else set()
    if typ:
        lib.update(i for i, row in enumerate(libs) if any(
            "Type" in arg and arg["Type"]["id"] in typ for arg in row["long_id"]["generic_args"]))
    pc = index if section == "statements" else None
    fn = index if section == "funcs" else None
    owners = {f["entry_point"]: i for i, f in enumerate(funcs)}
    callers = {}
    owner = None
    for i, s in enumerate(program["statements"]):
        owner = owners.get(i, owner)
        if "Invocation" in s:
            op = s["Invocation"]["libfunc_id"]["id"]
            if pc is None and op in lib:
                pc = i
            for arg in libs[op]["long_id"]["generic_args"]:
                if "UserFunc" in arg and owner is not None:
                    callers.setdefault(arg["UserFunc"]["id"], []).append(owner)
        if pc == i:
            fn = owner
    if fn is None:
        fn = next((i for i, f in enumerate(funcs) if any(t["id"] in typ for t in
                   f["signature"]["param_types"] + f["signature"]["ret_types"])), None)
    if fn is None:
        return None
    result = {"function": labels[fn], "entry": funcs[fn]["entry_point"]}
    if pc is not None:
        result["statement"] = pc
        invocation = program["statements"][pc].get("Invocation")
        result["operation"] = "return" if invocation is None else libs[
            invocation["libfunc_id"]["id"]]["long_id"]["generic_id"]
    todo, seen = deque([fn]), set()
    while todo:
        i = todo.popleft()
        if i in seen:
            continue
        seen.add(i)
        label = labels[i].split("::{", 1)[0].split("::<", 1)[0].split("{", 1)[0]
        name = label.split("::")[-1]
        if not label.startswith("core::") and names.get(name):
            result["declaration"] = {"name": name, "via_caller": i != fn, **names[name]}
            break
        todo.extend(callers.get(i, ()))
    return result


def placed_statement(placement, location):
    """Resolve a Sierra PC through the exact producer block and instruction map.

    A match target has one inserted branch_align before the block's body.
    A goto may fall through without emitting any statement. Generated AP
    controls and jumps can have no binding location at all.
    """
    doc, witness = placement
    pc = location.get("statement", location["entry"])
    for body, proof in zip(doc["functions"], witness["functions"], strict=True):
        if body["id"] != proof["id"]:
            raise ValueError("Lowered function maps disagree")
        for block, image in zip(body["blocks"], proof["blocks"], strict=True):
            start, stop = image["start"], image["stop"]
            if not start <= pc < stop:
                continue
            if image["id"] != block["id"]:
                raise ValueError("Lowered block maps disagree")
            reasons = {r["at"]: r for r in image["decisions"]}
            offset = pc - start - int(reasons.get(start, {}).get("op") == "branch_align")
            statements = block["statements"]
            if offset < 0:
                stmt = {}
                name = "branch_align"
            elif offset < len(statements):
                stmt = statements[offset]
                name = stmt["op"]["name"]
            else:
                stmt = block["end"]
                name = stmt["op"]["name"] if "op" in stmt else {"return": "return", "goto": "jump"}[stmt["kind"]]
            if "operation" in location and name != location["operation"]:
                raise ValueError(f"Lowered mapping for statement {pc} gives {name}, expected {location['operation']}")
            return {"function_id": body["id"], "block": block["id"], "range": [start, stop],
                    "operation": name, "binding_bytes": stmt.get("span"),
                    "decision": reasons.get(pc, {}).get("reason")}
    raise ValueError(f"missing Lowered map for Sierra statement {pc}")


def first_differences(native, reference, source: Path, placement=None) -> dict:
    """First differing row in each section, with canonical declaration IDs."""
    if native == reference:
        return {}
    names = functions(source)
    report = {}
    for section in SECTIONS:
        a, b = native[section], reference[section]
        for index, (x, y) in enumerate(zip_longest(a, b, fillvalue=ABSENT)):
            if x != y:
                report[section] = {
                    "counts": [len(a), len(b)],
                    **difference(x, y, f"/{section}/{index}"),
                    "locations": {key: anchor(doc, section, index, names)
                                  for key, doc in (("native", native), ("reference", reference))},
                }
                location = report[section]["locations"]["native"]
                if placement is not None and location is not None:
                    location["placed"] = placed_statement(placement, location)
                break
    metadata = [{k: v for k, v in p.items() if k not in SECTIONS} for p in (native, reference)]
    if metadata[0] != metadata[1]:
        report["metadata"] = difference(*metadata)
    return report
