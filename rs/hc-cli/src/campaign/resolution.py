"""Resolve trait dispatch against Scarb's selected Starknet compilation unit."""

import json
import os
import tempfile
from pathlib import Path

from history import atomic, digest, require
from measure import ORACLE, identity, run

TOOL = os.getenv("HC_PROJECT_ORACLE", ORACLE)


def description(project):
    meta = project.meta
    packages = {p["id"]: p for p in meta["packages"]}
    units = [
        u
        for u in meta["compilation_units"]
        if packages[u["package"]]["name"] == project.name
        and u["target"]["kind"] == "starknet-contract"
    ]
    require(len(units) == 1, "ambiguous Starknet compilation unit")
    u = units[0]
    require(
        all(
            packages[p["package"]]["source"] == "std"
            or packages[p["package"]]["name"] == "snforge_scarb_plugin"
            for p in u["cairo_plugins"]
        ),
        "foreign compiler plugin",
    )
    known = {c["id"] for c in u["components_data"]}
    nodes = []
    for c in u["components_data"]:
        p = packages[c["package"]]
        nodes.append(
            {
                "id": c["id"],
                "name": c["name"],
                "file": c["source_path"],
                "edition": p["edition"],
                "cfg": c.get("cfg"),
                "features": p["experimental_features"],
                "dependencies": [
                    d["id"] for d in c["dependencies"] if d["id"] in known
                ],
            }
        )
    return {
        "format": "hc-meta/project/v1",
        "cfg": u["cfg"],
        "main": u["package"],
        "external": [],
        "packages": nodes,
    }


def lowered(project, names, reference=None):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "unit.json"
        out = Path(tmp) / "ir.json"
        unit = description(project)
        if reference:
            file, source = reference
            file.write_text(source)
            for c in unit["packages"]:
                if c["id"] == unit["main"]:
                    c["file"] = str(file)
        atomic(path, unit)
        run(
            TOOL,
            "lowered-project",
            path,
            *[part for name in sorted(set(names)) for part in ("--function", name)],
            "-o",
            out,
        )
        return json.loads(out.read_bytes())


def reachable(lir, name):
    roots = [k for k in lir["roots"] if k.split("::")[-1] == name]
    require(len(roots) == 1, "ambiguous function " + name)
    stack = roots.copy()
    graph = {}

    def visit(obj):
        if isinstance(obj, dict):
            if "callee" in obj and "user" in obj["callee"]:
                stack.append(obj["callee"]["user"])
            for v in obj.values():
                visit(v)
        elif isinstance(obj, list):
            for v in obj:
                visit(v)

    while stack:
        key = stack.pop()
        if key in graph:
            continue
        graph[key] = lir["functions"][key]
        visit(graph[key])
    return roots[0], graph


def match(project, name, primitive_source):
    # Load the *same* compilation settings for the closed reference as for the
    # actual module. Only local module qualification may differ.
    if not hasattr(project, "resolution_cache"):
        project.resolution_cache = {}
    if name not in project.resolution_cache:
        project.resolution_cache[name] = lowered(project, [name])
    actual = project.resolution_cache[name]
    root, graph = reachable(actual, name)
    prefix = root.rsplit("::", 1)[0] + "::"
    with tempfile.TemporaryDirectory() as temp:
        ref = lowered(project, [name], (Path(temp) / "lib.cairo", primitive_source))
    refname, expected = reachable(ref, name)

    def normalized(g, ns):
        return json.dumps(g, sort_keys=True).replace(ns, "$local::")

    require(
        normalized(graph, prefix)
        == normalized(expected, refname.rsplit("::", 1)[0] + "::"),
        "full unit has different resolved dispatch or control flow",
    )
    return {
        "function": root,
        "graph": digest(graph),
        "functions": len(graph),
        "oracle": identity(TOOL),
        "omitted_plugins": sorted(
            {
                p["package"].split()[0]
                for u in project.meta["compilation_units"]
                if u["target"]["kind"] == "starknet-contract"
                for p in u["cairo_plugins"]
                if not p["package"].endswith("(std)")
            }
        ),
    }
