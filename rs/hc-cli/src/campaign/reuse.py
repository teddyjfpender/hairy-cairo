"""Propose local view specializations with one repeated lookup removed.

Only for experimental validation. Never move a read across a writer.
"""

import re

from history import digest


def proposal(fn, site, replacement, helper, clone, rule):
    parts = [
        {"file": fn["file"], "span": site["span"], "text": replacement},
        {
            "file": helper["file"],
            "span": [helper["span"][1]] * 2,
            "text": "\n\n    " + clone,
        },
    ]
    return {
        "file": fn["file"],
        "line": site["line"],
        "function": fn["function"],
        "rule": rule,
        "parts": parts,
        "key": digest([rule, parts]),
        "domain": {
            "op": "storage",
            "primitive": "projection",
            "path": [fn["function"], helper["function"]],
        },
        "review": "Only for deterministic successful lookups. Requires same-frame execution proof and a separate gas review.",
    }


def clone_body(root, f, stmt, replacement, name):
    raw = (root / f["file"]).read_bytes()
    a, b = f["span"]
    i, j = stmt["span"]
    if not (a < i < j < b) or name.encode() in raw:
        return None
    code = (raw[a:i] + replacement.encode() + raw[j:b]).decode()
    if not code.startswith("fn " + f["function"] + "("):
        return None
    return code.replace("fn " + f["function"] + "(", "fn " + name + "(", 1)


def projections(catalog, root):
    fs = catalog["functions"]
    for caller in fs:
        body = caller["statements"]
        for i, x in enumerate(body):
            # Two adjacent local lookups followed by a view whose first
            # statements recompute both before projecting the returned field.
            m = re.fullmatch(
                r"let (\w+)=Self::(\w+)\(@self,(\w+),(\w+)\);", x["tokens"]
            )
            if not m or i < 2:
                continue
            helper = [
                g for g in fs if g["file"] == caller["file"] and g["function"] == m[2]
            ]
            if len(helper) != 1:
                continue
            f = helper[0]
            inner = f["statements"]
            if (
                len(inner) < 3
                or len(f["params"]) != 3
                or f["params"][0][1] != "@" + caller["params"][0][1]
                or f["params"][1][0] != m[3]
                or f["params"][2][0] != m[4]
            ):
                continue
            if inner[0]["tokens"] != body[i - 2]["tokens"].replace("(@self,", "(self,"):
                continue
            read = re.fullmatch(
                r"let (?:mut )?(\w+)=(Self::\w+\(@\w+,\w+\));", body[i - 1]["tokens"]
            )
            if not read:
                continue
            field = re.fullmatch(
                r"let (\w+)=" + re.escape(read[2]) + r"\.(\w+);", inner[1]["tokens"]
            )
            if not field or not any(
                "return " + field[1] + ";" in s["tokens"] for s in inner[2:]
            ):
                continue
            if f["returns"] not in ("u64", "u32", "u128", "felt252"):
                continue
            name = "hc_with_" + m[2]
            clone = clone_body(
                root, f, inner[1], "let " + field[1] + " = hc_cached;", name
            )
            if clone and "hc_cached" not in "".join(s["tokens"] for s in inner):
                clone = clone.replace(
                    ") ->", ", hc_cached: " + f["returns"] + ") ->", 1
                )
                yield proposal(
                    caller,
                    x,
                    f"let {m[1]} = Self::{name}(@self, {m[3]}, {m[4]}, {read[1]}.{field[2]});",
                    f,
                    clone,
                    "reuse-projection",
                )


def bitmaps(catalog, root):
    fs = catalog["functions"]
    for caller in fs:
        for x in caller["statements"]:
            m = re.fullmatch(
                r"if!(self\.\w+)\.(\w+)\((\w+)\)\{\1\.(\w+)\(\3\);\}", x["tokens"]
            )
            if not m:
                continue
            pairs = [
                (a, b)
                for a in fs
                for b in fs
                if a["file"] == b["file"]
                and a["function"] == m[2]
                and b["function"] == m[4]
                and len(a["params"]) == len(b["params"]) == 2
                and a["params"][0][1] == "@" + b["params"][0][1]
                and b["params"][0][2]
                and a["params"][1] == b["params"][1]
            ]
            if len(pairs) != 1:
                continue
            a, b = pairs[0]
            test = [s["tokens"] for s in a["statements"]]
            write = [s["tokens"] for s in b["statements"]]
            if (
                len(test) != 4
                or len(write) < 5
                or test[:2] != [write[0], write[1].replace("let mut ", "let ")]
            ):
                continue
            load = re.fullmatch(
                r"let (\w+)=(Self::\w+\(self,\w+\.into\(\)\));", test[2]
            )
            mask = re.fullmatch(r"let (\w+):u256=.+;", test[1])
            if not load or not mask or test[3] != f"{load[1]}&{mask[1]}=={mask[1]}":
                continue
            second = re.fullmatch(
                r"let (\w+)=" + re.escape(load[2].replace("(self,", "(@self,")) + ";",
                write[2],
            )
            if not second or not write[3].startswith(
                f"assert({second[1]}&{mask[1]}==0,"
            ):
                continue
            name = "hc_unless_" + m[2] + "_" + m[4]
            clone = clone_body(
                root,
                b,
                b["statements"][3],
                f"if {second[1]} & {mask[1]} == {mask[1]} {{ return; }}\n        "
                + write[3],
                name,
            )
            if clone:
                yield proposal(
                    caller, x, f"{m[1]}.{name}({m[3]});", b, clone, "reuse-bitmap"
                )
