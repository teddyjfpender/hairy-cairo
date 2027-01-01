"""Deterministic search, checkpointing and validation of eligible alternatives."""

import difflib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from discovery import signature
from history import atomic, choices, digest, frontier, prioritize, require
from measure import (
    HC,
    ORACLE,
    Runner,
    compare,
    identity,
    replay_proof,
    run,
    storage,
    verify,
)
from semantics import certificate, recognize


def read(path):
    return json.loads(path.read_bytes())


def apply(root, original, edits):
    grouped = {}
    for c in edits:
        for e in c["parts"]:
            key = e["file"]
            if key not in original:
                original[key] = (root / key).read_bytes()
            grouped.setdefault(key, []).append(e)
    diff = []
    for name, raw in sorted(original.items()):
        require(
            not any(ch in name for ch in ("\n", "\r", "\t")), "unsupported patch path"
        )
        result = raw
        bound = len(raw) + 1
        for edit in sorted(
            grouped.get(name, []), key=lambda item: item["span"], reverse=True
        ):
            lo, hi = edit["span"]
            require(0 <= lo <= hi < bound, "overlapping edits")
            result = result[:lo] + edit["text"].encode() + result[hi:]
            bound = lo
        path = root / name
        if path.read_bytes() != result:
            path.write_bytes(result)
        if result != raw:
            diff.extend(
                difflib.unified_diff(
                    raw.decode().splitlines(True),
                    result.decode().splitlines(True),
                    "a/" + name,
                    "b/" + name,
                )
            )
    return "".join(
        line if line.endswith("\n") else line + "\n\\ No newline at end of file\n"
        for line in diff
    ).encode()


def score(data, weights):
    entries = {}
    for row in data["calls"]:
        k = row["name"]
        info = entries.setdefault(k, {"calls": 0, "panics": 0, "total": 0, "worst": 0})
        info["calls"] += 1
        info["panics"] += row["status"] == "panic"
        info["total"] += row["gas"]
        info["worst"] = max(info["worst"], row["gas"])
    require(
        entries and weights.keys() <= entries.keys(),
        "empty workload or missing weighted entry",
    )
    return dict(
        total=sum(d["total"] for d in entries.values()),
        weighted=sum(
            d["total"] * weights.get(k, 0 if weights else 1) for k, d in entries.items()
        ),
        worst=max(d["worst"] for d in entries.values()),
        entries=entries,
        **{k: data[k] for k in ("words", "bytes", "felts")},
    )


def workloads(o):
    groups = [o.scenario.copy(), o.check.copy()]
    if o.discovery:
        report = read(o.discovery / "discovery.json")
        require(report["artifact"] == o.class_name, "discovery for another artifact")
        for name, info in report["scenarios"].items():
            p = o.discovery / name
            require(
                p.resolve().is_relative_to(o.discovery.resolve())
                and digest(read(p)) == info["sha256"],
                "discovery changed",
            )
            groups[int(name.startswith("check/"))].append(p)
    sets = [[read(p) for p in group] for group in groups]
    require(
        sets[0] and all(sc.get("calls") for group in sets for sc in group),
        "supply nonempty training scenarios",
    )
    signatures = [signature(sc) for group in sets for sc in group]
    require(
        len(signatures) == len(set(signatures)),
        "duplicate tuning or validation sequence",
    )
    return sets


def weights(items):
    out = {}
    for item in items:
        k, n = item.split("=")
        require(
            k not in out and k and 0 < int(n) <= 10**9,
            "use unique ENTRY=POSITIVE_INTEGER",
        )
        out[k] = int(n)
    return out


def load_plan(p, o):
    catalog = json.loads(run(HC, "campaign", "catalog", p.member))
    candidates = recognize(catalog, p.member, o.storage_model, p)
    from history import features

    bodies = {
        (f["file"], f["function"]): " ".join(s["tokens"] for s in f["statements"])
        for f in catalog["functions"]
    }
    for c in candidates:
        c["features"] = features(c, bodies.get((c["file"], c["function"]), ""))
    return [
        c
        for c in candidates
        if (not o.rule or c["rule"] in o.rule)
        and (not o.source or any(Path(c["file"]).is_relative_to(s) for s in o.source))
    ]


def watch(row, live):
    if not live:
        return
    detail = (
        row.get("rejected")
        or f"{row['weighted']:,} weighted gas   {row['words']:,} words"
    )
    msg = f"{row['trial']:4}  {row['operation']:20} {detail}"
    print(re.sub(r"[\x00-\x1f\x7f]", " ", msg), file=sys.stderr, flush=True)


def rank(row):
    return tuple(row[k] for k in ("weighted", "worst", "words", "bytes", "felts"))


class Search:
    def __init__(self, o, project, store):
        self.o = o
        self.out = o.out
        self.p = project
        self.store = store
        self.runner = Runner(store)
        self.train, self.check = workloads(o)
        self.backend = "runner"
        if o.discovery:
            report = read(o.discovery / "discovery.json")
            self.backend = report.get("backend", "runner")
            if self.backend == "foundry":
                from foundry import Harness

                require(
                    not o.scenario and not o.check and not o.storage_model,
                    "do not mix Foundry and runner scenarios or storage policies",
                )
                require(
                    report["workspace"] == project.inputs["source"],
                    "stale Foundry tests",
                )
                self.runner = Harness(project, report["contract"])
                require(
                    report["foundry"]
                    == run(os.getenv("HC_SNFORGE", "snforge"), "--version")
                    .decode()
                    .strip(),
                    "Foundry version changed",
                )
        self.weights = weights(o.weight)
        self.start = time.monotonic()
        self.original = {}
        self.observed = []
        self.first = None
        self.resumed = 0
        self.plan = load_plan(self.p, o)
        if o.require_lean:
            self.plan = [
                x
                for x in self.plan
                if x.get("domain", {}).get("op") in ("packed", "fixed", "quotient")
            ]
        self.index = {c["key"]: c for c in self.plan}
        self.version = self.p.version
        self.model = {
            "hc": identity(HC),
            "oracle": identity(ORACLE),
            "solver": identity(os.getenv("HC_Z3", "z3"))
            if shutil.which(os.getenv("HC_Z3", "z3"))
            else None,
            "scripts": digest(
                [
                    digest(path.read_bytes())
                    for path in sorted(Path(__file__).parent.glob("*.py"))
                ]
            ),
        }
        if o.require_lean:
            from proofs import lean_tool

            self.model["lean"] = identity(lean_tool())
        self.fingerprint = digest(
            [
                self.p.key,
                self.runner.key,
                self.model,
                self.o.class_name,
                digest(self.train),
                digest(self.check),
                self.weights,
                self.plan,
                o.max_bytes,
                o.max_words,
                o.learn,
                o.require_arithmetic,
                o.require_lean,
                o.storage_model,
                o.ablate,
                o.finish_sierra,
                o.require_sierra,
                o.sierra_finalists,
                o.rule,
                o.source,
                o.beam,
                read(o.recipe) if o.recipe else None,
            ]
        )
        state = self.out / "campaign.json"
        if o.resume:
            old = read(state)
            require(
                o.trials >= len(list((self.out / "trials").glob("*.json"))),
                "trial budget below saved history",
            )
            require(
                digest([old["order"], read(self.out / "plan.json")])
                == old["order_digest"],
                "corrupt campaign plan",
            )
            require(
                old["identity"] == self.fingerprint,
                "campaign inputs changed, start a new output directory",
            )
            self.plan = [self.index[k] for k in old["order"]]
            require(self.plan == read(self.out / "plan.json"), "catalog changed")
        else:
            if o.learn:
                self.plan = prioritize(self.plan, store.hints(), self.version)
            atomic(self.out / "plan.json", self.plan)
            atomic(
                state,
                {
                    "model": self.model,
                    "identity": self.fingerprint,
                    "order_digest": digest([[c["key"] for c in self.plan], self.plan]),
                    "order": [c["key"] for c in self.plan],
                    "inputs": project.inputs,
                    "training": digest(self.train),
                    "validation": digest(self.check),
                    "class_name": o.class_name,
                },
            )
        self.base_raw = project.build(o.class_name, store)
        if o.discovery:
            require(
                digest(self.base_raw)
                == read(o.discovery / "discovery.json")["class_sha256"],
                "discovery class changed",
            )
        self.base = self.runner.measure(self.base_raw, self.train)
        self.reference = (
            self.runner.measure(self.base_raw, self.check) if self.check else None
        )
        self.baseline = dict(
            score(self.base, self.weights),
            sha=digest(self.base_raw),
            edits=[],
            operation="baseline",
            trial=0,
            patch=digest(b""),
        )
        self.observed.append(self.baseline)
        self.seen = set()
        self.pending = []

    def path(self, sha):
        return self.out / "objects" / sha

    def eligible(self, row):
        return row["words"] <= self.o.max_words and row["bytes"] <= self.o.max_bytes

    def trial(self, ids, parent, op):
        key = tuple(sorted(ids))
        if key in self.seen:
            return None
        edits = [self.index[i] for i in ids]
        try:
            patch = apply(self.p.member, self.original, edits)
        except ValueError:
            return None
        self.seen.add(key)
        number = len(self.observed)
        checkpoint = self.out / "trials" / f"{number:06}.json"
        token = digest([self.fingerprint, ids, parent["edits"], op])
        if checkpoint.exists() and self.o.resume:
            saved = read(checkpoint)
            r = saved["trial"]
            require(
                saved["digest"] == digest([token, r]) and r["patch"] == digest(patch),
                "stale or corrupt checkpoint",
            )
            if "sha" in r:
                require(
                    digest(self.path(r["sha"]).read_bytes()) == r["sha"],
                    "corrupt candidate class",
                )
            if "lean_kernel" in r:
                from proofs import checked_kernel

                checked, text = checked_kernel(
                    self.p,
                    edits,
                    self.o.class_name,
                    self.base_raw,
                    self.path(r["sha"]).read_bytes(),
                )
                require(
                    checked == r["lean_kernel"]
                    and (self.out / "proofs" / r["patch"]).read_bytes() == text,
                    "stale resumed kernel proof",
                )
            self.observed.append(r)
            if (
                "sha" in r
                and self.first is None
                and r["weighted"] < self.baseline["weighted"]
            ):
                self.first = r["elapsed"]
            self.remember(r, parent, edits)
            self.resumed += 1
            return r if "rejected" not in r else None
        row = {
            "operation": op,
            "trial": number,
            "edits": ids,
            "parent": parent["edits"],
            "patch": digest(patch),
        }
        started = time.monotonic()
        try:
            raw = self.p.build(self.o.class_name, self.store, row["patch"])
            data = self.runner.measure(raw, self.train)
            row.update(score(data, self.weights))
            row["storage"] = storage(data["calls"])
            row["certificates"] = [certificate(c, self.p, raw) for c in edits]
            require(self.eligible(row), "class size limit")
            relaxed = next(
                (
                    c["rule"]
                    for c in edits
                    if c["rule"]
                    in (
                        "adjacent-read",
                        "forward-map-read",
                        "reuse-projection",
                        "reuse-bitmap",
                    )
                ),
                False,
            )
            compare(self.base, data, relaxed)
            if relaxed:
                require(
                    storage(self.base["calls"]).get("reads", 0)
                    > row["storage"].get("reads", 0),
                    "no redundant read exercised",
                )
            certs = row["certificates"]
            require(
                not any(c["arithmetic"] == "refuted" for c in certs),
                "refuted arithmetic",
            )
            if self.o.require_arithmetic:
                require(
                    all(c["arithmetic"] == "solver-unsat" for c in certs),
                    "missing arithmetic evidence",
                )
            if self.o.require_lean:
                from proofs import checked_kernel

                checked, text = checked_kernel(
                    self.p, edits, self.o.class_name, self.base_raw, raw
                )
                atomic(self.out / "proofs" / row["patch"], text)
                row["lean_kernel"] = checked
            row.update(
                sha=digest(raw),
                certificates=certs,
                storage=storage(data["calls"]),
                experimental=bool(relaxed),
                read_policy=relaxed,
            )
            atomic(self.path(row["sha"]), raw)
            if self.first is None and row["weighted"] < self.baseline["weighted"]:
                self.first = time.monotonic() - self.start
        except (ValueError, subprocess.TimeoutExpired) as e:
            row["rejected"] = str(e)
        row["seconds"] = time.monotonic() - started
        row["elapsed"] = time.monotonic() - self.start
        row["source"] = self.p.inputs["source"]
        row["class_name"] = self.o.class_name
        row["replay"] = [
            "hc",
            "campaign",
            "run",
            str(self.o.package.resolve()),
            "--class-name",
            self.o.class_name,
            "--recipe",
            str(checkpoint.resolve()),
            "--trials",
            "1",
            "-o",
            "REPLAY",
        ]
        for flag, items in [
            ("--scenario", self.o.scenario),
            ("--check", self.o.check),
            ("--weight", self.o.weight),
            ("--source", self.o.source),
            ("--rule", self.o.rule),
        ]:
            for item in items:
                row["replay"].extend(
                    [flag, str(item.resolve() if isinstance(item, Path) else item)]
                )
        for flag, item in [
            ("--member", self.o.member),
            ("--discovery", self.o.discovery),
            ("--max-words", self.o.max_words),
            ("--max-bytes", self.o.max_bytes),
        ]:
            if item:
                row["replay"].extend(
                    [flag, str(item.resolve() if isinstance(item, Path) else item)]
                )
        for key in ("storage_model", "require_arithmetic", "require_lean"):
            if getattr(self.o, key):
                row["replay"].append("--" + key.replace("_", "-"))
        row["effect_policy"] = row.get("read_policy") or "strict"
        row["sites"] = [
            {k: self.index[i][k] for k in ("file", "line", "function", "rule")}
            for i in sorted(set(ids) ^ set(parent["edits"]))
        ]
        if op == "omit":
            row["omission_delta"] = (
                row.get("total", parent["total"]) - parent["total"]
                if "rejected" not in row
                else None
            )
        atomic(checkpoint, {"digest": digest([token, row]), "trial": row})
        self.observed.append(row)
        if self.o.live:
            if row["sites"]:
                site = row["sites"][0]
                print(
                    f"  {site['file']}:{site['line']} {site['function']}   {number}/{self.o.trials}   {row['elapsed']:.1f}s",
                    file=sys.stderr,
                )
            watch(row, True)
            best = min(
                (r for r in self.observed if "rejected" not in r and self.eligible(r)),
                key=rank,
                default=None,
            )
            if best:
                print(
                    f"  Training best {best['weighted']:,} weighted, {self.o.max_words - best['words']:,} words free, {max(0, self.o.seconds - row['elapsed']):.1f}s remaining. Validation pending.",
                    file=sys.stderr,
                )
        self.remember(row, parent, edits)
        return row if "rejected" not in row else None

    def remember(self, row, parent, edits):
        op, ids = row["operation"], row["edits"]
        if op not in ("omit", "prune", "recipe") and ids[:-1] == parent["edits"]:
            c = edits[-1]
            self.pending.append(
                {
                    "rule": c["rule"],
                    "shape": c["shape"],
                    "features": c["features"],
                    "version": self.version,
                    "result": "rejected"
                    if "rejected" in row
                    else (
                        "won"
                        if row["weighted"] < parent["weighted"]
                        else "smaller"
                        if rank(row) < rank(parent)
                        else "lost"
                    ),
                    "recipe": ids,
                    "compiler": self.p.inputs["compiler"],
                    "workload": digest(self.train),
                    "domain": c.get("domain"),
                    "baseline": parent["weighted"],
                    "candidate": row.get("weighted"),
                    "reason": row.get("rejected"),
                    "review": c["review"],
                    "sha": row.get("sha"),
                    "arithmetic": [
                        x["arithmetic"] for x in row.get("certificates", [])
                    ],
                }
            )

    def stop(self):
        return (
            len(self.observed) > self.o.trials
            or time.monotonic() - self.start >= self.o.seconds
        )

    def search(self):
        parents = [self.baseline]
        if self.o.recipe:
            recipe = read(self.o.recipe)
            if isinstance(recipe.get("trial"), dict):
                recipe = recipe["trial"]
            require(
                recipe["source"] == self.p.inputs["source"]
                and recipe["class_name"] == self.o.class_name,
                "recipe source or class changed",
            )
            ids = recipe["edits"]
            require(
                len(set(ids)) == len(ids) and all(i in self.index for i in ids),
                "stale recipe",
            )
            require(
                digest(
                    apply(self.p.member, self.original, [self.index[i] for i in ids])
                )
                == recipe["patch"],
                "changed patch",
            )
            seed = self.trial(ids, self.baseline, "recipe")
            if seed is None:
                require(not self.o.ablate, "cannot ablate a rejected recipe")
                return
            if self.o.ablate:
                remove = []
                for i in ids:
                    if self.stop():
                        return
                    row = self.trial([x for x in ids if x != i], seed, "omit")
                    if row and rank(row) <= rank(seed):
                        remove.append(i)
                if len(remove) > 1 and not self.stop():
                    self.trial([i for i in ids if i not in remove], seed, "prune")
                return
            parents = [seed]
        for site in self.plan:
            group = []
            for parent in parents:
                if self.stop():
                    return
                if site["key"] in parent["edits"]:
                    continue

                def compatible(key, site=site):
                    return all(
                        a["file"] != b["file"]
                        or a["span"][1] < b["span"][0]
                        or b["span"][1] < a["span"][0]
                        for a in self.index[key]["parts"]
                        for b in site["parts"]
                    )

                row = self.trial(
                    [k for k in parent["edits"] if compatible(k)] + [site["key"]],
                    parent,
                    site["rule"],
                )
                if row:
                    group.append(row)
            parents = sorted({r["sha"]: r for r in group + parents}.values(), key=rank)[
                : self.o.beam
            ]

    def finish(self, rows):
        if not self.o.finish_sierra:
            return
        # Give each objective a turn before filling any remaining slots.
        strict = frontier([r for r in rows if not r.get("experimental")])
        candidates = strict or frontier(rows)
        order = list(
            dict.fromkeys(
                [*choices(candidates).values(), *(r["sha"] for r in candidates)]
            )
        )
        for sha in order[: self.o.sierra_finalists]:
            winner = next(r for r in candidates if r["sha"] == sha)
            if self.o.live:
                print(f"Checking Sierra from {sha[:12]}", file=sys.stderr)
            self.finish_one(rows, winner)

    def finish_one(self, rows, winner):
        raw = self.path(winner["sha"]).read_bytes()
        folder = self.out / "sierra" / winner["sha"]
        folder.parent.mkdir(exist_ok=True)
        # Build and execution caches never authorize a proof. Reverify the exact bundle.
        if folder.is_dir():
            improved = replay_proof(raw, folder)
        else:
            with tempfile.TemporaryDirectory(dir=folder.parent) as tmp:
                work = Path(tmp) / "proof"
                improved = verify(raw, work)
                work.rename(folder)
        data = self.runner.measure(improved, self.train)
        row = dict(
            winner,
            **score(data, self.weights),
            operation="sierra",
            verified_entries=sum(
                map(len, json.loads(raw)["entry_points_by_type"].values())
            ),
            storage=storage(data["calls"]),
            sha=digest(improved),
            verified_from=winner["sha"],
        )
        compare(self.base, data, winner.get("read_policy", False))
        compare(self.runner.measure(raw, self.train), data)
        if self.eligible(row):
            atomic(self.path(row["sha"]), improved)
            rows.append(row)

    def validate(self, row):
        def replay(sha):
            raw = self.path(sha).read_bytes()
            require(digest(raw) == sha, "stale validation class")
            return self.runner.measure(raw, self.check)

        data = replay(row["sha"])
        compare(self.reference, data, row.get("read_policy", False))
        if row.get("verified_from"):
            # Only the source step may remove reads. Keep the Sierra step strict
            # against its actual input, including the per-call gas bound.
            compare(replay(row["verified_from"]), data)
        return data

    def result(self):
        atomic(self.path(self.baseline["sha"]), self.base_raw)
        if self.o.live:
            print(
                f"Baseline {self.baseline['total']:,} gas, {self.baseline['words']:,} of {self.o.max_words:,} words",
                file=sys.stderr,
            )
        atomic(
            self.out / "progress.json",
            {
                "baseline": self.baseline,
                "limit_words": self.o.max_words,
                "limit_bytes": self.o.max_bytes,
                "budget": self.o.trials,
                "seconds_budget": self.o.seconds,
                "identity": self.fingerprint,
            },
        )
        self.search()
        rows = [r for r in self.observed if "rejected" not in r and self.eligible(r)]
        require(rows, "no qualifying class fits the budget")
        self.finish(rows)
        if self.o.require_sierra:
            rows = [r for r in rows if "verified_from" in r or r is self.baseline]
        passed = []
        withheld = []
        # Validate after search. Removing a failed point can expose a dominated alternative.
        while rows:
            candidates = frontier(rows)
            # Keep strict alternatives when an experimental point dominates them.
            for strict in frontier([x for x in rows if not x.get("experimental")]):
                if strict not in candidates:
                    candidates.append(strict)
            failed = []
            for r in candidates:
                if r in passed:
                    continue
                try:
                    if self.reference:
                        r["validation"] = score(self.validate(r), {})
                    passed.append(r)
                except ValueError as e:
                    withheld.append({"sha": r["sha"], "reason": str(e)})
                    failed.append(r)
            if not failed:
                break
            rows = [r for r in rows if r["sha"] not in {f["sha"] for f in failed}]
        require(passed, "no class passed validation")
        picks = choices([x for x in passed if not x.get("experimental")])
        for row in passed:
            require(
                digest(self.path(row["sha"]).read_bytes()) == row["sha"],
                "class digest changed before export",
            )
            dest = self.out / "frontier" / row["sha"]
            patch = apply(
                self.p.member, self.original, [self.index[k] for k in row["edits"]]
            )
            require(digest(patch) == row["patch"], "export patch mismatch")
            if row.get("lean_kernel"):
                text = (self.out / "proofs" / row["patch"]).read_bytes()
                require(
                    digest(text) == row["lean_kernel"]["theorem"],
                    "corrupt kernel proof",
                )
                atomic(dest / "Kernel.lean", text)
            atomic(dest / "source.patch", patch)
            atomic(
                dest / "class.contract_class.json", self.path(row["sha"]).read_bytes()
            )
            receipt = dict(
                row,
                source=self.p.inputs["source"],
                original_class=self.baseline["sha"],
                class_name=self.o.class_name,
                proof="+".join(
                    label
                    for label, key in (
                        ("pure kernel", "lean_kernel"),
                        ("Sierra", "verified_from"),
                    )
                    if key in row
                )
                or "none",
                qualification="experimental"
                if row.get("experimental")
                else ("sampled" if self.check else "training only"),
            )
            atomic(dest / "recipe.json", receipt)
        if self.o.learn:
            for hint in self.pending:
                if any(hint["sha"] == w["sha"] for w in withheld):
                    hint.update(result="rejected", reason="held-out regression")
                self.store.learn(hint)
        result = {
            "format": "hc-campaign/v1",
            "backend": self.backend,
            "original_class": self.baseline["sha"],
            "effect_coverage": "ordered runner effects"
            if self.backend == "runner"
            else "Foundry displayed call trees, assertions and events, with typed deployment relocation",
            "identity": self.fingerprint,
            "baseline": self.baseline,
            "validation_baseline": score(self.reference, {})
            if self.reference
            else None,
            "evidence": "Local execution. Source equivalence unresolved. A verified_from digest covers the subsequent Sierra step only.",
            "weights": self.weights,
            "limit_words": self.o.max_words,
            "limit_bytes": self.o.max_bytes,
            "training_calls": len(self.base["calls"]),
            "baseline_storage": storage(self.base["calls"])
            if self.backend == "runner"
            else None,
            "sierra_finalists": self.o.sierra_finalists if self.o.finish_sierra else 0,
            "frontier": passed,
            "choices": picks,
            "experimental_choices": choices(
                [x for x in passed if x.get("experimental")]
            ),
            "budget": self.o.trials,
            "seconds_budget": self.o.seconds,
            "validation_storage": storage(self.reference["calls"])
            if self.reference and self.backend == "runner"
            else None,
            "withheld": withheld,
            "trials": len(self.observed) - 1,
            "rejected": sum("rejected" in r for r in self.observed),
            "resumed": self.resumed,
            "builds": self.p.builds,
            "build_seconds": self.p.build_seconds,
            "execution_seconds": self.runner.seconds,
            "seconds": time.monotonic() - self.start,
            "first_improvement_seconds": self.first,
            "cache_limit_bytes": self.store.limit,
            "cache_usage": self.store.stats(),
            "cache_hits": self.store.hits,
            "cache_misses": self.store.misses,
            "validation_calls": len(self.reference["calls"]) if self.reference else 0,
        }
        atomic(self.out / "result.json", result)
        (self.out / "progress.json").unlink(missing_ok=True)
        return result
