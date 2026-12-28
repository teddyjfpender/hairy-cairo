"""Check fixture, reference and arithmetic consistency of published contract runs offline.

This catches changed fixtures and stale summaries. Use run.py to replay proofs and VM traces.
"""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from run import HERE, WORKLOADS, read, replay  # noqa: E402
from falcon import INTEGRATION, PINS, VALID  # noqa: E402
from clob_cases import workloads as order_books  # noqa: E402
from workloads import step, text  # noqa: E402
from budgets import plan  # noqa: E402
import original  # noqa: E402
import spending  # noqa: E402
import swaps  # noqa: E402
import unfolded  # noqa: E402

# The default rules of `hc optimize --contract` for Sierra, in their order.
RULES = ("products", "narrow", "divisions", "share", "reuse", "joins", "refund")


def reference(call):
    out = {k: v for k, v in call.items() if k != "range_checks"}
    for k in ("steps", "memory_holes"):
        out[k] = out[k][0]
    return out


def fixture(calls):
    raw = json.dumps({"calls": calls}, separators=(",", ":"), sort_keys=True) + "\n"
    return sha256(raw.encode()).hexdigest()


def expected(step):
    return [str(int(x, 0) if isinstance(x, str) else x) for x in step["expect"]]


def rc(call):
    return call.get("range_checks", [call["builtins"].get("range_check_builtin", 0)] * 2)


def totals(rows, key):
    return tuple(map(sum, zip(*(rc(r) if key == "rc" else r[key] for r in rows), strict=True)))


class Original(unittest.TestCase):
    """The record of original.py, and the table in chapter 25 that comes from it."""
    def test_record(self):
        data = read(original.RECORD)
        self.assertEqual((data["format"], data["cairo"]), (original.FORMAT, replay.TARGET))
        chapter = (HERE.parents[1] / "docs/spec/25-improvement.md").read_text()
        self.assertIn(original.table(data), chapter)
        rows = data["classes"].values()
        (some, public), (more, examples) = (original.changes(data, example) for example in (False, True))
        same = sorted(name for name, row in data["classes"].items() if not row["changed"])
        self.assertEqual(some + more + len(same), len(rows))
        prose = " ".join(chapter.split())
        self.assertIn(f"Only {public + examples} of the {sum(len(row['entries']) for row in rows)} entry points are evidence "
                      f"about changed code**: {public} of ", prose)
        self.assertIn(f"nothing in {len(same)} classes with {sum(len(data['classes'][name]['entries']) for name in same)} "
                      f"entry points: {', '.join(f'`{name}`' for name in same)}.", prose)
        for row in data["classes"].values():
            self.assertTrue(row["accepted"])
            self.assertEqual(row["open"] > 0, "open_types" in row["premises"])
            entries = row["entries"].values()
            # A claim about a class that the optimizer left alone is no evidence about the optimizer.
            self.assertEqual(row["changed"], row["original_sierra_sha256"] != row["sierra_sha256"])
            self.assertLessEqual(any(e["changed"] for e in entries), row["changed"])
            # One statement can leave several types open.
            self.assertTrue(all(0 <= e["open"] <= min(row["open"], sum(e["types"].values())) for e in entries))
            self.assertEqual("curve_points" in row["premises"], any(e["curve"] for e in entries))
            self.assertEqual("dictionary_refund" in row["premises"], any(e["squash"] for e in entries))

    def test_changed_code(self):
        def program(*functions):
            """Functions with the ids 0, 1, ... Each has its variables, and operations as (libfunc, arguments, results)."""
            rows, funcs, number = [], [], lambda ids: [{"id": x} for x in ids]
            for k, (params, body, returned) in enumerate(functions):
                funcs.append({"id": {"id": k}, "entry_point": len(rows), "params": [{"id": x} for x in number(params)],
                              "signature": {"param_types": number(params and [9]), "ret_types": number([9])}})
                start = len(rows)
                rows += [{"Invocation": {"libfunc_id": {"id": f}, "args": number(args), "branches": [
                    {"target": "Fallthrough", "results": number(results)},
                    {"target": {"Statement": start + len(body)}, "results": []}]}} for f, args, results in body]
                rows.append({"Return": number(returned)})
            return {"funcs": funcs, "statements": rows}

        first, second = ([0], [(5, [0], [1]), (6, [1], [2])], [2]), ([3], [(7, [3], [4])], [4])
        old = program(first, second)
        self.assertEqual(original.rewritten(old, old), set())
        # Other names, and another place in the program.
        renamed = ([8], [(7, [8], [6])], [6])
        self.assertEqual(original.rewritten(old, program(first, renamed)), set())
        self.assertEqual(original.rewritten(program(first, second), program((*first[:1], first[1][:1], [1]), second)), {0})
        # Another operation, another operand, another result and a new function.
        for other in (([3], [(8, [3], [4])], [4]), ([3], [(7, [3], [4])], [3])):
            self.assertEqual(original.rewritten(old, program(first, other)), {3})
        self.assertEqual(original.rewritten(old, program(first, second, second)), {5})


class Reports(unittest.TestCase):
    def setUp(self):
        data = read(HERE / "results.json")
        self.assertEqual((data["format"], data["cairo"]), ("hc-contract-execution/v1", replay.TARGET))
        self.rows = data["contracts"]
        self.previous = read(HERE / "layout.json")["contracts"]
        self.assertEqual(set(self.rows), set(WORKLOADS))
        self.assertEqual(set(self.rows), set(self.previous))

    def test_pins(self):
        _, outputs, pins, _ = replay.load()
        ekubo = read(HERE.parent / "backend/profiles" / replay.TARGET / "ekubo.json")["programs"]
        for name, row in self.rows.items():
            module, calls = WORKLOADS[name]
            self.assertEqual(row["module"], module)
            self.assertEqual(row["fixture_sha256"], fixture(calls))
            if module.startswith("ekubo_"):
                pin = ekubo[module]
            else:
                self.assertEqual({r["id"] for r in outputs if r["profile"] == "release" and r["module"] == module},
                                 {row["class_id"]})
                pin = pins[row["class_id"]]
                self.assertEqual(row["entries_sha256"], pin["entries_sha256"])
                self.assertEqual(row["stock_words"], pin["words"])
            self.assertEqual(row["sierra_sha256"], pin["sierra_sha256"])
            for k in ("module", "fixture_sha256", "class_id", "sierra_sha256", "entries_sha256",
                      "base_receipt", "stock_words"):
                self.assertEqual(row[k], self.previous[name][k])
            base = row["base_receipt"]
            self.assertEqual(base["sierra_sha256"], row["sierra_sha256"])
            self.assertEqual(base["format"], "hc-check/sierra-casm/v1")
            self.assertEqual((base["kernel"], base["scope"], base["mode"]), (True, "complete", "metered"))
            self.assertEqual("products_receipt" in row, "products" in row["rewrites"])
            if "products_receipt" in row:
                short = row["products_receipt"]
                self.assertEqual(short["format"], "hc-check/sierra-casm-products/v1")
                for k in ("costs_sha256", "sierra_sha256", "meta_sha256", "kernel", "scope", "mode"):
                    self.assertEqual(short[k], base[k])
                self.assertNotEqual(short["casm_sha256"], base["casm_sha256"])
            for k in ("manifest_sha256", "output_sha256"):
                self.assertRegex(row[k], "^[0-9a-f]{64}$")

    def test_calls(self):
        for name, row in self.rows.items():
            self.assertLess(row["candidate_words"], row["stock_words"])
            for step, a, b in zip(WORKLOADS[name][1], self.previous[name]["calls"], row["calls"], strict=True):
                self.assertEqual(reference(a), reference(b))
                self.assertEqual((b["name"], b.get("case")), (step["name"], step.get("case")))
                self.assertEqual(b["values"], expected(step))
                self.assertEqual(b["status"], step.get("status", "success"))
                self.assertRegex(b["effects_keccak"], "^[0-9a-f]{64}$")
                self.assertEqual(b["gas_consumed"] + b["gas_counter"], step.get("gas", 1 << 40))
                self.assertGreater(b["steps"][0], b["steps"][1])
                self.assertGreaterEqual(b["memory_holes"][0], b["memory_holes"][1])
                self.assertEqual("range_checks" in b, "products_receipt" in row)
                first, last = rc(b)
                self.assertEqual(first, b["builtins"].get("range_check_builtin", 0))
                self.assertGreaterEqual(first, last)
                self.assertGreaterEqual(last, 0)
                self.assertEqual((first - last) % 3, 0)

    def test_totals(self):
        rows = [c for row in self.rows.values() for c in row["calls"]]
        self.assertEqual((len(rows), sum(r["status"] == "panic" for r in rows)), (281, 14))
        self.assertEqual(totals(rows, "steps"), (302703, 270837))
        self.assertEqual(totals(rows, "memory_holes"), (214386, 185021))
        self.assertEqual(totals(rows, "rc"), (47866, 37741))
        self.assertEqual([sum(c[k] for c in self.rows.values()) for k in ("stock_words", "candidate_words")],
                         [302139, 289385])
        swaps = [c for c in self.rows["ekubo"]["calls"] if c["name"] == "swap" and c["status"] == "success"]
        self.assertEqual(len(swaps), 10)
        self.assertEqual(totals(swaps, "steps"), (118064, 101331))
        self.assertEqual(totals(swaps, "rc"), (21973, 16456))


class Repriced(unittest.TestCase):
    def setUp(self):
        self.suites = {k: read(HERE / f"{k}-repriced.json") for k in ("ekubo", "ecosystem", "clob")}
        self.rows = {k: v for d in self.suites.values() for k, v in d["contracts"].items()}

    def test_bindings(self):
        originals = read(HERE / "results.json")["contracts"]
        books = order_books(step, text)
        profiles = read(HERE.parent / "backend/profiles" / replay.TARGET / "clob.json")
        self.assertEqual(set(self.suites["ekubo"]["contracts"]), {"ekubo"})
        self.assertEqual(set(self.suites["ecosystem"]["contracts"]), set(WORKLOADS) - {"ekubo"})
        self.assertEqual(set(self.suites["clob"]["contracts"]), set(books))
        for doc in self.suites.values():
            self.assertEqual((doc["format"], doc["cairo"]), ("hc-contract-repriced/v1", replay.TARGET))
        for name, row in self.rows.items():
            module, calls = (WORKLOADS | books)[name]
            self.assertEqual(row["module"], module)
            self.assertEqual(row["fixture_sha256"], fixture(calls))
            if name in books:
                info = profiles["modules"][module]
                self.assertEqual(row["class_id"][0], info["class_id"])
                self.assertEqual(row["entries_sha256"], info["entries_sha256"])
                self.assertEqual(row["sierra_sha256"], profiles["programs"][info["name"]]["sierra_sha256"])
            else:
                old = originals[name]
                self.assertEqual(row["class_id"][0], old["class_id"])
                for field in ("sierra_sha256", "entries_sha256", "fixture_sha256"):
                    self.assertEqual(row[field], old[field])
                for c, ref in zip(row["calls"], old["calls"], strict=True):
                    for field in ("status", "name", "values", "syscalls"):
                        self.assertEqual(c[field], ref[field])
                    for field in ("steps", "memory_holes"):
                        self.assertEqual(c[field][0], ref[field][0])
                    for field in ("builtins", "gas_consumed", "statement"):
                        self.assertEqual(c[field][0], ref[field])
            self.assertNotEqual(*row["class_id"])
            report, receipt = row["report"], row["receipt"]
            self.assertEqual((report["format"], report["gas"]), ("hc-sierra-traces/v1", "repriced"))
            self.assertTrue(report["specialize_products"] and report["reuse_addresses"])
            for opt in ("inline", "inline_branches"):
                self.assertEqual(report[opt], name != "ekubo")
            self.assertEqual(report["sha256"]["base.sierra.json"], row["sierra_sha256"])
            self.assertEqual(receipt["sierra_sha256"], report["sha256"]["program.sierra.json"])
            self.assertEqual((receipt["kernel"], receipt["scope"], receipt["mode"]), (True, "complete", "metered"))
            self.assertEqual(receipt["format"], "hc-check/sierra-casm/v1")
            for stage in report["rewrites"].keys() | {"traces"}:
                self.assertRegex(report["sha256"][stage + ".cert.json"], "^[0-9a-f]{64}$")
            for c, fixture_step in zip(row["calls"], calls, strict=True):
                self.assertEqual((c["name"], c.get("case")), (fixture_step["name"], fixture_step.get("case")))
                self.assertEqual(c["status"], fixture_step.get("status", "success"))
                self.assertEqual(c["values"], expected(fixture_step))
                self.assertRegex(c["effects_sha256"], "^[0-9a-f]{64}$")

    def test_never_dearer(self):
        """The checked passes on the same calls: each class has a receipt and no call costs more."""
        rows = {}
        for suite in ("contracts", "clob"):
            doc = read(HERE / f"{suite}-never-dearer.json")
            self.assertEqual((doc["format"], doc["cairo"]), ("hc-contract-repriced/v1", replay.TARGET))
            rows |= doc["contracts"]
        self.assertEqual(set(rows), set(self.rows))
        for name, row in rows.items():
            old, report, receipt = self.rows[name], row["report"], row["receipt"]
            for key in ("module", "fixture_sha256", "sierra_sha256", "entries_sha256"):
                self.assertEqual(row[key], old[key])
            self.assertEqual(row["class_id"][0], old["class_id"][0])
            claim = dict(report["never_dearer"])
            self.assertTrue(claim.pop("entries"))
            self.assertEqual(claim, {"claim": "never costs more", "semantics": "value-level Sierra",
                                     "until": "the old program runs out of gas",
                                     "theorem": "HairyCairoChecker.Improve.improves_sound"})
            self.assertEqual([s["rule"] for s in report["steps"][:-1]],
                             [r for r in RULES if r in report["rewrites"]])
            self.assertEqual((receipt["kernel"], receipt["scope"], receipt["mode"]), (True, "complete", "metered"))
            self.assertEqual(receipt["sierra_sha256"], report["sha256"]["program.sierra.json"])
            for new, ref in zip(row["calls"], old["calls"], strict=True):
                for key in ("status", "name", "values", "syscalls"):
                    self.assertEqual(new[key], ref[key])
                self.assertEqual(new["gas_consumed"][0], ref["gas_consumed"][0])
                self.assertLessEqual(new["gas_consumed"][1], new["gas_consumed"][0])
        calls = [c for row in rows.values() for c in row["calls"]]
        self.assertEqual(len(calls), 377)
        self.assertEqual(totals(calls, "gas_consumed"), (177672024, 113179563))
        self.assertEqual(totals([r["report"] for r in rows.values()], "words"), (397656, 409717))

    def test_swaps(self):
        """The recorded swaps with one pair of classes, and the claim for the CASM of the new one."""
        doc, old = read(swaps.RECORD), read(HERE / "contracts-never-dearer.json")["contracts"]["ekubo"]
        self.assertEqual((doc["format"], doc["cairo"], doc["claim"]),
                         (swaps.FORMAT, replay.TARGET, "optimized-to-original"))
        self.assertEqual(doc["premises"], ["same_network", "typed_caller", "field_addresses", "operation_types",
                                           "open_types"])
        self.assertEqual(doc["class_id"][0], old["class_id"][0])
        names = [c.get("case") or "ekubo-in0" for c in old["calls"]]
        before = {n: c["gas_consumed"][0] for n, c in zip(names, old["calls"], strict=True)
                  if c["name"] == "swap" and c["status"] == "success"}
        self.assertEqual({s["case"]: s["gas"][0] for s in doc["swaps"]}, before)
        self.assertEqual(totals(doc["swaps"], "gas"), (33297282, 15168978))
        self.assertTrue(all(new < old for old, new in (s["gas"] for s in doc["swaps"])))
        self.assertEqual(doc["stages"][-1]["gas"], 15168978)
        self.assertEqual(doc["calls"], {"number": 180, "gas": [91243238, 50832767], "dearer": 0})
        self.assertIn(swaps.table(doc), (HERE / "REPRICE.md").read_text())

    def test_known_calls(self):
        """The recorded calls with calls on constants computed first, and the claim for the classes that this changed."""
        rows, page = read(HERE / "known-calls.json")["contracts"], (HERE / "REPRICE.md").read_text()
        self.assertEqual(set(rows), set(self.rows))
        self.assertEqual({n: len(r["known_calls"]) for n, r in rows.items() if r["known_calls"]},
                         {"vesu": 1, "vesu-v2": 3, "prediction-market-controller": 1})
        for name, row in rows.items():
            self.assertEqual((row["receipt"]["kernel"], row["receipt"]["scope"]), (True, "complete"))
            for new, ref in zip(row["calls"], self.rows[name]["calls"], strict=True):
                for key in ("status", "name", "values", "syscalls"):
                    self.assertEqual(new[key], ref[key])
                self.assertEqual(new["gas_consumed"][0], ref["gas_consumed"][0])
                self.assertLessEqual(new["gas_consumed"][1], new["gas_consumed"][0])
        gas = {n: totals(r["calls"], "gas_consumed") for n, r in rows.items()}
        self.assertEqual(tuple(map(sum, zip(*gas.values()))), (177672024, 112365349))
        for name in ("vesu", "vesu-v2", "prediction-market-controller"):
            self.assertIn(f"{gas[name][1]:,}", page)
        # reprice.py --certify wrote the claim. Its premises are those of the swaps, which the page names.
        claims = {n: r["original"] for n, r in rows.items() if "original" in r}
        self.assertEqual(set(claims), {n for n, r in rows.items() if r["known_calls"]})
        for claim in claims.values():
            for key in ("claim", "strength", "premises"):
                self.assertEqual(claim[key], read(swaps.RECORD)[key])
            self.assertEqual(len(set(claim["class_sha256"])), 2)

    def test_known_calls_synthetic(self):
        """Public classes with calls on constants. The checker was extended because of them, so they are not held out."""
        doc = read(HERE / "known-calls-synthetic.json")
        answers, held = doc["accepted"], doc["contracts"].values()
        self.assertEqual(set(answers), {"9d665c5c", "eedce069"})
        self.assertEqual([(len(a), sum(a.values())) for _, a in sorted(answers.items())], [(23, 12), (23, 23)])
        self.assertEqual(len(held), 21)
        self.assertLess(set(doc["contracts"]), set(answers["eedce069"]))
        for status, wanted in (("success", (1205, 7)), ("panic", (1009, 65))):
            pairs = [c["gas_consumed"] for r in held for c in r["calls"] if c["status"] == status]
            self.assertTrue(all(new <= old for old, new in pairs))
            self.assertEqual((len(pairs), sum(new < old for old, new in pairs)), wanted)

    def test_spending(self):
        """The table of what ordinary calls pay for. Its groups add up to the measured gas."""
        doc, calls = read(HERE / "spending.json"), read(HERE / "known-calls.json")["contracts"]
        self.assertIn(spending.table(doc, spending.CHOSEN), (HERE / "REPRICE.md").read_text())
        for name, rows in doc["contracts"].items():
            self.assertEqual([[side["gas"] for side in pair] for pair in rows],
                             [c["gas_consumed"] for c in calls[name]["calls"]])
            self.assertTrue(all(sum(side["groups"].values()) == side["gas"] for pair in rows for side in pair))

    def test_unfolded(self):
        """The two tables about unfolded entry points in chapter 25. No call costs more."""
        chapter = (HERE.parents[1] / "docs/spec/25-improvement.md").read_text()
        doc, spent, before = (read(HERE / f"{name}.json") for name in ("unfolded", "unfolded-spending", "spending"))
        self.assertIn(unfolded.table(doc), chapter)
        self.assertIn(spending.ceiling(before, spent), chapter)
        for name, row in doc["contracts"].items():
            self.assertTrue(all(new <= old for old, new in (c["gas_consumed"] for c in row["calls"])))
            self.assertEqual([c["gas_consumed"][0] for c in row["calls"]],
                             [old["gas"] for old, _ in before["contracts"][name]])
        self.assertEqual([[side["gas"] for side in p] for p in spent["contracts"]["openzeppelin"]],
                         [c["gas_consumed"] for c in doc["contracts"]["openzeppelin"]["calls"]])

    def test_heldout(self):
        """Classes that no setting was chosen on, with synthetic calls. None costs more."""
        expected = {"ekubo": (10, 0, (237, 9115187, 8205642, 69), (342, 57875044, 32856634, 180), (148623, 154486)),
                    "others": (21, 7, (753, 74695021, 74023811, 356), (254, 122642075, 88953971, 214), (232843, 237840))}
        for group, wanted in expected.items():
            rows = read(HERE / f"heldout-{group}.json")["contracts"].values()
            found = [len(rows), sum(not r["calls"] for r in rows)]
            for status in ("success", "panic"):
                pairs = [c["gas_consumed"] for r in rows for c in r["calls"] if c["status"] == status]
                self.assertTrue(all(new <= old for old, new in pairs))
                found.append((len(pairs), *map(sum, zip(*pairs, strict=True)), sum(new < old for old, new in pairs)))
            self.assertEqual((*found, totals(rows, "words")), wanted)

    def test_heldout_again(self):
        """The same classes with the present rules, one of them left out."""
        expected = {"ekubo": (10, (245, 10023527, 9079232), (334, 57172384, 32155734)),
                    "others": (20, (954, 90447768, 89586638), (335, 147789943, 105932909))}
        for group, wanted in expected.items():
            rows = read(HERE / f"heldout-{group}-again.json")["contracts"].values()
            found = [len(rows)]
            for status in ("success", "panic"):
                pairs = [c["gas_consumed"] for r in rows for c in r["calls"] if c["status"] == status]
                self.assertTrue(all(new <= old for old, new in pairs))
                found.append((len(pairs), *map(sum, zip(*pairs, strict=True))))
            self.assertEqual(tuple(found), wanted)

    def test_front_versions(self):
        """Cairo programs with the search over front-end versions. No call costs more."""
        rows = read(HERE.parent / "front/versions.json")["programs"]
        self.assertEqual(len(rows), 108)
        for kind, wanted in (("front", (139, 28977789, 28735139, 8)), ("all", (139, 28977789, 28462299, 24))):
            pairs = [c["gas"] for r in rows.values() for c in r[kind].get("calls", ())]
            self.assertTrue(all(new <= old for old, new in pairs))
            self.assertEqual((len(pairs), *map(sum, zip(*pairs, strict=True)),
                              sum(new < old for old, new in pairs)), wanted)
            self.assertEqual(sum("error" in r[kind] for r in rows.values()), 19)

    def test_never_dearer_probes(self):
        """The claim ends where the old program runs out of gas. After that the new one can use more."""
        found = {}
        for suite in ("contracts", "clob"):
            raw = (HERE / f"{suite}-never-dearer.json").read_bytes()
            doc = read(HERE / f"{suite}-never-dearer-budgets.json")
            self.assertEqual((doc["format"], doc["report_sha256"]),
                             ("hc-contract-budget-probes/v1", sha256(raw).hexdigest()))
            source = json.loads(raw)["contracts"]
            self.assertEqual(set(doc["contracts"]), set(source))
            fixtures = WORKLOADS | order_books(step, text)
            count = [0] * 6
            for name, runs in doc["contracts"].items():
                rows = source[name]["calls"]
                steps, schedule = plan(fixtures[name][1], rows)
                probes = [(i, s["gas"]) for s, (i, trial) in zip(steps, schedule, strict=True) if trial]
                self.assertEqual([(p["index"], p["budget"]) for p in runs], probes)
                for p in runs:
                    a, b = p["outcomes"]
                    fails = [x["status"] == "panic" for x in (a, b)]
                    dearer = a["gas_consumed"] < b["gas_consumed"]
                    # The new program finishes whatever the old one finishes, for no more gas.
                    self.assertTrue(fails[0] or not fails[1] and not dearer)
                    more = all(fails) and dearer
                    for k, hit in enumerate((True, all(fails), not any(fails), fails == [True, False], more,
                                             more and a["effects_sha256"] != b["effects_sha256"])):
                        count[k] += hit
            found[suite] = tuple(count)
        # Probes, both fail, both finish, only the new one finishes, then those of the failures
        # where the new one used more gas, and those of them with other effects on the host.
        self.assertEqual(found, {"contracts": (240, 156, 8, 76, 19, 17), "clob": (110, 75, 3, 32, 9, 7)})

    def test_budget_probes(self):
        sizes = {"ekubo": (20, 5), "clob": (45, 9), "ecosystem": (65, 22)}
        fixtures = WORKLOADS | order_books(step, text)
        for suite, source in self.suites.items():
            doc = read(HERE / f"{suite}-budgets.json")
            self.assertEqual(doc["format"], "hc-contract-budget-probes/v1")
            self.assertEqual(doc["report_sha256"], sha256((HERE / f"{suite}-repriced.json").read_bytes()).hexdigest())
            self.assertEqual(set(doc["contracts"]), set(source["contracts"]))
            count = changes = different_errors = 0
            for name, runs in doc["contracts"].items():
                rows = source["contracts"][name]["calls"]
                steps, schedule = plan(fixtures[name][1], rows)
                probes = [(i, s) for s, (i, trial) in zip(steps, schedule, strict=True) if trial]
                for probe, (i, s) in zip(runs, probes, strict=True):
                    count += 1
                    self.assertTrue(s["probe_only"] and s["probe_status"] and "expect" not in s)
                    self.assertEqual((probe["index"], probe["budget"], probe["name"]), (i, s["gas"], s["name"]))
                    a, b = probe["outcomes"]
                    for side in (a, b):
                        self.assertIn(side["status"], ("panic", "success"))
                        self.assertLessEqual(side["gas_consumed"], s["gas"])
                        if side["status"] == "success":
                            self.assertEqual(side["values"], rows[i]["values"])
                            self.assertEqual(side["effects_sha256"], rows[i]["effects_sha256"])
                    if a["status"] != b["status"]:
                        self.assertEqual(b["status"], "success")
                        changes += 1
                    elif a["values"] != b["values"]:
                        different_errors += 1
            self.assertEqual((count, changes), sizes[suite])
            self.assertEqual(different_errors, 2)

    def test_aggregates(self):
        rows = [c for row in self.rows.values() for c in row["calls"]]
        self.assertEqual(len(rows), 377)
        for key, wanted, wins in (("steps", (623903, 563904), 99), ("gas_consumed", (177672024, 156744044), 123),
                                  ("memory_holes", (326550, 245073), 107)):
            self.assertEqual(totals(rows, key), wanted)
            self.assertTrue(all(c[key][0] >= c[key][1] >= 0 for c in rows))
            self.assertEqual(sum(c[key][0] > c[key][1] for c in rows), wins)
        self.assertEqual(totals([r["report"] for r in self.rows.values()], "words"), (397656, 406534))
        self.assertEqual(totals(self.rows.values(), "sierra_felts"), (165665, 170310))
        swaps = [c for c in self.rows["ekubo"]["calls"] if c["name"] == "swap" and c["status"] == "success"]
        self.assertEqual(totals(swaps, "steps"), (118064, 91448))
        self.assertEqual(totals(swaps, "gas_consumed"), (33297282, 26250342))
        for subset, counts in [(swaps, (21973, 14962)), (rows, (113044, 97984))]:
            self.assertEqual(tuple(sum(c["builtins"][i].get("range_check_builtin", 0)
                                       for c in subset) for i in range(2)), counts)


class Falcon(unittest.TestCase):
    def test_combined_boundaries(self):
        report = HERE / "falcon-repriced.json"
        data = read(report)
        probes = read(HERE / "falcon-budgets.json")
        self.assertEqual(probes["report_sha256"], sha256(report.read_bytes()).hexdigest())
        self.assertEqual(probes["cairo"], data["cairo"])
        self.assertEqual(set(probes["contracts"]), set(data["contracts"]))
        for name, rows in probes["contracts"].items():
            base = data["contracts"][name]["calls"]
            steps, schedule = plan(base, base)
            intended = [(s["gas"], i) for s, (i, run) in zip(steps, schedule, strict=True) if run]
            self.assertEqual([(t["budget"], t["index"]) for t in rows], intended)
            self.assertEqual(len(rows), 62)
            self.assertEqual(len({t["vector"] for t in rows if t["name"] == "__validate__"}), 6)
            new = changed = 0
            for t in rows:
                r = base[t["index"]]
                self.assertEqual((t["name"], t["vector"]), (r["name"], r["vector"]))
                a, b = t["outcomes"]
                self.assertGreater(t["compact"]["steps"], 0)
                self.assertEqual(a["status"], "panic")
                if b["status"] == "success":
                    new += 1
                    self.assertEqual((b["values"], b["effects_sha256"]), (r["values"], r["effects_sha256"]))
                else:
                    self.assertEqual(b["status"], "panic")
                    if a["values"] != b["values"]:
                        changed += 1
                        self.assertEqual((t["name"], t["budget"]), ("constructor", 2498685))
                        self.assertEqual([v["values"] for v in (a, b)],
                                         [[str(int.from_bytes(s, "big"))] for s in (b"Syscall out of gas", b"Out of gas")])
            self.assertEqual((new, changed), (35, 1))

    def test_rotation(self):
        source = HERE / "falcon-repriced.json"
        report = read(HERE / "falcon-rotation.json")
        self.assertEqual(report["report_sha256"], sha256(source.read_bytes()).hexdigest())
        self.assertEqual(report["suite"], "falcon-rotation")
        self.assertEqual(report["public_vectors"]["fixture_sha256"],
                         {"rotation": INTEGRATION["rotation"][0], "preset": PINS["preset"]})
        self.assertEqual(set(report["contracts"]), set(read(source)["contracts"]))
        for name, row in report["contracts"].items():
            base = read(source)["contracts"][name]
            self.assertEqual(row["class_id"], base["class_id"])
            self.assertEqual(row["output_sha256"], base["compact"]["output_sha256"])
            self.assertEqual(len(row["calls"]), 14)
            calls = {c["case"]: c for c in row["calls"]}
            self.assertEqual(len(calls), 14)
            self.assertEqual(calls["retained-key"]["values"], calls["initial-key"]["values"])
            self.assertNotEqual(calls["new-key"]["values"], calls["initial-key"]["values"])
            self.assertEqual(calls["same-key-stored"]["values"], calls["new-key"]["values"])
            for k in ("initial-key", "new-key"):
                self.assertEqual((len(calls[k]["values"]), calls[k]["values"][0]), (30, "29"))
            for k in ("rotate", "same-key"):
                self.assertEqual(calls[k]["syscalls"], {"EmitEvent": 2, "GetExecutionInfo": 3,
                                                         "StorageRead": 89, "StorageWrite": 29})
            for k in ("initial-owner", "new-owner", "same-owner"):
                self.assertEqual(calls[k]["values"], [str(int(VALID, 0))])
            bad = {"zero-key", "short-key", "short-signature", "caller-guard"}
            self.assertEqual({k for k, v in calls.items() if v["status"] == "panic"}, bad)
            worse = {}
            for a, b in zip(row["calls"], row["compact_calls"], strict=True):
                self.assertGreater(a["steps"][0], b["steps"])
                x, y = a["gas_consumed"]
                if x < y:
                    worse[a["case"]] = y - x
            self.assertEqual(worse, {"caller-guard": 1400 if name.endswith("hint") else 2000})

    def test_combined(self):
        doc = read(HERE / "falcon-repriced.json")
        before = read(HERE / "falcon-vectors.json")
        self.assertEqual((doc["format"], doc["cairo"]), ("hc-contract-repriced/v1", replay.TARGET))
        self.assertEqual(doc["public_vectors"], before["public_vectors"])
        self.assertEqual(set(doc["contracts"]), set(before["contracts"]))
        expected = {
            "hint": ((1246687, 1182181, 1105047), (188523900, 182073300), 54, 66),
            "direct": ((1934071, 1880785, 1807785), (261829740, 256501140), 48, 60),
        }
        for name, r in doc["contracts"].items():
            ref = before["contracts"][name]
            for k in ("sierra_sha256", "entries_sha256", "module", "fixture_sha256"):
                self.assertEqual(r[k], ref[k])
            self.assertEqual(r["class_id"][0], ref["class_id"])
            self.assertNotEqual(*r["class_id"])
            trace, compact = r["report"], r["compact"]
            self.assertEqual((trace["format"], trace["gas"]), ("hc-sierra-traces/v1", "repriced"))
            self.assertTrue(all(trace[k] for k in ("tail_loops", "share_stores", "inline", "inline_branches")))
            self.assertEqual(trace["rewrites"]["tail"], 2)
            for stage in ("tail", "share", "inline", "branches", "traces"):
                self.assertRegex(trace["sha256"][stage + ".cert.json"], "^[a-f0-9]{64}$")
            self.assertEqual(trace["words"][0], ref["stock_words"])
            self.assertLess(compact["words"], min(trace["words"]))
            self.assertEqual(compact["format"], "hc-repriced-compact/v1")
            self.assertEqual(compact["rewrites"], ["arithmetic", "superopt"])
            base, arithmetic = r["receipt"], compact["arithmetic_receipt"]
            self.assertEqual(base["sierra_sha256"], trace["sha256"]["program.sierra.json"])
            self.assertEqual((base["kernel"], base["scope"], base["mode"]), (True, "complete", "metered"))
            self.assertEqual(base["format"], "hc-check/sierra-casm/v1")
            self.assertEqual(arithmetic["format"], "hc-check/sierra-casm-arithmetic/v1")
            for k in ("kernel", "scope", "mode", "costs_sha256", "meta_sha256", "sierra_sha256"):
                self.assertEqual(base[k], arithmetic[k])
            self.assertNotEqual(base["casm_sha256"], arithmetic["casm_sha256"])
            steps, gas, wins, count = expected[name.split("-")[-1]]
            self.assertEqual(len(r["calls"]), count)
            self.assertEqual(sum(c["gas_consumed"][0] > c["gas_consumed"][1] for c in r["calls"]), wins)
            valid = []
            for a, b, c in zip(ref["calls"], r["calls"], compact["calls"], strict=True):
                for k in ("name", "case", "status", "values", "vector", "syscalls"):
                    self.assertEqual(a[k], b[k])
                for k in ("builtins", "statement", "gas_consumed"):
                    self.assertEqual(a[k], b[k][0])
                for k in ("steps", "memory_holes"):
                    self.assertEqual(a[k][0], b[k][0])
                    self.assertGreaterEqual(b[k][1], c[k])
                self.assertGreater(b["steps"][0], c["steps"])
                self.assertGreaterEqual(b["gas_consumed"][0], b["gas_consumed"][1])
                self.assertEqual(b["builtins"][0], b["builtins"][1])
                self.assertEqual(c["range_checks"], a["builtins"].get("range_check_builtin", 0))
                self.assertRegex(b["effects_sha256"], "^[a-f0-9]{64}$")
                if b["name"] == "__validate__" and b["case"] == "valid":
                    self.assertLess(c["steps"], a["steps"][1])
                    valid.append((b, c))
            self.assertEqual(len({a["vector"] for a, _ in valid}), 6)
            self.assertEqual(totals([a for a, _ in valid], "steps") + (sum(c["steps"] for _, c in valid),), steps)
            self.assertEqual(totals([a for a, _ in valid], "gas_consumed"), gas)

    def test_rounds(self):
        doc = read(HERE / "falcon-rounds.json")
        self.assertEqual((doc["format"], doc["status"]), ("hc-falcon-rounds/v1", "matched"))
        self.assertEqual(doc["revision"], read(HERE / "falcon-graph.json")["revision"])
        self.assertEqual((doc["schedule"]["rounds"], doc["interpreted_functions"]), (24, 66))
        self.assertEqual(len(set(doc["negative_controls"])), 22)
        folder = HERE.parents[1] / "spec/HairyCairoSpec/Verify"
        sources = doc["lean"]["sources"]
        expected = {"Lane", "Pairs", "Rounds", "Sampling", "Sponge", "Tables"}
        self.assertEqual({k.split(".")[-1] for k in sources}, expected)
        for namespace, entry in sources.items():
            name = namespace.split(".")[-1]
            stem = "Challenge" if name == "Sampling" else name
            self.assertEqual(sha256((folder / f"Falcon{stem}.lean").read_bytes()).hexdigest(), entry["sha256"])
        shake = doc["shake256"]
        self.assertEqual((shake["fixture_keys"], shake["fixture_messages"], shake["input_bytes_checked"]), (3, 6, 72))
        examples = {v["name"]: v for v in shake["vectors"]}
        self.assertEqual(len(examples), 10)
        for tag, items in read(HERE / "falcon-vectors.json")["public_vectors"]["shake"].items():
            v = examples[tag]
            self.assertEqual(v["accepted"], 512)
            self.assertEqual(v["shake_bytes_consumed"], 2 * (512 + v["rejected_before_completion"]))
            for mode in ("direct", "hint"):
                self.assertEqual(v["shake_bytes_consumed"], items[mode]["shake_bytes_consumed"])

    def test_reference(self):
        graph = read(HERE / "falcon-graph.json")
        self.assertEqual((graph["status"], graph["common_operations"], graph["matching_outputs"],
                          len(graph["negative_controls"])), ("matched", 6912, 512, 30))
        vectors = read(HERE / "falcon-vectors.json")["public_vectors"]
        self.assertEqual(vectors["fixture_sha256"],
                         dict(preset=PINS["preset"], **{k: v[0] for k, v in INTEGRATION.items()}))
        self.assertEqual(len(vectors["shake"]), 6)
        self.assertEqual(vectors["shake"]["benchmark"],
                         read(HERE / "falcon-presets.json")["public_vectors"]["shake"])
        for pair in vectors["shake"].values():
            for mode in ("hint", "direct"):
                row = pair[mode]
                self.assertTrue(row["valid"])
                self.assertEqual(row["norm_squared"], row["residual_squared"] + row["signature_squared"])
                self.assertEqual(row["norm_bound"], 34034726)
                self.assertLessEqual(row["norm_squared"], row["norm_bound"])
                self.assertEqual("changed-hint" in row["rejected"], mode == "hint")
            self.assertEqual(pair["hint"]["norm_squared"], pair["direct"]["norm_squared"])

    def test_calls(self):
        data = read(HERE / "falcon-vectors.json")
        self.assertEqual((data["format"], data["cairo"]), ("hc-contract-execution/v1", replay.TARGET))
        _, outputs, pins, _ = replay.load()
        self.assertEqual(set(data["contracts"]), {"preset-shake-hint", "preset-shake-direct"})
        for name, row in data["contracts"].items():
            key = name.split("-")[-1]
            single = read(HERE / "falcon-presets.json")["contracts"][name]
            layout = read(HERE / "falcon-layout.json")["contracts"][name]
            self.assertEqual({r["id"] for r in outputs if r["profile"] == "release" and r["module"] == row["module"]},
                             {row["class_id"]})
            for field in ("entries_sha256", "sierra_sha256"):
                self.assertEqual(row[field], pins[row["class_id"]][field])
            self.assertEqual(row["stock_words"], pins[row["class_id"]]["words"])
            self.assertEqual(layout["base_receipt"], row["base_receipt"])
            self.assertEqual(row["arithmetic_receipt"]["format"], "hc-check/sierra-casm-arithmetic/v1")
            for field in ("sierra_sha256", "meta_sha256", "costs_sha256", "mode", "scope", "kernel"):
                self.assertEqual(row["arithmetic_receipt"][field], row["base_receipt"][field])
            for field in row.keys() - {"calls", "fixture_sha256"}:
                self.assertEqual(row[field], single[field])
            for a, b in zip(single["calls"], layout["calls"], strict=True):
                self.assertEqual(reference(a), reference(b))
            for label, pair in data["public_vectors"]["shake"].items():
                calls = [c for c in row["calls"] if c["vector"] == label]
                for c, first in zip(calls, single["calls"], strict=True):
                    if label == "benchmark":
                        self.assertEqual({k: v for k, v in c.items() if k != "vector"}, first)
                    for field in ("name", "status", "case", "values", "syscalls"):
                        self.assertEqual(c[field], first[field])
                    self.assertGreater(c["steps"][0], c["steps"][1])
                    self.assertEqual(c["gas_counter"] + c["gas_consumed"], 1 << 40)
                    self.assertEqual(c["range_checks"], [c["builtins"].get("range_check_builtin", 0)] * 2)
                rejected = [c["case"] for c in calls if c["name"] == "is_valid_signature" and c["values"] == ["0"]]
                self.assertCountEqual(rejected, pair[key]["rejected"])
            self.assertEqual(len(row["calls"]), 66 if key == "hint" else 60)
            invoke = [c for c in row["calls"] if c["name"] == "__validate__" and c["case"] == "valid"]
            self.assertEqual(len(invoke), 6)
            self.assertTrue(all(c["values"] == [str(int(VALID, 16))] for c in invoke))
            self.assertEqual(totals(invoke, "steps"),
                             (1246687, 1169553) if key == "hint" else (1934071, 1861071))


if __name__ == "__main__":
    unittest.main()
