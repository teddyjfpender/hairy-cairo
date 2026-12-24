"""List the corpus programs with a claim from Cairo source to CASM, by strength, and rank what blocks the others.

Reads the recorded results of `make test-source-sierra` (tools/source_sierra.json) and the classes of the
CASM passes (tools/target_classes.json). It runs no check and changes no gate or count. Every row gives
the theorem, its strength and its premises. An accepted program is a verdict of the compiled checker,
whose soundness is proved, and not a kernel theorem for this program.

The source reader stops at the first thing that it does not read. So the ranking has two parts: the first
refusal, which is a recorded fact, and the features that a search in the text finds, which is an estimate.

  python3 -I tools/source_to_casm_report.py [--json]
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "build/targets/2.22.0/corpus"
PLATFORM = ("the rules of the platform: `air.range_check`, the trace bound, placement and public memory; "
            "the printed table of functions; the Cairo semantics of chapter 20")
NO_COUNTER = f"the Sierra has no gas counter, compiled with or without gas; {PLATFORM}"
WORDS = "The words of the panic are read from the memory of the run and are those of the source"
RUN = "every accepted run, at every placement of memory, gives the outcome of the source"
# Strongest first. The theorem, what it says and what it needs.
STRENGTHS = {
    "exact": ("Whole.exact", f"{RUN}, and each call has an accepted run at an honest placement", NO_COUNTER),
    "exact-words": ("Whole.exactWords", f"the same for a program that can panic. {WORDS}", NO_COUNTER),
    "panic-results": ("Whole.upToPanicData", "the same, but the words of a panic are not compared", NO_COUNTER),
    "every-run-exact": ("EveryRun.exact", f"{RUN}. It does not say that a run exists", NO_COUNTER),
    "every-run-exact-words": ("EveryRun.exactWords", f"the same for a program that can panic. {WORDS}", NO_COUNTER),
    "every-run-panic-results": ("EveryRun.upToPanicData", "the same, but the words of a panic are not compared", NO_COUNTER),
    "sound-only-words": ("WholeMetered.wordsSoundOnly", "every accepted run returns what the source returns, or it panics "
                         "with the words of the source's panic, or it panics with `Out of gas` where the source reaches a "
                         "gas site, also if the source returns a value. It does not say that a run exists, or that the "
                         "gas was too low", f"the Sierra has a gas counter; the counter at the entry has the printed headroom; "
                         f"{PLATFORM}. The CASM class has closed lists of panic result types, and for a single loop of "
                         "panic words"),
    "sound-only": ("WholeMetered.soundOnly", "every accepted run returns what the source returns, or it panics. A "
                   "panic with **any words** is allowed if the source panics or reaches a gas site, also where the "
                   "source returns a value. It does not say that a run exists, or that the gas was too low",
                   f"the Sierra has a gas counter; the counter at the entry has the printed headroom; {PLATFORM}. "
                   "The CASM class has closed lists of panic result types, and for a single loop of panic words"),
}
ROUTES = [(front, back) for front in ("upstream", "native") for back in ("rust", "haskell")]
# Source features outside the reader, found by a search in the text without comments.
FEATURES = {
    "arrays and spans": r"\b(Array|Span)<|\b(Array|Span)Trait\b|\.(append|span|pop_front|at)\(",
    "`for`": r"\bfor\s+[\w(]", "snapshots": r"@", "`u256` or wider": r"\bu(256|512)\b",
    "traits, impls and generics": r"\b(trait|impl)\b|\bfn\s+\w+<", "explicit type arguments": r"::<",
    "`extern` declarations": r"\bextern\b", "strings, `ByteArray` and `bytes31`": r'"|\bByteArray\b|\bbytes31\b',
    "Starknet": r"\bstarknet::", "`const` declarations": r"^\s*(pub )?const\b",
    "fixed-size arrays": r"\[[^\[\]!]*;\s*\w+\]|[:=(]\s*\[", "dictionaries": r"\bFelt252Dict",
    "hashes, curves and circuits": r"\b(pedersen|poseidon|keccak|sha256|sha512|blake|ec|hash|circuit|qm31)\w*::|"
                                   r"\bHashState",
    "boxes and nullables": r"\b(Box|Nullable)(Trait)?\b", "closures": r"[(=,]\s*\|[\w:, ]*\|\s*[\w{(]",
}


def text_of(name):
    text = (CORPUS / name / "program.cairo").read_text(encoding="utf-8")
    return re.sub(r"//[^\n]*", "", text)


def parts(row):
    """What one front end gave: compiled without gas, and with gas, where the program has a gas counter or not."""
    return [row, *(row[key] for key in ("with-gas", "metered") if key in row)]


def claims(row):
    """The strength on each route of one program. Without a claim it is `None`."""
    found = {}
    for front, back in ROUTES:
        kinds = [part.get("casm", {}).get(back) for part in parts(row[front])]
        found[f"{front}, {back}"] = next((s for s in STRENGTHS if s in kinds), None)
    return found


def clean(reason):
    reason = reason.removeprefix("refused: ").removeprefix("the source reader refuses the file: ")
    reason = re.sub(r'^HairyCairoSpec\.Cairo\.Refusal\.unsupported "(.*)"$', r"reader: \1", reason)
    reason = re.sub(r"^function \d+: |at Sierra entry \d+: |at statement \d+", "", reason)
    return "reader: `use` of a corelib or Starknet item" if reason.startswith("reader: `use ") else reason


def collect(results, classes):
    """The report as data."""
    proved, partial, first, open_ = {}, {}, {}, []
    for name, row in sorted(results.items()):
        found = claims(row)
        sierra = [part["sierra"].removesuffix(", only runs that end") for r in row.values() for part in parts(r)]
        if any(found.values()):
            proved[name] = found
        if not all(found.values()) and any(s in STRENGTHS for s in sierra):
            partial[name] = {f"{f}, {b}": clean((row[f].get("casm") or row[f].get("metered", {}).get("casm") or
                                                {b: row[f]["sierra"]})[b])
                             for f, b in ROUTES if not found[f"{f}, {b}"]}
        if not any(s in STRENGTHS for s in sierra):
            # With gas the check comes further, for example if the program does not compile without it.
            first[name] = clean(row["upstream"].get("metered", row["upstream"])["sierra"])
            open_.append(name)
    uses = {n: [f for f, pattern in FEATURES.items() if re.search(pattern, text_of(n), re.M)]
            for n in open_ if first[n].startswith("reader: ")}
    return {
        "programs": len(results), "proved": proved, "not_on_every_route": partial,
        "first_refusal": first, "features": uses,
        "ready_below": sorted(n for n in uses if classes.get(n, {}).get("rust", {}).get("class") != "refused"),
    }


def ranking(report):
    """(feature, programs that use it, programs that use nothing else, those with a CASM class)."""
    rows = []
    for feature in FEATURES:
        using = [n for n, fs in report["features"].items() if feature in fs]
        alone = [n for n in using if report["features"][n] == [feature]]
        rows.append((feature, len(using), len(alone), sum(n in report["ready_below"] for n in using)))
    return sorted(rows, key=lambda r: (-r[1], r[0]))


def markdown(report):
    out = ["# Claims from Cairo source to CASM, by strength", "",
           "Informational. No gate, receipt or release count reads this. Each row is a verdict of the "
           "compiled checker, and the checker is proved sound.", "", "| Program | " +
           " | ".join(f"{f}, {b}" for f, b in ROUTES) + " |", "| --- |" + " --- |" * len(ROUTES)]
    for name, found in report["proved"].items():
        out.append(f"| `{name}` | " + " | ".join(found[f"{f}, {b}"] or "none" for f, b in ROUTES) + " |")
    out += ["", "| Strength | Theorem | Meaning | Premises |", "| --- | --- | --- | --- |"]
    out += [f"| {s} | `{t}` | {m} | {p} |" for s, (t, m, p) in STRENGTHS.items()]
    counts = [Counter(found[f"{f}, {b}"] for found in report["proved"].values()) for f, b in ROUTES]
    out += ["", f"| Of {report['programs']} programs | " + " | ".join(f"{f}, {b}" for f, b in ROUTES) + " |",
            "| --- |" + " --- |" * len(ROUTES)]
    out += [f"| {s} | " + " | ".join(str(c[s]) for c in counts) + " |" for s in STRENGTHS]
    out += ["", "The rows are different claims and have no total. The exact rows compare every outcome, with the words of a "
            "panic where the program can panic. `panic-results`, `every-run-panic-results` and `sound-only` hide the "
            "words. They are for code whose appends fail the check `appendsPlaced`. The `every-run` and sound-only claims "
            "do not say that a run exists. A program that always runs out of gas at a gas site satisfies the sound-only ones. Their programs pass a CASM class with closed lists, and many "
            "ordinary loops do not (chapter 24, 24.7).", "",
            "## Source to Sierra only, on some route", "", "| Program | Routes and cause |", "| --- | --- |"]
    out += [f"| `{n}` | " + "; ".join(f"{r}: {why}" for r, why in row.items()) + " |"
            for n, row in report["not_on_every_route"].items()]
    out += ["", "## First refusal of the other programs", "", "| Programs | Reason | Names |", "| --- | --- | --- |"]
    causes = {}
    for name, why in report["first_refusal"].items():
        causes.setdefault(why, []).append(name)
    out += [f"| {len(names)} | {why} | {', '.join(names)} |"
            for why, names in sorted(causes.items(), key=lambda x: (-len(x[1]), x[0]))]
    out += ["", "## Features of the programs that the reader refuses", "",
            "Found by a search in the text, so this is an estimate. “Only this” counts programs with no other "
            "feature of the list. They can still need more.", "",
            "| Feature | Programs | Only this | With a CASM class |", "| --- | --- | --- | --- |"]
    out += [f"| {f} | {n} | {alone} | {ready} |" for f, n, alone, ready in ranking(report)]
    out += ["", f"{len(report['ready_below'])} refused programs have a CASM class already: "
            + ", ".join(f"`{n}`" for n in report["ready_below"]) + "."]
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--json", action="store_true", help="the data instead of Markdown")
    options = parser.parse_args()
    results = json.loads((ROOT / "tools/source_sierra.json").read_bytes())
    classes = json.loads((ROOT / "tools/target_classes.json").read_bytes())["corpus"]
    if set(results) != {p.name for p in CORPUS.iterdir() if p.is_dir()}:
        sys.exit("tools/source_sierra.json has other programs than the corpus. Run make corpus, and "
                 "make test-source-sierra SOURCE_SIERRA_ARGS=--update")
    report = collect(results, classes)
    print(json.dumps(report, indent=1, sort_keys=True) if options.json else markdown(report))


if __name__ == "__main__":
    main()
