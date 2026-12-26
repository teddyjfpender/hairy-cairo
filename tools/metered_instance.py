"""Specialize the metered theorems to the class and Sierra wrapper signatures.

Only the compiled class fields and nominal type trees become Lean literals.
Caller-provided method names, filenames and free-form text never enter Lean.
"""
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_class_binding import PRIME, canonical, digest, require  # noqa: E402

TOOLS = Path(__file__).resolve().parent
# SHA-256 of the canonical JSON map of imported HC module names to file
# SHA-256s. The generated program varies with the active compiler inputs.
MINIMAL_PIN = "0c3efc2397d43b2522e42601f486091a84811a357c2afb925aca8ebc211d6640"
COUNTER_PIN = "73cfcdc154e5e44388c7812149b1f97469427dabceb89a804e92f9588c54390d"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
GETTER_KEY = 223925651276572801467025322450506123433664924558092583619131301620304795732


def number(n):
    require(type(n) is int and 0 <= n < PRIME, "expected a canonical natural field value")
    return str(n)


def sequence(items):
    return "[" + ",".join(items) + "]"


def token(t):
    generic = t["generic"]
    require(re.fullmatch("[A-Za-z0-9_]+", generic), "unsupported Sierra type token")
    args = sequence(number(i) for i in t["identity"])
    return f'⟨"{generic}",{args},{number(t["children"])}⟩'


def shapes(trees):
    return sequence(sequence(map(token, tree)) for tree in trees)


def site(pc, hint):
    base = hint["base"]
    fp = {"FP": "true", "AP": "false"}[base["register"]]
    offset = base["offset"]
    require(type(offset) is int, "expected a signed system offset")
    return f'⟨{number(pc)},{fp},{offset},{number(int(hint["add"]))}⟩'


MINIMAL = """
theorem calls : MeteredClass.Single compiled table target :=
  (MeteredClass.minimal identical selected typed rows).1

theorem history : MeteredClass.History compiled table :=
  (MeteredClass.minimal identical selected typed rows).2

theorem whole : MeteredClass.Single compiled table target ∧ MeteredClass.History compiled table :=
  ⟨calls,history⟩
"""
COUNTER = """
theorem getter (caller owner : Nat) (s : World) (budget limit : Nat) (r : Receipt)
    (callerFits : caller < 2^251) (addr : owner < 2^251) (store : MeteredClass.Representable s)
    (gas : budget < 2^64) (paid : 19480 ≤ budget) (fits : s.get SLOT < 2^128) :
    (∃ w, MeteredABI.accepts table
      (MeteredClass.call compiled target caller owner s #[] budget limit) target r w) ↔
    28 ≤ limit ∧ r = ⟨⟨false,[s.get SLOT]⟩,budget-17840,
      [.read (budget-14480) SLOT (s.get SLOT)],s,28,[2]⟩ := by
  have valid : (MeteredCounter.request caller owner s budget).valid MeteredCounter.entry :=
    (MeteredCounter.valid_iff ..).mpr ⟨callerFits,addr,gas,store⟩
  rw [identical,selected]
  exact MeteredCounter.exact_get typed rows valid paid fits limit
""".replace("SLOT", str(GETTER_KEY))


def render(plan, index, counter):
    src = ["import MeteredClass"]
    if counter:
        src.append("import MeteredCounter")
    src.extend(["open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered",
                "namespace CheckedClass", "set_option maxRecDepth 8192",
                "set_option maxHeartbeats 2000000"])
    pairs, entries = [], []
    for i, row in enumerate(plan["dispatch"]):
        kind = {"EXTERNAL": "external", "CONSTRUCTOR": "constructor"}[row["kind"]]
        require(row["builtins"] == ["range_check"], "unsupported ports")
        fields = f'.{kind},{number(int(row["selector"]))},{number(row["offset"])},[.rc]'
        src.append(f"def point{i} : Entry := ⟨{fields}⟩")
        sig = row["signature"]
        layout = shapes(sig["parameters"]) + "," + shapes(sig["returns"])
        pairs.append(f"(point{i},⟨{layout}⟩)")
        entries.append(f"point{i}")
    sites = sequence(site(pc, h) for pc, h in plan["hints"] if h["kind"] == "SystemCall")
    words = sequence("Felt.ofNat " + number(int(x)) for x in plan["words"])
    target = "MeteredCounter" if counter else "Minimal"
    src.extend([f"def compiled : Class := ⟨#{words},{sequence(entries)},{sites}⟩",
                f"def table : MeteredClass.Table := {sequence(pairs)}",
                f"def target : Entry := {entries[index]}",
                f"theorem identical : compiled = {target}.contract := rfl",
                f"theorem selected : target = {target}.entry := rfl",
                "theorem typed : MeteredABI.validate table := by decide +kernel",
                "theorem rows : compiled.entries = table.map Prod.fst := rfl",
                COUNTER if counter else MINIMAL])
    names = ["identical", "selected", "typed", "rows"] + (["getter"] if counter else ["calls", "history", "whole"])
    src.extend("#print axioms " + name for name in names)
    src.append("end CheckedClass\n")
    return "\n".join(src), ["CheckedClass." + name for name in names]


def audit(lines, names):
    """All exported declarations must have one complete Lean kernel assumption report."""
    report = {}
    for line in lines.splitlines():
        result = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])", line)
        require(result and result[1] in names and result[1] not in report, "unexpected Lean output " + line[:200])
        axioms = sorted(result[2].split(", ")) if result[2] else []
        require(set(axioms) <= AXIOMS, "unexpected Lean assumptions in " + result[1])
        report[result[1]] = axioms
    require(set(report) == set(names), "incomplete Lean audit")
    return report


def dependencies(counter):
    """Collect only the trusted bridge modules needed for this class."""
    files = {}

    def visit(module):
        if module in files:
            return
        src = (TOOLS / f"{module}.lean").read_bytes()
        for dep in re.findall(r"^import (Metered\w+)$", src.decode(), re.M):
            visit(dep)
        files[module] = src

    visit("MeteredClass")
    if counter:
        visit("MeteredCounter")
    expected = COUNTER_PIN if counter else MINIMAL_PIN
    calculated = digest(canonical({name: digest(data) for name, data in files.items()}))
    require(calculated == expected, "unexpected metered proof source closure: " + calculated)
    return files


def compile_module(lean, env, work, name, data):
    # The work directory contains only fresh sources and objects, including
    # the rebuilt VM. Do not read an olean from an earlier run of this adapter.
    (work / f"{name}.lean").write_bytes(data)
    result = subprocess.run([lean, "-j1", "-s65536", "-DwarningAsError=true",
                             "-DautoImplicit=false", "-o", f"{name}.olean", f"{name}.lean"],
                            cwd=work, env=env, timeout=300, capture_output=True, text=True)
    require(result.returncode == 0 and not result.stderr,
            f"Lean failed on {name}: " + (result.stderr + result.stdout)[:700])
    return result.stdout


def check(lean, env, work, plan, index, counter, files):
    for module, src in files.items():
        compile_module(lean, env, work, module, src)
    text, names = render(plan, index, counter)
    files["CheckedClass"] = text.encode()
    lines = compile_module(lean, env, work, "CheckedClass", text.encode())
    return {"theorems": audit(lines, names),
            "source_sha256": {f"{k}.lean": digest(b) for k, b in files.items()}}
