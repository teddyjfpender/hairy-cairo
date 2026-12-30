"""Specialize the metered theorems to the class and Sierra wrapper signatures.

Only the compiled class fields and nominal type trees become Lean literals.
Caller-provided method names, filenames and free-form text never enter Lean.
"""
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
import os
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_class_binding import PRIME, canonical, digest, require  # noqa: E402

TOOLS = Path(__file__).resolve().parent
# SHA-256 of the canonical JSON map of imported HC module names to file
# SHA-256s. The generated program varies with the active compiler inputs.
MINIMAL_PIN = "0c3efc2397d43b2522e42601f486091a84811a357c2afb925aca8ebc211d6640"
COUNTER_PIN = "27bdb8294127731314e15864857658705587bdcd7994c3792d77607f3aaa8354"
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
    (gas : budget < 2^64) (fits : s.get SLOT < 2^128) :
    (∃ w, MeteredABI.accepts table
      (MeteredClass.call compiled target caller owner s #[] budget limit) target r w) ↔
    10000 ≤ budget ∧ (MeteredCounter.getterResult s budget).steps ≤ limit ∧
      r = MeteredCounter.getterResult s budget := by
  have valid : (MeteredCounter.request caller owner s budget).valid MeteredCounter.entry :=
    (MeteredCounter.valid_iff ..).mpr ⟨callerFits,addr,gas,store⟩
  rw [identical,selected]
  exact MeteredCounter.exact_getter typed rows valid fits limit

theorem construct (caller owner : Nat) (s : World) (n other budget limit : Nat) (r : Receipt)
    (callerFits : caller < 2^251) (addr : owner < 2^251) (store : MeteredClass.Representable s)
    (gas : budget < 2^64) (count : n < 2^128) (account : other < 2^251) :
    (∃ w, MeteredABI.accepts table
      (MeteredClass.call compiled point3 caller owner s
        (MeteredCounter.Constructor.calldata n other) budget limit) point3 r w) ↔
    10000 ≤ budget ∧ (MeteredCounter.Constructor.result s n other budget).steps ≤ limit ∧
      r = MeteredCounter.Constructor.result s n other budget := by
  have valid : (MeteredCounter.Constructor.invoke caller owner s n other budget).valid point3 :=
    (MeteredCounter.Constructor.valid_iff ..).mpr ⟨callerFits,addr,gas,store⟩
  rw [identical]
  exact MeteredCounter.Constructor.exact_constructor typed rows valid count account limit

open MeteredCounter.Policy

theorem readback (address caller : AddressValue) (n : Amount) (other : AddressValue)
    (gas : Fin (2^64)) (s t : World) (rs : List Receipt) (valid : Valid s) (paid : 30750 ≤ gas.val) :
    MeteredSchedule.observed compiled table address.val s (roundTrip caller gas n other) rs t ↔
    let first := MeteredCounter.Constructor.result s n.val other.val gas.val
    rs = [first,MeteredCounter.success first.after 19480] ∧
      t = (if gas.val < 35750 then s else MeteredCounter.Constructor.after s n.val other.val) := by
  rw [identical]
  exact MeteredCounter.Policy.readback typed rows address caller n other valid gas paid

theorem whole : Whole compiled table :=
  MeteredCounter.Policy.whole identical typed rows

theorem history : Histories compiled table := whole.many

theorem increase (address : AddressValue) (i : Limits) (n : Amount) :
    MeteredSchedule.Exact compiled table address.val Valid (plus i n) :=
  whole.single address ⟨i,.increase n⟩

theorem decrease (address : AddressValue) (i : Limits) (n : Amount) :
    MeteredSchedule.Exact compiled table address.val Valid (minus i n) :=
  whole.single address ⟨i,.decrease n⟩

theorem rollback (address : AddressValue) (c : Command) (s : World) (valid : Valid s)
    (r : Receipt) (w : Witness)
    (ok : MeteredABI.accepts table (c.call.input.request compiled address.val s) c.call.entry r w)
    (panic : r.outcome.panic = true) : r.after = s :=
  MeteredCounter.Policy.atomic whole.single address c valid ok panic

theorem unique (address : AddressValue) (cs : List Command) (s t u : World)
    (rs qs : List Receipt) (valid : Valid s)
    (left : MeteredSchedule.observed compiled table address.val s (schedule cs) rs t)
    (right : MeteredSchedule.observed compiled table address.val s (schedule cs) qs u) :
    rs = qs ∧ t = u :=
  MeteredCounter.Policy.deterministic history address cs valid left right
""".replace("SLOT", str(GETTER_KEY))


def render(plan, index, counter):
    src = ["import MeteredClass"]
    if counter:
        src.append("import MeteredCounterSession")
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
    names = ["identical", "selected", "typed", "rows"]
    names += (["getter", "construct", "readback", "increase", "decrease", "history",
               "whole", "rollback", "unique"] if counter else ["calls", "history", "whole"])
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


def imports(src):
    return re.findall(r"^import (Metered\w+)$", src.decode(), re.M)


def dependencies(counter):
    """Collect only the trusted bridge modules needed for this class."""
    files = {}

    def visit(module):
        if module in files:
            return
        src = (TOOLS / f"{module}.lean").read_bytes()
        for dep in imports(src):
            visit(dep)
        files[module] = src

    visit("MeteredClass")
    if counter:
        visit("MeteredCounterSession")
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
                            cwd=work, env=env, timeout=900, capture_output=True, text=True)
    require(result.returncode == 0 and not result.stderr,
            f"Lean failed on {name}: " + (result.stderr + result.stdout)[:700])
    return result.stdout


def compile_closure(lean, env, work, files):
    """Build independent proof branches once, each in its own Lean process.

    The pinned bytes govern both the dependency graph and what Lean reads.
    No generated consumer runs until every process has succeeded.
    """
    graph = {name: imports(data) for name, data in files.items()}
    require(all(dep in files for deps in graph.values() for dep in deps), "missing proof source")
    order = TopologicalSorter(graph)
    order.prepare()
    jobs = int(os.environ.get("HC_CHECK_JOBS") or 2)
    require(jobs > 0, "HC_CHECK_JOBS must be positive")
    # Keep waiting work outside the executor. On a failed import only
    # already running siblings finish. A serial worker stops immediately.
    ready = deque()
    active = {}
    width = min(jobs, 3)
    with ThreadPoolExecutor(max_workers=width) as pool:
        while order.is_active():
            ready.extend(order.get_ready())
            while ready and len(active) < width:
                module = ready.popleft()
                future = pool.submit(compile_module, lean, env, work, module, files[module])
                active[future] = module
            for finished in wait(active, return_when=FIRST_COMPLETED).done:
                finished.result()
                order.done(active.pop(finished))


def check(lean, env, work, plan, index, counter, files):
    compile_closure(lean, env, work, files)
    text, names = render(plan, index, counter)
    files["CheckedClass"] = text.encode()
    lines = compile_module(lean, env, work, "CheckedClass", text.encode())
    return {"theorems": audit(lines, names),
            "source_sha256": {f"{k}.lean": digest(b) for k, b in files.items()}}
