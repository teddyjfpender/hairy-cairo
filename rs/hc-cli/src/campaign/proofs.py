"""Generate closed Lean obligations. Never execute user-supplied Lean text."""

import ast
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from history import atomic, digest, encoded, require
from measure import Runner, compare, identity, storage
from semantics import PRIME, obligation

HEADER = """import Std
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
"""


def term(node, word):
    """Only literals, limb references and primitive unsigned operators can enter Lean."""
    if (
        isinstance(node, ast.Constant)
        and type(node.value) is int
        and 0 <= node.value < 2**128
    ):
        return str(node.value)
    if (
        isinstance(node, ast.Attribute)
        and isinstance(node.value, ast.Name)
        and node.value.id == word
    ):
        return {"low": "(x % 2^128)", "high": "(x / 2^128)"}[node.attr]
    require(isinstance(node, ast.BinOp), "unexpected expression")
    left = term(node.left, word)
    right = term(node.right, word)
    if isinstance(node.op, ast.BitAnd):
        mask = int(right)
        require(mask > 0 and (mask + 1) & mask == 0, "non-contiguous mask")
        return f"({left} &&& (2^{mask.bit_length()} - 1))"
    op = {ast.Mult: "*", ast.Div: "/", ast.Add: "+"}[type(node.op)]
    return f"({left} {op} {right})"


def packed_theorem(edit):
    d = edit["domain"]
    w, n = d["width"], d["count"]
    code = edit["parts"][0]["text"]
    obligation(edit)
    lanes = re.findall(r"let hc_lane: u128 = ([^;]+);", code)
    require(len(lanes) == n, "wrong lane count")
    output = []

    target = []
    for i, lane in enumerate(lanes):
        formula = term(ast.parse(lane, mode="eval").body, d["word"])
        base = f"(x / 2^{i * w} % 2^{w})"
        output.append(
            f"""theorem lane{i} (x : Nat) (hx : x < 2^256) :
  {formula} = {base} := by
  simp only [Nat.and_two_pow_sub_one_eq_mod] <;> omega
"""
            if "&&&" in formula
            else f"theorem lane{i} (x : Nat) (hx : x < 2^256) : {formula} = {base} := by omega\n"
        )

        target.append(f"(if lo ≤ {i} ∧ {i} < hi then {formula} else 0)")
    output.append(f"""
def loop (lo hi i x : Nat) : Nat → Nat
| 0 => 0
| fuel+1 =>
    (if lo ≤ i ∧ i < hi then x % 2^{w} else 0) +
    loop lo hi (i+1) (x / 2^{w}) fuel

theorem loopBound (lo hi i x fuel : Nat) :
    loop lo hi i x fuel ≤ fuel * (2^{w} - 1) := by
  induction fuel generalizing i x with
  | zero => simp [loop]
  | succ n ih =>
    rw [loop]
    have h := ih (i+1) (x / 2^{w})
    split <;> omega

def scan (lo hi i x : Nat) : Nat → Nat
| 0 => 0
| fuel+1 =>
    if i < hi then
      (if lo ≤ i then x % 2^{w} else 0) +
      scan lo hi (i+1) (x / 2^{w}) fuel
    else 0

theorem stopped (lo hi i x fuel : Nat) (h : hi ≤ i) : loop lo hi i x fuel = 0 := by
  induction fuel generalizing i x with
  | zero => rfl
  | succ n ih =>
    rw [loop, ite_eq_right (by omega), ih (i+1) (x / 2^{w}) (by omega)]

theorem unfoldScan (lo hi i x fuel : Nat) : scan lo hi i x fuel = loop lo hi i x fuel := by
  induction fuel generalizing i x with
  | zero => rfl
  | succ n ih =>
    by_cases h : i < hi
    · simp [scan, loop, h, ih]
    · rw [stopped lo hi i x _ (by omega)]
      simp [scan, h]

def original (lo hi x : Nat) : Option Nat :=
  if hi ≤ {n} then some (scan lo hi 0 x {n}) else none

def proposed (lo hi x : Nat) : Option Nat :=
  if hi ≤ {n} then some ({" + ".join(target)}) else none

theorem equivalence (lo hi x : Nat) (hx : x < 2^256) :
    original lo hi x = proposed lo hi x ∧ loop lo hi 0 x {n} < 2^64 := by
  constructor
  · unfold original proposed
    rw [unfoldScan, {", ".join(f"lane{i} x hx" for i in range(n))}]
    simp [loop, Nat.div_div_eq_div_mul, Nat.add_assoc]
  · have h := loopBound lo hi 0 x {n}
    omega
""")
    return "".join(output)


def fixed_theorem(edit):
    obligation(edit)
    d = edit["domain"]
    q = d["q"]
    code = edit["parts"][0]["text"]
    rhs = "z / Q"
    if edit["rule"] != "fixed-division":
        factors = re.findall(
            r"product.high \* (0x[\da-f]+) \+ product.low / (0x[\da-f]+);", code
        )
        require(len(factors) == 1, "wrong rounding")
        mul, div = [int(x, 0) for x in factors[0]]
        rhs = f"(z / 2^128) * {mul} + (z % 2^128) / {div}"
    return f"""
def original (a b : Nat) : Option Nat :=
  if a*b < 2^256 then some (a*b / Q) else none
def proposed (a b : Nat) : Option Nat :=
  if a ≤ Q ∧ b ≤ Q then
    let z := ((a % 2^128) * (b % 2^128)) % prime
    some ({rhs})
  else original a b

theorem equivalence (a b : Nat) : original a b = proposed a b := by
  unfold proposed
  split
  · rename_i h
    have bound := Nat.mul_le_mul h.1 h.2
    have ha : a < 2^128 := by omega
    have hb : b < 2^128 := by omega
    have hp : a*b < prime := by omega
    have hw : a*b < 2^256 := by omega
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hp]
    simp only [original, if_pos hw, Option.some.injEq]
    omega
  · rfl

theorem productBound (a b : Nat) (ha : a ≤ Q) (hb : b ≤ Q) :
    a*b < prime ∧ a*b / Q ≤ Q ∧ a*b / Q < 2^128 := by
  have h := Nat.mul_le_mul ha hb
  omega
""".replace("Q", str(q)).replace("prime", str(PRIME))


def quotient_theorem(edit):
    obligation(edit)
    q = edit["domain"]["q"]
    return f"""
def original (low high : Nat) : Nat := (low + high * 2^128) / {q}
def proposed (_low high : Nat) : Nat := high / {q >> 128}

theorem equivalence (low high : Nat) (a : low < 2^128) (b : high < 2^128) :
    original low high = proposed low high ∧ proposed low high < 2^128 := by
  unfold original proposed
  omega
"""


def target_reference(project, fn, edit):
    """Check actual lowering against independent, complete replacement bodies."""
    from resolution import match

    d = edit["domain"]
    q = d["q"]
    params = ", ".join(k + ": u256" for k, _, _ in d["types"])
    if d["op"] == "quotient":
        x = d["word"]
        body = (
            f"{x}.high.into()" if q == 2**128 else f"({x}.high / {q // 2**128}).into()"
        )
    else:
        x, y, scale = d["a"], d["b"], d["scale"]
        reduction = (
            f"product / {scale}"
            if edit["rule"] == "fixed-division"
            else f"let reduced: u128 = product.high * {2**128 // q} + product.low / {q}; reduced.into()"
        )
        cold = (
            "core::gas::withdraw_gas().expect('Out of gas');"
            if edit["rule"] == "fixed-cold"
            else ""
        )
        body = f"""if {scale} == {q}_u256 && {x} <= {scale} && {y} <= {scale} {{
        let v: felt252 = {x}.low.into() * {y}.low.into();
        let product: u256 = v.into();
        {reduction}
        }} else {{ {cold} ({x} * {y}) / {scale} }}"""
    source = f"const {d['scale']}: u256 = {q};\nfn {fn}({params}) -> u256 {{ {body} }}"
    match(project, fn, source)
    return digest(source.encode()), body


def lean_tool():
    return os.getenv("HC_LEAN", "lean")


def packed_reference(change, fn):
    """Reconstruct the bounded scan and unrolled sum without copying the edit."""
    d = change["domain"]
    word, lo, hi = d["word"], d["lo"], d["hi"]
    width, n = d["width"], d["count"]
    guard, _, _, *tail = [s["tokens"] for s in fn["statements"]]
    require(
        re.fullmatch(rf"assert\({hi}<={n},'[^']*'\);", guard), "changed range check"
    )
    start = guard + f"\nlet mut {word}: u256 = {d['types'][0][0]}.into();\n"
    # Names are irrelevant for lowering. Preserve the resolved helper call and
    # branch form because each can change compiler gas accounting.
    scan = tail[-2]
    total = tail[-1]
    digit = f"({word} {d['mode']} {d['mask']}.into()).try_into().unwrap()"
    helper = re.search(rf"(?:\+=|={total}\+)(\w+)\({word}\);", scan)
    if helper:
        digit = f"{helper[1]}({word})"
    if scan.startswith("for "):
        m = re.fullmatch(rf"for (\w+) in 0\.\.{hi}\{{.*\}}", scan)
        require(m, "unknown iterator")
        i = m[1]
        decl = f"let mut {total}: u64 = 0;"
        head = f"for {i} in 0..{hi}"
        step = ""
    else:
        match = re.match(r"while (\w+)(<|>|!=)(\w+)\{", scan)
        require(match, "unknown loop")
        i = match[3] if match[1] == hi else match[1]
        head = f"while {match[1]} {match[2]} {match[3]}"
        decl = f"let mut {i}: u8 = 0; let mut {total}: u64 = 0;"
        step = f"{i} += 1;"
    rest = f"""{decl}
    {head} {{
        if {lo} <= {i} {{ {total} += {digit}; }}
        {word} = {word} / {d["divisor"]}.into();
        {step}
    }}
    {total}"""
    values = [(d["divisor"], 2**width), (d["mask"], 2**width - int(d["mode"] == "&"))]
    condition = (
        " && ".join(f"{k} == {v}" for k, v in values if not k[0].isdigit()) or "true"
    )
    acc = change["rule"].removeprefix("packed-")
    reduction = "hc_lane.into()" if acc == "felt252" else "hc_lane"
    unrolled = f"if {condition} {{ let mut hc_total: {acc} = 0;"
    for j in range(n):
        limb, offset = divmod(j * width, 128)
        operand = word + (".high" if limb else ".low")
        if offset:
            operand = f"({operand} / {2**offset})"
        crossing = offset + width - 128
        if crossing > 0:
            lane = f"{operand} + ({word}.high & {2**crossing - 1}) * {2 ** (width - crossing)}"
        else:
            lane = f"{operand} & {2**width - 1}"
        unrolled += f"if {lo} <= {j} && {hi} > {j} {{ let hc_lane: u128 = {lane}; hc_total += {reduction}; }}"
    return (
        start + rest,
        start + unrolled + "return hc_total.try_into().unwrap(); }\n" + rest,
    )


def bind_classes(project, change, stem, original, target):
    """Reconstruct both complete kernel bodies independently and recompile the unit.

    Matching the LIR alone cannot detect an edit outside the recognized kernel.
    No previously compiled cache entry is used for either comparison.
    """
    from measure import HC, run

    d = change["domain"]
    name = change["function"]
    catalog = json.loads(run(HC, "campaign", "catalog", project.member))
    funcs = [
        f
        for f in catalog["functions"]
        if f["file"] == change["file"] and f["function"] == name
    ]
    require(len(funcs) == 1, "ambiguous binding")
    lo, hi = funcs[0]["span"]
    path = project.member / change["file"]
    data = path.read_bytes()
    start = data.index(b"{", lo, hi) + 1
    require(data[hi - 1 : hi] == b"}", "unexpected kernel span")
    if d["op"] == "packed":
        before, after = packed_reference(change, funcs[0])
    else:
        lhs = d["word"] if d["op"] == "quotient" else f"({d['a']} * {d['b']})"
        before = lhs + " / " + d["scale"]
        _, after = target_reference(project, name, change)
    hashes = {}
    try:
        for label, body, expected in [
            ("original", before, original),
            ("candidate", after, target),
        ]:
            path.write_bytes(
                data[:start] + ("\n" + body + "\n").encode() + data[hi - 1 :]
            )
            rebuilt = project.build(stem)
            require(rebuilt == expected, f"{label} canonical class mismatch")
            hashes[label] = {"body": digest(body.encode()), "class": digest(rebuilt)}
    finally:
        path.write_bytes(data)
    return hashes


def checked_kernel(project, edits, stem, original, target):
    text, domain = kernel_evidence(project, edits)
    domain["canonical_classes"] = bind_classes(
        project, edits[0], stem, original, target
    )
    return {**domain, **check(text)}, (HEADER + text).encode()


def check(text):
    cmd = lean_tool()
    require(shutil.which(cmd), "need Lean 4 or HC_LEAN")
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "Campaign.lean"
        file.write_text(HEADER + text)
        result = subprocess.run(
            [cmd, str(file)], cwd=tmp, timeout=120, capture_output=True, check=False
        )
        require(
            result.returncode == 0 and b"sorry" not in result.stdout + result.stderr,
            "Lean failed " + (result.stdout + result.stderr).decode()[:700],
        )
        return {
            "lean": identity(cmd),
            "version": subprocess.check_output([cmd, "--version"], cwd=tmp)
            .decode()
            .strip(),
            "theorem": digest(file.read_bytes()),
        }


TRACE = """
namespace ReadReuse
variable {S K V E R : Type} [DecidableEq K]

-- Logical execution inside one frame. Keys include domain and contract.
-- A barrier can implement any state transition and produce an observable
-- result. A failed read aborts the frame and cannot populate the cache.
inductive Code (S K V E R : Type) where
| done : R → Code S K V E R
| revert : R → Code S K V E R
| read : Bool → K → (V → Code S K V E R) → Code S K V E R
| barrier : (S → S × E) → (E → Code S K V E R) → Code S K V E R

abbrev Cache (K V : Type) := K → Option V
def empty : Cache K V := fun _ => none
def save (c : Cache K V) (k : K) (v : V) : Cache K V :=
  fun j => if j = k then some v else c j

def execute (load : S → K → Except R V) (reuse : Bool) (initial : S)
    (p : Code S K V E R) (s : S) (c : Cache K V) (events : List E) :
    Except R R × S × List E :=
  match p with
  | .done r => (.ok r, s, events.reverse)
  | .revert r => (.error r, initial, [])
  | .barrier step next =>
    let x := step s
    execute load reuse initial (next x.2) x.1 empty (x.2 :: events)
  | .read allow k next =>
    let result := if reuse && allow then
      match c k with
      | some v => Except.ok v
      | none => load s k
    else load s k
    match result with
    | .error e => (.error e, initial, [])
    | .ok v => execute load reuse initial (next v) s (save c k v) events

def valid (load : S → K → Except R V) (s : S) (c : Cache K V) :=
  ∀ k v, c k = some v → load s k = .ok v

theorem simulation (load : S → K → Except R V) (initial : S)
    (p : Code S K V E R) (s : S) (c : Cache K V) (events : List E)
    (h : valid load s c) :
    execute load true initial p s c events =
    execute load false initial p s c events := by
  induction p generalizing s c events with
  | done r => rfl
  | revert r => rfl
  | barrier step next ih =>
    simp only [execute]
    exact ih _ _ _ _ (by simp [valid, empty])
  | read allow k next ih =>
    have eq : (match c k with
               | some v => Except.ok v
               | none => load s k) = load s k := by
      cases hk : c k with
      | none => rfl
      | some v => exact (h k v hk).symm
    simp only [execute, eq, ite_self]
    cases hl : load s k with
    | error e => rfl
    | ok v =>
      apply ih v
      intro j w hw
      by_cases hj : j = k
      · subst j
        simp [save] at hw
        exact hw ▸ hl
      · exact h j w (by simpa [save,hj] using hw)

theorem allPrograms (load : S → K → Except R V) (initial : S)
    (p : Code S K V E R) :
    execute load true initial p initial empty [] =
    execute load false initial p initial empty [] :=
  simulation load initial p initial empty [] (by simp [valid, empty])
end ReadReuse

-- A read ID names the entire (address, domain, key, value, charge)
-- tuple. A barrier names an indivisible observable effect, including a failed read.
inductive Action where
| fetchRead (id : Nat)
| barrier (id : Nat)
deriving DecidableEq
open Action

def keep : List Action → List Nat
| [] => []
| fetchRead _ :: tail => keep tail
| barrier i :: tail => i :: keep tail

def compact (seen : List Nat) : List Action → List Action
| [] => []
| fetchRead i :: tail =>
    if i ∈ seen then compact seen tail
    else fetchRead i :: compact (i :: seen) tail
| barrier i :: tail => barrier i :: compact [] tail

theorem keep_compact (seen : List Nat) (xs : List Action) :
    keep (compact seen xs) = keep xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | fetchRead i => simp only [compact]; split <;> simp [keep, ih]
    | barrier i => simp [compact, keep, ih]

-- For any initial state and interpreter of non-read effects, the same ordered
-- transitions imply the same committed state, or the same rollback.
theorem stateEq {S : Type} (step : S → Nat → S) (initial : S)
    (commit : Bool) (xs ys : List Action)
    (h : compact [] xs = compact [] ys) :
    (if commit then (keep xs).foldl step initial else initial) =
    (if commit then (keep ys).foldl step initial else initial) := by
  have e : keep xs = keep ys := by
    rw [← keep_compact [] xs, ← keep_compact [] ys, h]
  rw [e]

-- Each bit corresponds to one original action. Only an already seen successful
-- read may be dropped. Every barrier resets the window, even on a failed read.
def filterReads (across commit : Bool) (seen : List Nat) :
    List Action → List Bool → Option (List Action)
| [], [] => some []
| fetchRead i :: xs, drop :: ds =>
    if drop then
      if commit && decide (i ∈ seen) then filterReads across commit seen xs ds else none
    else (filterReads across commit (if across then i :: seen else [i]) xs ds).map (fetchRead i :: ·)
| barrier i :: xs, false :: ds =>
    (filterReads across commit [] xs ds).map (barrier i :: ·)
| _, _ => none

theorem directional (across commit : Bool) (seen : List Nat) (xs ys : List Action)
    (ds : List Bool) (h : filterReads across commit seen xs ds = some ys) :
    ys.Sublist xs ∧ keep xs = keep ys ∧ (commit = false → xs = ys) := by
  induction xs generalizing seen ys ds with
  | nil =>
    cases ds <;> simp [filterReads] at h
    subst ys
    simp
  | cons x xs ih =>
    cases ds with
    | nil => cases x <;> simp [filterReads] at h
    | cons drop ds =>
      cases x with
      | barrier i =>
        cases drop <;> simp [filterReads] at h
        obtain ⟨tail, ht, rfl⟩ := h
        obtain ⟨sub, same, panic⟩ := ih _ _ _ ht
        exact ⟨sub.cons_cons _, by simp [keep, same], fun e => by rw [panic e]⟩
      | fetchRead i =>
        cases drop with
        | false =>
          simp [filterReads] at h
          obtain ⟨tail, ht, rfl⟩ := h
          obtain ⟨sub, same, panic⟩ := ih _ _ _ ht
          exact ⟨sub.cons_cons _, by simp [keep, same], fun e => by rw [panic e]⟩
        | true =>
          cases commit with
          | false => simp [filterReads] at h
          | true =>
            by_cases hi : i ∈ seen
            · simp [filterReads, hi] at h
              obtain ⟨sub, same, _⟩ := ih _ _ _ h
              exact ⟨sub.cons _, by simp [keep, same], by simp⟩
            · simp [filterReads, hi] at h

theorem filteredState {S : Type} (step : S → Nat → S) (initial : S)
    (across commit : Bool) (xs ys : List Action) (ds : List Bool)
    (h : filterReads across commit [] xs ds = some ys) :
    (if commit then (keep xs).foldl step initial else initial) =
    (if commit then (keep ys).foldl step initial else initial) := by
  rw [(directional across commit [] xs ys ds h).2.1]
"""


def state_evidence(original, candidate, recipe, groups):
    require(all(groups), "supply the original --scenario and --check inputs")
    text = TRACE
    runner = Runner()
    checked = []
    obligations = {}
    removed = 0
    for split, scenarios in zip(("training", "validation"), groups, strict=True):
        left = runner.measure(original, scenarios)
        right = runner.measure(candidate, scenarios)
        compare(left, right, recipe["read_policy"])
        reference = recipe if split == "training" else recipe["validation"]
        require(
            sum(x["gas"] for x in right["calls"]) == reference["total"],
            "gas replay mismatch",
        )
        for a, b in zip(left["calls"], right["calls"], strict=True):
            if a["effects"] == b["effects"]:
                continue
            symbols = {}

            def actions(row, symbols=symbols):
                result = []
                for effect in row["effects"]:
                    read = (
                        effect[0] == "StorageRead"
                        and len(effect) == 6
                        and effect[4] == "0"
                    )
                    index = symbols.setdefault(
                        encoded([row["address"], effect]), len(symbols)
                    )
                    result.append(("fetchRead " if read else "barrier ") + str(index))
                return result

            before, after = actions(a), actions(b)
            # Lean replays the precise mask independently of the Python policy.
            cursor = 0
            mask = []
            for op in before:
                keep = cursor < len(after) and after[cursor] == op
                mask.append("false" if keep else "true")
                cursor += int(keep)
            require(cursor == len(after), "candidate inserted effects")
            across = (
                "true"
                if recipe["read_policy"]
                in (
                    "forward-map-read",
                    "reuse-projection",
                    "reuse-bitmap",
                    "read-window",
                )
                else "false"
            )
            commit = "true" if a["status"] == "success" else "false"
            key = encoded([across, commit, before, after, mask])
            if key not in obligations:
                label = "replay" + str(len(obligations))
                xs, ys, ds = (
                    "[" + ",".join(seq) + "]" for seq in (before, after, mask)
                )
                text += f"theorem {label} : filterReads {across} {commit} [] {xs} {ds} = some {ys} := by decide +kernel\n"
                obligations[key] = label
            removed += len(a["effects"]) - len(b["effects"])
        checked.append(
            {
                "split": split,
                "inputs": digest(scenarios),
                "calls": len(left["calls"]),
                "before": digest(left),
                "after": digest(right),
                "original_reads": storage(left["calls"])["reads"],
                "candidate_reads": storage(right["calls"])["reads"],
            }
        )
    require(removed, "no read removed")
    return text, {
        "scope": "observed frame state and rollback only",
        "model_theorem": "ReadReuse.allPrograms",
        "trace_theorem": "directional",
        "model_domain": "all finite branching programs with deterministic reads, arbitrary barriers, rollback and return or failure",
        "unresolved": ["Cairo to storage model refinement", "gas thresholds"],
        "removed": removed,
        "shapes": len(obligations),
        "checked": checked,
        "assumptions": [
            "pinned host and supplied gas budgets",
            "successful deterministic reads",
            "no observation of residual gas",
        ],
    }


def kernel_evidence(project, edits):
    from measure import HC, run
    from semantics import literals, resolved

    require(len(edits) == 1, "prove a single primitive kernel at a time")
    c = edits[0]
    d = c.get("domain", {})
    require(
        d.get("op") in ("packed", "fixed", "quotient")
        and d.get("resolved", {}).get("project"),
        "not a resolved pure kernel",
    )
    catalog = json.loads(run(HC, "campaign", "catalog", project.member))
    project.resolution_cache = {}
    funcs = [
        f
        for f in catalog["functions"]
        if f["file"] == c["file"] and f["function"] == c["function"]
    ]
    require(len(funcs) == 1, "ambiguous target function")
    after = resolved(project, catalog, funcs[0], d, literals(catalog))["project"]
    before = d["resolved"]["project"]
    require(
        not before.get("omitted_plugins"),
        "independent source certification requires built-in compiler plugins only",
    )
    require(after["function"] == before["function"], "changed resolved identity")
    if d["op"] in ("fixed", "quotient"):
        require(before.get("reference"), "missing original reference")
        after["reference"], _ = target_reference(project, c["function"], c)
    theorem = {
        "packed": packed_theorem,
        "fixed": fixed_theorem,
        "quotient": quotient_theorem,
    }[d["op"]](c)
    return theorem, {
        "scope": "all inputs of extracted pure kernel including arithmetic panic",
        "original_ir": before,
        "target_ir": after,
        "assumptions": [
            "Cairo primitive semantics and source extraction",
            "Scarb lowering and class construction",
            "sufficient gas including fallback withdrawals",
        ],
    }


def prove(project, edits, recipe, original, candidate, options):
    if recipe.get("experimental"):
        require(
            all(c["domain"]["op"] == "storage" for c in edits),
            "isolate storage changes",
        )
        groups = [
            [json.loads(p.read_bytes()) for p in files]
            for files in (options.scenario, options.check)
        ]
        state = json.loads(
            (options.directory.parents[1] / "campaign.json").read_bytes()
        )
        require(
            [state["training"], state["validation"]] == list(map(digest, groups)),
            "changed proof workloads",
        )
        text, record = state_evidence(original, candidate, recipe, groups)
    else:
        text, record = kernel_evidence(project, edits)
    result = dict(
        format="hc-lean-evidence/v1",
        original=digest(original),
        candidate=digest(candidate),
        recipe=digest(recipe),
        **record,
        **check(text),
    )
    if options.recheck:
        require(
            json.loads((options.recheck / "proof.json").read_bytes()) == result
            and (options.recheck / "Campaign.lean").read_bytes()
            == (HEADER + text).encode(),
            "stale proof",
        )
    else:
        options.prove.mkdir(parents=True)
        atomic(options.prove / "Campaign.lean", (HEADER + text).encode())
        atomic(options.prove / "proof.json", result)
    return result
