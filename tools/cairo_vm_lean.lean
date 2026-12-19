import CairoVM.Execution.Deduction
import CairoVM.Runner.Execute
import Lean

/-!
Optional conformance process for the separately pinned cairo-vm-lean toolchain.
Direct requests supply code words, a start offset and a step limit. The separate
rc-add path takes the original callee words, width, two inputs and one untrusted
Boolean. Neither path accepts a caller-supplied trace, memory image or result.
-/

open CairoVM CairoVM.Runner CairoVM.Execution Lean

namespace VMComparison

abbrev State := MachineState Store

/-- Each recorded triple comes from the actual state before its instruction. -/
inductive Recorded (q : Plan) : State → List Registers → State → Prop where
  | stop {s} (atEnd : s.regs.pc = q.endPC) : Recorded q s [] s
  | step {s t u rs} (live : s.regs.pc ≠ q.endPC)
      (cpu : Deduction.Transition .base s t) (tail : Recorded q t rs u) :
      Recorded q s (s.regs :: rs) u

structure Walk (q : Plan) (fuel : Nat) (s : State) where
  states : List Registers
  last : State
  within : states.length ≤ fuel
  recorded : Recorded q s states last

def walk (q : Plan) : (fuel : Nat) → (s : State) → Except String (Walk q fuel s)
  | 0, s =>
    if h : s.regs.pc = q.endPC then .ok ⟨[], s, Nat.zero_le _, .stop h⟩
    else .error "fuel"
  | fuel + 1, s =>
    if h : s.regs.pc = q.endPC then .ok ⟨[], s, Nat.zero_le _, .stop h⟩
    else
      match hs : Deduction.step .base s with
      | .error e => .error s!"cpu at {repr s.regs.pc}: {repr e}"
      | .ok t => do
        let rest ← walk q fuel t
        return ⟨s.regs :: rest.states, rest.last, Nat.succ_le_succ rest.within,
          .step h (Deduction.step_sound hs) rest.recorded⟩

structure Checked (q : Plan) (fuel : Nat) where
  initial : State
  loaded : q.startState = .ok initial
  path : Walk q fuel initial
  endChecked : EndValid q path.last ∅ {} path.last.regs.ap

def execute (q : Plan) (fuel : Nat) : Except String (Checked q fuel) :=
  match hs : q.startState with
  | .error e => .error s!"load: {repr e}"
  | .ok s => do
    let w ← walk q fuel s
    if h : validateEnd q w.last ∅ {} = some w.last.regs.ap then
      return ⟨s, hs, w, (validateEnd_iff ..).mp h⟩
    throw "end checkpoint"

theorem Recorded.reaches {q : Plan} {s t : State} {rs : List Registers}
    (h : Recorded q s rs t) : Reaches Deduction.Transition .base q.endPC rs.length s t := by
  induction h with
  | stop h => exact .done h
  | step live cpu _ ih => exact .next live cpu ih

/-- The external VM's initialization, CPU and secure runner predicates, for
exactly the number of recorded steps. Serialization is tested separately. -/
theorem execute_sound {q : Plan} {fuel : Nat} {x : Checked q fuel} (_ok : execute q fuel = .ok x) :
    q.startState = .ok x.initial ∧ x.path.states.length ≤ fuel ∧
    Reaches Deduction.Transition .base q.endPC x.path.states.length x.initial x.path.last ∧
    EndValid q x.path.last ∅ {} x.path.last.regs.ap :=
  ⟨x.loaded, x.path.within, x.path.recorded.reaches, x.endChecked⟩

private def relocate (q : Plan) {fuel : Nat} (x : Checked q fuel) : Except String Json := do
  let final := x.path.last
  let size := q.program.words.size
  let n := size + final.regs.ap + 1
  unless n ≤ 65536 && final.regs.fp == 0 do throw "final frame"
  let .ok layout := Relocation.Layout.fromSizes [size, final.regs.ap, 0, 0]
    | throw "layout"
  let mut cells := Array.replicate n ""
  cells := cells.set! 0 "0"
  for (addr, value) in final.memory.bindings do
    let some key := layout.cell addr | throw "unexpected address"
    let some v := layout.value value | throw "unrelocatable value"
    unless cells[key.val]? == some "" do throw "duplicate or out-of-bounds address"
    cells := cells.set! key.val (toString v.val)
  if cells.contains "" then throw "hole"
  let mut trace := #[]
  for r in x.path.states do
    let some pc := layout.pointer r.pc | throw "pc"
    let some ap := layout.pointer r.apAddr | throw "ap"
    let some fp := layout.pointer r.fpAddr | throw "fp"
    trace := trace.push #[pc.val, ap.val, fp.val]
  return Json.mkObj [("registers", toJson trace), ("memory", toJson cells)]

private def decimal (s : String) : Option Nat := do
  let n ← s.toNat?
  guard (toString n == s)
  return n

def process (line : String) : Except String Json := do
  let some (entry :: fuel :: raw) := (line.trim.splitOn " ").mapM decimal | throw "request"
  unless entry < raw.length && raw.length ≤ 65533 && fuel ≤ 4097 do throw "limits"
  let some words := raw.mapM Felt.ofCanonical? | throw "noncanonical word"
  let some q := prepare {layout := .plain} {words := words.toArray, declared := [], main := some entry}
    | throw "prepare"
  relocate q (← execute q fuel)

namespace RC

open CairoVM.Builtin

/-- Append a six-instruction caller, preserving the callee's original PC offsets.
Push [fp-3] (the runner's range-check base), x and y, call rel 0-(length+5),
then push the callee's returned [ap-3] stop pointer for final_stack and return. -/
def program (code : List Felt) (x y : Nat) : Program :=
  let wrapper := [5191102247248822272, 5189976364521848832, x, 5189976364521848832, y,
    1226245742482522112, feltModulus - (code.length + 5), 5193354047062507520, 2345108766317314046]
  { words := (code ++ wrapper.map Felt.ofNat).toArray, declared := [.rangeCheck], main := some code.length }

def hintSlot : Address := ⟨1, 8⟩

def rc : Binding := RangeCheck.binding .standard ⟨2, 1, 1, none⟩

/-- The only prefill extends an empty stack slot and leaves the first instruction
untouched. The first CPU transition therefore also holds before the prefill. -/
theorem unseed {q : Plan} {s t : State} {rs : List Registers} {m : Store} {v : Value}
    (live : s.regs.pc ≠ q.endPC) (other : hintSlot ≠ s.regs.pc)
    (write : s.memory.write hintSlot v = .ok m)
    (path : Recorded q {s with memory := m} rs t) : Recorded q s rs t := by
  cases path with
  | stop ended => exact (live ended).elim
  | step alive cpu tail =>
    obtain ⟨ext, fetch, base⟩ := cpu
    refine .step alive ⟨?_, ?_, base⟩ tail
    · intro a w h
      exact ext (Store.write_extends write h)
    · change m.read s.regs.pc = _ at fetch
      rw [Store.read_write write, if_neg other] at fetch
      exact fetch

structure Run (q : Plan) (flag : Bool) where
  initial : State
  loaded : q.startState = .ok initial
  fresh : initial.regs.pc ≠ q.endPC ∧ hintSlot ≠ initial.regs.pc ∧ initial.memory.read hintSlot = none
  memory : Store
  hint : initial.memory.write hintSlot (.felt (Felt.ofNat flag.toNat)) = .ok memory
  path : Walk q 15 {initial with memory := memory}
  single : q.instances = [⟨.rangeCheck, 2, true⟩] ∧ extent path.last.memory 2 = 1
  returned : q.returnBase path.last ∅ = some 14
  checked : Felt
  cell : path.last.memory.read ⟨2, 0⟩ = some (.felt checked)
  endResult : validateEnd q path.last ∅ {} =
    (if rc.validate path.last.memory then some 14 else none)
  large : rc.validate path.last.memory = false → 2^128 ≤ checked.val

private def checked (p : Prop) [Decidable p] (message : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error message

def run (q : Plan) (flag : Bool) : Except String (Run q flag) := do
  match loaded : q.startState with
  | .error _ => throw "load"
  | .ok s =>
    let ⟨fresh⟩ ← checked (s.regs.pc ≠ q.endPC ∧ hintSlot ≠ s.regs.pc ∧
      s.memory.read hintSlot = none) "hint slot"
    match write : s.memory.write hintSlot (.felt (Felt.ofNat flag.toNat)) with
    | .error _ => throw "hint"
    | .ok m =>
      let w ← walk q 15 {s with memory := m}
      let t := w.last
      unless t.regs.fp == 0 && t.regs.ap == 15 do throw "final frame"
      let ⟨single⟩ ← checked (q.instances = [⟨.rangeCheck, 2, true⟩] ∧
        extent t.memory 2 = 1) "range-check allocation"
      let ⟨ret⟩ ← checked (q.returnBase t ∅ = some 14) "stop pointer"
      match cell : t.memory.read ⟨2, 0⟩ with
      | some (.felt z) =>
        let accepted := rc.validate t.memory
        let ⟨endResult⟩ ← checked (validateEnd q t ∅ {} =
          (if accepted then some 14 else none)) "end checkpoint"
        let ⟨large⟩ ← checked (accepted = false → 2^128 ≤ z.val) "unexplained range-check refusal"
        return ⟨s, loaded, fresh, m, write, w, single, ret, z, cell, endResult, large⟩
      | _ => throw "range-check value"

private theorem preserved {q : Plan} {s t : State} {rs : List Registers}
    (h : Recorded q s rs t) : t.memory.read.Extends s.memory.read := by
  induction h with
  | stop _ => exact fun _ _ h => h
  | step _ cpu _ ih => exact fun _ _ h => ih (cpu.1 h)

/-- Both outcomes require a completed CPU run from the runner's pristine
initialization, a valid return stack and the real singleton builtin binding. -/
theorem run_sound {q : Plan} {flag : Bool} {r : Run q flag} (_ok : run q flag = .ok r) :
    q.startState = .ok r.initial ∧
    r.initial.memory.read hintSlot = none ∧
    r.initial.memory.write hintSlot (.felt (Felt.ofNat flag.toNat)) = .ok r.memory ∧
    r.path.last.memory.read hintSlot = some (.felt (Felt.ofNat flag.toNat)) ∧
    r.path.states.length ≤ 15 ∧
    Reaches Deduction.Transition .base q.endPC r.path.states.length r.initial r.path.last ∧
    q.returnBase r.path.last ∅ = some 14 ∧ q.bindings r.path.last.memory ∅ = [rc] ∧
    r.path.last.memory.read ⟨2, 0⟩ = some (.felt r.checked) ∧
    (rc.validate r.path.last.memory = true ↔ r.checked.val < 2^128) ∧
    (∀ base, EndValid q r.path.last ∅ {} base ↔ rc.validate r.path.last.memory = true ∧ base = 14) := by
  have path := unseed r.fresh.1 r.fresh.2.1 r.hint r.path.recorded
  refine ⟨r.loaded, r.fresh.2.2, r.hint, ?_, r.path.within, path.reaches, r.returned, ?_, r.cell, ?_, ?_⟩
  · apply preserved r.path.recorded
    simp [Store.read_write r.hint]
  · rw [Plan.bindings, r.single.1]
    simp only [List.map_cons, List.map_nil, Instance.binding, r.single.2]
    rfl
  · constructor
    · intro ok
      have h := ((RangeCheck.validate_iff .standard ⟨2, 1, 1, none⟩ _).mp ok).2.2.2 0 (by decide)
      change RangeCheck.Accepts .standard (r.path.last.memory.read ⟨2, 0⟩) at h
      simpa [RangeCheck.Accepts, r.cell, RangeCheck.Kind.bits] using h
    · intro small
      exact Bool.eq_true_of_not_eq_false (fun bad => Nat.not_le.mpr small (r.large bad))
  · intro base
    rw [← validateEnd_iff, r.endResult]
    cases rc.validate r.path.last.memory <;> simp [eq_comm]

/-- One Boolean at the callee's entry AP. Narrow adds read [ap] at PC zero.
For u128 the first assertion advances AP by one before [ap-1] at PC one.
The caller supplies no result, memory image or trace. -/
def process (raw : List String) : Except String Json := do
  let some (bits :: x :: y :: flag :: words) := raw.mapM decimal | throw "request"
  unless [8,16,32,64,128].contains bits && x < 2^bits && y < 2^bits && flag < 2 do throw "arguments"
  unless words[4]? == some (2^bits) && (if bits = 128 then
      words.length == 23 && words[1]? == some 722405534170316799
    else words.length == 24 && words[0]? == some 722405534170316800) do throw "hint layout"
  let some code := words.mapM Felt.ofCanonical? | throw "noncanonical word"
  let some q := prepare {layout := .small} (program code x y) | throw "prepare"
  let r ← run q (flag == 1)
  let m := r.path.last.memory
  let some (.felt v) := m.read ⟨1,12⟩ | throw "result"
  let some (.felt carry) := m.read ⟨1,13⟩ | throw "carry"
  unless carry.val < 2 && m.read ⟨1,11⟩ == some (.relocatable ⟨2,1⟩) do throw "return shape"
  let len := code.length
  let rows := r.path.states.map (·.pc.offset)
  let pcs := (rows.drop 4).take (rows.length - 6)
  unless r.path.states.all (·.pc.segment == 0) && pcs.head? == some 0 && pcs.all (· < len) &&
      pcs.getLast?.bind (words[·]?) == some 2345108766317314046 &&
      rows == [len, len + 1, len + 3, len + 5] ++ pcs ++ [len + 7, len + 8] do throw "call path"
  return Json.mkObj [("status",Json.str (if rc.validate m then "ok" else "rejected-range-check")),
    ("checked",toJson (toString r.checked.val)), ("rc",toJson (extent m 2)),
    ("value",toJson (toString v.val)), ("carry",toJson (toString carry.val)),
    ("pcs",toJson pcs), ("steps",toJson rows.length)]

end RC

def dispatch (line : String) : Except String Json :=
  match line.trim.splitOn " " with
  | "rc-add" :: raw => RC.process raw
  | _ => process line

end VMComparison

-- Reject additional assumptions in the execution path or its external proofs.
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``VMComparison.execute, ``VMComparison.execute_sound, ``VMComparison.process,
      ``VMComparison.dispatch, ``VMComparison.RC.run_sound, ``Deduction.step_sound, ``Runner.validateEnd_iff] do
    for assumption in ← Lean.collectAxioms name do
      unless allowed.contains assumption do
        throwError "{name} depends on {assumption}"

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let answer := match VMComparison.dispatch line with
      | .ok data => data
      | .error e => Json.mkObj [("error", Json.str e)]
    output.putStrLn answer.compress
    output.flush
