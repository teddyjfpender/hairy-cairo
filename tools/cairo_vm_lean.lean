import CairoVM.Execution.Deduction
import CairoVM.Runner.Execute
import Lean

/-!
Optional conformance process for the separately pinned cairo-vm-lean toolchain.
Only code words, a starting instruction offset and a step limit enter this process.
Neither compiler supplies memory, a trace, a result or an instruction interpretation.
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

end VMComparison

-- Reject additional assumptions in the execution path or its external proofs.
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``VMComparison.execute, ``VMComparison.execute_sound, ``VMComparison.process,
      ``Deduction.step_sound, ``Runner.validateEnd_iff] do
    for assumption in ← Lean.collectAxioms name do
      unless allowed.contains assumption do
        throwError "{name} depends on {assumption}"

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let answer := match VMComparison.process line with
      | .ok data => data
      | .error e => Json.mkObj [("error", Json.str e)]
    output.putStrLn answer.compress
    output.flush
