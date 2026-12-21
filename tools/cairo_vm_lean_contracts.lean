import CairoVM.Execution.Dispatch
import CairoVM.Runner.Execute
import Lean

/-!
Contract-qualification engine (issue #44) for the separately pinned
cairo-vm-lean toolchain. Two request kinds, one JSON object per line.

Execution: `{"run": {"words": [...], "declared": [...], "fuel": n}}` runs a
hint-free CairoZero-style image (o2-run's `independent_image`) with
`Dispatch.runProgram` in layout all_cairo: builtin deduction from the
runner's own bindings, then `validateEnd` with the secure-runner checks
(`runProgram_sound`: `Reaches` plus `EndValid`). It reports main's return
cells (felts; null for a pointer), read below the returned builtin pointers.

Differential: each other line is

  {"cells": [[segment, offset, value], ...], "builtins": [[name, segment], ...]}

where a value is a canonical decimal felt string or a `[segment, offset]`
relocatable. The process builds the store by `Store.write` and evaluates
the model's own builtin validity, `Binding.validate` of
`Instance.bindingWithExtent` (the binding `Plan.bindings` gives an execution
runner, with the measured extent), for every named builtin segment. It reports
one Boolean per builtin. `Secure`, and so `validateEnd`, requires exactly this
validity of every binding. The other clauses of `validateEnd` (registers,
image, return stack) need a `Plan`, so only the execution request covers them.
The caller compares the answers with `hc-check qualify`. Its restatement
(spec/HairyCairoSpec/Trust/Model.lean) is weaker: it leaves the hash and
EC-op functions uninterpreted, so it accepts a wrong output this model
rejects. Every other rejection must agree. The request supplies no verdict.
-/

open CairoVM CairoVM.Runner CairoVM.Builtin CairoVM.Builtin.Registry Lean

namespace ContractDiff

private def nat? (j : Json) : Option Nat :=
  match j with
  | .num n => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
  | _ => none

private def value? (j : Json) : Option Value :=
  match j with
  | .str s => do
    let n ← s.toNat?
    guard (toString n == s)
    return .felt (← Felt.ofCanonical? n)
  | .arr #[seg, off] => do
    return .relocatable ⟨Int.ofNat (← nat? seg), ← nat? off⟩
  | _ => none

def store (cells : Array Json) : Except String Store := do
  let mut s := Store.empty
  for c in cells do
    let .arr #[seg, off, v] := c | throw "cell"
    let some seg := nat? seg | throw "segment"
    let some off := nat? off | throw "offset"
    let some v := value? v | throw "value"
    match s.write ⟨Int.ofNat seg, off⟩ v with
    | .ok t => s := t
    | .error e => throw s!"write: {repr e}"
  return s

/-- The binding an execution runner uses for builtin `n` at `seg`. -/
def binding (s : Store) (n : Registry.Name) (seg : Nat) : Binding :=
  Instance.bindingWithExtent ⟨n, seg, true⟩ (extent s seg) ∅

def run (r : Json) : Except String Json := do
  let raw ← r.getObjValAs? (Array String) "words"
  let declared ← r.getObjValAs? (Array String) "declared"
  let fuel ← r.getObjValAs? Nat "fuel"
  let returns ← r.getObjValAs? Nat "returns"
  unless raw.size ≤ 65533 && fuel ≤ 2000000 && returns ≤ 64 do throw "limits"
  let some words := raw.mapM (fun w => w.toNat? >>= Felt.ofCanonical?) | throw "noncanonical word"
  let some names := declared.mapM Registry.Name.parse | throw "unknown builtin"
  let modular := names.contains .addMod || names.contains .mulMod
  let some q := prepare {layout := .allCairo, modBuiltin := modular}
      {words := words, declared := names.toList, main := some 0} | throw "prepare"
  match Execution.Dispatch.runProgram q .base fuel ∅ {} with
  | .error e => return Json.mkObj [("end", Json.str s!"{repr e}")]
  | .ok done =>
    let base := done.returnBase
    unless returns ≤ base do throw "return frame"
    let cells := (List.range returns).map fun j =>
      match done.state.memory.read ⟨1, base - returns + j⟩ with
      | some (.felt v) => Json.str (toString v.val)
      | _ => Json.null
    return Json.mkObj [("end", Json.str "ok"), ("return_cells", Json.arr cells.toArray)]

def process (line : String) : Except String Json := do
  let j ← Json.parse line
  if let .ok r := j.getObjVal? "run" then return ← run r
  let cells ← j.getObjValAs? (Array Json) "cells"
  let named ← j.getObjValAs? (Array Json) "builtins"
  unless cells.size ≤ 200000 && named.size ≤ 16 do throw "limits"
  let s ← store cells
  let mut out : List (String × Json) := []
  for b in named do
    let .arr #[.str name, seg] := b | throw "builtin"
    let some n := Registry.Name.parse name | throw s!"unknown builtin {name}"
    let some seg := nat? seg | throw "builtin segment"
    let bd := binding s n seg
    out := out ++ [(name, Json.mkObj [("valid", Json.bool (bd.validate s)),
      ("extent", toJson (extent s seg)), ("rows", toJson bd.count)])]
  return Json.mkObj out

end ContractDiff

-- Reject additional assumptions in the evaluated path.
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``ContractDiff.process, ``Builtin.Binding.validate_iff,
      ``Execution.Dispatch.runProgram_sound] do
    for assumption in ← Lean.collectAxioms name do
      unless allowed.contains assumption do
        throwError "{name} depends on {assumption}"

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let answer := match ContractDiff.process line with
      | .ok data => data
      | .error e => Json.mkObj [("error", Json.str e)]
    output.putStrLn answer.compress
    output.flush
