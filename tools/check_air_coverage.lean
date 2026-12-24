import HairyCairoSpec.Air.Code
import Lean.Data.Json

/-!
Runs `Air.Layout.check` on compiled programs for `check_air_coverage.py`.

    lean --run check_air_coverage.lean PROGRAMS.json

The input lists words and entry points. The proposed layout holds the instructions that static jumps
and calls reach from the entry points. It is not trusted: only the result of the check counts.
-/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.EndToEnd HairyCairoSpec.Air

private def successors (ws : List Int) (o : Nat) (i : Instruction) : List Nat :=
  let target := ((immediate ws i o).map fun v => ((o : Int) + v).toNat).toList
  if i.opcode = .ret then [] else
    match i.pcUpdate with
    | .regular => [o + i.size]
    | .jump => []
    | .jumpRel => if i.opcode = .call then (o + i.size) :: target else target
    | .jnz => (o + i.size) :: target

private partial def reach (ws : List Int) (table : Array (Option Instruction)) :
    List Nat → Array Bool → Array Bool
  | [], seen => seen
  | o :: rest, seen =>
    if seen[o]?.getD true then reach ws table rest seen else
      match table[o]?.join with
      | none => reach ws table rest (seen.set! o true)
      | some i => reach ws table (successors ws o i ++ rest) (seen.set! o true)

private def propose (ws : List Int) (entries : List Nat) : Layout :=
  let table := ((List.range ws.length).map (instrAt ws)).toArray
  let seen := reach ws table entries (Array.replicate ws.length false)
  let starts := (List.range ws.length).filter fun o => seen[o]!
  let used := starts.filterMap fun o => (table[o]!).map fun i => (o, i)
  let low := used.foldl (init := 0) fun n (_, i) =>
    let registers := [i.off0.val, i.off1.val] ++
      (if i.op1Addr = .ap ∨ i.op1Addr = .fp then [i.off2.val] else [])
    registers.foldl (init := n) fun n off => max n (-off).toNat
  let deep := used.filterMap fun (o, i) => if i.op1Addr = .op0 ∧ i.off2.val < 0 then some o else none
  ⟨starts, low, deep⟩

private def verdict (ws : List Int) (entries : List Nat) : Lean.Json :=
  let c := propose ws entries
  Lean.Json.mkObj [("accepted", c.check ws && entries.all c.starts.contains),
    ("low", c.low), ("deep", c.deep.length), ("starts", c.starts.length),
    ("plain", c.plain ws), ("rise", c.rise ws),
    ("refused", Lean.toJson (c.starts.filter fun o => !c.ok ws o))]

private def program (j : Lean.Json) : Except String Lean.Json := do
  let ws ← (← (← j.getObjVal? "words").getArr?).toList.mapM fun w => do
    match (← w.getStr?).toInt? with
    | some n => return n
    | none => throw "expected an integer"
  let entries ← (← (← j.getObjVal? "entries").getArr?).toList.mapM (·.getNat?)
  -- The return instruction that a caller of the runtime helper expects behind the code.
  let tail := ws ++ (Refine.retInstr.words)
  return Lean.Json.mkObj [("code", verdict ws entries), ("tail", verdict tail entries)]

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: check_air_coverage PROGRAMS.json"; return 2
  let input ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let programs ← IO.ofExcept input.getArr?
  let results ← programs.mapM fun j => IO.ofExcept (program j)
  IO.println (Lean.Json.arr results).compress
  return 0
