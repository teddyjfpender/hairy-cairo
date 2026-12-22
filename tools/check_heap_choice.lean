import HairyCairoChecker.SierraCasm.HeapChoice
import HairyCairoChecker.SierraCasm.Closed

/-! Search compiled programs for functions that no exactness label can hold for.

`HeapChoice.refutes_sound` proves that a function has neither label when it
returns values of different shapes in two heaps. This search tries a few heaps
and arguments on every declared function. `HeapChoice.blocked_sound` proves the
same for a function that always creates a dictionary.

For each program the output has its name, whether the whole program is
disproved, and the entries of the functions found: first those with two returns,
then, after a bar, those that are blocked. The whole program is disproved if a
function of the first kind has arguments inside its declared domains
(`HeapChoice.refutes_program`), or if there is one of the second kind
(`HeapChoice.blocked_program`). Not finding a function proves nothing. -/

open HairyCairoSpec HairyCairoSpec.Casm
open HairyCairoChecker.V1

private def load (path : String) : IO Lean.Json := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))

private def gas (j : Lean.Json) : Except String Meta := do
  let rows ← j.getObjValAs? (Array Lean.Json) "gas"
  let gas ← rows.toList.mapM fun r => return (← r.getObjValAs? Nat "statement", ← r.getObjValAs? Nat "amount")
  let usages ← match j.getObjVal? "token_usages" with
    | .error _ => pure []
    | .ok rows => (← rows.getArr?).toList.mapM fun r =>
      return (← r.getObjValAs? Nat "statement", (← r.getObjValAs? (Array Nat) "usages").toList)
  return { gas, usages }

/-- Constant heaps (49 is the digit one), and one where a cell holds the square of its address. -/
private def heaps : List HairyCairoSpec.Sierra.RunContext :=
  ([0, 1, 2, 5, 49].map HeapChoice.constant) ++ [⟨fun a => some (Felt.ofNat' (a * a)), 0⟩]

/-- Small cells, different in each parameter, enough gas, and twelve cells in each array. -/
private def arguments (p : Sierra) (f : SFunc) : Except String (List (List Refine.Value)) := do
  let sizes ← (p.sizesOf (f.params.map (·.2))).mapError fun t => s!"no size for type {t}"
  let gas := f.params.map fun x => (p.types.lookup x.2).any (·.generic == "GasBuiltin")
  return [0, 1, 2, 3].flatMap fun k => [false, true].map fun span =>
    ((sizes.zip gas).zipIdx k).map fun ((n, g), k) =>
      if g then [Felt.ofNat' (2 ^ 40)] else if span && n == 2 then [0, 12] else List.replicate n (Felt.ofNat' k)

private def found (p : Sierra) (md : Meta) (f : SFunc) : Except String (Option Bool) := do
  let mut some? := none
  for args in ← arguments p f do
    let runs := heaps.filterMap fun H => (HeapChoice.returned p md f args H 5000).map fun ys => (H, HeapChoice.shape ys.1)
    let some (H, first) := runs.head? | continue
    let some (K, _) := runs.find? (·.2 != first) | continue
    if HeapChoice.refutes p md f args H K 5000 then
      if (Automatic.inputDomains p f).any fun ins => decide (Refine.TypedFlow.Typed ins args) then return some true
      some? := some false
  return some?

private partial def go : List String → IO Unit
  | name :: sierra :: md :: rest => do
    let p ← IO.ofExcept (Sierra.parse (← load sierra))
    let md ← IO.ofExcept (gas (← load md))
    let mut entries := []
    let barred := p.funcs.filter fun f => HeapChoice.blocked p md 400 f.entry
    let mut whole := !barred.isEmpty
    for f in p.funcs do
      if let some admissible ← IO.ofExcept (found p md f) then
        entries := entries ++ [toString f.entry]
        whole := whole || admissible
    IO.println (" ".intercalate (name :: toString whole :: entries ++ "|" :: barred.map (toString ·.entry)))
    go rest
  | [] => return
  | _ => throw (IO.userError "expected name, Sierra and metadata")

def main (args : List String) : IO Unit := go args
