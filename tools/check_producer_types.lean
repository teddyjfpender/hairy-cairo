import HairyCairoChecker.Math.CompositeRole

/-! Compare declared producer types with upstream's specialized signatures.

The first argument is a corpus folder, the second a folder with the output
of `hc-oracle signatures` for each program. Every declaration that the table
resolves must have exactly the operand and result types that the pinned
registry gives it, by type id, position and branch. A declaration whose name
is in the table but whose types do not resolve is an error too, so a wrong
constructor or a wrong user type cannot hide as missing coverage, and every
row must occur in the corpus. The composite role, which prefers its own
resolution, must agree wherever it has an answer without a statement.
Mutations of the program must change or remove the answer. -/

open HairyCairoSpec HairyCairoChecker HairyCairoChecker.Math HairyCairoChecker.V1
open HairyCairoChecker.Math.Composite (Types declaredTypes producerTypes role)

private def fail {α : Type} (s : String) : IO α :=
  throw (IO.userError s!"[OBL-LF-REFINE] producer types: {s}")

private def require (label : String) (ok : Bool) : IO Unit := do
  unless ok do fail label

private def ctx : V1.ImplCtx := {align := 0, outs := [], code := fun _ => []}

private def load (f : System.FilePath) : IO Lean.Json := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile f))

private def upstream (j : Lean.Json) : Except String (Nat × Types) := do
  let id ← j.getObjValAs? Nat "id"
  let types := fun (xs : List Lean.Json) => xs.mapM fun x => x.getObjValAs? Nat "type"
  let ins ← types (← j.getObjValAs? (List Lean.Json) "params")
  let outs ← (← j.getObjValAs? (List Lean.Json) "branches").mapM fun b => do
    types (← b.getObjValAs? (List Lean.Json) "results")
  return (id,⟨ins,outs⟩)

/-- Remove or rename one type the answer names. No such program keeps the answer. -/
private def mutate (label : String) (p : V1.Sierra) (d : V1.Decl) (k : Types) : IO Nat := do
  let mut n := 0
  for t in (k.inputs ++ k.outputs.flatten).eraseDups do
    let some decl := p.types.lookup t | fail s!"{label}: missing type {t}"
    let other := {p with types := p.types.map fun (i,x) => (i,if i == t then ⟨"Mystery",[]⟩ else x)}
    require s!"{label}: type {t} renamed" (declaredTypes other d != some k ||
      (Composite.permissions other t).isNone && (producerTypes other d ctx).isNone)
    let twice := {p with types := (2^63+1,decl) :: p.types}
    require s!"{label}: type {t} declared twice" (declaredTypes twice d != some k ||
      d.args.any fun a => typeArg a == some t)
    let some flags := p.declared.lookup t | fail s!"{label}: missing permissions {t}"
    let live := (producerTypes p d ctx).isSome
    let lie := {p with declared := p.declared.map fun (i,x) =>
      (i,if i == t then flags.map (!·) else x)}
    require s!"{label}: false permissions of {t}" (producerTypes lie d ctx).isNone
    n := n + (if live then 3 else 2)
  return n

def main (argv : List String) : IO Unit := do
  let [corpus,signatures] := argv | fail "expected a corpus and a signature folder"
  let mut programs := 0
  let mut compared := 0
  let mut roles := 0
  let mut refused := 0
  let mut seen : List String := []
  for e in (← System.FilePath.readDir corpus).qsort (·.fileName < ·.fileName) do
    let f := e.path / "program.sierra.json"
    unless ← f.pathExists do continue
    let p ← IO.ofExcept (V1.Sierra.parse (← load f))
    let doc ← load (System.FilePath.mk signatures / (e.fileName ++ ".json"))
    let table ← IO.ofExcept do (← doc.getObjValAs? (List Lean.Json) "signatures").mapM upstream
    require s!"{e.fileName}: signature inventory" (table.length == p.libfuncs.length)
    programs := programs + 1
    for (id,d) in p.libfuncs do
      let label := s!"{e.fileName}: {d.generic} ({id})"
      let some want := table.lookup id | fail s!"{label}: no upstream signature"
      if let some r := role p d ctx then
        require s!"{label}: role {r.inputs} {r.outputs}, upstream {repr want}"
          (r.inputs == want.inputs && r.outputs == want.outputs)
        roles := roles + 1
      unless (Composite.Producer.rows.map Prod.fst).contains d.generic do continue
      let some k := declaredTypes p d | fail s!"{label}: types do not resolve, upstream {repr want}"
      require s!"{label}: table {repr k}, upstream {repr want}" (k == want)
      compared := compared + 1
      unless seen.contains d.generic do
        seen := d.generic :: seen
        refused := refused + (← mutate label p d k)
  let missing := (Composite.Producer.rows.map Prod.fst).filter fun n => !seen.contains n
  require s!"rows outside the corpus: {missing}" missing.isEmpty
  require "duplicate rows" (decide (Composite.Producer.rows.map Prod.fst).Nodup)
  IO.println s!"producer types: {programs} programs, {Composite.Producer.rows.length} operations, {
    compared} declarations and {roles} roles equal to upstream, {refused} altered programs refused"
