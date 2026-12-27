import HairyCairoChecker.Improve.PathsSound
import HairyCairoChecker.Sha256

/-! # Cut one entry point out of an accepted pair

`Join.excerpt` collects the statements that an entry point can reach and the meaning of their libfuncs, and
`Excerpt.source` writes them as a Lean literal. No proof uses this file. A literal counts only after `Join.reads` compared
it with the pair (`Paths.reads_sound`).

`readPair` runs `accept` on the files that `hc certify NEW --original OLD -o` wrote, for tools that then use a theorem
about the pair.
-/

namespace HairyCairoChecker.Improve

open HairyCairoSpec.Improve
open HairyCairoSpec.Simulation (Row)
open HairyCairoChecker.Improve.Paths

private def callee : Row → Option Nat
  | .call entry .. => some entry
  | _ => none

private def used : Row → Option Nat
  | .op lib .. => some lib
  | _ => none

/-- The rows from `start` to the next function. `cuts` has the first rows of all functions and the end. -/
private def block (rows : Array Row) (cuts : List Nat) (start : Nat) : List Row :=
  (rows.extract start ((cuts.find? (· > start)).getD start)).toList

/-- Cut a long function into parts, because Lean reads no literal of many hundred items. -/
private def parts (start : Nat) (rows : List Row) : List (Nat × List Row) :=
  (List.range ((rows.length + 199) / 200)).map fun k => (start + 200 * k, (rows.drop (200 * k)).take 200)

/-- The functions that can be within from these. Each of the `fuel` steps looks at one call. -/
private def within (next : Nat → List Nat) : Nat → List Nat → List Nat → List Nat
  | 0, seen, _ | _, seen, [] => seen
  | fuel + 1, seen, s :: todo =>
    if seen.contains s then within next fuel seen todo else within next fuel (s :: seen) (next s ++ todo)

private def libOf (j : Join) (id : Nat) : Except String Lib := do
  let some decl := j.pair.decl id | throw s!"libfunc {id} has no meaning in the comparison"
  let some takes := j.takes id | throw s!"libfunc {id} has no operands"
  let some gives := (j.signature[id]?).bind fun s => (List.range s.results.length).mapM (j.gives id)
    | throw s!"libfunc {id} has no results"
  let l : Lib := { id, decl, impl := j.impl id 0, takes, gives }
  return if l.plain then { id, decl } else l

/-- What the entry point that starts at this statement of the original can reach. -/
def Join.excerpt (j : Join) (start : Nat) : Except String Excerpt := do
  let old := j.pair.old.listing
  let some (f, entry) := old.funcs.toList.zipIdx.find? (·.1.1 == start) | throw "no entry point of the comparison"
  let cuts := (old.rows.size :: old.funcs.toList.map (·.1) ++ old.rows.toList.filterMap callee).eraseDups.mergeSort
  let starts := (within (fun s => (block old.rows cuts s).filterMap callee) (old.rows.size + 1) [] [start]).mergeSort
  let code := starts.flatMap fun s => parts s (block old.rows cuts s)
  let libs ← (code.flatMap fun p => p.2.filterMap used).eraseDups.mergeSort.mapM (libOf j)
  return { entry, start := f, code, libs }

/-! ## As Lean source -/

private def showRow : Row → String
  | .op lib site args brs => s!".op {lib} {site} {args} {brs}"
  | .call entry ps args xs => s!".call {entry} {ps} {args} {xs}"
  | .ret args => s!".ret {args}"
  | .skip to => s!".skip {to}"

/-- Items with commas, a few in each line. -/
private def wrap (items : List String) : String := Id.run do
  let mut out := ""
  let mut line := "   "
  for (s, i) in items.zipIdx do
    let s := if i + 1 = items.length then s else s ++ ","
    if line.length + s.length + 1 > 118 ∧ line.trimAscii.toString ≠ "" then
      out := out ++ line ++ "\n"
      line := "   "
    line := line ++ " " ++ s
  return out ++ line

private def flat {α : Type} [Repr α] (x : α) : String :=
  let line := " ".intercalate (((reprStr x).splitOn "\n").map (·.trimAscii.toString))
  ["HairyCairoSpec.Improve.Decl", "HairyCairoSpec.Improve.Op", "HairyCairoSpec.Improve.Val", "HairyCairoSpec.Improve.Shape",
    "HairyCairoChecker.Impl", "HairyCairoSpec.Refine.CellOp"].foldl (fun s name => s.replace (name ++ ".") ".") line

private def showLib (l : Lib) : String :=
  let more := if l.plain then "" else
    s!", impl := {flat l.impl},\n      takes := {flat l.takes},\n      gives := {flat l.gives}"
  s!"\{ id := {l.id}, decl := {flat l.decl}{more} }"

/-- The definition of `name` as this literal, after one definition for each part of the code. -/
def Paths.Excerpt.source (p : Excerpt) (name about : String) : String :=
  let part (s : Nat) := s!"{name}{s}"
  let rows := p.code.map fun (s, rows) =>
    s!"/-- The rows from {s}. -/\ndef {part s} : List Row := [\n{wrap (rows.map showRow)}]\n\n"
  let code := p.code.map fun (s, _) => s!"({s}, {part s})"
  s!"{String.join rows}/-- {about} -/
def {name} : Excerpt where
  entry := {p.entry}
  start := {p.start}
  code := [
{wrap code}]
  libs := [
{wrap (p.libs.map showLib)}]
"

/-! ## The files of a pair -/

/-- Two programs and a CASM that `accept` accepted. -/
structure Accepted where
  /-- The original. -/
  old : V1.Sierra
  /-- Its successor. -/
  new : V1.Sierra
  /-- The CASM of the successor. -/
  casm : V1.Casm
  /-- The certificate of the CASM. -/
  cert : V1.Cert
  /-- What was checked. -/
  pair : Optimized
  /-- And that it was. -/
  valid : pair.Valid old new casm cert

/-- Run `accept` on the evidence in this folder. A file that is missing or no JSON is an error of the call. -/
def readPair (dir : String) : IO (Except String Accepted) := do
  let bytes (name : String) := IO.FS.readBinFile (dir ++ "/" ++ name)
  let load (name : String) : IO Lean.Json := do
    IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir ++ "/" ++ name)))
  let (digest, digest') := (Sha256.hexDigest (← bytes "original.sierra.json"), Sha256.hexDigest (← bytes "sierra.json"))
  let (oj, nj) := (← load "original.sierra.json", ← load "sierra.json")
  let (kj, kj') := (← load "original.costs.json", ← load "costs.json")
  let (gj, cj, tj) := (← load "signatures.json", ← load "casm.json", ← load "cert.json")
  return do
    let (old, new) := (← V1.Sierra.parse oj, ← V1.Sierra.parse nj)
    let (casm, cert) := (← V1.Casm.parse cj, ← V1.Cert.parse tj)
    let ⟨pair, valid⟩ ← accept old new (← Gas.Costs.parse kj .cairo222) (← Gas.Costs.parse kj' .cairo222)
      digest digest' (← Signature.table gj) casm cert
    return { old, new, casm, cert, pair, valid }

end HairyCairoChecker.Improve
