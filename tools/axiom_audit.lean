/-
Axiom audit for the trusted base (rule DEP-5, docs/spec/05-lean-spec.md §5.4).

Collects the axioms of every theorem *and every definition* declared in `HairyCairoSpec`,
`HairyCairoChecker` and the CLI module `Main`. It fails if any is outside the allowed set.
Definitions matter because the
checker's executable glue is definitions, not theorems: an `opaque` or `implemented_by` stand-in,
or a definition built on `sorryAx` or `Lean.ofReduceBool`, would otherwise go unnoticed (review
finding M1-9). Counting theorems cannot establish the premises of `check_sound`.
The import closure must include every file in the source inventory, including the modules
excluded from the line budget. Run from `checker/` after building both packages.

  cd checker && lake env lean ../tools/axiom_audit.lean

This file is a tool, not part of either package: it imports `Lean` to walk the
environment, which the packages themselves may not.
-/
import HairyCairoSpec
import HairyCairoChecker
import Main
import Lean

open Lean Elab Command

/-- The only axioms a trusted theorem may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Module prefixes whose theorems are audited. -/
def auditedRoots : List Name := [`HairyCairoSpec, `HairyCairoChecker, `Main]

/-- Cross-check all imported project modules, including all per-libfunc proofs.
The companion source audit also checks the inventory against the filesystem. -/
def reviewedModules : IO (Std.HashSet String) := do
  let file ← IO.FS.readFile "../tools/trusted-sources.txt"
  let mut names : Std.HashSet String := {}
  for line in file.splitOn "\n" do
    if line.isEmpty || line.startsWith "#" then continue
    let folder :: modules := line.splitOn " " | throw (IO.userError "empty module row")
    let parts := (folder.splitOn "/").drop 1
    for stem in modules do
      let key := String.intercalate "." (parts ++ [stem])
      if names.contains key then throw (IO.userError s!"repeated module {key}")
      names := names.insert key
  return names

/-- A printer `deriving Repr` generated (`instReprFoo.repr`, …). -/
def derivedRepr (n : Name) : Bool :=
  n.components.any fun c => c.toString.startsWith "instRepr"

run_cmd do
  let env ← getEnv
  let audited := fun (n : Name) => auditedRoots.any (·.isPrefixOf n)
  let expected ← liftIO reviewedModules
  let mut unseen := expected
  for mod in env.header.moduleNames do
    unless audited mod do continue
    let key := toString mod
    unless expected.contains key do throwError "unreviewed library module {key}"
    unseen := unseen.erase key
  unless unseen.isEmpty do throwError "missing from axiom audit: {unseen.toList}"
  let mut count : Nat := 0
  let mut defs : Nat := 0
  let mut bad : Array String := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some moduleName := env.header.moduleNames[idx.toNat]? | continue
    unless audited moduleName do continue
    match info with
    | .thmInfo _ => count := count + 1
    | .defnInfo _ => defs := defs + 1
    | .opaqueInfo _ =>
      -- `deriving Repr` on a nested inductive emits a `partial` (opaque) printer; it only
      -- renders values for humans. Any other opaque constant is a finding.
      unless derivedRepr name do bad := bad.push s!"{name} is opaque"
    | _ => continue
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowedAxioms.contains ax do
        bad := bad.push s!"{name} depends on {ax}"
  if count == 0 then
    throwError "axiom audit found no theorems; is the environment loaded?"
  unless bad.isEmpty do
    throwError "axiom audit failed:\n{String.intercalate "\n" bad.toList}"
  logInfo m!"axiom audit: {count} theorem(s) and {defs} definition(s), axioms within {allowedAxioms}"
  logInfo m!"source inventory: {expected.size} modules loaded, including implementation proofs and CLI"
