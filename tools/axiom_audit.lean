/-
Axiom audit for the trusted base (rule DEP-5, docs/spec/05-lean-spec.md §5.4).

Collects the axioms of every theorem declared in `HairyCairoSpec` and `HairyCairoChecker`
and fails if any is outside the allowed set. Run from `checker/` (whose environment
contains both packages):

  cd checker && lake env lean ../tools/axiom_audit.lean

This file is a tool, not part of either package: it imports `Lean` to walk the
environment, which the packages themselves may not.
-/
import HairyCairoSpec
import HairyCairoChecker
import Lean

open Lean Elab Command

/-- The only axioms a trusted theorem may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Module prefixes whose theorems are audited. -/
def auditedRoots : List Name := [`HairyCairoSpec, `HairyCairoChecker]

run_cmd do
  let env ← getEnv
  let audited := fun (n : Name) => auditedRoots.any (·.isPrefixOf n)
  let mut count := 0
  let mut bad : Array String := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some moduleName := env.header.moduleNames[idx.toNat]? | continue
    unless audited moduleName do continue
    unless info matches .thmInfo _ do continue
    count := count + 1
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowedAxioms.contains ax do
        bad := bad.push s!"{name} depends on {ax}"
  if count == 0 then
    throwError "axiom audit found no theorems; is the environment loaded?"
  unless bad.isEmpty do
    throwError "axiom audit failed:\n{String.intercalate "\n" bad.toList}"
  logInfo m!"axiom audit: {count} theorem(s), axioms within {allowedAxioms}"
