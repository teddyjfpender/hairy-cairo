/-
Axiom audit for the trusted base (rule DEP-5, docs/spec/05-lean-spec.md §5.4).

Collects the axioms of every theorem *and every definition* declared in `HairyCairoSpec` and
`HairyCairoChecker` and fails if any is outside the allowed set. Definitions matter because the
checker's executable glue is definitions, not theorems: an `opaque` or `implemented_by` stand-in,
or a definition built on `sorryAx` or `Lean.ofReduceBool`, would otherwise go unnoticed (review
finding M1-9). The count of theorems says nothing about the glue being proved; that is
REQ-SND-1 (`check_sound`), which is open. Run from `checker/` (whose environment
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

/-- A printer `deriving Repr` generated (`instReprFoo.repr`, …). -/
def derivedRepr (n : Name) : Bool :=
  n.components.any fun c => c.toString.startsWith "instRepr"

run_cmd do
  let env ← getEnv
  let audited := fun (n : Name) => auditedRoots.any (·.isPrefixOf n)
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
