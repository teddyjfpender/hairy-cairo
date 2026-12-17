import HairyCairoSpec.Casm.Step
import HairyCairoSpec.Sierra.Libfunc

/-! # Refinement: Sierra libfunc ⊑ CASM code

A CASM fragment implements a libfunc when every complete run of the fragment from its entry,
with inputs laid out as the calling convention prescribes, exits through branch `b` with outputs
`outs` such that the libfunc relation allows `(b, ins, outs)`.

Soundness against a malicious prover is part of the statement: the hypothesis quantifies over
*every* memory consistent with the code, so values the prover supplies through hints are covered.
A hint whose value is not pinned down by later constraints makes this unprovable, which is how an
unconstrained hint is caught.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Where the inputs live and where each branch leaves its outputs. -/
structure CallingConvention where
  /-- Addresses of the inputs, relative to the entry registers. -/
  inputs : Registers → List Nat
  /-- Exit pc of each branch, relative to the entry pc. -/
  exitPc : Nat → Nat
  /-- Addresses of the outputs on exit. -/
  outputs : Registers → List Nat

/-- Reads a list of addresses. -/
def readAll (mem : Memory) (as : List Nat) : Option (List Felt) := as.mapM mem

/-- `code` at `entry` implements `sem` under `cc`. -/
def Implements (sem : LibfuncSem) (cc : CallingConvention) (code : List Nat) : Prop :=
  ∀ (mem : Memory) (s t : Registers) (n : Nat) (b : Fin sem.branches) (ins outs : List Felt),
    (∀ k (h : k < code.length), mem (s.pc + k) = some (Felt.ofNat' code[k])) →
    Run mem n s t →
    t.pc = s.pc + cc.exitPc b.val →
    readAll mem (cc.inputs s) = some ins →
    readAll mem (cc.outputs t) = some outs →
    sem.rel b ins outs

end HairyCairoSpec.Refine
