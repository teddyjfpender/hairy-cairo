import HairyCairoSpec.Felt

/-! # Memory model

Cairo memory is write-once and non-deterministic: a run is valid if *some* memory assignment
satisfies every instruction's constraints. We model a memory as a partial function from addresses
to field elements; executions are relations over a fixed memory, so write-once is structural.
Segments and relocation are introduced in `Casm/Segments.lean` (TODO).
-/

namespace HairyCairoSpec.Casm

/-- A (partial) memory: address ↦ value. -/
abbrev Memory := Nat → Option Felt

/-- Register file. -/
structure Registers where
  /-- Program counter. -/
  pc : Nat
  /-- Allocation pointer. -/
  ap : Nat
  /-- Frame pointer. -/
  fp : Nat
  deriving DecidableEq, Repr

/-- `base + off` as an address, if non-negative. -/
def addr (base : Nat) (off : Int) : Option Nat :=
  let a : Int := base + off
  if a < 0 then none else some a.toNat

end HairyCairoSpec.Casm
