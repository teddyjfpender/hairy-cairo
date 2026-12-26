import HairyCairoChecker.SourceSierra.Fees.Route

/-!
# One operation on the payment route

Each arithmetic branch proves the new range-check pointer, the residual
of a failing operation, and the preconditions of the real Sierra relation.
-/

namespace HairyCairoChecker.V1.SourceSierra.Fees.Step

open HairyCairoSpec
open HairyCairoSpec.Sierra
open Transfer (Word cell value)

/-- Duplicate a pending input for a later operation. -/
theorem dup (v : Value) : Step duplicate [v] 0 [v,v] :=
  ⟨duplicate_det,⟨_,rfl⟩,⟨rfl,_,rfl,rfl⟩⟩

/-- Store one output. -/
theorem store (v : Value) : Step identity [v] 0 [v] :=
  ⟨identity_det,⟨_,rfl⟩,⟨rfl,_,rfl,rfl⟩⟩

/-- Discard an intermediate on a panic path. -/
theorem drop (v : Value) : Step dropValue [v] 0 [] :=
  ⟨dropValue_det,⟨_,rfl⟩,⟨rfl,⟨_,rfl⟩,rfl⟩⟩

/-- Jump or align two branches. -/
theorem align : Step nothing [] 0 [] := ⟨nothing_det,rfl,⟨rfl,rfl,rfl⟩⟩

/-- Form a tuple in the given order. -/
theorem tuple (vs : List Value) : Step structConstruct vs 0 [vs.flatten] :=
  ⟨structConstruct_det,trivial,⟨rfl,rfl⟩⟩

/-- Construct the success variant. -/
theorem paid (v : Value) : Step (enumInit 0 0) [v] 0 [0::v] :=
  ⟨enumInit_det _ _,⟨_,rfl⟩,⟨rfl,_,rfl,rfl⟩⟩

/-- The error variant has a padding cell before the two array pointers. -/
theorem failed (v : Value) : Step (enumInit 1 1) [v] 0 [1::0::v] :=
  ⟨enumInit_det _ _,⟨_,rfl⟩,⟨rfl,_,rfl,rfl⟩⟩

private theorem fits (x : Word) : (cell x).val < 2^128 := (value x).symm ▸ x.isLt

/-- A funded debit. -/
theorem sub {x y : Word} (rc : Felt) (ok : y.val ≤ x.val) :
    Step (uintOverflowingSub (2^128)) [[rc],[cell x],[cell y]] 0
      [[rc+1],[Felt.ofNat' (x.val-y.val)]] := by
  let u : Word := ⟨x.val-y.val,by omega⟩
  refine ⟨uintOverflowingSub_det _,⟨_,_,_,rfl,fits x,fits y⟩,
    ⟨_,_,_,cell u,rfl,rfl,.inl ⟨rfl,?_,?_⟩⟩⟩
  · rwa [value,value]
  · rw [value,value,value]

/-- A successful credit. -/
theorem add {x y : Word} (rc : Felt) (ok : x.val + y.val < 2^128) :
    Step (uintOverflowingAdd (2^128)) [[rc],[cell x],[cell y]] 0
      [[rc+1],[Felt.ofNat' (x.val+y.val)]] := by
  let u : Word := ⟨x.val+y.val,ok⟩
  refine ⟨uintOverflowingAdd_det _,⟨_,_,_,rfl,fits x,fits y⟩,
    ⟨_,_,_,cell u,rfl,rfl,.inl ⟨rfl,?_,?_⟩⟩⟩
  · rwa [value,value]
  · rw [value,value,value]

/-- Subtraction underflows, so the operation produces the wrapped residual. -/
theorem underflow {x y : Word} (rc : Felt) (low : x.val < y.val) :
    Step (uintOverflowingSub (2^128)) [[rc],[cell x],[cell y]] 1
      [[rc+1],[Felt.ofNat' (x.val+2^128-y.val)]] := by
  let u : Word := ⟨x.val+2^128-y.val,by omega⟩
  refine ⟨uintOverflowingSub_det _,⟨_,_,_,rfl,fits x,fits y⟩,
    ⟨_,_,_,cell u,rfl,rfl,.inr ⟨rfl,?_,?_⟩⟩⟩
  · rwa [value,value]
  · rw [value,value,value]

/-- Addition overflows, leaving the excess as the residual. -/
theorem overflow {x y : Word} (rc : Felt) (full : 2^128 ≤ x.val + y.val) :
    Step (uintOverflowingAdd (2^128)) [[rc],[cell x],[cell y]] 1
      [[rc+1],[Felt.ofNat' (x.val+y.val-2^128)]] := by
  let u : Word := ⟨x.val+y.val-2^128,by omega⟩
  refine ⟨uintOverflowingAdd_det _,⟨_,_,_,rfl,fits x,fits y⟩,
    ⟨_,_,_,cell u,rfl,rfl,.inr ⟨rfl,?_,?_⟩⟩⟩
  · rwa [value,value]
  · rw [value,value,value]

end HairyCairoChecker.V1.SourceSierra.Fees.Step
