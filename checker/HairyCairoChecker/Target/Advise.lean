import HairyCairoChecker.Registry
import HairyCairoSpec.Target.DutyFlow

/-! # What the reference prover writes at each libfunc

HONEST ONLY. `duty` gives the cells for a registry implementation, and `duty_serves` proves that
the code then runs. `silent` lists the implementations that only rename references. There the check
`Silent` on the built code replaces a lemma. An implementation in neither list is outside the class
of `Target/Realize`.
-/

namespace HairyCairoChecker.V1.Target

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Target

/-- What to write, from the argument values and `ap`. -/
abbrev Adviser := List Sierra.Value → Nat → Advice

/-- Implementations that normally have no code and never read the heap. -/
def silent : Impl → Bool
  | .feltBinOp _ | .const _ | .rename | .dup | .drop | .enumInit _ _ | .enumMatchOne _ | .passthrough
  | .revokeAp | .structConstruct | .structDeconstruct _ | .constCells _ | .wideMul _ | .intWideMul
  | .unspentGas _ | .redepositGas _ | .feltOpConst _ _ | .enumV2 false [_] _ => true
  | _ => false

/-- The advice for an implementation with code. -/
def duty : Impl → Option Adviser
  | .storeTemp => some storeAdvice
  | .jump | .branchAlign _ | .feltIsZero | .enumMatch _ _ _ | .enumMatchZero
  | .enumV2 false [_, _] _ => some fun _ _ => {}
  | .feltDiv => some divAdvice
  | .feltOpConst .div k => some fun vals ap => divAdvice (vals ++ [[Felt.ofInt k]]) ap
  | .boolBinary op => some (boolAdvice op)
  | .boolNot => some fun _ _ => { stack := [1] }
  | .eq => some eqAdvice
  | .trim t => some (trimAdvice t)
  | .arrayNew => some newAdvice
  | .arrayAppend => some appendAdvice
  | _ => none

variable {impl : Impl} {c : Compiled} {ins : List RefExpr} {T : Int} {adv : Adviser}

/-- No meaning in the class reads the heap. -/
theorem heapless (h : silent impl = true ∨ (duty impl).isSome = true) (H H' : RunContext) :
    impl.sem H = impl.sem H' := by
  cases impl <;> first
    | rfl
    | (simp [silent, duty] at h; done)
    | skip
  rename_i boxed sizes words
  match boxed, sizes, h with
  | _, [], _ => cases boxed <;> rfl
  | false, [_], _ => rfl
  | false, [_, _], _ => rfl
  | true, [_], h => simp [silent, duty] at h
  | true, [_, _], h => simp [silent, duty] at h
  | true, _ :: _ :: _ :: _, h => simp [silent, duty] at h
  | false, _ :: _ :: _ :: _, h => simp [silent, duty] at h

/-- **The code runs with this advice.** -/
theorem duty_serves (h : duty impl = some adv) (b : impl.build T ins = some c) (H : RunContext) :
    Serves c (impl.sem H).pre ins adv NoClaim := by
  unfold duty at h
  split at h <;> cases h
  · exact storeTemp_serves b _
  · exact jump_serves b _
  · exact branchAlign_serves b _
  · exact feltIsZero_serves b _
  · exact enumMatch2_serves b
  · exact Serves.unreached fun vals ⟨_, _, _, _, k, lt, _⟩ => Nat.not_lt_zero k lt
  · exact enumMatch2_serves b
  · exact feltDiv_serves b
  · exact feltOpConst_serves b
  · exact bool_serves b
  · exact boolNot_serves b
  · exact uintEq_serves b
  · exact trim_serves b
  · exact arrayNew_serves b
  · exact arrayAppend_serves b

end HairyCairoChecker.V1.Target
