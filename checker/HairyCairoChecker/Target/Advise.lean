import HairyCairoChecker.Registry
import HairyCairoSpec.Target.DutyProducts
import HairyCairoSpec.Target.DutySigned
import HairyCairoSpec.Target.DutyTree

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
  | .u128Add => some u128AddAdvice
  | .smallAdd L => some (smallAddAdvice L)
  | .sub _ => some subAdvice
  | .divmod _ => some divmodAdvice
  | .downcast _ L | .positiveCast _ _ L => some (downcastAdvice L)
  | .uint128Divmod => some splitDivAdvice
  | .uintSqrt => some sqrtAdvice
  | .wideInterval len => if Splits len ∧ Splits (PRIME - len) then some (wideAdvice len) else none
  | .intDiff _ => some intDiffAdvice
  | .constrainInt 0 => some signAdvice
  | .downcastNonnegative _ => some nonnegativeAdvice
  | .mulWitness => some productAdvice
  | .verifyMul => some verifyAdvice
  | .signedOverflow sub h _ => some (signedAdvice sub h)
  | .enumV2 false (a :: b :: d :: sizes) _ => some (treeAdvice (a :: b :: d :: sizes).length)
  | _ => none

/-- The meaning in a finished program. A later verifier fixes the product of a guarantee. -/
def settled : Impl → ExecSem
  | .mulWitness => fun _ => guaranteedMul
  | impl => impl.sem

/-- What the outputs satisfy beyond the refinement theorem. -/
def claimOf : Impl → List Sierra.Value → Nat → List Sierra.Value → Prop
  | .mulWitness => ProductClaim
  | _ => NoClaim

/-- What the duty assumes of the arguments. -/
def assumes : Impl → RunContext → List Sierra.Value → Prop
  | .verifyMul => fun _ => VerifyPre
  | impl => fun H => (impl.sem H).pre

theorem settled_pre (impl : Impl) (H : RunContext) (vals : List Sierra.Value) :
    (settled impl H).pre vals ↔ (impl.sem H).pre vals := by
  cases impl <;> exact Iff.rfl

theorem settled_rel {impl : Impl} {H : RunContext} {vals outs : List Sierra.Value} {b : Nat}
    (rel : (impl.sem H).rel b vals outs) (claim : claimOf impl vals b outs) : (settled impl H).rel b vals outs := by
  cases impl <;> first
    | exact rel
    | (obtain ⟨x, y, hi, lo, e₁, e₂, ok⟩ := claim
       exact ⟨rel.1, x, y, hi, lo, e₁, e₂, ok⟩)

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
  | false, _ :: _ :: _ :: _, _ => rfl

/-- A guarded builder succeeds only when its guard holds. -/
private theorem guard_eq {ok : Prop} [Decidable ok] {o : Option Compiled} (h : (if ok then o else none) = some c) :
    ok ∧ o = some c := by
  split at h
  · exact ⟨‹ok›, h⟩
  · cases h

private theorem limitBounds {L : Nat} (h : limitOk L = true) : 0 < L ∧ L ≤ 2 ^ 128 := by
  simpa [limitOk] using h

/-- **The code runs with this advice.** -/
theorem duty_serves (h : duty impl = some adv) (b : impl.build T ins = some c) (H : RunContext) :
    Serves c (assumes impl H) ins adv (claimOf impl) := by
  unfold duty at h
  split at h
  case h_24 => split at h <;> cases h; obtain ⟨ok, b⟩ := guard_eq b; exact wide_serves ok ‹_› b _ _
  all_goals cases h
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
  · exact u128Add_serves b
  · obtain ⟨ok, b⟩ := guard_eq b; exact smallAdd_serves (limitBounds ok).2 b
  · obtain ⟨ok, b⟩ := guard_eq b; exact sub_serves (limitBounds ok).2 b
  · obtain ⟨ok, b⟩ := guard_eq b
    exact divmod_serves b fun _ ⟨p, x, y, e, hx, hy, pos⟩ => ⟨p, x, y, e, by omega, by omega, pos⟩
  · obtain ⟨ok, b⟩ := guard_eq b
    exact downcast_serves ok.2 b fun _ ⟨p, x, e, hx⟩ => ⟨p, x, e, by omega⟩
  · obtain ⟨ok, b⟩ := guard_eq b
    exact downcast_serves ok.2 b fun _ ⟨p, x, e, _, hx⟩ => ⟨p, x, e, by omega⟩
  · exact splitDiv_serves b
  · exact sqrt_serves b
  · exact intDiff_serves b
  · exact sign_serves b
  · exact nonnegative_serves b _
  · exact product_serves b
  · exact verify_serves b
  · exact signed_serves b
  · exact enumTree_serves b

end HairyCairoChecker.V1.Target
