import HairyCairoChecker.Math.DirectRun

/-! # The u128 product verifier, generic over its layout

`u128_mul_guarantee_verify` with the ordinary (non-compact) builder. Its
relation holds exactly for a guarantee `(a, b, hi, lo)` with
`a, b, hi, lo < 2^128` and `a * b = hi * 2^128 + lo`. On every such input
it returns the range-check pointer advanced by nine. The pointer and the
guarantee may sit at any reference (`verifyMulImpl_sound`).

The producer `u128_guarantee_mul` is not covered: its relation leaves the
high and low limbs open until verification, and its settlement is a
composition of producer and verifier, not a standalone operation.
-/

namespace HairyCairoChecker.Math.MulVerify

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/mul-guarantee/v1"

/-- Only the ordinary verifier. -/
def specialize (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Option Unit :=
  match p.implFor d ctx with
  | some .verifyMul => some ()
  | _ => none

/-- A bounded guarantee with the exact product. -/
def Dom (_ : Unit) (xs : List Value) : Prop :=
  ∃ rc a b hi lo, xs = [[rc], [a, b, hi, lo]] ∧ a.val < 2 ^ 128 ∧ b.val < 2 ^ 128 ∧ MulOK a b hi lo

/-- The verified product and the advanced pointer. -/
def Law (_ : Unit) (xs : List Value) (br : Nat) (ys : List Value) : Prop :=
  br = 0 ∧ ∀ rc a b hi lo, xs = [[rc], [a, b, hi, lo]] →
    ys = [[rc + Felt.ofNat' 9]] ∧ a.val * b.val = hi.val * 2 ^ 128 + lo.val

theorem det : verifyMul.Deterministic := by
  rintro vs b b' ws ws' - ⟨rfl, rc, x, y, hi, lo, rfl, rfl, _⟩ ⟨rfl, rc', x', y', hi', lo', e, rfl, _⟩
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  exact ⟨rfl, rfl⟩

private theorem run (R : RunContext) (fresh : Felt) (p a b hi lo : Felt)
    (h : a.val < 2 ^ 128 ∧ b.val < 2 ^ 128 ∧ hi.val < 2 ^ 128 ∧ lo.val < 2 ^ 128 ∧
      a.val * b.val = hi.val * 2 ^ 128 + lo.val) :
    Executable.run R fresh .verifyMul [[p], [a, b, hi, lo]] = some (0, [[p + Felt.ofNat' 9]]) := by
  have code : Executable.step R fresh .verifyMul [[p], [a, b, hi, lo]] =
      if h : a.val < 2 ^ 128 ∧ b.val < 2 ^ 128 ∧ hi.val < 2 ^ 128 ∧ lo.val < 2 ^ 128 ∧
          a.val * b.val = hi.val * 2 ^ 128 + lo.val then
        some ⟨0, [[p + Felt.ofNat' 9]], ⟨[p], a, b, hi, lo, rfl, h.1, h.2.1⟩,
          ⟨rfl, p, a, b, hi, lo, rfl, rfl, h.2.2⟩⟩
      else none := rfl
  rw [Executable.run, code, dite_eq_left_of_eq_true (eq_true h)]
  rfl

/-- The family record. -/
def rule : Direct.Rule where
  key := "mulVerify"
  names := ["u128_mul_guarantee_verify"]
  version := version
  L := Unit
  deq := inferInstance
  specialize := specialize
  Nominal := fun _ d _ => d.generic = "u128_mul_guarantee_verify" ∧ d.args = []
  nominal := fun _ _ _ => inferInstance
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := fun _ => .verifyMul
  sem := fun _ => verifyMul
  sem_eq := fun _ _ => rfl
  helper := fun _ => rfl
  account := fun _ => rfl
  exact := true
  det := fun _ _ _ => det
  Dom := Dom
  dom := fun _ _ _ _ _ pre rel => by
    obtain ⟨-, rc, a, b, hi, lo, rfl, -, ok⟩ := rel
    obtain ⟨rc', a', b', hi', lo', e, ha, hb⟩ := pre
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := e
    exact ⟨_, _, _, _, _, rfl, ha, hb, ok⟩
  inhabited := fun _ _ => ⟨[[0], [0, 0, 0, 0]], 0, 0, 0, 0, 0, rfl, by decide, by decide,
    by decide, by decide, rfl⟩
  total := fun _ _ R fresh _ ⟨rc, a, b, hi, lo, e, ha, hb, ok⟩ => by
    rw [e, run R fresh rc a b hi lo ⟨ha, hb, ok⟩]
    rfl
  Law := Law
  law := fun _ _ xs br ys _ rel => by
    obtain ⟨rfl, rc, a, b, hi, lo, rfl, rfl, ok⟩ := rel
    refine ⟨rfl, fun rc' a' b' hi' lo' e => ?_⟩
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
    exact ⟨rfl, ok.2.2⟩

/-- The layout family. -/
def family : Layout.Family := Direct.family rule

private def code := (verifyMulChecks ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩ ⟨.fp, 2⟩ ⟨.fp, 3⟩ ⟨.fp, 4⟩).emit 0
private def t2 : Felt := Felt.ofInt (3 + 2^128 - 2^64)
private def t8 : Felt := Felt.ofInt (2^128 - 2^64)
private def t12 : Felt := Felt.ofInt (2^128 - 2^65)

/-- Standalone execution verifying 3 * 5 = 0 * 2^128 + 15, with every
hint temporary and all nine range-checked cells explicit. -/
theorem witness : Direct.Realized rule () [[200], [3, 5, 0, 15]] := by
  refine Direct.realized (T := 1000)
    (rs := [[.deref ⟨.fp, 0⟩], [.deref ⟨.fp, 1⟩, .deref ⟨.fp, 2⟩, .deref ⟨.fp, 3⟩, .deref ⟨.fp, 4⟩]])
    (s := ⟨1, 120, 100⟩) (t := ⟨31, 135, 100⟩) (n := 23)
    (mem := Direct.image code
      [(100, 200), (101, 3), (102, 5), (103, 0), (104, 15),
       (120, 3), (121, 0), (122, t2), (123, 0), (124, 15), (125, 0), (126, 0), (127, 0), (128, t8),
       (129, 0), (130, 0), (131, 0), (132, t12), (133, 0), (134, 15),
       (200, t2), (201, 3), (202, 0), (203, t8), (204, 0), (205, 0), (206, t12), (207, 0), (208, 15)])
    trivial rfl
    ⟨by unfold Loaded; decide, by decide, by decide, by decide, rfl,
      ⟨[200], 3, 5, 0, 15, rfl, by decide, by decide⟩, ?_, fun _ => rfl⟩ ?_ (by decide)
  · intro cell k h p hp j hj v hv
    cases h
    cases hp
    simp only [Nat.zero_add] at hj
    change some _ = some v at hv
    cases hv
    revert hj
    revert j
    decide
  · derive_family code

end HairyCairoChecker.Math.MulVerify
