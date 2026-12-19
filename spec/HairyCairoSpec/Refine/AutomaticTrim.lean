import HairyCairoSpec.Refine.AutomaticWide

/-! # Endpoint trims and exact unsigned decrement

The two branches of a trim are exhaustive. The endpoint branch consumes
one argument and returns nothing. Its complement returns exactly that input
with the endpoint removed. Subtracting the singleton one from the positive
interval is ordinary integer subtraction, without modular reduction.
-/

namespace HairyCairoSpec.Refine.TypedFlow

open HairyCairoSpec.Sierra

/-- Exclude exactly one endpoint of a fixed-width unsigned argument. -/
def trimEndpoint (bits endpoint : Nat) (out : Cell) (small : endpoint < PRIME)
    (narrow : ∀ x : Felt, x.val < 2^bits → x.val ≠ endpoint → out.ok x) :
    Rule (fun _ => boundedTrim endpoint) where
  inputs := [scalar (.word bits)]
  outputs := [[], [scalar out]]
  eval vs := if (part (vs.headD []) 0).val = endpoint then (0,[]) else (1,vs)
  valid := by
    intro _ h
    obtain ⟨x, _, rfl, hx, he⟩ := takeCell h
    cases he
    have same : x = Felt.ofInt endpoint ↔ x.val = endpoint := by
      rw [Fin.ext_iff, Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast]
    by_cases hit : (part ([[x]].headD []) 0).val = endpoint
    · rw [ite_eq_left hit]
      exact ⟨[], rfl, .nil, fun _ => ⟨⟨x,rfl⟩,boundedTrim_det _,x,rfl,.inl ⟨rfl,same.mpr hit,rfl⟩⟩⟩
    · rw [ite_eq_right hit]
      exact ⟨_, rfl, .cons (.cons (narrow x hx hit) .nil) .nil, fun _ =>
        ⟨⟨x,rfl⟩,boundedTrim_det _,x,rfl,.inr ⟨rfl,mt same.mp hit,rfl⟩⟩⟩

/-- All u16 values except the maximum. -/
def belowMax16 : Cell := .carry (2^16-2) (by decide)

/-- All u16 values except zero. -/
def positive16 : Cell := .positive 1 (2^16-1) (by decide) false

/-- The maximum is the one rejected endpoint. -/
def trimMax16 : Rule (fun _ => boundedTrim (2^16-1)) :=
  trimEndpoint 16 (2^16-1) belowMax16 (by decide) fun x bound diff => by
    change x.val ≤ 2^16-2
    omega

/-- Zero is the one rejected endpoint. -/
def trimMin16 : Rule (fun _ => boundedTrim 0) :=
  trimEndpoint 16 0 positive16 (by decide) fun x bound diff => by
    change 1 ≤ (x.val : Int) ∧ (x.val : Int) ≤ 2^16-1
    omega

/-- The mathematical difference is nonnegative and below the maximum word. -/
theorem decrement_exact {x y : Felt} (hx : positive16.ok x)
    (hy : (Cell.positive 1 1 (by decide) false).ok y) :
    (x-y).val + 1 = x.val ∧ (x-y).val ≤ 2^16-2 := by
  change 1 ≤ (x.val : Int) ∧ (x.val : Int) ≤ 2^16-1 at hx
  change 1 ≤ (y.val : Int) ∧ (y.val : Int) ≤ 1 at hy
  have prime : 2^16 < PRIME := by decide
  have eq : PRIME - y.val + x.val = (x.val - 1) + PRIME := by omega
  rw [Felt.val_sub, eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Positive u16 minus the singleton one. Both endpoints are included. -/
def decrement16 : Rule (fun _ => felt252BinOp (· - ·)) :=
  single _ [scalar positive16, scalar (.positive 1 1 (by decide) false)] [scalar belowMax16]
    (fun vs => [[part (vs.headD []) 0 - part (vs[1]?.getD []) 0]]) (felt252BinOp_det _)
    fun _ hv => by
      obtain ⟨x, _, rfl, hx, h⟩ := takeCell hv
      obtain ⟨y, _, rfl, hy, he⟩ := takeCell h
      cases he
      exact ⟨.cons (.cons (decrement_exact hx hy).2 .nil) .nil, ⟨x,y,rfl⟩, rfl,x,y,rfl,rfl⟩

/-- Recover the same u16 cell from the exact positive interval. -/
def positiveTo16 : Rule (fun _ => passthrough) :=
  coerce positive16 (.word 16) fun x hx => by
    change 1 ≤ (x.val : Int) ∧ (x.val : Int) ≤ 2^16-1 at hx
    change x.val < 2^16
    omega

/-- Recover the same u16 cell from the interval excluding 65535. -/
def belowMaxTo16 : Rule (fun _ => passthrough) :=
  coerce belowMax16 (.word 16) fun x hx => by
    change x.val ≤ 2^16-2 at hx
    change x.val < 2^16
    omega

end HairyCairoSpec.Refine.TypedFlow
