import HairyCairoSpec.Source.SignedOps

/-! # Source meaning of conversions from felt252 to signed words

Use the centered integer representative of the field element. Its membership
in the target interval determines the option, the preserved value, the fallback
and the exact consumption of the implicit range-check argument.
-/

namespace HairyCairoSpec.Source.SignedOps

open Math.Signed

/-- The two distinct source programs using the same signed primitives. -/
inductive Mode where
  /-- i128_ops converts to i128 and uses 77 on failure. -/
  | full
  /-- sint_ops adds four independently converted values or decimal defaults. -/
  | small
  deriving DecidableEq, Repr

/-- Ordinary balanced representative of a field element. -/
def centered (x : Felt) : Int := if 2*x.val < PRIME then x.val else (x.val : Int) - PRIME

theorem centered_exact (x : Felt) : Felt.ofInt (centered x) = x := by
  have := x.isLt
  apply Fin.ext
  unfold centered
  split
  · rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]
    omega
  · rw [Felt.val_ofInt_of_neg (by omega) (by omega)]
    omega

/-- Signed conversion is strict at the positive bound and inclusive at the negative bound. -/
def fits (w : Width) (x : Felt) : Bool :=
  decide (-(w.half : Int) ≤ centered x ∧ centered x < w.half)

/-- The optional result is an integer before the explicit conversion back to felt252. -/
def converted (w : Width) (x : Felt) : Option Int := narrow w.half (centered x)

/-- Source match on a single conversion, with the literal failure alternative. -/
def choose (w : Width) (x k : Felt) := ((converted w x).map Felt.ofInt).getD k

/-- The closed form: a value that fits is kept. -/
theorem choose_eq (w : Width) (x k : Felt) :
    choose w x k = if fits w x then x else k := by
  unfold choose converted narrow fits
  simp only [decide_eq_true_eq]
  split <;> simp [centered_exact]

/-- Both complete conversion functions. -/
def conversion (mode : Mode) (x : Felt) : Felt :=
  match mode with
  | .full => choose .i128 x 77
  | .small => choose .i8 x 1 + choose .i16 x 10 + choose .i32 x 100 + choose .i64 x 1000

/-- Range-check usage of one attempt. -/
def consumption (w : Width) (ok : Bool) : Nat :=
  if ok then (if w = .i128 then 1 else 2) else 3

/-- The implicit range-check result counts all four attempts in the small-width program. -/
def consumed (mode : Mode) (x : Felt) : Nat :=
  match mode with
  | .full => consumption .i128 (fits .i128 x)
  | .small => consumption .i8 (fits .i8 x) + consumption .i16 (fits .i16 x) +
    consumption .i32 (fits .i32 x) + consumption .i64 (fits .i64 x)

end HairyCairoSpec.Source.SignedOps
