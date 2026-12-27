import HairyCairoSpec.Refine.AllPaths
import HairyCairoSpec.SourceSierra.Execute

/-!
# The gas counter next to the gas sites of the source

`withdraw_gas` succeeds if the counter covers the amount of the statement. `price` is the greatest of
these amounts. On a path, `Owed` relates the counter to the gas sites that the source has passed:

- after `v` sites the counter is at least the counter at the start less `v * price`;
- so a failed withdrawal after `v` sites means that the counter at the start was below
  `(v + 1) * price` (`Owed.short`).

A withdrawal takes at most `price` and passes one site, and `redeposit_gas` only adds. An addition in the
field could wrap around, so `Owed` also bounds the counter from above. Each site pays for `share` more, and
`rise` is what a path added beyond that. A function that calls itself adds nothing beyond it, because each of
its rounds passes a site. A counter near the prime would need more than `2 ^ 120` sites. Then the claim about
`price` holds because the counter at the start is below `2 ^ 64`.
See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.SourceSierra

/-- The cell that holds the gas counter, and what a path added to it beyond the share of its gas sites. -/
structure Purse where
  /-- The counter. -/
  cell : Term
  /-- What was added. -/
  rise : Int := 0

/-- The counter in a world. -/
def Purse.value (u : Purse) (w : World) : Nat := (Felt.ofInt (u.cell.eval w)).val

/-- What each gas site pays for additions to the counter. -/
def share : Nat := 2 ^ 128

/-- Below this an addition does not wrap around. -/
def brink : Nat := 2 ^ 250

/-- The source has no gas left. -/
def spentFocus : SFocus → Bool
  | .out => true
  | _ => false

/-- The source ended without gas. -/
def spentResult : Cairo.Res Cairo.Opd → Bool
  | .halt .outOfGas _ => true
  | _ => false

theorem spent_den (e : SEnd) (w : World) (v : Nat) : spentResult (e.den w v) = spentFocus e.focus := by
  obtain ⟨f, env⟩ := e
  cases f <;> rfl

theorem spent_subst (g : Nat → Term) (f : SFocus) : spentFocus (f.subst g) = spentFocus f := by
  cases f <;> rfl

/-- **What the counter owes to the gas sites.** `least` and `most` bound the counter at the start from both
sides, `value` is the counter now, and the source has passed `v` sites. -/
def Owed (price least : Nat) (most rise : Int) (value : Nat) (spent : Bool) (v : Nat) : Prop :=
  (brink : Int) ≤ most + v * share + rise ∨
    if spent then least < (v + 1) * price
    else (value : Int) ≤ most + v * share + rise ∧ least ≤ value + v * price

variable {price least value v : Nat} {most rise : Int} {spent : Bool}

/-- At the start. -/
theorem Owed.start : Owed price value value 0 value false 0 := .inr (by simp)

/-- The source passes a site, and the counter lost at most `price`. -/
theorem Owed.visit {value' : Nat} (h : Owed price least most rise value false v)
    (down : value' ≤ value) (paid : value ≤ value' + price) :
    Owed price least most (rise - share) value' false (v + 1) := by
  simp only [Owed, Bool.false_eq_true, ite_false, Nat.succ_mul, Int.natCast_add, Int.natCast_one,
    Int.add_mul, Int.one_mul] at h ⊢
  omega

/-- The source passes a site without a withdrawal. -/
theorem Owed.tick (h : Owed price least most rise value false v) :
    Owed price least most rise value false (v + 1) := by
  simp only [Owed, Bool.false_eq_true, ite_false, Nat.succ_mul, Int.natCast_add, Int.natCast_one,
    Int.add_mul, Int.one_mul] at h ⊢
  omega

/-- The source passes more sites without a withdrawal. -/
theorem Owed.later {v' : Nat} (h : Owed price least most rise value false v) (le : v ≤ v') :
    Owed price least most rise value false v' := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.tick

/-- A withdrawal fails. -/
theorem Owed.fail (h : Owed price least most rise value false v) (low : value < price) (value' : Nat) :
    Owed price least most rise value' true v := by
  simp only [Owed, Bool.false_eq_true, ite_false, ite_true, Nat.succ_mul] at h ⊢
  omega

/-- `redeposit_gas`. The sum cannot wrap around while the counter is below `brink`. -/
theorem Owed.add (h : Owed price least most rise value spent v) (k : Nat) :
    Owed price least most (rise + k) ((value + k) % PRIME) spent v := by
  have : brink < PRIME := by decide
  cases spent <;> simp only [Owed, Bool.false_eq_true, ite_false, ite_true] at h ⊢
  · by_cases low : (brink : Int) ≤ most + v * share + (rise + k)
    · exact .inl low
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · omega

/-- A called function starts with what the counter may be now. -/
theorem Owed.enter (h : Owed price least most rise value false v) :
    Owed price least (most + rise) 0 value false v := by
  simp only [Owed, Bool.false_eq_true, ite_false] at h ⊢
  omega

/-- What it added counts for the caller. -/
theorem Owed.leave {more : Int} (h : Owed price least (most + rise) more value spent v) :
    Owed price least most (rise + more) value spent v := by
  cases spent <;> simp only [Owed, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> omega

theorem Owed.weaken {more : Int} (h : Owed price least most rise value spent v) (le : rise ≤ more) :
    Owed price least most more value spent v := by
  cases spent <;> simp only [Owed, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> omega

/-- **A run out of gas after `v` sites started with less than `(v + 1) * price`.** -/
theorem Owed.short (h : Owed price least least rise value true v) (start : least < 2 ^ 64)
    (small : rise ≤ share) (one : 1 ≤ price) : least < (v + 1) * price := by
  simp only [Owed, ite_true] at h
  rcases h with h | h
  · have many : 2 ^ 64 ≤ v := by
      refine Nat.le_of_not_lt fun few => ?_
      have : v * share ≤ 2 ^ 64 * share := Nat.mul_le_mul_right _ (Nat.le_of_lt few)
      have : (v : Int) * share ≤ (2 ^ 64 * share : Nat) := by exact_mod_cast this
      simp only [share, brink] at *
      omega
    exact Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right (v + 1) one)
  · exact h

/-! ## The counter among returned values -/

/-- One cell of a value list. -/
def coin (vs : List Refine.Value) (i : Nat) : Nat :=
  match vs[i]? with
  | some [x] => x.val
  | _ => 0

/-- The value is the counter. -/
def Purse.holds (u : Purse) : List Term → Bool
  | [x] => x.same u.cell
  | _ => false

/-- The position of the counter. -/
def Purse.find (u : Purse) (vs : List (List Term)) : Option Nat := vs.findIdx? u.holds

theorem Purse.find_coin {u : Purse} {vs : List (List Term)} {i : Nat} (h : u.find vs = some i)
    (w : World) : coin (vs.map (words w)) i = u.value w := by
  obtain ⟨lt, ok, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  unfold coin
  rw [List.getElem?_map, List.getElem?_eq_getElem lt]
  revert ok
  cases vs[i] with
  | nil => exact nofun
  | cons x xs => cases xs with
    | cons => exact nofun
    | nil =>
      intro ok
      simp only [Option.map_some, words, List.map_cons, List.map_nil, Purse.value,
        Term.same_sound ok w]

end HairyCairoChecker.V1.SourceSierra
