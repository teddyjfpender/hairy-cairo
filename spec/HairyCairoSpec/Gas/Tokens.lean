import HairyCairoSpec.Sierra.Libfuncs.Runner

/-! # Builtin tokens priced by the runtime table

Upstream prices a gas withdrawal in several cost tokens: `Const`, and one token per builtin
(Pedersen, Poseidon, Bitwise, EcOp, AddMod, MulMod, RangeCheck96, in the precost order of
`iter_precost`). The `Const` amount is an immediate the solver computes; the builtin tokens are
counted by the solver (the statement's token usages) and priced at run time from the
`BuiltinCosts` table, whose pointer the runner stores after its `ret`
(`RunContext.priceTable`). The amount withdrawn or refunded is
`RunContext.charge k counts = k + Σ count · price` (`Price.total`).

This module states that sum over the seven tokens as a plain integer sum, `tokenSum`, with the
price of token `j` read from slot `Price.slots[j]` of the table (`price`), and proves the
equality `charge_eq` together with the monotonicity and additivity the composition uses. Prices
are field elements read from memory: nonnegative integers below the prime, with no further
bound assumed here.
-/

namespace HairyCairoSpec.Gas

open HairyCairoSpec.Sierra

/-- Number of builtin cost tokens. -/
def tokenCount : Nat := 7

/-- `Σ_{j < 7} ps j · f j`. -/
def tokenSum (ps f : Nat → Int) : Int := ((List.range tokenCount).map fun j => ps j * f j).sum

/-- The runtime price of token `j` (precost order) in the table at `table`. -/
def price (H : Heap) (table : Felt) (j : Nat) : Int :=
  ((Price.read H table (Price.slots.getD j 0)).val : Int)

/-- The prices of the runner's table. -/
def _root_.HairyCairoSpec.Sierra.RunContext.prices (R : RunContext) : Nat → Int := price R.heap R.priceTable

theorem price_nonneg (H : Heap) (table : Felt) (j : Nat) : 0 ≤ price H table j := by
  unfold price; omega

private theorem sum_map_le {l : List Nat} {f g : Nat → Int} (h : ∀ j ∈ l, f j ≤ g j) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self
    have := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    omega

private theorem sum_map_add {l : List Nat} {f g : Nat → Int} :
    (l.map fun j => f j + g j).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_nonneg {l : List Nat} {f : Nat → Int} (h : ∀ j ∈ l, 0 ≤ f j) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self
    have := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    omega

/-- Componentwise smaller token vectors cost less at nonnegative prices. -/
theorem tokenSum_mono {ps f g : Nat → Int} (pos : ∀ j, 0 ≤ ps j) (le : ∀ j, j < tokenCount → f j ≤ g j) :
    tokenSum ps f ≤ tokenSum ps g := by
  unfold tokenSum
  apply sum_map_le
  intro j hj
  have := le j (List.mem_range.mp hj)
  exact Int.mul_le_mul_of_nonneg_left this (pos j)

/-- Componentwise lower prices cost less on nonnegative token vectors. -/
theorem tokenSum_le_of_price {ps qs f : Nat → Int} (le : ∀ j, j < tokenCount → ps j ≤ qs j)
    (nonneg : ∀ j, j < tokenCount → 0 ≤ f j) : tokenSum ps f ≤ tokenSum qs f := by
  unfold tokenSum
  apply sum_map_le
  intro j hj
  have lt := List.mem_range.mp hj
  exact Int.mul_le_mul_of_nonneg_right (le j lt) (nonneg j lt)

theorem tokenSum_add (ps f g : Nat → Int) :
    tokenSum ps (fun j => f j + g j) = tokenSum ps f + tokenSum ps g := by
  unfold tokenSum
  rw [← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro j _
  exact Int.mul_add _ _ _

theorem tokenSum_nonneg {ps f : Nat → Int} (pos : ∀ j, 0 ≤ ps j) (h : ∀ j, j < tokenCount → 0 ≤ f j) :
    0 ≤ tokenSum ps f := by
  unfold tokenSum
  apply sum_map_nonneg
  intro j hj
  exact Int.mul_nonneg (pos j) (h j (List.mem_range.mp hj))

theorem tokenSum_zero (ps : Nat → Int) : tokenSum ps (fun _ => 0) = 0 := by
  unfold tokenSum
  induction List.range tokenCount with
  | nil => rfl
  | cons a l ih =>
    simp only [Int.mul_zero] at ih ⊢
    simp only [List.map_cons, List.sum_cons, ih, Int.add_zero]

theorem tokenSum_congr {ps f g : Nat → Int} (h : ∀ j, f j = g j) : tokenSum ps f = tokenSum ps g := by
  have : f = g := funext h
  rw [this]

theorem tokenSum_neg (ps f : Nat → Int) : tokenSum ps (fun j => -f j) = -tokenSum ps f := by
  have := tokenSum_add ps f (fun j => -f j)
  rw [tokenSum_congr (g := fun _ => 0) (fun j => by omega), tokenSum_zero] at this
  omega

/-- A componentwise token budget `f + m + t ≤ s` priced: `Σf + Σm + Σt ≤ Σs`. -/
theorem tokenSum_split {ps f m t s : Nat → Int} (pos : ∀ j, 0 ≤ ps j)
    (le : ∀ j, j < tokenCount → f j + m j + t j ≤ s j) :
    tokenSum ps f + tokenSum ps m + tokenSum ps t ≤ tokenSum ps s := by
  have h := tokenSum_mono (f := fun j => (f j + m j) + t j) pos le
  rw [tokenSum_add, tokenSum_add] at h
  exact h

private theorem foldl_filter {l : List (Nat × Nat)} {F : Nat → Nat × Nat → Nat}
    (zero : ∀ x s, F x (s, 0) = x) (acc : Nat) :
    (l.filter fun t => t.2 != 0).foldl F acc = l.foldl F acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨s, c⟩ := t
    by_cases hc : c = 0
    · subst hc
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.foldl_cons, zero]
      exact ih acc
    · have : (c != 0) = true := by simpa using hc
      simp only [List.filter_cons, this, ↓reduceIte, List.foldl_cons]
      exact ih _

/-- **The runtime charge is the constant plus the priced token counts.** -/
theorem total_eq (H : Heap) (table : Felt) (k : Nat) {counts : List Nat}
    (len : counts.length = tokenCount) :
    (Price.total H table k (Price.terms counts) : Int) =
      k + tokenSum (price H table) (fun j => (counts.getD j 0 : Int)) := by
  unfold Price.total Price.terms
  rw [foldl_filter (fun x s => by simp)]
  match counts, len with
  | [c0, c1, c2, c3, c4, c5, c6], _ =>
    simp only [Price.slots, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons,
      List.foldl_nil, tokenSum, tokenCount, price, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.getD_cons_zero, List.getD_cons_succ, Int.natCast_add,
      Int.natCast_mul]
    omega

/-- A token count vector: empty (no builtin tokens) or one count per token. -/
def Shaped (counts : List Nat) : Prop := counts = [] ∨ counts.length = tokenCount

theorem charge_eq (R : RunContext) (k : Nat) {counts : List Nat} (shape : Shaped counts) :
    (R.charge k counts : Int) = k + tokenSum R.prices (fun j => (counts.getD j 0 : Int)) := by
  rcases shape with rfl | len
  · have : tokenSum R.prices (fun j => (([] : List Nat).getD j 0 : Int)) = 0 := by
      rw [tokenSum_congr (g := fun _ => 0) (fun j => by simp), tokenSum_zero]
    rw [this]
    simp [RunContext.charge, Price.total, Price.terms]
  · exact total_eq R.heap R.priceTable k len

end HairyCairoSpec.Gas
