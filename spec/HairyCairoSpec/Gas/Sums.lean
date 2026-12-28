import HairyCairoSpec.Felt

/-! # Sums over lists

The laws of `sumBy f l`, the sum of `f` over the members of `l`. The other sums of the gas proofs are this one:
the cost of a path (`amount`), the price of a token vector (`tokenSum`) and the counted calls (`runs`). -/

namespace HairyCairoSpec.Gas

/-- Sum over a list. -/
def sumBy {α : Type} (f : α → Int) (l : List α) : Int := (l.map f).sum

section Sums

variable {α : Type} {f g : α → Int}

@[simp] theorem sumBy_nil : sumBy f [] = 0 := rfl

@[simp] theorem sumBy_cons {a : α} {l : List α} : sumBy f (a :: l) = f a + sumBy f l := by
  simp [sumBy]

@[simp] theorem sumBy_append {l m : List α} : sumBy f (l ++ m) = sumBy f l + sumBy f m := by
  simp [sumBy]

@[simp] theorem sumBy_zero : ∀ l : List α, sumBy (fun _ => 0) l = 0
  | [] => rfl
  | _ :: l => by rw [sumBy_cons, sumBy_zero l]; rfl

theorem sumBy_add {l : List α} : sumBy (fun a => f a + g a) l = sumBy f l + sumBy g l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumBy_cons, ih]; omega

theorem sumBy_mul (k : Int) {l : List α} : sumBy (fun a => k * f a) l = k * sumBy f l := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [sumBy_cons, ih, Int.mul_add]

theorem sumBy_le {l : List α} (h : ∀ a ∈ l, f a ≤ g a) : sumBy f l ≤ sumBy g l := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    have := h a List.mem_cons_self
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [sumBy_cons]
    omega

theorem sumBy_nonneg (pos : ∀ a, 0 ≤ f a) (l : List α) : 0 ≤ sumBy f l :=
  sumBy_zero l ▸ sumBy_le fun a _ => pos a

theorem sumBy_congr {l : List α} (h : ∀ a ∈ l, f a = g a) : sumBy f l = sumBy g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumBy_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem sumBy_map {β : Type} {h : β → α} {l : List β} : sumBy f (l.map h) = sumBy (f ∘ h) l := by
  simp [sumBy]

theorem sumBy_filter (p : α → Bool) (l : List α) :
    sumBy f l = sumBy f (l.filter p) + sumBy f (l.filter fun a => !p a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp only [List.filter_cons, h, sumBy_cons, ih, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] <;> omega

variable [DecidableEq α]

theorem sumBy_erase {a : α} {l : List α} (mem : a ∈ l) : sumBy f l = f a + sumBy f (l.erase a) := by
  induction l with
  | nil => cases mem
  | cons b l ih =>
    by_cases e : b = a
    · subst e; simp
    · have := ih ((List.mem_cons.mp mem).resolve_left fun (h : a = b) => e h.symm)
      rw [List.erase_cons_tail (by simpa using e)]
      simp only [sumBy_cons, this]
      omega

/-- Distinct members of a list sum to at most the list. -/
theorem sumBy_subset (pos : ∀ a, 0 ≤ f a) {l m : List α} (nd : l.Nodup) (sub : ∀ a ∈ l, a ∈ m) :
    sumBy f l ≤ sumBy f m := by
  induction l generalizing m with
  | nil => exact sumBy_nonneg pos m
  | cons a l ih =>
    obtain ⟨na, nd⟩ := List.nodup_cons.mp nd
    have := ih (m := m.erase a) nd fun b hb =>
      (List.mem_erase_of_ne (fun (e : b = a) => na (e ▸ hb))).mpr (sub b (List.mem_cons_of_mem _ hb))
    rw [sumBy_erase (sub a List.mem_cons_self), sumBy_cons]
    omega

end Sums

end HairyCairoSpec.Gas
