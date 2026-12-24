import HairyCairoSpec.Cairo.Halts

/-!
# Enough gas

`Source.Defined` holds for a tariff that refuses every invocation. So a metered claim says little
until a budget is named that is enough. `Enough P τ e need` is that second claim: with at least
`need` gas, entry `e` behaves as if nobody counted gas. It is separate from `Program.admits`,
because a condition on gas there would hide the runs that fail.

`Tariff.linear` is a model with one price for the entry and one for each gas site. It is not the
price list of upstream, whose sites have different costs. See
docs/spec/20-cairo-source-semantics.md.
-/

namespace HairyCairoSpec.Cairo

variable {P : Program} {τ : Tariff}

/-- With at least `need` gas, every run of entry `e` behaves like the run without a counter. -/
structure Enough (P : Program) (τ : Tariff) (e need : Nat) : Prop where
  /-- Some admitted budget is large enough, so the second part is not empty. -/
  reached : ∃ i : Invocation, i.entry = e ∧ P.admits .metered i = true ∧ need ≤ i.gas
  /-- Such a budget changes nothing. -/
  same : ∀ i : Invocation, i.entry = e → P.admits .metered i = true → need ≤ i.gas →
    ∀ r, Behaves P τ i r ↔ Behaves P .free i r

/-- A larger amount is also enough, as long as some budget reaches it. -/
theorem Enough.mono {e a b : Nat} (h : Enough P τ e a) (le : a ≤ b)
    (reached : ∃ i : Invocation, i.entry = e ∧ P.admits .metered i = true ∧ b ≤ i.gas) :
    Enough P τ e b := ⟨reached, fun i x y z => h.same i x y (Nat.le_trans le z)⟩

/-- With enough gas a run is neither refused nor out of gas. -/
theorem Enough.runs {e need : Nat} (h : Enough P τ e need) {i : Invocation} (x : i.entry = e)
    (y : P.admits .metered i = true) (z : need ≤ i.gas) {r : Ending}
    (b : Behaves P τ i (some r)) : r ≠ .refused ∧ r ≠ .outOfGas :=
  Behaves.free ((h.same i x y z _).mp b)

/-- A run that is not refused behaves like the run without a counter if it ends and passes no more
gas sites than the tariff allows. -/
theorem Behaves.iff_free {i : Invocation} {n v : Nat} (open_ : τ.refuses i = false)
    (run : (exec P none n i).visits = some v) (allowed : ∀ k, τ.cut i = some k → v ≤ k)
    (r : Option Ending) : Behaves P τ i r ↔ Behaves P .free i r := by
  have same : exec P (τ.cut i) n i = exec P none n i := by
    cases c : τ.cut i with
    | none => rfl
    | some k => exact (gas_boundary P k n i run).mpr (allowed k c)
  obtain ⟨x, e⟩ : ∃ x, (exec P none n i).ending? = some x := by
    cases q : (exec P none n i).ending? with
    | some x => exact ⟨x, rfl⟩
    | none => rw [Res.ending?_eq_none.mp q] at run; cases run
  rw [Behaves.iff_of_run open_ (same ▸ e) r, Behaves.iff_of_run (τ := .free) rfl e r]

/-- `entry` gas to start, and `site` gas for each gas site. -/
def Tariff.linear (entry site : Nat) : Tariff where
  refuses i := decide (i.gas < entry)
  cut i := some ((i.gas - entry) / site)
  left _ := 0

theorem Tariff.linear_finite (entry site : Nat) : (Tariff.linear entry site).Finite :=
  fun _ => rfl

/-- A bound on the gas sites of all runs gives an amount that is enough. -/
theorem Enough.linear {e v entry site : Nat} (price : 0 < site)
    (reached : ∃ i : Invocation, i.entry = e ∧ P.admits .metered i = true ∧
      entry + v * site ≤ i.gas)
    (bound : ∀ i : Invocation, i.entry = e → P.admits .metered i = true →
      ∃ n w, (exec P none n i).visits = some w ∧ w ≤ v) :
    Enough P (.linear entry site) e (entry + v * site) := by
  refine ⟨reached, fun i x y z => ?_⟩
  obtain ⟨n, w, run, le⟩ := bound i x y
  refine Behaves.iff_free (n := n) (v := w) ?_ run ?_
  · simp only [Tariff.linear, decide_eq_false_iff_not]; omega
  · rintro k c
    simp only [Tariff.linear, Option.some.injEq] at c
    refine c ▸ (Nat.le_div_iff_mul_le price).mpr ?_
    have := Nat.mul_le_mul_right site le
    omega

/-- A tariff that refuses everything has no sufficient amount, although `Source.Defined` holds. -/
theorem not_enough_of_refuses {e need : Nat} (all : ∀ i, τ.refuses i = true) :
    ¬ Enough P τ e need := by
  intro h
  obtain ⟨i, x, y, z⟩ := h.reached
  exact (h.runs x y z (.refused (all i))).1 rfl

/-- A tariff that stops every run at its first gas site has none either, if the entry passes a
gas site at every input. -/
theorem not_enough_of_starves {e need : Nat} (open_ : ∀ i, τ.refuses i = false)
    (starves : ∀ i, τ.cut i = some 0)
    (sites : ∀ i : Invocation, i.entry = e → P.admits .metered i = true →
      ∃ n v, (exec P none n i).visits = some (v + 1)) : ¬ Enough P τ e need := by
  intro h
  obtain ⟨i, x, y, z⟩ := h.reached
  obtain ⟨n, v, run⟩ := sites i x y
  rcases gas_only_stops P 0 n i with same | ⟨w, out⟩
  · exact absurd ((gas_boundary P 0 n i run).mp same) (by omega)
  · exact (h.runs x y z (.done n _ (open_ i) (by rw [starves i, out]; rfl))).2 rfl

end HairyCairoSpec.Cairo
