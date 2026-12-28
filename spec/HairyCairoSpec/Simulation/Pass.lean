import HairyCairoSpec.Simulation.Machine
import HairyCairoSpec.Simulation.Transfer

/-! # Evidence for one pass

A pass turns a source program into a target program. This file says what one has to show about it, step by step, and
`preserves` concludes that the target means the same as the source.

Three kinds of evidence, each a proposition over an explicit order and relation. The premise that
the order is well founded is an argument of the theorems and not a field. `Controls` can therefore
show for each premise that dropping it makes the conclusion false.

* `Reflection` follows an arbitrary accepted target run back to the source.
* `Coverage` obtains the same conclusion from a source-driven matching, given that the target is
  deterministic for each accepted choice and every accepted choice is covered.
* `Realization` builds the honest target run and shows that honest runs settle.
-/

namespace HairyCairoSpec.Simulation

open HairyCairoSpec.Source

variable {P Q I E R : Type}

/-- ADVERSARIAL direction, driven by the target run. Its choice is arbitrary. -/
structure Reflection (S : Machine P I E R) (T : Machine Q I E R) (p : P) (q : Q) {ι : Type}
    (lt : ι → ι → Prop) (rel : I → S.Choice → T.Choice → ι → T.State → S.State → Prop) :
    Prop where
  /-- Every accepted start is related to some accepted source start. -/
  init : ∀ i w y, T.accepts q i w → T.start q i w y →
    ∃ v x k, S.accepts p i v ∧ S.start p i v x ∧ rel i v w k y x
  /-- Source safety may be used only where the source choice is honest. -/
  diagram : ∀ i v w, Matches (T.sys q i w) (S.sys p i v)
    (fun k y x => rel i v w k y x ∧ (S.honest p i v → (S.sys p i v).Safe x)) lt

/-- ADVERSARIAL direction, driven by the source run. Coverage ranges over every accepted target
choice that finishes. Honest choices alone would not be enough. -/
structure Coverage (S : Machine P I E R) (T : Machine Q I E R) (p : P) (q : Q) {ι : Type}
    (lt : ι → ι → Prop) (rel : I → S.Choice → T.Choice → ι → S.State → T.State → Prop) :
    Prop where
  /-- Each accepted finished target run is related to an honest source start. -/
  cover : ∀ i w y n b, T.accepts q i w → T.start q i w y → (T.sys q i w).Completes n y b →
    ∃ v x k, S.honest p i v ∧ S.start p i v x ∧ rel i v w k x y
  /-- The target may be assumed to finish. A choice that breaks an emitted check is not an
  accepted run, and the source need not be followed there. -/
  diagram : ∀ i v w, Matches (S.sys p i v) (T.sys q i w)
    (fun k x y => rel i v w k x y ∧ ∃ n b, (T.sys q i w).Completes n y b) lt

/-- HONEST direction, driven by the source run. The target choice is constructed. -/
structure Realization (S : Machine P I E R) (T : Machine Q I E R) (p : P) (q : Q) {ι : Type}
    (lt : ι → ι → Prop) (rel : I → S.Choice → T.Choice → ι → S.State → T.State → Prop) :
    Prop where
  /-- An honest target choice exists for each honest source start. -/
  prepare : ∀ i v x, S.honest p i v → S.start p i v x →
    ∃ w y k, T.honest q i w ∧ T.start q i w y ∧ rel i v w k x y
  /-- The target can follow. -/
  diagram : ∀ i v w, Matches (S.sys p i v) (T.sys q i w) (rel i v w) lt
  /-- Every honest choice has a start. -/
  starts : ∀ i w, T.honest q i w → ∃ y, T.start q i w y
  /-- No honest run gets stuck or runs for ever. See `settles_of_determinate` and
  `settle_of_progress` for the two ways to prove this. -/
  settles : ∀ i w y, T.honest q i w → T.start q i w y →
    (T.sys q i w).Safe y ∧ (T.sys q i w).Terminates y

variable {S : Machine P I E R} {T : Machine Q I E R} {p : P} {q : Q}

/-- **Reflect, target driven.** No determinism is used. -/
theorem Reflection.reflect {ι : Type} {lt : ι → ι → Prop}
    {rel : I → S.Choice → T.Choice → ι → T.State → S.State → Prop}
    (r : Reflection S T p q lt rel) (wf : WellFounded lt) (d : Defined S.semantics p) (i : I)
    (b : Behaviour E R) (h : T.semantics.possible q i b) : S.semantics.possible p i b := by
  obtain ⟨w, y, n, ok, st, run⟩ := h
  obtain ⟨v, x, k, ok', st', m⟩ := r.init i w y ok st
  obtain ⟨j, c⟩ := (r.diagram i v w).transfer wf n k y x b
    ⟨m, fun h => (Machine.honest_ok d h st').1⟩ run
  exact ⟨v, x, j, ok', st', c⟩

/-- **Reflect, from determinism.** The premise `det` fixes the choice first and is required for
every accepted choice. -/
theorem Coverage.reflect {ι : Type} {lt : ι → ι → Prop}
    {rel : I → S.Choice → T.Choice → ι → S.State → T.State → Prop}
    (r : Coverage S T p q lt rel) (wf : WellFounded lt)
    (det : ∀ i w, T.accepts q i w → (T.sys q i w).Determinate) (d : Defined S.semantics p)
    (i : I) (b : Behaviour E R) (h : T.semantics.possible q i b) :
    S.semantics.possible p i b := by
  obtain ⟨w, y, n, ok, st, run⟩ := h
  obtain ⟨v, x, k, hon, st', m⟩ := r.cover i w y n b ok st run
  have good := Machine.honest_ok d hon st'
  obtain ⟨n', b', run'⟩ := good.1.completes good.2
  obtain ⟨j, c⟩ := (r.diagram i v w).transfer wf n' k x y b' ⟨m, n, b, run⟩ run'
  obtain rfl := (det i w ok).unique c run
  exact ⟨v, x, n', S.honest_accepts hon, st', run'⟩

/-- **Realize, from a measured forward simulation.** -/
theorem Realization.realize {ι : Type} {lt : ι → ι → Prop}
    {rel : I → S.Choice → T.Choice → ι → S.State → T.State → Prop}
    (r : Realization S T p q lt rel) (wf : WellFounded lt) (settled : S.Settled p) (i : I)
    (b : Behaviour E R) (h : S.semantics.possible p i b) :
    T.semantics.honest q i (some b) := by
  obtain ⟨v, x, n, ok, st, run⟩ := settled i b h
  obtain ⟨w, y, k, ok', st', m⟩ := r.prepare i v x ok st
  obtain ⟨j, c⟩ := (r.diagram i v w).transfer wf n k x y b m run
  exact ⟨w, y, j, ok', st', c⟩

/-- Honest target runs never fail. -/
theorem Realization.safe {ι : Type} {lt : ι → ι → Prop}
    {rel : I → S.Choice → T.Choice → ι → S.State → T.State → Prop}
    (r : Realization S T p q lt rel) (i : I) : ¬ T.semantics.honest q i none := by
  rintro ⟨w, ok, none | ⟨y, st, bad⟩⟩
  · obtain ⟨y, h⟩ := r.starts i w ok; exact none y h
  · exact bad (r.settles i w y ok st)

/-- **Main theorem.** `reflect` comes from `Reflection.reflect` or `Coverage.reflect`. -/
theorem preserves {ι : Type} {lt : ι → ι → Prop}
    {rel : I → S.Choice → T.Choice → ι → S.State → T.State → Prop}
    (d : Defined S.semantics p) (legal : T.admissible q) (settled : S.Settled p)
    (reflect : ∀ i b, T.semantics.possible q i b → S.semantics.possible p i b)
    (wf : WellFounded lt) (down : Realization S T p q lt rel) :
    Preserves S.semantics T.semantics p q :=
  ⟨d, legal, down.safe, reflect, down.realize wf settled⟩

/-- `Realization.settles` for a choice under which the target is deterministic: one related
honest source run is enough. -/
theorem settles_of_determinate {ι : Type} {lt : ι → ι → Prop} (d : Defined S.semantics p)
    {i : I} {v : S.Choice} {w : T.Choice} {x : S.State} {y : T.State} {k : ι}
    {M : ι → S.State → T.State → Prop} (wf : WellFounded lt) (h : S.honest p i v)
    (s : S.start p i v x) (m : M k x y) (g : Matches (S.sys p i v) (T.sys q i w) M lt)
    (det : (T.sys q i w).Determinate) :
    (T.sys q i w).Safe y ∧ (T.sys q i w).Terminates y := by
  have good := Machine.honest_ok d h s
  obtain ⟨n, b, run⟩ := good.1.completes good.2
  obtain ⟨j, c⟩ := g.transfer wf n k x y b m run
  exact det.settle c

/-- Non-vacuity. Evidence for a defined source exhibits an honest, accepted target run at every
input. An unsatisfiable `accepts` or an empty relation therefore cannot be used. -/
theorem Realization.inhabited {ι : Type} {lt : ι → ι → Prop}
    {rel : I → S.Choice → T.Choice → ι → S.State → T.State → Prop}
    (r : Realization S T p q lt rel) (d : Defined S.semantics p) (i : I) :
    ∃ v w k x y, T.accepts q i w ∧ T.start q i w y ∧ rel i v w k x y := by
  obtain ⟨_, v, x, _, ok, st, _⟩ := d.total i
  obtain ⟨w, y, k, ok', st', m⟩ := r.prepare i v x ok st
  exact ⟨v, w, k, x, y, T.honest_accepts ok', st', m⟩

section Composition

variable {A : Type} {U : Machine A I E R} {a : A} {ι κ : Type} {lt : ι → ι → Prop}
  {lt' : κ → κ → Prop}

/-- Realizations compose. Whole passes compose by `Preserves.trans`. Composing the evidence as
here avoids stating the middle theorem. -/
theorem Realization.comp
    {rel : I → S.Choice → T.Choice → ι → S.State → T.State → Prop}
    {rel' : I → T.Choice → U.Choice → κ → T.State → U.State → Prop}
    (h : Realization S T p q lt rel) (wf : WellFounded lt)
    (h' : Realization T U q a lt' rel') (wf' : WellFounded lt') :
    Realization S U p a (fun _ _ : Unit => False)
      (fun i v u _ x z => ∃ w k k' y, rel i v w k x y ∧ rel' i w u k' y z) where
  prepare i v x ok st := by
    obtain ⟨w, y, k, ok', st', m⟩ := h.prepare i v x ok st
    obtain ⟨u, z, k', ok'', st'', m'⟩ := h'.prepare i w y ok' st'
    exact ⟨u, z, (), ok'', st'', w, k, k', y, m, m'⟩
  diagram i v u := by
    rintro - x z n b ⟨w, k, k', y, m, m'⟩ run
    obtain ⟨j, c⟩ := (h.diagram i v w).transfer wf n k x y b m run
    exact .inl ((h'.diagram i w u).transfer wf' j k' y z b m' c)
  starts := h'.starts
  settles := h'.settles

/-- Reflections compose. `Defined` for the middle program follows from the first pass
(`Preserves.target`) and supplies safety where the middle choice is honest. -/
theorem Reflection.comp
    {rel : I → S.Choice → T.Choice → ι → T.State → S.State → Prop}
    {rel' : I → T.Choice → U.Choice → κ → U.State → T.State → Prop}
    (h : Reflection S T p q lt rel) (wf : WellFounded lt) (middle : Defined T.semantics q)
    (h' : Reflection T U q a lt' rel') (wf' : WellFounded lt') :
    Reflection S U p a (fun _ _ : Unit => False)
      (fun i v u _ z x => ∃ w k k' y, rel' i w u k' z y ∧
        (T.honest q i w → (T.sys q i w).Safe y) ∧ rel i v w k y x) where
  init i u z ok st := by
    obtain ⟨w, y, k', ok', st', m'⟩ := h'.init i u z ok st
    obtain ⟨v, x, k, ok'', st'', m⟩ := h.init i w y ok' st'
    exact ⟨v, x, (), ok'', st'', w, k, k', y, m',
      fun hon => (Machine.honest_ok middle hon st').1, m⟩
  diagram i v u := by
    rintro - z x n b ⟨⟨w, k, k', y, m', safe, m⟩, src⟩ run
    obtain ⟨j, c⟩ := (h'.diagram i w u).transfer wf' n k' z y b ⟨m', safe⟩ run
    exact .inl ((h.diagram i v w).transfer wf j k y x b ⟨m, src⟩ c)

end Composition

end HairyCairoSpec.Simulation
