import HairyCairoSpec.Refine.Exec
import HairyCairoSpec.Refine.Libfuncs.Mem

/-! # Variable environments and the simulation relation

A Sierra state maps variables to values; the compiler maps the same variables to reference
expressions. `Env α` is an association list from variable ids to `α`, read by `Env.find?` (the
first entry wins), so the order of entries never matters to the meaning.

`Agree mem s E V` is the simulation relation of the whole-program theorem
(`Refine/Soundness.lean`): every variable the compiler still tracks in `E` has a value in the
Sierra environment `V`, and its reference expression evaluates to that value in the VM state
`s`. It is a *sub*-environment relation, so forgetting a reference (as upstream does after an
unknown `ap` change) never breaks it.

Also here: splitting a run at the first exit from a region (`RunIn.split`), concatenating runs,
and how stack references read back flattened values.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- An environment: variable id ↦ datum. -/
abbrev Env (α : Type) := List (Nat × α)

/-- The datum of `x`: the first entry for it. -/
def Env.find? {α : Type} : Env α → Nat → Option α
  | [], _ => none
  | (y, a) :: e, x => if x = y then some a else Env.find? e x

/-- The data of several variables, in order. -/
def Env.get {α : Type} (e : Env α) (xs : List Nat) : Option (List α) := xs.mapM e.find?

/-- Forgets the variables `xs`. -/
def Env.drop {α : Type} (e : Env α) (xs : List Nat) : Env α := e.filter fun p => !xs.contains p.1

/-- Sets `x` to `a`, replacing any previous datum. -/
def Env.set {α : Type} (e : Env α) (x : Nat) (a : α) : Env α := (x, a) :: e

/-- Sets each `xs[j]` to `as[j]` in order (extra entries of the longer list are ignored). -/
def Env.setAll {α : Type} (e : Env α) : List Nat → List α → Env α
  | x :: xs, a :: as => (e.set x a).setAll xs as
  | _, _ => e

/-- Applies `f` to every datum. -/
def Env.map {α β : Type} (f : α → β) (e : Env α) : Env β := List.map (fun p => (p.1, f p.2)) e

/-- Builds an environment from variables and their data. -/
def Env.ofList {α : Type} (xs : List Nat) (as : List α) : Env α := Env.setAll [] xs as

theorem Env.find?_set {α : Type} (e : Env α) (x : Nat) (a : α) (y : Nat) :
    (e.set x a).find? y = if y = x then some a else e.find? y := rfl

theorem Env.find?_drop {α : Type} (e : Env α) (xs : List Nat) (y : Nat) :
    (e.drop xs).find? y = if xs.contains y then none else e.find? y := by
  induction e with
  | nil => simp [Env.drop, Env.find?]
  | cons p e ih =>
    obtain ⟨z, a⟩ := p
    simp only [Env.drop, List.filter_cons] at ih ⊢
    by_cases hz : xs.contains z = true
    · simp only [hz, Bool.not_true, Bool.false_eq_true, ite_false, Env.find?]
      rw [ih]
      by_cases hy : y = z
      · subst hy; have hz' : y ∈ xs := by simpa using hz
        simp [hz']
      · simp [hy]
    · simp only [Bool.not_eq_true] at hz
      simp only [hz, Bool.not_false, ite_true, Env.find?]
      rw [ih]
      by_cases hy : y = z
      · subst hy; have hz' : y ∉ xs := by simpa using hz
        simp [hz']
      · simp [hy]

theorem Env.find?_map {α β : Type} (f : α → β) (e : Env α) (y : Nat) :
    (e.map f).find? y = (e.find? y).map f := by
  induction e with
  | nil => rfl
  | cons p e ih =>
    obtain ⟨z, a⟩ := p
    simp only [Env.map, List.map_cons, Env.find?] at ih ⊢
    split <;> simp_all

theorem Env.mem_of_find? {α : Type} {e : Env α} {y : Nat} {a : α} (h : e.find? y = some a) :
    (y, a) ∈ e := by
  induction e with
  | nil => cases h
  | cons p e ih =>
    obtain ⟨z, b⟩ := p
    simp only [Env.find?] at h
    split at h
    · cases h; rename_i hy; subst hy; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-! ## The simulation relation -/

/-- Every variable `E` tracks has a value in `V`, and its reference reads that value at `s`. -/
def Agree (mem : Memory) (s : Registers) (E : Env RefExpr) (V : Env Value) : Prop :=
  ∀ x r, E.find? x = some r → ∃ v, V.find? x = some v ∧ r.eval mem s = some v

/-- `E'` is at most `E`: every variable `E'` tracks, `E` tracks with the same reference. -/
def Env.Sub (E' E : Env RefExpr) : Prop := ∀ x r, E'.find? x = some r → E.find? x = some r

theorem Agree.sub {mem : Memory} {s : Registers} {E E' : Env RefExpr} {V : Env Value}
    (h : Agree mem s E V) (hs : E'.Sub E) : Agree mem s E' V :=
  fun x r hr => h x r (hs x r hr)

theorem Agree.drop {mem : Memory} {s : Registers} {E : Env RefExpr} {V : Env Value}
    (h : Agree mem s E V) (xs : List Nat) : Agree mem s (E.drop xs) (V.drop xs) := by
  intro x r hr
  rw [Env.find?_drop] at hr ⊢
  split at hr
  · cases hr
  · rename_i hx; simp only [hx]; exact h x r hr

theorem Agree.shift {mem : Memory} {s t : Registers} {E : Env RefExpr} {V : Env Value} {d : Nat}
    (h : Agree mem s E V) (hap : t.ap = s.ap + d) (hfp : t.fp = s.fp) :
    Agree mem t (E.map (RefExpr.shift d)) V := by
  intro x r hr
  rw [Env.find?_map] at hr
  obtain ⟨r₀, hr₀, rfl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨v, hv, he⟩ := h x r₀ hr₀
  exact ⟨v, hv, by rw [RefExpr.eval_shift hap hfp, he]⟩

/-- References that read the same at two states keep agreeing. -/
theorem Agree.congr {mem : Memory} {s t : Registers} {E : Env RefExpr} {V : Env Value}
    (h : Agree mem s E V) (hap : t.ap = s.ap) (hfp : t.fp = s.fp) : Agree mem t E V := by
  have := h.shift (d := 0) (t := t) (by simp [hap]) hfp
  intro x r hr
  obtain ⟨v, hv, he⟩ := h x r hr
  refine ⟨v, hv, ?_⟩
  rw [← he]
  unfold RefExpr.eval
  congr 1; funext e; exact CellExpr.eval_congr hap hfp e

theorem Agree.setAll {mem : Memory} {s : Registers} :
    ∀ {E : Env RefExpr} {V : Env Value} {xs : List Nat} {rs : List RefExpr} {vs : List Value},
    Agree mem s E V → evalRefs mem s rs = some vs →
    Agree mem s (E.setAll xs rs) (V.setAll xs vs)
  | E, V, [], rs, vs, h, _ => by cases rs <;> cases vs <;> exact h
  | E, V, x :: xs, [], vs, h, hv => by cases hv; exact h
  | E, V, x :: xs, r :: rs, vs, h, hrs => by
    obtain ⟨v, vs', hv, hvs, rfl⟩ := evalRefs_cons.mp hrs
    apply Agree.setAll (xs := xs) _ hvs
    intro y q hq
    rw [Env.find?_set] at hq ⊢
    split at hq
    · cases hq; exact ⟨v, by simp_all, hv⟩
    · rename_i hy; simp only [hy, ite_false]; exact h y q hq

theorem Agree.get {mem : Memory} {s : Registers} {E : Env RefExpr} {V : Env Value}
    (h : Agree mem s E V) :
    ∀ {xs : List Nat} {rs : List RefExpr}, E.get xs = some rs →
      ∃ vs, V.get xs = some vs ∧ evalRefs mem s rs = some vs
  | [], rs, hr => by cases hr; exact ⟨[], rfl, rfl⟩
  | x :: xs, rs, hr => by
    simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hr
    obtain ⟨r, hr, rs', hrs, rfl⟩ := hr
    obtain ⟨v, hv, he⟩ := h x r hr
    obtain ⟨vs, hvs, hevs⟩ := Agree.get h (xs := xs) hrs
    refine ⟨v :: vs, ?_, evalRefs_cons.mpr ⟨v, vs, he, hevs, rfl⟩⟩
    simp only [Env.get] at hvs
    simp [Env.get, List.mapM_cons, hv, hvs]

theorem evalRefs_length {mem : Memory} {s : Registers} {rs : List RefExpr} {vs : List Value}
    (h : evalRefs mem s rs = some vs) : vs.length = rs.length := mapM_length h

end HairyCairoSpec.Refine

/-! ## Runs -/

namespace HairyCairoSpec.Casm.RunIn

variable {mem : Memory}

/-- A run stays a run under a weaker region. -/
theorem mono {inside inside' : Nat → Prop} (hw : ∀ pc, inside pc → inside' pc) :
    ∀ {n : Nat} {s t : Registers}, RunIn mem inside n s t → RunIn mem inside' n s t
  | _, _, _, .done s => .done s
  | _, _, _, .step hin hs hr => .step (hw _ hin) hs (mono hw hr)

/-- Runs compose. -/
theorem append {inside : Nat → Prop} :
    ∀ {n m : Nat} {s t u : Registers}, RunIn mem inside n s t → RunIn mem inside m t u →
      RunIn mem inside (n + m) s u
  | _, _, _, _, _, .done _, h => by simpa using h
  | _, _, _, _, _, .step hin hs hr, h => by
    have := RunIn.step hin hs (append hr h)
    simpa [Nat.add_right_comm] using this

/-- **Splitting a run** at the first state that leaves `inner`: a prefix that stays in both
regions, and the rest. Either the prefix ends outside `inner`, or it is the whole run. -/
theorem split {outer : Nat → Prop} (inner : Nat → Prop) :
    ∀ {n : Nat} {s t : Registers}, RunIn mem outer n s t →
      ∃ m w, m ≤ n ∧ RunIn mem (fun pc => inner pc ∧ outer pc) m s w ∧
        RunIn mem outer (n - m) w t ∧ (¬ inner w.pc ∨ (w = t ∧ m = n))
  | _, _, _, .done s => ⟨0, s, Nat.le_refl _, .done s, .done s, Or.inr ⟨rfl, rfl⟩⟩
  | _, s, t, .step (t := v) (n := k) hin hs hr => by
    by_cases hi : inner s.pc
    · obtain ⟨m, w, hm, hp, hrest, hw⟩ := split inner hr
      refine ⟨m + 1, w, by omega, .step ⟨hi, hin⟩ hs hp, ?_, ?_⟩
      · have : k + 1 - (m + 1) = k - m := by omega
        rw [this]; exact hrest
      · rcases hw with hw | ⟨rfl, rfl⟩
        · exact Or.inl hw
        · exact Or.inr ⟨rfl, rfl⟩
    · exact ⟨0, s, by omega, .done s, by simpa using RunIn.step hin hs hr, Or.inl hi⟩

end HairyCairoSpec.Casm.RunIn

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm

/-! ## Stack references -/

theorem eval_flatten {mem : Memory} {s : Registers} :
    ∀ {rs : List RefExpr} {vs : List Value}, evalRefs mem s rs = some vs →
      RefExpr.eval mem s rs.flatten = some vs.flatten
  | [], vs, h => by cases h; rfl
  | r :: rs, vs, h => by
    obtain ⟨v, vs', hv, hvs, rfl⟩ := evalRefs_cons.mp h
    have ih := eval_flatten hvs
    simp only [RefExpr.eval] at hv ih ⊢
    rw [List.flatten_cons, List.mapM_append, hv, ih]
    rfl

end HairyCairoSpec.Refine
