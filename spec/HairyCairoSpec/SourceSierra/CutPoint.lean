import HairyCairoSpec.Cairo.Halts
import HairyCairoSpec.Refine.AllPaths

/-!
# Relational cut points between Sierra and source

A `Goal` pairs a Sierra statement with a configuration of the source. It says that every finished
Sierra run from there, in any context and with any permitted libfunc result, is matched by an ending
of the source. `table_sound` justifies a table of goals that refer to one another. The induction is
on the length of the finished Sierra run, so calls and recursion need no measure, and nothing is
said about a Sierra run that never ends.

`Shows` keeps the gas account of the source: a result holds under every place where a withdrawal may
fail later. No honest prover is assumed anywhere in this file.
See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoSpec.SourceSierra

open HairyCairoSpec.Refine
open HairyCairoSpec.Sierra (RunContext ExecSem)
open HairyCairoSpec.Cairo (Res Opd Halt Within)

/-! ## Sized runs -/

/-- `Returns` with the number of statements, callee included. -/
inductive ReturnsIn (P : Nat → Option PStmt) (H : RunContext) : Nat → Nat → Env Value →
    List Value → Prop where
  /-- A return. -/
  | ret {i V args vs} : P i = some (.ret args) → V.get args = some vs → ReturnsIn P H 1 i V vs
  /-- A libfunc, with any permitted result. -/
  | invoke {i V sem args brs b vals outs t xs vs n} :
      P i = some (.invoke sem args brs) → V.get args = some vals → (sem H).pre vals →
      (sem H).rel b vals outs → brs[b]? = some (t, xs) → outs.length = xs.length →
      ReturnsIn P H n t ((V.drop args).setAll xs outs) vs → ReturnsIn P H (n+1) i V vs
  /-- A call. -/
  | call {i V entry ps args xs vals rets vs n k} :
      P i = some (.call entry ps args xs) → V.get args = some vals →
      ReturnsIn P H n entry (Env.ofList ps vals) rets → rets.length = xs.length →
      ReturnsIn P H k (i+1) ((V.drop args).setAll xs rets) vs → ReturnsIn P H (n+k+1) i V vs

variable {P : Nat → Option PStmt} {H : RunContext}

theorem returnsIn_iff {i V vs} : Returns P H i V vs ↔ ∃ n, ReturnsIn P H n i V vs := by
  constructor
  · intro h
    induction h with
    | ret a b => exact ⟨_, .ret a b⟩
    | invoke a b c d e f _ ih => obtain ⟨_, ih⟩ := ih; exact ⟨_, .invoke a b c d e f ih⟩
    | call a b _ d _ ih ih' =>
      obtain ⟨_, ih⟩ := ih; obtain ⟨_, ih'⟩ := ih'; exact ⟨_, .call a b ih d ih'⟩
  · rintro ⟨n, h⟩
    induction h with
    | ret a b => exact .ret a b
    | invoke a b c d e f _ ih => exact .invoke a b c d e f ih
    | call a b _ d _ ih ih' => exact .call a b ih d ih'

/-! ## What the source shows, for every place where gas may fail -/

/-- A source computation, one for each gas cut. -/
abbrev Run := Option Nat → Res Opd

/-- Started after `v` gas sites, the source ends in `r`. An ending other than out of gas holds under
every cut that lets the run reach its end. Out of gas at `k` holds for the cut at `k`. -/
def Shows (v : Nat) (m : Run) : Res Opd → Prop
  | .halt .outOfGas k => v ≤ k ∧ m (some k) = .halt .outOfGas k
  | r => ∃ n, r.visits = some n ∧ v ≤ n ∧ ∀ cut, Within cut n → m cut = r

theorem Shows.congr {v : Nat} {m m' : Run} {r} (e : ∀ cut, m cut = m' cut) (h : Shows v m' r) :
    Shows v m r := by
  obtain rfl : m = m' := funext e
  exact h

/-- **One successful withdrawal.** The rest was reached, so the cut is not here. -/
theorem Shows.visit {v : Nat} {m m' : Run} {r}
    (e : ∀ cut, cut ≠ some v → m cut = m' cut) (h : Shows (v+1) m' r) : Shows v m r := by
  unfold Shows at h ⊢
  split at h
  · exact ⟨by omega, (e _ (by simp; omega)).trans h.2⟩
  · next r _ =>
    obtain ⟨n, a, b, c⟩ := h
    refine ⟨n, a, by omega, fun cut w => (e cut ?_).trans (c cut w)⟩
    intro q; have := w v q; omega

/-- **A failed withdrawal** fixes the cut. -/
theorem Shows.fail {v : Nat} {m : Run} (e : m (some v) = .halt .outOfGas v) :
    Shows v m (.halt .outOfGas v) := ⟨Nat.le_refl _, e⟩

/-- **Sequencing**: a contract for the first part, then the rest from its result. -/
theorem Shows.seq {v : Nat} {m₁ : Run} {k : Option Nat → Res Opd → Res Opd} {r₁ r : Res Opd}
    (h₁ : Shows v m₁ r₁)
    (stop : ∀ h n, r₁ = .halt h n → r = r₁ ∧ ∀ cut, k cut r₁ = r₁)
    (rest : ∀ n, r₁.visits = some n → (∀ h, r₁ ≠ .halt h n) → Shows n (fun cut => k cut r₁) r) :
    Shows v (fun cut => k cut (m₁ cut)) r := by
  cases r₁ with
  | timeout => obtain ⟨_, a, _⟩ := h₁; cases a
  | stuck => obtain ⟨_, a, _⟩ := h₁; cases a
  | halt h n =>
    obtain ⟨rfl, same⟩ := stop h n rfl
    cases h with
    | outOfGas => exact ⟨h₁.1, by show k _ (m₁ _) = _; rw [h₁.2, same]⟩
    | panic d =>
      obtain ⟨n, a, b, c⟩ := h₁
      exact ⟨n, a, b, fun cut w => by show k _ (m₁ _) = _; rw [c cut w, same]⟩
  | jump j s | ok j s =>
    obtain ⟨n, a, b, c⟩ := h₁
    have x := rest n a (by intro; simp)
    unfold Shows at x ⊢
    split at x
    · next q =>
      refine ⟨by omega, ?_⟩
      show k _ (m₁ _) = _
      rw [c _ (by intro l e; cases e; exact x.1)]; exact x.2
    · obtain ⟨n', a', b', c'⟩ := x
      refine ⟨n', a', by omega, fun cut w => ?_⟩
      show k _ (m₁ _) = _
      rw [c _ (fun l e => Nat.le_trans b' (w l e))]
      exact c' cut w

/-! ## Goals -/

/-- `V` holds everything that `E` tracks. -/
def Tracks (V E : Env Value) : Prop := ∀ x v, E.find? x = some v → V.find? x = some v

theorem Tracks.get {V E : Env Value} (h : Tracks V E) : ∀ {xs vs}, E.get xs = some vs →
    V.get xs = some vs
  | [], _, e => by simpa [Env.get] using e
  | x :: xs, vs, e => by
    simp only [Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at e ⊢
    obtain ⟨a, ha, as, has, rfl⟩ := e
    exact ⟨a, h x a ha, as, Tracks.get h has, rfl⟩

theorem Tracks.drop {V E : Env Value} (h : Tracks V E) (xs) : Tracks (V.drop xs) (E.drop xs) := by
  intro x v e; rw [Env.find?_drop] at e ⊢; split at e
  · cases e
  · next q => simp only [q]; exact h x v e

theorem Tracks.setAll : ∀ {xs vs} {V E : Env Value}, Tracks V E →
    Tracks (V.setAll xs vs) (E.setAll xs vs)
  | [], _, _, _, h => by simpa [Env.setAll] using h
  | _ :: _, [], _, _, h => by simpa [Env.setAll] using h
  | x :: xs, a :: as, V, E, h => by
    refine Tracks.setAll (xs := xs) (vs := as) (V := V.set x a) (E := E.set x a) ?_
    intro y v e; rw [Env.find?_set] at e ⊢; split at e
    · next q => simp [q, e]
    · next q => simp only [q, ite_false]; exact h y v e

/-- A relational cut point. `W` is the type of its variables: integers, opaque values and pointers.
At statement `pc`, if the variables satisfy `inv` and Sierra holds `store`, then every return `vs`
is matched by an ending `r` of the source `src` with `post`. -/
structure Goal where
  /-- The variables. -/
  W : Type
  /-- Path conditions and ranges. -/
  inv : W → Prop
  /-- Sierra statement. -/
  pc : Nat
  /-- Sierra variables. -/
  store : W → Env Value
  /-- Gas sites passed. -/
  visits : W → Nat
  /-- The source configuration. -/
  src : W → Run
  /-- What a return means. -/
  post : W → List Value → Res Opd → Prop

/-- The claim for runs of at most `n` statements, in one context. -/
def Goal.Upto (P : Nat → Option PStmt) (H : RunContext) (n : Nat) (g : Goal) : Prop :=
  ∀ w, g.inv w → ∀ V, Tracks V (g.store w) → ∀ k ≤ n, ∀ vs, ReturnsIn P H k g.pc V vs →
    ∃ r, g.post w vs r ∧ Shows (g.visits w) (g.src w) r

/-- **The table justifies itself**: recursion, loops and joins need no measure. A cut point may use
the table only for shorter runs. -/
theorem table_sound {T : Goal → Prop} (all : ∀ c, T c → ∀ n,
    (∀ d, T d → ∀ m < n, d.Upto P H m) → c.Upto P H n) : ∀ c, T c → ∀ n, c.Upto P H n := by
  intro c tc n
  induction n using Nat.strongRecOn generalizing c with
  | _ n ih => exact all c tc n fun d td m lt => ih m lt d td

/-- **A cut point speaks about every accepted run.** -/
theorem Goal.all_runs {g : Goal} (h : ∀ n, g.Upto P H n) {w} (iw : g.inv w) {vs}
    (run : Returns P H g.pc (g.store w) vs) :
    ∃ r, g.post w vs r ∧ Shows (g.visits w) (g.src w) r := by
  obtain ⟨n, run⟩ := returnsIn_iff.mp run
  exact h n w iw _ (fun _ _ e => e) n (Nat.le_refl _) vs run

/-! ## Controls -/

private def bad : Goal :=
  ⟨Unit, fun _ => True, 0, fun _ => [], fun _ => 0, fun _ _ => .timeout, fun _ _ _ => False⟩
private def one : Nat → Option PStmt := fun _ => some (.ret [])

private theorem badRun : ReturnsIn one H 1 bad.pc [] [] := .ret (args := []) rfl rfl

/-- **A false claim does not justify itself** from shorter runs. The strict order in `table_sound`
is what refuses it: from runs of the same length every claim would follow. -/
theorem bad_refused : ¬ ∀ n, (∀ m < n, bad.Upto one H m) → bad.Upto one H n := fun h =>
  have := table_sound (P := one) (H := H) (T := (· = bad))
    (fun c e n ih => by subst e; exact h n (ih _ rfl)) bad rfl 1
  (this () trivial [] (fun _ _ e => e) 1 (Nat.le_refl _) [] badRun).elim fun _ x => x.1

end HairyCairoSpec.SourceSierra
