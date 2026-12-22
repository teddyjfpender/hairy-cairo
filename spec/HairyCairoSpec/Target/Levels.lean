import HairyCairoSpec.Simulation.Casm
import HairyCairoSpec.Simulation.Sierra
import HairyCairoSpec.Target.Semantics

/-! # The target semantics are machines of the simulation library

`sierra_level` and `casm_level` are equalities: `sierra` and `casm` of `Target.Semantics` are the
induced meanings of two `Simulation.Machine`s. A result proved with the library is therefore a result
about `Preserves (sierra …) (casm …)` and the other way round.

**The honest side of CASM.** There is one: a prover that writes memory during the run (`Plays`).
`Abi.machine` has it as a machine whose states contain the memory written so far. `casmMachine`
fixes a finished memory before the run. For accepted runs both say the same (`fixed_possible`). For
honest runs the fixed form has the same answers (`fixed_honest`) but can never fail
(`fixed_never_fails`), so it must not be used to claim that a prover does not get stuck
(`Controls.fixed_hides`).
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra HairyCairoSpec.Simulation

variable {P I O : Type}

/-! ## Sierra -/

/-- Sierra as a machine of the library: every context is accepted and is a reference context, no
event is shown, and the result is the list of returned cells. -/
def Meaning.machine (s : Meaning P I) : Machine P I Empty (List Felt) :=
  sierraMachine s.legal s.code (fun _ i => some (s.entry i, s.env i)) (fun _ _ _ => True)
    (fun _ _ _ => True) id (fun _ _ _ => []) fun _ vs r => r = vs.flatten

/-- **One meaning of Sierra.** -/
theorem sierra_level (s : Meaning P I) (view : View I O) :
    s.machine.semantics.through (fun i b => view i (some b.2)) = sierra s view := by
  have key := fun (p : P) (i : I) => sierraMachine_meaning (legal := s.legal) (code := s.code)
    (entry := fun _ i => some (s.entry i, s.env i)) (enforced := fun _ _ _ => True)
    (reference := fun _ _ _ => True) (sub := id) (emit := fun _ _ _ => ([] : List Empty))
    (decode := fun _ vs r => r = vs.flatten) (q := p) (i := i) rfl (fun _ _ => rfl)
    fun vs => ⟨_, rfl⟩
  have answers : ∀ p i o, (s.machine.semantics.through (fun i b => view i (some b.2))).possible p i o ↔
      (sierra s view).possible p i o := by
    intro p i o
    constructor
    · rintro ⟨⟨es, r⟩, run, rfl⟩
      obtain ⟨_, H, vs, _, ret, rfl⟩ := ((key p i).1 es r).mp run
      exact ⟨H, vs, ret, rfl⟩
    · rintro ⟨H, vs, ret, rfl⟩
      exact ⟨([], vs.flatten), ((key p i).1 _ _).mpr ⟨rfl, H, vs, trivial, ret, rfl⟩, rfl⟩
  refine Source.Semantics.ext (fun _ => Iff.rfl) answers (fun p i o => answers p i o) fun p i => ?_
  refine (key p i).2.trans ⟨fun ⟨H, _, bad⟩ => ⟨H, bad⟩, fun ⟨H, bad⟩ => ⟨H, trivial, bad⟩⟩

/-! ## CASM with a staged prover -/

/-- Who supplies the memory. -/
inductive Supply where
  /-- An adversary, before the run. -/
  | fixed (l : Layout) (m : Memory)
  /-- HONEST ONLY. The prover, during the run. -/
  | played (l : Layout)

/-- A point of a run. -/
structure Stage where
  /-- Offset of the entry point. -/
  entry : Nat
  /-- Executed instructions. -/
  clock : Nat
  /-- The memory written so far and the registers. -/
  now : Config

/-- The plan that writes nothing. -/
def idle : Plan := fun _ _ => some []

/-- The moves of a prover. A run is finished if it has arrived, the verifier accepts its memory and
`good` holds. A run that arrives and is refused is therefore stuck. -/
def trace (abi : Abi P I) (b : P) (i : I) (l : Layout) (π : Plan) (good : Config → Prop) :
    Lts Stage Empty (Option (List Felt)) where
  step s es t := es = [] ∧ s.now.reg.pc ≠ l.fin ∧ Tick π s.now t.now ∧ t.entry = s.entry ∧
    t.clock = s.clock + 1
  final s r := Accepts abi b i l s.entry s.now.mem s.clock s.now.reg ∧ good s.now ∧
    r = result abi i s.now.mem s.now.reg
  halted h g := g.2.1 h.1.done

/-- What the reference runner asks of the final state, besides acceptance. -/
def Neat (abi : Abi P I) (i : I) (σ : Config) : Prop :=
  Tight σ.mem σ.reg (abi.base i) (abi.slot i) ∧ (result abi i σ.mem σ.reg).isSome

/-- CASM as a machine of the library, with an adversary and the staged prover. -/
def Abi.machine (abi : Abi P I) (π : Prover P) : Machine P I Empty (Option (List Felt)) where
  State := Stage
  Choice := Supply
  admissible := abi.legal
  accepts b i
    | .fixed _ m => ∀ a, (m a).isSome
    | .played l => l.Honest (abi.code b).length (abi.args i).length (abi.base i)
  honest b i
    | .fixed _ _ => False
    | .played l => l.Honest (abi.code b).length (abi.args i).length (abi.base i)
  honest_accepts {_ _ w} h := by
    cases w with
    | fixed => exact h.elim
    | played => exact h
  start b i
    | .fixed l m, s => ∃ e, abi.entry b i e ∧ s = ⟨e, 0, m, l.start e⟩
    | .played l, s => ∃ e, abi.entry b i e ∧ s = ⟨e, 0, abi.begin b i l e⟩
  sys b i
    | .fixed l _ => trace abi b i l idle fun _ => True
    | .played l => trace abi b i l (π b l.base) (Neat abi i)

section Trace
variable {abi : Abi P I} {b : P} {i : I} {l : Layout} {plan : Plan} {good : Config → Prop}

theorem trace_steps {n : Nat} {s t : Stage} :
    (trace abi b i l plan good).Steps n s [] t ↔
      Plays plan l.fin n s.now t.now ∧ t.entry = s.entry ∧ t.clock = s.clock + n := by
  constructor
  · intro h
    generalize ([] : List Empty) = es at h
    induction h with
    | refl => exact ⟨.refl _, rfl, rfl⟩
    | cons a _ ih =>
      obtain ⟨_, away, tick, same, clock⟩ := a
      obtain ⟨run, e, c⟩ := ih
      exact ⟨.step away tick run, e.trans same, by omega⟩
  · rintro ⟨run, e, c⟩
    obtain ⟨se, sc, σ⟩ := s
    obtain ⟨te, tc, τ⟩ := t
    simp only at run e c
    subst e c
    induction run generalizing sc with
    | refl => exact .refl _
    | @step n σ τ υ away tick _ ih =>
      have rest := ih (sc + 1)
      rw [show sc + 1 + n = sc + (n + 1) by omega] at rest
      exact .cons (es := []) (e := []) (t := ⟨te, sc + 1, τ⟩) ⟨rfl, away, tick, rfl, rfl⟩ rest

/-- The plan is fixed, so nothing is left to choose. -/
theorem trace_determinate : (trace abi b i l plan good).Determinate where
  step := by
    rintro s _ _ ⟨e, c, σ⟩ ⟨e', c', τ⟩ ⟨rfl, _, h, he, hc⟩ ⟨rfl, _, g, ge, gc⟩
    cases (show σ = τ from h.det g)
    cases he.trans ge.symm
    cases hc.trans gc.symm
    exact ⟨rfl, rfl⟩
  final h g := h.2.2.trans g.2.2.symm

theorem trace_completes {n e : Nat} {σ : Config} {bh : Behaviour Empty (Option (List Felt))} :
    (trace abi b i l plan good).Completes n ⟨e, 0, σ⟩ bh ↔ ∃ τ, Plays plan l.fin n σ τ ∧
      Accepts abi b i l e τ.mem n τ.reg ∧ good τ ∧ bh = ([], result abi i τ.mem τ.reg) := by
  obtain ⟨es, r⟩ := bh
  have none : es = [] := by cases es with
    | nil => rfl
    | cons e => exact e.elim
  subst none
  constructor
  · rintro ⟨⟨e', n', τ⟩, moves, acc, ok, eq⟩
    obtain ⟨run, same, clock⟩ := trace_steps.mp moves
    clear moves
    simp only [Nat.zero_add] at run same clock acc eq
    subst same clock
    exact ⟨τ, run, acc, ok, by rw [eq]⟩
  · rintro ⟨τ, run, acc, ok, eq⟩
    cases eq
    exact ⟨⟨e, n, τ⟩, trace_steps.mpr ⟨run, rfl, (Nat.zero_add n).symm⟩, acc, ok, rfl⟩

/-- Playing without writing is running in the given memory. -/
theorem plays_idle {fin n : Nat} {m : Memory} {s : Registers} {τ : Config} :
    Plays idle fin n ⟨m, s⟩ τ ↔ τ.mem = m ∧ RunS m (·.pc ≠ fin) n s τ.reg := by
  constructor
  · intro h
    generalize eq : (⟨m, s⟩ : Config) = σ at h
    induction h generalizing s with
    | refl => cases eq; exact ⟨rfl, .done _⟩
    | @step _ _ τ _ away tick _ ih =>
      cases eq
      obtain ⟨_, plan, write, a⟩ := tick
      cases plan
      obtain ⟨m', r⟩ := τ
      cases write
      obtain ⟨same, run⟩ := ih rfl
      exact ⟨same, .step away a run⟩
  · obtain ⟨m', z⟩ := τ
    rintro ⟨rfl, run⟩
    simp only at run
    generalize z = u at run
    induction run with
    | done => exact .refl _
    | @step _ _ t _ away a _ ih => exact .step (τ := ⟨m', t⟩) away ⟨[], rfl, rfl, a⟩ ih

end Trace

section Bridge
variable {abi : Abi P I} {view : View I O} {π : Prover P} {b : P} {i : I} {l : Layout} {e : Nat}

private theorem completes_iff {o : O} :
    Completes abi view π b i l e o ↔ ∃ n bh,
      (trace abi b i l (π b l.base) (Neat abi i)).Completes n ⟨e, 0, abi.begin b i l e⟩ bh ∧
        view i bh.2 = o := by
  constructor
  · rintro ⟨n, σ, cells, run, acc, tight, read, rfl⟩
    exact ⟨n, _, trace_completes.mpr ⟨σ, run, acc, ⟨tight, by simp [read]⟩, rfl⟩, by rw [read]⟩
  · rintro ⟨n, _, done, rfl⟩
    obtain ⟨σ, run, acc, ⟨tight, some⟩, rfl⟩ := trace_completes.mp done
    obtain ⟨cells, read⟩ := Option.isSome_iff_exists.mp some
    exact ⟨n, σ, cells, run, acc, tight, read, by rw [read]⟩

/-- **One meaning of CASM.** Accepted runs, honest answers and honest failures all agree, so
`Target.casm` is a machine of the library whose prover writes memory during the run. -/
theorem casm_level (abi : Abi P I) (view : View I O) (π : Prover P) :
    (abi.machine π).semantics.through (fun i bh => view i bh.2) = casm abi view π := by
  refine Source.Semantics.ext (fun _ => Iff.rfl) (fun b i o => ⟨?_, ?_⟩) (fun b i o => ⟨?_, ?_⟩)
    fun b i => ⟨?_, ?_⟩
  · rintro ⟨bh, ⟨w, s, n, ok, start, run⟩, rfl⟩
    cases w with
    | fixed l m =>
      obtain ⟨e, entry, rfl⟩ := start
      obtain ⟨⟨m', z⟩, play, acc, _, rfl⟩ :=
        trace_completes (plan := idle) (good := fun _ => True).mp run
      cases (plays_idle.mp play).1
      exact ⟨l, _, ok, e, n, z, entry, acc, rfl⟩
    | played l =>
      obtain ⟨e, entry, rfl⟩ := start
      exact (casm abi view π).honest_possible
        ⟨l, e, ok, entry, completes_iff.mpr ⟨n, bh, run, rfl⟩⟩
  · rintro ⟨l, m, total, e, n, z, entry, acc, rfl⟩
    exact ⟨([], result abi i m z), ⟨.fixed l m, ⟨e, 0, m, l.start e⟩, n, total, ⟨e, entry, rfl⟩,
      trace_completes (plan := idle) (good := fun _ => True).mpr
        ⟨⟨m, z⟩, plays_idle.mpr ⟨rfl, acc.run⟩, acc, trivial, rfl⟩⟩, rfl⟩
  · rintro ⟨bh, ⟨w, s, n, ok, start, run⟩, rfl⟩
    cases w with
    | fixed => exact ok.elim
    | played l =>
      obtain ⟨e, entry, rfl⟩ := start
      exact ⟨l, e, ok, entry, completes_iff.mpr ⟨n, bh, run, rfl⟩⟩
  · rintro ⟨l, e, ok, entry, done⟩
    obtain ⟨n, bh, run, rfl⟩ := completes_iff.mp done
    exact ⟨bh, ⟨.played l, _, n, ok, ⟨e, entry, rfl⟩, run⟩, rfl⟩
  · rintro ⟨w, ok, bad⟩
    cases w with
    | fixed => exact ok.elim
    | played l =>
      refine ⟨l, ok, bad.imp (fun no e entry => no _ ⟨e, entry, rfl⟩) ?_⟩
      rintro ⟨_, ⟨e, entry, rfl⟩, bad⟩
      refine ⟨e, entry, fun o done => bad ?_⟩
      obtain ⟨n, bh, run, _⟩ := completes_iff.mp done
      exact trace_determinate.settle run
  · rintro ⟨l, ok, bad⟩
    refine ⟨.played l, ok, bad.imp (fun no => ?_) ?_⟩
    · rintro s ⟨e, entry, _⟩
      exact no e entry
    · rintro ⟨e, entry, no⟩
      refine ⟨_, ⟨e, entry, rfl⟩, fun ⟨safe, fin⟩ => ?_⟩
      obtain ⟨n, bh, run⟩ := safe.completes fin
      exact no _ (completes_iff.mpr ⟨n, bh, run, rfl⟩)

/-! ## CASM with a fixed memory -/

/-- The run starts at an entry point of the artifact, in a frame of this layout. -/
def Enters (abi : Abi P I) (b : P) (i : I) (l : Layout) (e : Nat) (w : Placed) : Prop :=
  abi.entry b i e ∧ w.base = l.base ∧ w.start = l.start e

/-- HONEST ONLY. A memory that the staged prover left behind after a complete run. -/
def Left (abi : Abi P I) (π : Prover P) (b : P) (i : I) (w : Placed) : Prop :=
  ∃ l e n σ, l.Honest (abi.code b).length (abi.args i).length (abi.base i) ∧ Enters abi b i l e w ∧
    Plays (π b l.base) l.fin n (abi.begin b i l e) σ ∧ Accepts abi b i l e σ.mem n σ.reg ∧
    Neat abi i σ ∧ w.mem = σ.mem.fill

/-- `Target.casm` with the memory fixed before the run, as an instance of `casmMachine`. -/
def Abi.fixed (abi : Abi P I) (π : Prover P) : Machine P I Empty (Option (List Felt)) :=
  casmMachine abi.legal (fun b i w => (∀ a, (w.mem a).isSome) ∧ ∃ l e, Enters abi b i l e w)
    (Left abi π)
    (fun ⟨l, e, _, _, _, enter, _, _, _, eq⟩ => ⟨fun a => eq ▸ Memory.fill_total _ a, l, e, enter⟩)
    (fun _ _ _ _ => [])
    fun b i w z r => ∃ l e n, Enters abi b i l e w ∧ Accepts abi b i l e w.mem n z ∧
      r = result abi i w.mem z

private theorem word {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64)
    (h : Felt.ofNat' a = Felt.ofNat' c) : a = c := by
  have := congrArg Fin.val h
  have big : (2 : Nat) ^ 64 < PRIME := by rw [PRIME_eq]; decide
  rw [show (Felt.ofNat' a).val = a from (Felt.val_ofNat' a).trans (Nat.mod_eq_of_lt (by omega)),
    show (Felt.ofNat' c).val = c from (Felt.val_ofNat' c).trans (Nat.mod_eq_of_lt (by omega))] at this
  exact this

private theorem fixed_final {w : Placed} {z : Registers} {r r' : Option (List Felt)}
    (h : ((abi.fixed π).sys b i w).final z r) (g : ((abi.fixed π).sys b i w).final z r') :
    r = r' := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h
  obtain ⟨_, _, _, _, _, rfl⟩ := g
  rfl

private theorem fixed_determinate {w : Placed} : ((abi.fixed π).sys b i w).Determinate :=
  casm_determinate (fixed_final (π := π))

-- The library's run stops at accepted states, `Accepts` at the caller. The public return cell
-- makes these the same place.
private theorem fixed_completes {w : Placed} {n : Nat} {z : Registers} (enter : Enters abi b i l e w)
    (acc : Accepts abi b i l e w.mem n z) :
    ((abi.fixed π).sys b i w).Completes n w.start ([], result abi i w.mem z) := by
  have run : RunS w.mem (fun s => ¬ Halted (((abi.fixed π).sys b i w).final) s) n w.start z := by
    rw [enter.2.2]
    refine acc.run.mono fun x away => ?_
    rintro ⟨_, l', e', n', enter', acc', _⟩
    have fp : l'.fp = l.fp := congrArg Registers.fp (enter'.2.2.symm.trans enter.2.2)
    have ret := acc'.ret
    rw [fp, acc.ret] at ret
    have same := word acc.ok.caller.2.1 acc'.ok.caller.2.1 (Option.some.inj ret)
    exact away (acc'.done.trans same.symm)
  obtain ⟨es, steps⟩ := casm_runs (emit := fun _ => ([] : List Empty)).mpr run
  have none : es = [] := by cases es with
    | nil => rfl
    | cons e => exact e.elim
  subst none
  exact ⟨z, steps, l, e, n, enter, acc, rfl⟩

/-- **Accepted runs agree**, for every prover, so also for every dishonest one. -/
theorem fixed_possible (o : O) :
    ((abi.fixed π).semantics.through fun i bh => view i bh.2).possible b i o ↔
      (casm abi view π).possible b i o := by
  constructor
  · rintro ⟨_, ⟨w, _, _, ⟨total, _⟩, rfl, z, _, l, e, n, enter, acc, eq⟩, rfl⟩
    exact ⟨l, w.mem, total, e, n, z, enter.1, acc, congrArg (view i) eq⟩
  · rintro ⟨l, m, total, e, n, z, entry, acc, rfl⟩
    have enter : Enters abi b i l e ⟨m, l.base, l.start e⟩ := ⟨entry, rfl, rfl⟩
    exact ⟨_, ⟨⟨m, l.base, l.start e⟩, _, n, ⟨total, l, e, enter⟩, rfl,
      fixed_completes enter acc⟩, rfl⟩

private theorem left_completes {w : Placed} (h : Left abi π b i w) :
    ∃ l e n σ cells, l.Honest (abi.code b).length (abi.args i).length (abi.base i) ∧
      abi.entry b i e ∧ Plays (π b l.base) l.fin n (abi.begin b i l e) σ ∧
      Accepts abi b i l e σ.mem n σ.reg ∧ Tight σ.mem σ.reg (abi.base i) (abi.slot i) ∧
      result abi i σ.mem σ.reg = some cells ∧
      ((abi.fixed π).sys b i w).Completes n w.start ([], some cells) := by
  obtain ⟨l, e, n, σ, honest, enter, run, acc, ⟨tight, some⟩, eq⟩ := h
  obtain ⟨cells, read⟩ := Option.isSome_iff_exists.mp some
  have full : Accepts abi b i l e w.mem n σ.reg := eq ▸ acc.fill fun q hq => by
    obtain ⟨Q, own, _⟩ := tight q hq
    simp [own]
  have same : result abi i w.mem σ.reg = Option.some cells := by
    rw [eq]; exact stackRef_mono σ.mem.fill_le read
  exact ⟨l, e, n, σ, cells, honest, enter.1, run, acc, tight, read, same ▸ fixed_completes enter full⟩

/-- **Honest answers agree.** -/
theorem fixed_honest (o : O) :
    ((abi.fixed π).semantics.through fun i bh => view i bh.2).honest b i (some o) ↔
      (casm abi view π).honest b i (some o) := by
  constructor
  · rintro ⟨bh, ⟨w, _, n, left, rfl, run⟩, rfl⟩
    obtain ⟨l, e, k, σ, cells, honest, entry, play, acc, tight, read, done⟩ := left_completes left
    have eq : bh = ([], some cells) := fixed_determinate.unique run done
    exact ⟨l, e, honest, entry, k, σ, cells, play, acc, tight, read, by rw [eq]⟩
  · rintro ⟨l, e, honest, entry, n, σ, cells, play, acc, tight, read, rfl⟩
    have left : Left abi π b i ⟨σ.mem.fill, l.base, l.start e⟩ :=
      ⟨l, e, n, σ, honest, ⟨entry, rfl, rfl⟩, play, acc, ⟨tight, by simp [read]⟩, rfl⟩
    have full := acc.fill fun q hq => by
      obtain ⟨Q, own, _⟩ := tight q hq
      simp [own]
    have done := fixed_completes (π := π) (w := ⟨σ.mem.fill, l.base, l.start e⟩)
      ⟨entry, rfl, rfl⟩ full
    exact ⟨_, ⟨_, _, n, left, rfl, done⟩, by
      simp only [result, stackRef_mono σ.mem.fill_le (show (stackRef _).eval σ.mem _ = _ from read)]⟩

/-- **Honest failures do not.** A finished memory always runs, so with it no prover ever gets
stuck. This is why the staged prover is the definition. -/
theorem fixed_never_fails : ¬ (abi.fixed π).semantics.honest b i none := by
  rintro ⟨w, left, none | ⟨_, rfl, bad⟩⟩
  · exact none _ rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, done⟩ := left_completes left
    exact bad (fixed_determinate.settle done)

/-- A claim about the staged prover gives the claim with fixed memories. The converse fails
(`Controls.fixed_hides`). -/
theorem fixed_of_staged {Q : Type} {s : Source.Semantics Q I O} {a : Q}
    (h : Source.Preserves s (casm abi view π) a b) :
    Source.Preserves s ((abi.fixed π).semantics.through fun i bh => view i bh.2) a b where
  source := h.source
  legal := h.legal
  safe _ := fixed_never_fails
  reflect i o run := h.reflect i o ((fixed_possible o).mp run)
  realize i o run := (fixed_honest o).mpr (h.realize i o run)

end Bridge

end HairyCairoSpec.Target
