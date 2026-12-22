import HairyCairoSpec.EndToEnd.Arrival
import HairyCairoSpec.EndToEnd.Open
import HairyCairoSpec.Refine.Dynamic

/-!
# The end-to-end statement

`Correct` is the claim a deployer reads: against every host that respects the interface, every
accepted run of the artifact shows a behaviour of the source at an allowed cost, and at every
input and placement an accepted run exists. `EndToEnd` is the form a receipt proves and that
composes with earlier passes. `EndToEnd.correct` and `Correct.endToEnd` relate the two.

Every memory counts, so no hint and no honest prover is assumed. The premises about the outside
world are the interface `A`, the `rules` of the platform, and that `Casm.Step` describes the machine
(`Accepts`). See docs/spec/19-end-to-end.md.
-/

namespace HairyCairoSpec.EndToEnd

open HairyCairoSpec.Source HairyCairoSpec.Casm

/-- The execution system, fixed by the verifier's profile and never by a compiler. `P` is the
artifact, `I` the invocation, `O` the outcome, `K` the resources a program cannot read and `L`
a placement in memory. Chapter 19 states for each field who enforces it. -/
structure Platform (P I Q R O K L : Type) where
  /-- Static rules for artifacts. -/
  admissible : P → Prop
  /-- Invocations the host turns away before the first step, with the outcome it reports. -/
  refuses : P → I → Option (O × K)
  /-- Placements the loader may choose. The theorem covers all of them. -/
  fits : P → I → L → Prop
  /-- Entry registers. -/
  start : P → I → L → Registers
  /-- All cells whose content is public at the start: code, the return instruction after it, the
  price pointer, arguments and the saved frame. -/
  cells : P → I → L → List (Nat × Felt)
  /-- The final program counter. -/
  halt : L → Nat
  /-- Facts the proof system enforces for every prover, given the step count and the final
  registers. Each clause is an assumption, and one that is too strong hides provers. -/
  rules : P → I → L → Memory → Nat → Registers → Prop
  /-- What an accepted run shows, from its memory, step count and final registers. It is total:
  unreadable data must become a malformed outcome. -/
  read : P → I → L → Memory → Nat → Registers → Trace Q R × O × K

variable {P P' P'' I Q R O K L : Type}

/-- An accepted run: `Casm.Step` leads to `t` in `n` steps, with the public cells and the rules. Memory is total, as in the AIR. `RunS.fill` extends any partial run.

This is weaker than acceptance by the AIR. `Casm.Step` has no successor for a wrapped address or a
malformed instruction, and the AIR may have one. A claim says nothing about such proofs, unless a
platform excludes them (chapter 19, section 19.7). -/
structure Accepts (m : Platform P I Q R O K L) (b : P) (i : I) (l : L) (mem : Memory) (n : Nat)
    (t : Registers) : Prop where
  /-- Every cell has some value. -/
  total : ∀ a, (mem a).isSome
  /-- Public cells hold their public values. -/
  loaded : ∀ c ∈ m.cells b i l, mem c.1 = some c.2
  /-- The run stops when it first reaches the final program counter. -/
  run : RunS mem (fun x => x.pc ≠ m.halt l) n (m.start b i l) t
  /-- It does reach it. -/
  halted : t.pc = m.halt l
  /-- The enforced facts hold. -/
  rules : m.rules b i l mem n t

/-- What an invocation shows under one memory. -/
inductive Shows (m : Platform P I Q R O K L) (b : P) (i : I) (l : L) (mem : Memory) :
    Trace Q R → O → K → Prop where
  /-- The host turned it away. The memory plays no part. -/
  | refused {o k} : m.refuses b i = some (o, k) → Shows m b i l mem [] o k
  /-- An accepted run, as the verifier's reader sees it. -/
  | ran {n t tr o k} : m.refuses b i = none → Accepts m b i l mem n t →
      m.read b i l mem n t = (tr, o, k) → Shows m b i l mem tr o k

/-- One memory at one placement shows one thing. -/
theorem Shows.unique {m : Platform P I Q R O K L} {b : P} {i : I} {l : L} {mem : Memory}
    {tr tr' : Trace Q R} {o o' : O} {k k' : K} (h : Shows m b i l mem tr o k)
    (g : Shows m b i l mem tr' o' k') : tr = tr' ∧ o = o' ∧ k = k' := by
  cases h with
  | refused x =>
    cases g with
    | refused y => cases x.symm.trans y; exact ⟨rfl, rfl, rfl⟩
    | ran y => cases x.symm.trans y
  | ran x acc eq =>
    cases g with
    | refused y => cases x.symm.trans y
    | ran _ acc' eq' =>
      obtain ⟨rfl, rfl⟩ := acc.run.arrival_unique acc.halted acc'.run acc'.halted
      cases eq.symm.trans eq'
      exact ⟨rfl, rfl, rfl⟩

/-- HONEST ONLY. A prover: the memory it commits to, given the host. -/
abbrev Prover (P I Q R L : Type) := P → I → L → Env Q R → Memory

/-- A platform as an open component. `accepts` ranges over all placements and memories. The
prover `w` occurs only in `honest`, where a memory that shows nothing counts as stuck. -/
def Platform.component (m : Platform P I Q R O K L) (w : Prover P I Q R L) :
    Component P I Q R O where
  admissible b := m.admissible b ∧ ∀ i, ∃ l, m.fits b i l
  accepts b i tr o := ∃ l mem k, m.fits b i l ∧ Shows m b i l mem tr o k
  honest b i e
    | some y => ∃ l k, m.fits b i l ∧ Shows m b i l (w b i l e) y.1 y.2 k ∧ Follows e [] y.1
    | none => ∃ l, m.fits b i l ∧ ¬ ∃ tr o k, Shows m b i l (w b i l e) tr o k ∧ Follows e [] tr
  honest_accepts := fun ⟨l, k, f, h, _⟩ => ⟨l, _, k, f, h⟩
  honest_follows := fun ⟨_, _, _, _, h⟩ => h

variable {s : Component P I Q R O} {s' : Component P' I Q R O}
  {A : Interface I Q R} {rel : I → K → K → Prop} {fine : O → Prop}

/-- What a receipt proves, and what composes.

**Restriction.** `observe` asks for one prover that realises every source behaviour, and a prover
fixes one memory for each placement. A source with more behaviours at one input and host than there
are placements therefore has no `EndToEnd`, even if `Correct` holds (`EndToEnd.one_behaviour`). The
form is meant for sources with one behaviour against each host, for which both claims are equivalent
(`Correct.endToEnd`). For other sources use `Correct` and `Correct.compose`. -/
structure EndToEnd (A : Interface I Q R) (rel : I → K → K → Prop) (fine : O → Prop)
    {s : Component P I Q R O} (src : Meter s K) (m : Platform P' I Q R O K L)
    (a : P) (b : P') : Prop where
  /-- Exact preservation of behaviours, realised by some prover. -/
  observe : ∃ w, Refines A s (m.component w) a b
  /-- Every accepted run costs what the source allows. -/
  resources : ∀ {i l mem tr o k}, A.Conforms i [] tr → m.fits b i l → Shows m b i l mem tr o k →
    ∃ j, src.cost a i tr o j ∧ rel i k j
  /-- The source itself never diverges and has no malformed outcome. -/
  settles : ∀ {i tr o}, A.Conforms i [] tr → s.accepts a i tr o → fine o

/-- **The end-to-end claim**, as a deployer reads it. -/
structure Correct (A : Interface I Q R) (rel : I → K → K → Prop) (fine : O → Prop)
    {s : Component P I Q R O} (src : Meter s K) (m : Platform P' I Q R O K L)
    (a : P) (b : P') : Prop where
  /-- Source and artifact are legal, some invocation exists, and each has a placement. -/
  real : s.admissible a ∧ m.admissible b ∧ Nonempty I ∧ ∀ i, ∃ l, m.fits b i l
  /-- Whatever any prover shows is a settled source behaviour at an allowed cost. -/
  sound : ∀ {i l mem tr o k}, A.Conforms i [] tr → m.fits b i l → Shows m b i l mem tr o k →
    fine o ∧ ∃ j, src.cost a i tr o j ∧ rel i k j
  /-- Against every allowed host, at every placement, some memory is accepted. -/
  provable : ∀ {i l e}, A.Meets i e → m.fits b i l →
    ∃ mem tr o k, Shows m b i l mem tr o k ∧ Follows e [] tr

variable {src : Meter s K} {src' : Meter s' K} {m : Platform P' I Q R O K L} {a : P} {b : P'}

/-- A receipt implies the readable claim. -/
theorem EndToEnd.correct (h : EndToEnd A rel fine src m a b) : Correct A rel fine src m a b := by
  obtain ⟨w, r⟩ := h.observe
  refine ⟨⟨r.source.legal, r.legal.1, r.source.inhabited.elim fun x => ⟨x.1.1⟩, r.legal.2⟩, ?_, ?_⟩
  · intro i l mem tr o k c f run
    obtain ⟨j, cost, x⟩ := h.resources c f run
    exact ⟨h.settles c (src.exact.mpr ⟨j, cost⟩), j, cost, x⟩
  · intro i l e meets f
    apply Classical.byContradiction
    intro no
    exact r.safe ⟨(i, e), meets⟩ ⟨l, f, fun ⟨tr, o, k, x⟩ => no ⟨_, tr, o, k, x⟩⟩

/-- The restriction of `EndToEnd`: with one placement, the source has one behaviour at each input
against each host. `Correct` does not imply this. -/
theorem EndToEnd.one_behaviour (h : EndToEnd A rel fine src m a b) (x : A.Input)
    (one : ∀ l l', m.fits b x.1.1 l → m.fits b x.1.1 l' → l = l') {y z : Trace Q R × O}
    (hy : (s.under A).possible a x y) (hz : (s.under A).possible a x z) : y = z := by
  obtain ⟨w, r⟩ := h.observe
  obtain ⟨l, _, f, run, _⟩ := r.realize x y hy
  obtain ⟨l', _, f', run', _⟩ := r.realize x z hz
  cases one l l' f f'
  obtain ⟨p, q, -⟩ := run.unique run'
  exact Prod.ext p q

/-- Nothing is lost for a defined source with one behaviour against each host. `trees_unique`
supplies `det` for sources given as trees. -/
theorem Correct.endToEnd (h : Correct A rel fine src m a b) (d : Defined (s.under A) a)
    (det : ∀ x y z, (s.under A).possible a x y → (s.under A).possible a x z → y = z) :
    EndToEnd A rel fine src m a b := by
  classical
  let w : Prover P' I Q R L := fun b i l e =>
    if x : ∃ mem tr o k, Shows m b i l mem tr o k ∧ Follows e [] tr then x.choose else fun _ => none
  have good : ∀ {i l e}, A.Meets i e → m.fits b i l →
      ∃ tr o k, Shows m b i l (w b i l e) tr o k ∧ Follows e [] tr := by
    intro i l e me f
    have x := h.provable me f
    simp only [w, dite_eq_left x]
    exact x.choose_spec
  have back : ∀ (x : A.Input) {l mem tr o k}, m.fits b x.1.1 l → Shows m b x.1.1 l mem tr o k →
      Follows x.1.2 [] tr → (s.under A).possible a x (tr, o) := by
    intro x l mem tr o k f run fol
    obtain ⟨_, j, c, _⟩ := h.sound (Interface.conforms_of_follows x.2 fol) f run
    exact ⟨src.exact.mpr ⟨j, c⟩, fol⟩
  refine ⟨⟨w, d, ⟨h.real.2.1, h.real.2.2.2⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro x ⟨l, f, no⟩
    exact no (good x.2 f)
  · rintro x y ⟨⟨l, mem, k, f, run⟩, fol⟩
    exact back x f run fol
  · intro x y ho
    obtain ⟨l, f⟩ := h.real.2.2.2 x.1.1
    obtain ⟨tr, o, k, run, fol⟩ := good x.2 f
    cases det x _ _ ho (back x f run fol)
    exact ⟨l, k, f, run, fol⟩
  · intro i l mem tr o k c f run
    exact (h.sound c f run).2
  · intro i tr o c run
    obtain ⟨e, me, fol⟩ := Interface.cover c
    obtain ⟨l, f⟩ := h.real.2.2.2 i
    obtain ⟨tr', o', k, run', fol'⟩ := good me f
    cases det ⟨(i, e), me⟩ (tr, o) (tr', o') ⟨run, fol⟩ (back ⟨(i, e), me⟩ f run' fol')
    exact (h.sound (Interface.conforms_of_follows me fol') f run').1

/-- **Vertical composition.** Any earlier pass in front of a receipt gives a receipt: behaviours,
progress, costs and settled endings all carry over. The passes may relate costs differently. -/
theorem EndToEnd.compose {m : Platform P'' I Q R O K L} {c : P''} {up low : I → K → K → Prop}
    (le : ∀ i x y z, low i x y → up i y z → rel i x z) (pass : Pass A up src src' a b)
    (h : EndToEnd A low fine src' m b c) : EndToEnd A rel fine src m a c := by
  obtain ⟨w, r⟩ := h.observe
  refine ⟨⟨w, pass.observe.trans r⟩, ?_, ?_⟩
  · intro i l mem t o k con f run
    obtain ⟨j, x, y⟩ := h.resources con f run
    obtain ⟨j', x', y'⟩ := pass.resources i t o j con x
    exact ⟨j', x', le _ _ _ _ y y'⟩
  · intro i t o con run
    obtain ⟨e, _, x⟩ := pass.observe.realize_trace con run
    exact h.settles con (s'.honest_accepts x)

/-- The readable claim composes as well, for sources with any number of behaviours. That an
accepted run exists at every input is a fact about the artifact, so the pass keeps it. -/
theorem Correct.compose {m : Platform P'' I Q R O K L} {c : P''} {up low : I → K → K → Prop}
    (le : ∀ i x y z, low i x y → up i y z → rel i x z) (pass : Pass A up src src' a b)
    (h : Correct A low fine src' m b c) : Correct A rel fine src m a c := by
  refine ⟨⟨pass.observe.source.legal, h.real.2⟩, ?_, h.provable⟩
  intro i l mem t o k con f run
  obtain ⟨good, j, x, y⟩ := h.sound con f run
  obtain ⟨j', x', y'⟩ := pass.resources i t o j con x
  exact ⟨good, j', x', le _ _ _ _ y y'⟩

/-- A receipt also holds for a stricter host, a looser cost relation and a larger set of endings.
None of the three may be moved the other way. -/
theorem EndToEnd.weaken {B : Interface I Q R} {rel' : I → K → K → Prop} {fine' : O → Prop}
    (h : EndToEnd A rel fine src m a b) (hosts : ∀ i h q r, B.ok i h q r → A.ok i h q r)
    (costs : ∀ i k j, rel i k j → rel' i k j) (ends : ∀ o, fine o → fine' o) :
    EndToEnd B rel' fine' src m a b := by
  obtain ⟨w, r⟩ := h.observe
  refine ⟨⟨w, r.strengthen (r.source.inhabited.elim fun x => ⟨x.1.1⟩) hosts⟩, ?_, ?_⟩
  · intro i l mem t o k con f run
    obtain ⟨j, x, y⟩ := h.resources (con.mono (hosts i)) f run
    exact ⟨j, x, costs _ _ _ y⟩
  · exact fun con run => ends _ (h.settles (con.mono (hosts _)) run)

/-- Provability of every run: against every allowed host, at every input and placement, an
accepted run exists and its outcome is settled. By `sound` no accepted run is anything else. -/
theorem Correct.ends (h : Correct A rel fine src m a b) {i l e} (me : A.Meets i e)
    (f : m.fits b i l) : ∃ mem tr o k, Shows m b i l mem tr o k ∧ Follows e [] tr ∧ fine o := by
  obtain ⟨mem, tr, o, k, x, y⟩ := h.provable me f
  exact ⟨mem, tr, o, k, x, y, (h.sound (Interface.conforms_of_follows me y) f x).1⟩

/-- What the host turns away, the source turns away with the same outcome. An artifact that
drops an entry point is therefore refused. -/
theorem Correct.refusal (h : Correct A rel fine src m a b) {i o k}
    (no : m.refuses b i = some (o, k)) : s.accepts a i [] o := by
  obtain ⟨l, f⟩ := h.real.2.2.2 i
  obtain ⟨_, j, c, _⟩ := h.sound (mem := fun _ => none) (tr := []) trivial f (.refused no)
  exact src.exact.mpr ⟨j, c⟩

/-- Each kind of invocation can reach a wanted outcome. A receipt prints this next to its
tariff, because a source that always runs out of gas is refined by an artifact that does. -/
def Reaches (A : Interface I Q R) (s : Component P I Q R O) (a : P) {J : Type}
    (kind : J → I → Prop) (good : O → Prop) : Prop :=
  ∀ j, ∃ i tr o, kind j i ∧ A.Conforms i [] tr ∧ s.accepts a i tr o ∧ good o

/-- The artifact then reaches it too. -/
theorem EndToEnd.reaches (h : EndToEnd A rel fine src m a b) {J : Type} {kind : J → I → Prop}
    {good : O → Prop} (r : Reaches A s a kind good) (j : J) :
    ∃ i l mem tr o k, kind j i ∧ m.fits b i l ∧ Shows m b i l mem tr o k ∧ good o := by
  obtain ⟨i, tr, o, x, c, run, g⟩ := r j
  obtain ⟨w, p⟩ := h.observe
  obtain ⟨e, _, l, k, f, y, _⟩ := p.realize_trace c run
  exact ⟨i, l, _, tr, o, k, x, f, y, g⟩

end HairyCairoSpec.EndToEnd
