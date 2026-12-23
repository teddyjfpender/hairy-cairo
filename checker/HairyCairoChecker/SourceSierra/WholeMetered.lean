import HairyCairoChecker.SourceSierra.EndToEnd
import HairyCairoChecker.SourceSierra.Report

/-!
# From Cairo source bytes to CASM with a gas counter

`Metered` (chapter 21) says that every accepted CASM run is a run of the Sierra program, when the
counter has headroom. `ValidatedMetered` says that every Sierra run shows the source. Together:
every accepted run returns what the source returns, or it panics (`WholeMetered.soundOnly`).

**The claim hides the words of a panic, so it cannot tell a user panic from a run out of gas.** It
allows a panic with any words for each call where the source panics or reaches a gas site, also if the
source returns a value there (`panic_allowed`, `Controls.any_panic`). The words are exact only in
`ValidatedMetered`, which is about Sierra. The claim is `SoundOnly`: it does not say that a run exists.
The headroom is a premise of the statement. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.EndToEnd HairyCairoSpec.SourceSierra HairyCairoSpec.Target
open HairyCairoChecker.V1.Target
open Lean (Json)

variable {Q R : Type} {src : ByteArray} {p : V1.Sierra} {costs : Gas.Costs} {casm : V1.Casm}

theorem splitBy_flatten {α : Type} : ∀ vs : List (List α),
    Sierra.splitBy (vs.map List.length) vs.flatten = vs
  | [] => rfl
  | v :: vs => by
    simp only [List.map_cons, List.flatten_cons, Sierra.splitBy, List.take_left, List.drop_left,
      splitBy_flatten vs]

/-- **The comparison of Sierra results gives the comparison of cells.** -/
theorem Reads.metered {full : Prop} {i : Input p} {heap : Sierra.Heap} {vs : List Sierra.Value}
    {o : EndToEnd.Outcome} (sizes : vs.map List.length = widths p i.f)
    (h : Reads full p .family i.f heap vs o) : meteredView p i (some vs.flatten) = blur o := by
  simp only [meteredView, ← sizes, splitBy_flatten]
  cases h with
  | returned zero =>
    rw [zero, ite_eq_right (by decide +kernel)]
    rfl
  | panicked _ one => rw [one]; rfl

/-- The headroom of a call. -/
def Roomy {A : Target.Artifact} (rates : Charged.Pricing p A.md) (k : Funded.Policy)
    {table : List (Nat × Nat)} (L : MeteredLink p src table) (j : MeteredCall src) : Prop :=
  Math.Charged.Admits (headroom rates k (L.place j).f) (Refine.Charged.counter (L.place j).args)

/-- The platform for calls that are given in source values. -/
abbrev meteredCalls (p : V1.Sierra) {table : List (Nat × Nat)} (L : MeteredLink p src table) :
    Abi Target.Artifact (MeteredCall src) := acomap (abi p) L.place

/-- A call with an empty counter and its Sierra function, whose counter is the second parameter. It
shows that the headroom premise can be met. -/
def SomeRoom {A : Target.Artifact} (rates : Charged.Pricing p A.md) (k : Funded.Policy)
    (src : ByteArray) (table : List (Nat × Nat)) (i : Cairo.Invocation) : Prop :=
  (∃ P, Cairo.read src = .ok P ∧ P.admits .metered i = true) ∧ i.gas = 0 ∧
    ∃ n f t, table.lookup i.entry = some n ∧ p.funcs[n]? = some f ∧
      (f.params.map Prod.snd)[1]? = some t ∧ isRc p t = false ∧ isGas p t = true ∧
      headroom rates k f < 2 ^ 64

theorem SomeRoom.roomy {A : Target.Artifact} {rates : Charged.Pricing p A.md} {k : Funded.Policy}
    {table : List (Nat × Nat)} {i : Cairo.Invocation} (h : SomeRoom rates k src table i)
    (L : MeteredLink p src table) : ∃ j, Roomy rates k L j := by
  obtain ⟨adm, empty, n, f, t, look, found, second, plain, gas, room⟩ := h
  let j : MeteredCall src := ⟨⟨i, adm⟩, 0, by decide⟩
  refine ⟨j, ?_⟩
  obtain ⟨m, a, b⟩ := L.entry j
  cases a.symm.trans look
  have same : (L.place j).f = f := Option.some.inj (b.symm.trans found)
  have cell := L.gas j 1 t (by rw [same]; exact second) plain gas
  have zero : Refine.Charged.counter (L.place j).args = 0 := by
    simp only [Refine.Charged.counter, cell, Option.getD_some, show j.1.1.gas = 0 from empty]
    rfl
  simp only [Roomy, zero, same, Math.Charged.Admits, Nat.zero_add]
  exact room

/-- What an ending of a metered run looks like. -/
theorem metered_settled {j : MeteredCall src} {o : EndToEnd.Outcome}
    (h : (sourceMetered src).possible src j o) : (blur o).Settled := by
  obtain ⟨_, P, _, x, g, ends, rfl⟩ := h
  rcases ends with ⟨free, no⟩ | ⟨rfl, _⟩
  · have := free.free
    cases x with
    | returned => exact ⟨trivial, rfl⟩
    | panicked => trivial
    | outOfGas => trivial
    | refused => exact absurd rfl this.1
    | diverged => exact absurd rfl no
  · trivial

/-- **When the composed claim allows a panic**: the source panics without a gas limit, or it reaches a
gas site. The words `w` and the counter `g` do not matter. So for a call that reaches a gas site the
claim allows a wrong panic, although the source may return a value. -/
theorem panic_allowed {j : MeteredCall src} {P : Cairo.Program} (r : Cairo.read src = .ok P)
    (w : List Felt) (g : Nat) :
    ((sourceMetered src).map blur).possible src j (blur ⟨.panicked w, g⟩) ↔
      (∃ v, Cairo.Behaves P .free j.1.1 (some (.panicked v))) ∨
        ∃ k, Cairo.Behaves P (stopAt k) j.1.1 (some .outOfGas) := by
  constructor
  · rintro ⟨_, ⟨_, Q, q, x, n, ends, rfl⟩, same⟩
    rw [r] at q; cases q
    rcases ends with ⟨free, no⟩ | ⟨_, k, out⟩
    · have := free.free
      cases x with
      | panicked v => exact .inl ⟨v, free⟩
      | returned => cases same
      | outOfGas => exact absurd rfl this.2
      | refused => exact absurd rfl this.1
      | diverged => exact absurd rfl no
    · exact .inr ⟨k, out⟩
  · rintro (⟨v, free⟩ | ⟨k, out⟩)
    · exact ⟨_, ⟨rfl, P, r, _, g, .inl ⟨free, nofun⟩, rfl⟩, rfl⟩
    · exact ⟨_, ⟨rfl, P, r, _, g, .inr ⟨rfl, k, out⟩, rfl⟩, rfl⟩

/-- **From source bytes to every accepted CASM run, with a gas counter.** Read it with
`panic_allowed`. -/
theorem ValidatedMetered.soundOnly {A : Target.Artifact} {rates : Charged.Pricing p A.md}
    {k : Funded.Policy} {table : List (Nat × Nat)} {i : Cairo.Invocation} (h : Metered p A rates k)
    (v : ValidatedMetered p A.md src table) (some_ : SomeRoom rates k src table i)
    (H : Interface (MeteredCall src) Q R) :
    ∃ L : MeteredLink p src table, SoundOnly H atMost Blurred.Settled
      (tariff ((sourceMetered src).map blur) fun _ _ => 2 ^ 48)
      (platform (meteredCalls p L) (fun j => meteredView p (L.place j)) anywhere)
      (Roomy rates k L) src A := by
  obtain ⟨_, L, follows, _⟩ := v
  have shows : ∀ j o, (sierra (Target.meaning p) (meteredView p)).possible rates.table (L.place j) o →
      ((sourceMetered src).map blur).possible src j o := by
    rintro j _ ⟨G, vs, run, rfl⟩
    have run : Refine.Returns ((Target.meaning p).code rates.table) G (L.place j).f.entry
        (Refine.Env.ofList ((L.place j).f.params.map Prod.fst) (L.place j).args) vs := run
    rw [(priced rates).code] at run
    obtain ⟨sizes, o, possible, reads⟩ := follows False j G vs (recorded_runs run)
    exact ⟨o, possible, (reads.metered sizes).symm⟩
  have readable : ((sourceMetered src).map blur).admissible src :=
    ⟨rfl, some_.1.imp fun _ h => h.1⟩
  refine ⟨L, sound_everywhere (π := prover p) readable
    (checkComplete_ok h.gate.complete) (some_.roomy L) (fun j room => ?_)
    (fun j o room run => ?_) (Paced.short _ _) ?_ H⟩
  · obtain ⟨⟨o, run⟩, _⟩ := h.settles (meteredView p) (L.place j) room
    exact ⟨o, shows j o run⟩
  · rw [← casm_comap (abi p) (meteredView p) (prover p) L.place] at run
    exact shows j o (h.reflect (meteredView p) (prover p) (L.place j) room o run)
  · rintro j _ _ ⟨o, possible, rfl⟩
    exact metered_settled possible

/-! ## Deciding the premises -/

/-- An accepted source file with its compiled program and gas amounts, and the proofs for both
parts. -/
structure WholeMetered (src : ByteArray) (p : V1.Sierra) (casm : V1.Casm) where
  /-- The CASM with the data of its certificate. -/
  A : Target.Artifact
  /-- It is the given CASM. -/
  same : A.casm = casm
  /-- The solved prices. -/
  rates : Charged.Pricing p A.md
  /-- Which headroom the class needs. -/
  k : Funded.Policy
  /-- Source and Sierra positions of the functions. -/
  table : List (Nat × Nat)
  /-- The part from Sierra to CASM. -/
  low : Metered p A rates k
  /-- The part from the source to Sierra. -/
  valid : ValidatedMetered p A.md src table
  /-- A call that the claim speaks about. -/
  one : Cairo.Invocation
  /-- It has its headroom. -/
  room : SomeRoom rates k src table one

/-- **What an accepted metered file means**, for calls with headroom. The words of a panic are not in
it (`panic_allowed`). -/
theorem WholeMetered.soundOnly (w : WholeMetered src p casm) (H : Interface (MeteredCall src) Q R) :
    ∃ L : MeteredLink p src w.table, SoundOnly H atMost Blurred.Settled
      (tariff ((sourceMetered src).map blur) fun _ _ => 2 ^ 48)
      (platform (meteredCalls p L) (fun j => meteredView p (L.place j)) anywhere)
      (Roomy w.rates w.k L) src w.A :=
  w.valid.soundOnly w.low w.room H

/-- Decides `SomeRoom` for some entry. -/
def findRoom {A : Target.Artifact} (rates : Charged.Pricing p A.md) (k : Funded.Policy)
    (src : ByteArray) (table : List (Nat × Nat)) :
    Except String { i // SomeRoom rates k src table i } :=
  match r : Cairo.read src with
  | .error _ => .error "the source reader refuses the file"
  | .ok P =>
    let try_ := fun (x : Cairo.Decl × Nat) => (do
      let args ← samples x.1.args
      let refs ← samples x.1.refs
      let i : Cairo.Invocation := { entry := x.2, args, refs }
      if adm : P.admits .metered i = true ∧ i.gas = 0 then
        match l : table.lookup i.entry with
        | none => none
        | some n => match g : p.funcs[n]? with
          | none => none
          | some f => match s : (f.params.map Prod.snd)[1]? with
            | none => none
            | some t =>
              if ok : isRc p t = false ∧ isGas p t = true ∧ headroom rates k f < 2 ^ 64 then
                some ⟨i, ⟨P, r, adm.1⟩, adm.2, n, f, t, l, g, s, ok⟩
              else none
      else none : Option { i // SomeRoom rates k src table i })
    match P.zipIdx.findSome? try_ with
    | some x => .ok x
    | none => .error "no entry with a gas counter and headroom"

/-- Decides the premises. `table` is part of the claim, and `roles` is not trusted. -/
def acceptWholeMetered (src : ByteArray) (p : V1.Sierra) (costs : Gas.Costs) (casm : V1.Casm)
    (cert : Cert) (digest : String) (table : List (Nat × Nat)) (roles : List (Nat × Role)) :
    Except String (WholeMetered src p casm) := do
  let md ← match gasOf p costs with
    | .ok md => pure md
    | .error e => throw s!"{e}"
  let rates ← Charged.price p md costs digest
  let ⟨(k, report), low⟩ ← enrollMetered p casm cert md rates
  let ⟨valid⟩ ← checkMetered p md src table roles
  let A : Target.Artifact := ⟨casm, cert, md, report⟩
  let ⟨one, room⟩ ← findRoom (A := A) rates k src table
  return ⟨A, rfl, rates, k, table, low, valid, one, room⟩

/-- The report. -/
def WholeMetered.json (w : WholeMetered src p casm) : Json :=
  let names := match Cairo.readFile src with
    | .ok (names, _) => names
    | .error _ => []
  let room := w.table.filterMap fun (e, n) => (p.funcs[n]?).map fun f =>
    ((names[e]?).getD s!"{e}", Json.num (headroom w.rates w.k f))
  Json.mkObj [("result", .str "accepted"),
    ("claim", .str "HairyCairoChecker.V1.SourceSierra.WholeMetered.soundOnly"),
    ("policy", .str "sound-only"), ("headroom", .mkObj room),
    ("table", .arr (w.table.map fun (e, k) => Json.arr #[.num e, .num k]).toArray)]

end HairyCairoChecker.V1.SourceSierra
