import HairyCairoChecker.Target.Contain
import HairyCairoChecker.Target.Sierra

/-! # Soundness for every accepted memory

The adversarial half of `Whole`: whatever an accepted run shows, on any memory and placement, a
Sierra run of the same call shows it too. Calls, recursion and panics are included.

The backend theorem alone gives a Sierra return **or** an ill-typed Sierra run
(`Contained.returns_or_illTyped`). `Answers` is what a typing gate proves about one Sierra call. It
excludes the second case, so `Contained.reflect` has no such alternative.

`Covered` is the class for the semantic gate, and `enroll` decides it. The metered class is in
`Target/Metered`.
-/

namespace HairyCairoChecker.V1.Target

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Target HairyCairoChecker.V1.Flow

variable {p : V1.Sierra} {table : Gas.Costs} {A : Artifact} {mode : Semantic.Mode} {O : Type} {i : Input p} {l : Layout}
  {e n : Nat} {m : Memory} {z : Registers}

/-- What the backend theorem gives without any typing: the run shows a Sierra return, or some
Sierra run is ill-typed. Then nothing is known about the cells. -/
theorem Contained.returns_or_illTyped (h : Contained p A) (acc : Accepts (abi p) A i l e m n z)
    (entry : (abi p).entry A i e) (total : ∀ a, (m a).isSome)
    (sizes : p.sizesOf (i.f.params.map Prod.snd) = .ok (i.args.map List.length)) :
    let H : RunContext := ⟨m, l.base + A.casm.bytecode.toList.length⟩
    let env := Refine.Env.ofList (i.f.params.map Prod.fst) i.args
    (∃ vs, Returns (strictMeaning p A.md) H i.f.entry env vs ∧
      (stackRef vs.flatten.length).eval m z = some vs.flatten) ∨
    IllTyped (strictMeaning p A.md) H i.f.entry env := by
  obtain ⟨u, run, rfl⟩ := h.backend acc entry total sizes
  obtain ⟨_, start, pc⟩ := run.entry
  obtain ⟨_, _, steps, ap, rc⟩ := run.trace
  rcases check_sound p A.casm A.cert A.md A.report h.checked h.complete i.f _ start i.args sizes m
      l.base _ u _ run.loaded run.bound total pc run.frame run.params _ steps run.ret run.fp ap rc with
    ⟨vs, ret, stack, _⟩ | bad
  · exact .inl ⟨vs, ret, by rw [stackRef_eval_ap (s := u) (t := ⟨l.fin, u.ap, l.old⟩) rfl]; exact stack⟩
  · exact .inr bad

/-- What a typing gate proves about one Sierra call, with no premise about CASM: every path is
typed and ends, and the returns are exactly the values of `render`. The argument of `render` is the
address of a panic payload. -/
structure Answers (p : V1.Sierra) (md : Meta) (i : Input p) (render : Felt → List Sierra.Value) :
    Prop where
  /-- Declared sizes of the arguments. -/
  sizes : p.sizesOf (i.f.params.map Prod.snd) = .ok (i.args.map List.length)
  /-- In every context, each path keeps the preconditions and returns. -/
  paths : ∀ H, AllPaths (strictMeaning p md) H i.f.entry
    (Refine.Env.ofList (i.f.params.map Prod.fst) i.args)
  /-- All returns, in every context. -/
  exact : ∀ H vs, Returns (strictMeaning p md) H i.f.entry
    (Refine.Env.ofList (i.f.params.map Prod.fst) i.args) vs ↔ ∃ x, vs = render x
  /-- Declared sizes of the results. -/
  shape : ∀ x, (render x).map List.length = widths p i.f

variable {render : Felt → List Sierra.Value}

/-- **An accepted run returns the cells of a Sierra answer.** The caller may read them after the
frame is gone, because `ret` keeps `ap`. -/
theorem Contained.cells (h : Contained p A) (a : Answers p A.md i render)
    (acc : Accepts (abi p) A i l e m n z) (entry : (abi p).entry A i e) (total : ∀ a, (m a).isSome) :
    ∃ x, result (abi p) i m z = some (render x).flatten := by
  rcases h.returns_or_illTyped acc entry total a.sizes with ⟨vs, ret, stack⟩ | bad
  · obtain ⟨x, rfl⟩ := (a.exact _ _).mp ret
    have width : (abi p).width i = (render x).flatten.length := by
      rw [List.length_flatten, a.shape x]; rfl
    exact ⟨x, by rw [result, width]; exact stack⟩
  · exact absurd bad (a.paths _).safe

/-- **Backward preservation at one input.** Everything that an accepted run shows, for any memory,
hints and placement, is shown by a Sierra run of the same call. It holds for every view, so no
choice of observation can hide a difference. The prover `π` plays no part. -/
theorem Contained.reflect (h : Contained p A) (priced : Priced p table A) (a : Answers p A.md i render) (view : View (Input p) O)
    (π : Prover Artifact) (o : O) (run : (casm (abi p) view π).possible A i o) :
    (sierra (meaning p) view).possible table i o := by
  obtain ⟨l, m, total, e, n, z, entry, acc, rfl⟩ := run
  obtain ⟨x, read⟩ := h.cells a acc entry total
  exact ⟨⟨m, 0⟩, _, priced.code ▸ (a.exact _ _).mpr ⟨x, rfl⟩, by rw [read]⟩

/-- The Sierra call has an answer and cannot fail. So backward preservation is not about a source
without behaviour. -/
theorem Answers.settles (a : Answers p A.md i render) (priced : Priced p table A)
    (view : View (Input p) O) :
    (∃ o, (sierra (meaning p) view).possible table i o) ∧
      ¬ (sierra (meaning p) view).honest table i none := by
  refine ⟨⟨_, ⟨fun _ => none, 0⟩, _, priced.code ▸ (a.exact _ _).mpr ⟨0, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨H, bad⟩
  rw [priced.code] at bad
  exact bad (SierraSteps.finishes (a.paths H) fun _ _ => trivial)

/-! ## The class of the semantic gate -/

/-- **The class.** The gas amounts are the solver's, the semantic gate accepts, the signatures read, and accepted runs stay in the
code. Each part is a check that ran on the artifact. -/
structure Covered (p : V1.Sierra) (table : Gas.Costs) (A : Artifact) (mode : Semantic.Mode) : Prop where
  /-- The Sierra side. -/
  admitted : Admitted p table A mode
  /-- The control-flow class. -/
  inside : contained p A = true

theorem Covered.contained (h : Covered p table A mode) : Contained p A :=
  let ok := checkComplete_ok h.admitted.gate.complete.1
  ⟨ok.1, ok.2, h.inside⟩

/-- **Checked typing leaves no ill-typed alternative**, at any input. -/
theorem Admitted.answers (h : Admitted p table A mode) (i : Input p) :
    ∃ o, Semantic.Allowed p i.f o mode ∧ Answers p A.md i (o.render ·) := by
  obtain ⟨sizes, o, allowed, exact, _⟩ := h.gate.sound i.declared i.typed
  have ok := List.all_eq_true.mp h.signatures i.f i.declared
  simp only [Bool.and_eq_true] at ok
  exact ⟨o, allowed, sizes, h.gate.tree i.declared i.typed, fun H => (exact H).2, shape_of_allowed ok.2 allowed⟩

/-- **Backward preservation for the class**, at every input. -/
theorem Covered.reflect (h : Covered p table A mode) (view : View (Input p) O) (π : Prover Artifact)
    (i : Input p) (o : O) (run : (casm (abi p) view π).possible A i o) :
    (sierra (meaning p) view).possible table i o := by
  obtain ⟨_, _, a⟩ := h.admitted.answers i
  exact h.contained.reflect h.admitted.priced a view π o run

/-- **One answer for all provers.** Every accepted run reads as the outcome of the Sierra call.
None reads as `malformed` or `absent`, and two provers cannot show two answers. -/
theorem Covered.answer (h : Covered p table A mode) (i : Input p) :
    ∃ o, Semantic.Allowed p i.f o mode ∧
      (∀ s, (sierra (meaning p) (readout p mode)).possible table i s ↔ s = .outcome o) ∧
      ∀ π s, (casm (abi p) (readout p mode) π).possible A i s → s = .outcome o := by
  obtain ⟨o, allowed, only⟩ := h.admitted.answer i
  exact ⟨o, allowed, only, fun π s run => (only s).mp (h.reflect _ π i s run)⟩

/-- **What is left to prove**: the prover's run completes at every honest placement. -/
theorem Whole.of_honest (h : Covered p table A mode) {π : Prover Artifact}
    (complete : ∀ i, ∃ s, (casm (abi p) (readout p mode) π).honest A i (some s))
    (safe : ∀ i, ¬ (casm (abi p) (readout p mode) π).honest A i none) :
    Whole p table A (readout p mode) π :=
  .of h.admitted (h.reflect _ π) complete safe

/-! ## The decision procedure -/

/-- The first part of the class that an artifact fails, for reports. -/
def outside (p : V1.Sierra) (A : Artifact) : Option String :=
  let t := tableOf p A
  let ws := A.casm.bytecode.toList
  if !flowOk ws t (retAt p A.cert) (entriesOf A.cert) then some "control flow"
  else if !growthOk t maxGrowth then some "dynamic ap"
  else if !noTail ws t then some "code after the image"
  else if !insideOk t (pcOfCert A.cert p.stmts.size) then some "constant segment"
  else if !A.report.rcSegment then some "range-check segment"
  else none

/-- **Decide the class.** Acceptance carries the proof, for this code, certificate and cost table.
The amounts are computed here, so nobody can propose them. -/
def enroll (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (table : Gas.Costs) :
    Except String {x : Semantic.Mode × Artifact // x.2.casm = c ∧ Covered p table x.2 x.1} := do
  let ⟨md, priced⟩ ← Automatic.attach (gasOf p table)
  let ⟨(mode, r), gate⟩ ← Semantic.check p c cert md
  let A : Artifact := ⟨c, cert, md, r⟩
  if signatures : signaturesOk p mode = true then
    if inside : contained p A = true then return ⟨(mode, A), rfl, ⟨priced, gate, signatures⟩, inside⟩
    else throw s!"OBL-TARGET: {(outside p A).getD "class"}"
  else throw "OBL-TARGET: signatures"

end HairyCairoChecker.V1.Target
