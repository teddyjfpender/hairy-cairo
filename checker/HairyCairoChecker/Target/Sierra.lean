import HairyCairoChecker.SierraCasm.Progress
import HairyCairoChecker.Target.Readout

/-! # What the semantic gate gives for the Sierra side

An accepted program is `Defined` at the Sierra level: every function can be called, every call has
an outcome, and no call is ill-typed or endless. Under `readout` the outcome is unique. With
`Whole.of` the whole-program claim is reduced to facts about CASM.
-/

namespace HairyCairoChecker.V1.Target

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Target

variable {p : V1.Sierra} {table : Gas.Costs} {A : Artifact} {mode : Semantic.Mode} {O : Type}

/-- The declarations agree with the decoded types at every entry. Independent of CASM. -/
def signaturesOk (p : V1.Sierra) (mode : Semantic.Mode) : Bool :=
  p.funcs.all fun f => entersOk p f && shapesOk p mode f

/-- The semantic gate with the signature check, at the amounts of the cost table. -/
structure Admitted (p : V1.Sierra) (table : Gas.Costs) (A : Artifact) (mode : Semantic.Mode) : Prop where
  /-- The gas amounts come from the solver. -/
  priced : Priced p table A
  /-- `Semantic.check` accepted. -/
  gate : Semantic.Accepted p A.casm A.cert A.md A.report mode
  /-- The declarations can be read. -/
  signatures : signaturesOk p mode = true

/-- **Every function of an admitted program has an input**, at every segment base. -/
theorem Admitted.callable (h : Admitted p table A mode) {f : SFunc} (hf : f ∈ p.funcs) {rc : Nat}
    (bound : rc < 2 ^ 63) : ∃ i : Input p, i.f = f ∧ i.rc = rc := by
  have ok := List.all_eq_true.mp h.signatures f hf
  simp only [Bool.and_eq_true] at ok
  obtain ⟨vs, typed⟩ := h.gate.complete.2.2 f hf
  obtain ⟨i, same, base, _⟩ := Input.exists hf ok.1 typed bound
  exact ⟨i, same, base⟩

/-- **An admitted program is defined.** No premise about memory, a prover or CASM is used. -/
theorem Admitted.defined (h : Admitted p table A mode) (view : View (Input p) O) :
    Source.Defined (sierra (meaning p) view) table where
  inhabited := by
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ h.gate.complete.2.1
    obtain ⟨i, _⟩ := h.callable hf (rc := 0) (by decide)
    exact ⟨i⟩
  legal := ⟨h.gate.complete.2.1, _, h.priced⟩
  total i := by
    obtain ⟨_, o, _, exact, _⟩ := h.gate.sound i.declared i.typed
    exact ⟨_, ⟨fun _ => none, 0⟩, _, h.priced.code ▸ ((exact _).2 _).mpr ⟨0, rfl⟩, rfl⟩
  safe i := by
    rintro ⟨H, bad⟩
    rw [h.priced.code] at bad
    exact bad (SierraSteps.finishes (h.gate.tree i.declared i.typed H) fun _ _ => trivial)

/-- **The one outcome of a call.** Every context, allocation and permitted result shows it. -/
theorem Admitted.answer (h : Admitted p table A mode) (i : Input p) :
    ∃ o, Semantic.Allowed p i.f o mode ∧
      ∀ s, (sierra (meaning p) (readout p mode)).possible table i s ↔ s = .outcome o := by
  have ok := List.all_eq_true.mp h.signatures i.f i.declared
  simp only [Bool.and_eq_true] at ok
  obtain ⟨_, o, allowed, exact, _⟩ := h.gate.sound i.declared i.typed
  have read := fun x => readout_render (i := i) allowed x (shape_of_allowed ok.2 allowed x)
  refine ⟨o, allowed, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨H, vs, run, rfl⟩
    rw [h.priced.code] at run
    obtain ⟨x, rfl⟩ := ((exact H).2 _).mp run
    exact read x
  · rintro rfl
    exact ⟨⟨fun _ => none, 0⟩, _, h.priced.code ▸ ((exact _).2 _).mpr ⟨0, rfl⟩, (read 0).symm⟩

/-- **What is left to prove about CASM**: soundness for every accepted memory, and completion of
the prover's run. The Sierra side is discharged. -/
theorem Whole.of (h : Admitted p table A mode) {π : Prover Artifact}
    (reflect : ∀ i s, (casm (abi p) (readout p mode) π).possible A i s →
      (sierra (meaning p) (readout p mode)).possible table i s)
    (complete : ∀ i, ∃ s, (casm (abi p) (readout p mode) π).honest A i (some s))
    (safe : ∀ i, ¬ (casm (abi p) (readout p mode) π).honest A i none) :
    Whole p table A (readout p mode) π := by
  refine assemble (h.defined _) ?_ reflect complete safe fun i x y hx hy => ?_
  · exact checkComplete_ok h.gate.complete.1
  · obtain ⟨o, _, unique⟩ := h.answer i
    exact ((unique x).mp hx).trans ((unique y).mp hy).symm

end HairyCairoChecker.V1.Target
