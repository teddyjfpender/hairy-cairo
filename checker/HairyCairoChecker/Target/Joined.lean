import HairyCairoChecker.EndToEnd.Addition
import HairyCairoChecker.Matching.Accepted
import HairyCairoChecker.Target.Artifact
import HairyCairoSpec.Target.Levels
import HairyCairoSpec.Target.Platform

/-! # The three tracks on compiled programs

`Target.Levels` and `Target.Platform` connect the general definitions. This file applies them to the
levels used for compiled code: the claim `Whole`, the Sierra level at which the Lowered passes
end, and the end-to-end receipt for addition. No receipt uses it.
-/

namespace HairyCairoChecker.V1.Target

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Simulation
open HairyCairoSpec.Source HairyCairoSpec.Target

variable {p : V1.Sierra} {table : Gas.Costs} {A : Artifact} {O : Type} {view : View (Input p) O}
  {π : Prover Artifact} {md : Meta} {legal : V1.Sierra → Prop}

/-- **`Whole` is a claim about two machines of the simulation library**, with the staged prover on
the honest side of CASM. -/
theorem whole_machines : Whole p table A view π ↔
    Preserves ((meaning p).machine.semantics.through fun i b => view i (some b.2))
      (((abi p).machine π).semantics.through fun i b => view i b.2) table A := by
  rw [sierra_level, casm_level]
  rfl

/-- `inv` calls the function of the input with its arguments. A function is named by its position. -/
def Names (p : V1.Sierra) (inv : Input p → Nat × List Refine.Value) : Prop :=
  ∀ i, p.funcs[(inv i).1]? = some i.f ∧ (inv i).2 = i.args

/-- Every program has such a naming. -/
theorem Names.exists (p : V1.Sierra) : ∃ inv, Names p inv :=
  ⟨fun i => ((List.mem_iff_getElem?.mp i.declared).choose, i.args),
    fun i => ⟨(List.mem_iff_getElem?.mp i.declared).choose_spec, rfl⟩⟩

/-- The Sierra level at which the passes from Lowered end (`Matching.target`), for the inputs of
`Whole`: every context, no events, and the returned cells. -/
def lowest (legal : V1.Sierra → Prop) (md : Meta) (inv : Input p → Nat × List Refine.Value) :
    Machine V1.Sierra (Input p) Empty (List Felt) :=
  Matching.target legal md inv (fun _ _ => True) (fun _ _ => True) (fun _ _ => id)
    (fun _ _ _ _ _ => []) fun vs r => r = vs.flatten

private theorem lowest_meaning {inv : Input p → Nat × List Refine.Value} (names : Names p inv)
    (priced : gasOf p table = .ok md) (i : Input p) :
    (∀ es r, (lowest legal md inv).semantics.possible p i (es, r) ↔ es = [] ∧ ∃ H vs,
      Returns ((meaning p).code table) H ((meaning p).entry i) ((meaning p).env i) vs ∧
        r = vs.flatten) ∧
    ((lowest legal md inv).semantics.honest p i none ↔ ∃ H,
      ¬ SierraSteps.Finishes ((meaning p).code table) H (fun _ => True)
        (.running ((meaning p).entry i) ((meaning p).env i) [])) := by
  have code : (meaning p).code table = strictMeaning p md := by simp only [meaning, priced]
  have key := sierraMachine_meaning (legal := legal) (code := fun p => strictMeaning p md)
    (entry := fun p i => (Matching.entry inv p i).map fun e => (e.1, Env.ofList e.2.1 e.2.2))
    (enforced := fun _ _ _ => True) (reference := fun _ _ _ => True) (sub := id)
    (emit := fun p => (Matching.statementEvents (fun _ _ _ _ _ => ([] : List Empty)) p).sierra
      (strictMeaning p md)) (decode := fun _ vs (r : List Felt) => r = vs.flatten) (q := p) (i := i)
    (e := ((meaning p).entry i, (meaning p).env i))
    (by simp only [Matching.entry, (names i).1, (names i).2]; rfl)
    (fun s t => by
      generalize Events.sierra _ _ s t = es
      cases es with
      | nil => rfl
      | cons e => exact e.elim)
    fun vs => ⟨_, rfl⟩
  rw [code]
  refine ⟨fun es r => (key.1 es r).trans ?_, key.2.trans ?_⟩ <;> simp

/-- **The passes from Lowered end where `Whole` begins.** For the amounts of the cost table, the two
Sierra levels allow the same outcomes and the same failures at every input. -/
theorem lowest_level {inv : Input p → Nat × List Refine.Value} (names : Names p inv)
    (priced : gasOf p table = .ok md) (i : Input p) :
    let low := (lowest legal md inv).semantics.through fun i b => view i (some b.2)
    (∀ o, low.possible p i o ↔ (sierra (meaning p) view).possible table i o) ∧
      ∀ o, low.honest p i o ↔ (sierra (meaning p) view).honest table i o := by
  obtain ⟨runs, fails⟩ := lowest_meaning (legal := legal) names priced i
  have answers : ∀ o, ((lowest legal md inv).semantics.through
      fun i b => view i (some b.2)).possible p i o ↔ (sierra (meaning p) view).possible table i o := by
    intro o
    constructor
    · rintro ⟨⟨es, r⟩, run, rfl⟩
      obtain ⟨_, H, vs, ret, rfl⟩ := (runs es r).mp run
      exact ⟨H, vs, ret, rfl⟩
    · rintro ⟨H, vs, ret, rfl⟩
      exact ⟨([], vs.flatten), (runs _ _).mpr ⟨rfl, H, vs, ret, rfl⟩, rfl⟩
  refine ⟨answers, fun o => ?_⟩
  cases o with
  | some o => exact answers o
  | none => exact fails

/-- What is preserved down to the lowest level is preserved down to the meaning used by `Whole`. -/
theorem to_meaning {B : Type} {s : Semantics B (Input p) O} {b : B}
    {inv : Input p → Nat × List Refine.Value} (names : Names p inv)
    (priced : gasOf p table = .ok md)
    (up : Preserves s ((lowest legal md inv).semantics.through fun i b => view i (some b.2)) b p)
    (d : Defined (sierra (meaning p) view) table) : Preserves s (sierra (meaning p) view) b table :=
  have same := lowest_level (legal := legal) (view := view) names priced
  ⟨up.source, d.legal, d.safe, fun i o run => up.reflect i o (((same i).1 o).mpr run),
    fun i o run => ((same i).2 (some o)).mp (up.realize i o run)⟩

/-- **A pass in front of `Whole`.** What is preserved down to the Sierra program is preserved down to
the machine. `up` can come from `Matching.covered_blocks` by `Preserves.through`. -/
theorem Whole.after {B : Type} {s : Semantics B (Input p) O} {b : B}
    {inv : Input p → Nat × List Refine.Value} (names : Names p inv)
    (priced : gasOf p table = .ok md)
    (up : Preserves s ((lowest legal md inv).semantics.through fun i b => view i (some b.2)) b p)
    (h : Whole p table A view π) : Preserves s (casm (abi p) view π) b A :=
  (to_meaning names priced up h.source).trans h

end HairyCairoChecker.V1.Target

namespace HairyCairoChecker.EndToEnd.Addition

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.EndToEnd HairyCairoSpec.Source.Addition
open HairyCairoChecker.V1 HairyCairoChecker.Source

variable {bits : Nat} {bytes : ByteArray} {version : Upstream} {p : V1.Sierra} {c : V1.Casm}
  {cert : Cert} {l : Placement} {mem : Memory} {n : Nat} {t : Registers}

/-- The entry convention names a range-check argument. -/
theorem pointed (i : Input bits) : Target.Pointed (entry bits) i := by
  rintro cell q eq
  cases eq
  exact ⟨0, rfl, rfl⟩

/-- **The runs of the end-to-end receipt are accepted runs of `Target`**, in the same memory, except
at the one return address that `Target` leaves out. The bound on the trace is a conclusion. -/
theorem target_run (v : AddTranslation.Verified version bits bytes p c cert) (extra : Extra p v.f v.r)
    (i : Input bits) (legal : l.Legal c.bytecode.toList.length 3 6)
    (away : l.halt ≠ l.base + c.bytecode.toList.length) :
    Accepts (direct (entry bits)) (artifact c cert) i l mem n t ↔ (∀ a, (mem a).isSome) ∧
      Target.Accepts (Target.abiOf (entry bits)) (artifact c cert) (i, l.cursor) (Target.layoutOf l)
        0 mem n t := by
  have size : c.bytecode.toList.length < 2 ^ 32 := (endToEnd host v extra).correct.real.2.1
  have found : (artifact c cert).entry ((entry bits).index i) = some 0 := by
    simp [artifact, Artifact.entry, entry, v.function.2.2.1]
  have same := Target.direct_iff (m := mem) (n := n) (z := t) (e := entry bits) (b := artifact c cert)
    size legal away found (pointed i)
  refine ⟨fun acc => same.mp ⟨acc, ?_⟩, fun h => (same.mpr h).1⟩
  have short := ((runs v extra i legal).2 _ _ _ acc).1
  have := legal.stack
  have := legal.small
  simp only [Target.maxGrowth]
  omega
where
  /-- Any host serves, because the program asks nothing. -/
  host : Interface (Input bits) Request Reply :=
    hosted (fun _ _ _ _ => True) 0

end HairyCairoChecker.EndToEnd.Addition
