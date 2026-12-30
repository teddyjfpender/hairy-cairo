import HairyCairoChecker.Starknet.Witness
import HairyCairoSpec.EndToEnd.Arrival

/-! # A metered contract execution on a supplied image

This gate checks the compiled code, the selected entry and the actual run.
It can also check instructions that use modular arrays. It does not infer
`definite` or universal typing from a finite run. Those remain requirements
of `certify`.
-/

namespace HairyCairoChecker.V1.Starknet.Concrete

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Starknet
open HairyCairoSpec.EndToEnd hiding Artifact
open HairyCairoSpec.Casm
open HairyCairoChecker.V1.Target (Artifact gasOf Priced widths)

variable {cap : Nat} {p : V1.Sierra} {a : Class Gas.Costs} {b : Class Artifact}

/-- Evidence for every compilation statement, without a static control-flow claim. -/
structure Complete (p : V1.Sierra) (A : Artifact) : Prop where
  /-- Kernel acceptance. -/
  checked : V1.check p A.casm A.cert A.md = .ok A.report
  /-- Coverage of the entire artifact. -/
  complete : A.cert.complete = true

/-- The complete code and its prices. No assertion of determinism or typing
of every class entry is made by this check. -/
def code (p : V1.Sierra) (c : Casm) (cert : Cert) (table : Gas.Costs) :
    Except String {A : Artifact // Complete p A ∧ Priced p table A ∧ A.casm = c} := do
  let ⟨md, priced⟩ ← Automatic.attach (gasOf p table)
  let ⟨r, complete⟩ ← Automatic.attach (checkComplete p c cert md)
  let A : Artifact := ⟨c, cert, md, r⟩
  have checked := checkComplete_ok complete
  return ⟨A, ⟨checked.1, checked.2⟩, priced, rfl⟩

/-- The last allowed PC is the extra return instruction loaded by the platform.
This is a condition on every executed instruction, including indirect targets. -/
def InCode (base last fin : Nat) (r : Registers) : Prop :=
  r.pc ≠ fin ∧ base ≤ r.pc ∧ r.pc ≤ last

/-- An execution of the stated length, bounded up to the first halt. -/
def walk (m : Memory) (base last fin : Nat) :
    (n : Nat) → (r : Registers) → Option {z : Registers // RunS m (InCode base last fin) n r z ∧ z.pc = fin}
  | 0, r => if stop : r.pc = fin then some ⟨r, .done r, stop⟩ else none
  | n + 1, r =>
    if here : r.pc ≠ fin ∧ base ≤ r.pc ∧ r.pc ≤ last then
      match step : next? m r with
      | none => none
      | some t => (walk m base last fin n t).map fun ⟨z, run, stop⟩ =>
          ⟨z, .step here (next?_sound step) run, stop⟩
    else none

/-- Precisely one metered execution and the dispatch and host conditions used
to check it. A refusal at entry cannot discharge this proposition. -/
structure Checked (F : Trust.AirFns) (p : V1.Sierra) (a : Class Gas.Costs) (b : Class Artifact)
    (i : Frame cap) (s : Seat) (image : Array Felt) (written : Nat → Bool) (x : Trace Request Reply × Outcome × Nat) : Prop where
  /-- A complete compilation proof. -/
  compiled : Complete p b.code
  /-- The selected costs are those charged in the code. -/
  priced : Priced p a.code b.code
  /-- The selector has the same target in both tables. -/
  entry : ∃ k e f, a.find i = some k ∧ b.find i = some e ∧ p.funcs[k]? = some f ∧
    home p b.code e = some f ∧ signed p f = true
  /-- This frame enters. -/
  enters : Starknet.turned (b.find i) i = none
  /-- Storage for arguments and returns fits. -/
  fits : (platform F p cap).fits b i s
  /-- Exact end, gas, trace and steps on the supplied memory. -/
  shown : EndToEnd.Shows (platform F p cap) b i s (solid image) x.1 x.2.1 x.2.2
  /-- No public cell, even a zero, is obtained by totalising the image. -/
  loaded : ∀ c ∈ (platform F p cap).cells b i s, visible image written c.1 = some c.2
  /-- All executed words and operands are present before any holes are filled. -/
  inside : ∃ z, RunS (visible image written)
    (InCode s.layout.base (s.layout.base + b.code.casm.bytecode.size) s.layout.fin)
    x.2.2 ((platform F p cap).start b i s) z ∧ z.pc = s.layout.fin
  /-- Host responses obey the testing-host rules. -/
  conforms : (starknet cap).Conforms i [] x.1

private def verifyAt (F : Trust.AirFns) (p : V1.Sierra) (a : Class Gas.Costs) (b : Class Artifact)
    (compiled : Complete p b.code) (prices : Priced p a.code b.code)
    (i : Frame cap) (s : Seat) (image : Array Felt) (written : Nat → Bool) (fuel : Nat) :
    Except String {xz : (Trace Request Reply × Outcome × Nat) × Registers //
      Checked F p a b i s image written xz.1 ∧
      RunS (visible image written) (InCode s.layout.base (s.layout.base + b.code.casm.bytecode.size) s.layout.fin)
        xz.1.2.2 ((platform F p cap).start b i s) xz.2 ∧ xz.2.pc = s.layout.fin} := do
  match sel : a.find i, pos : b.find i with
  | some k, some e =>
    match func : p.funcs[k]? with
    | some f =>
      if ok : home p b.code e = some f ∧ signed p f = true ∧
          (Starknet.turned (b.find i) i).isNone = true then
        let ⟨fit⟩ ← placed F p b i s
        let ⟨x, proof⟩ ← accepted F p b i s image fuel written
        if h : conformsOk i x.1 = true then
          if loaded : ((platform F p cap).cells b i s).all
              (fun c => visible image written c.1 = some c.2) = true then
            let some ⟨z, run⟩ := walk (visible image written) s.layout.base (s.layout.base + b.code.casm.bytecode.size)
                s.layout.fin x.2.2 ((platform F p cap).start b i s)
              | throw "HOST-IMAGE: missing execution word or PC outside code"
            return ⟨(x, z), ⟨compiled, prices, ⟨k, e, f, sel, pos, func, ok.1, ok.2.1⟩,
              Option.isNone_iff_eq_none.mp ok.2.2, fit, proof,
              fun c hc => by simpa using List.all_eq_true.mp loaded c hc, ⟨z, run⟩, conformsOk_sound h⟩, run⟩
          else throw "HOST-IMAGE: missing public cell"
        else throw "HOST-IMAGE: a reply breaks the host contract"
      else throw "HOST-IMAGE: entry, signature or admission differs"
    | none => throw "HOST-IMAGE: unknown function"
  | _, _ => throw "HOST-IMAGE: unknown selector"

/-- Proof-producing checker for a metered run. The mask is mandatory. -/
def verify (F : Trust.AirFns) (p : V1.Sierra) (a : Class Gas.Costs) (b : Class Artifact)
    (compiled : Complete p b.code) (prices : Priced p a.code b.code)
    (i : Frame cap) (s : Seat) (image : Array Felt) (written : Nat → Bool) (fuel : Nat) :
    Except String {x : Trace Request Reply × Outcome × Nat // Checked F p a b i s image written x} := do
  let ⟨(x, _), proof, _⟩ ← verifyAt F p a b compiled prices i s image written fuel
  return ⟨x, proof⟩

/-- Every extension of the sparse image agrees on all public cells and has
the same first return, including the step count and all three registers.
This statement concerns the CPU. Reading the host trace and returned data
from memory still uses the checked platform image. -/
theorem Checked.firstReturn {F : Trust.AirFns} {i : Frame cap} {s : Seat} {image : Array Felt}
    {written : Nat → Bool} {x : Trace Request Reply × Outcome × Nat}
    (h : Checked F p a b i s image written x) :
    ∃ z : Registers, z.pc = s.layout.fin ∧ ∀ m : Memory, Memory.Le (visible image written) m →
      (∀ c ∈ (platform F p cap).cells b i s, m c.1 = some c.2) ∧
      RunS m (fun r => r.pc ≠ s.layout.fin) x.2.2 ((platform F p cap).start b i s) z ∧
      ∀ n u, RunS m (fun r => r.pc ≠ s.layout.fin) n ((platform F p cap).start b i s) u →
        u.pc = s.layout.fin → n = x.2.2 ∧ u = z := by
  obtain ⟨z, ran, end_⟩ := h.inside
  refine ⟨z, end_, ?_⟩
  intro m extends_
  have run : RunS m (fun r => r.pc ≠ s.layout.fin) x.2.2 ((platform F p cap).start b i s) z :=
    (ran.extend extends_).mono fun _ within => within.1
  exact ⟨fun c mem => extends_ _ _ (h.loaded c mem), run,
    fun _ _ other last => other.arrival_unique last run end_⟩

/-- When universal certification is available, this *same* concrete result
also has a Sierra execution under the general class theorem. -/
theorem Checked.sierra {F : Trust.AirFns} {i : Frame cap} {s : Seat} {image : Array Felt}
    {written : Nat → Bool} {x : Trace Request Reply × Outcome × Nat} (h : Checked F p a b i s image written x) (class_ : Certified p a b) :
    Accepted F p a i x.1 x.2.1 :=
  (class_.sound h.conforms h.fits h.shown).2.1

/-! ## Extending a sparse image

A successful read of a record fixes both its inline fields and the contents
behind every pointer. This includes returned spans and execution info. -/

private def Keeps {α : Type} (x y : Option α) : Prop :=
  ∀ v, x = some v → y = some v

private theorem Keeps.same {α : Type} (x : Option α) : Keeps x x :=
  fun _ h => h

private theorem Keeps.bind {α β : Type} {x y : Option α} {f g : α → Option β}
    (h : Keeps x y) (k : ∀ a, Keeps (f a) (g a)) : Keeps (x.bind f) (y.bind g) := by
  intro b hb
  obtain ⟨a, ha, eq⟩ := Option.bind_eq_some_iff.mp hb
  exact Option.bind_eq_some_iff.mpr ⟨a, h _ ha, k a _ eq⟩

private theorem Keeps.map {α β : Type} {x y : Option α} {f : α → β}
    (h : Keeps x y) : Keeps (x.map f) (y.map f) := by
  intro b hb
  obtain ⟨a, ha, eq⟩ := Option.map_eq_some_iff.mp hb
  exact Option.map_eq_some_iff.mpr ⟨a, h _ ha, eq⟩

variable {m m' : Memory}

private theorem read_mono (le : m.Le m') (p : Felt) (n : Nat) :
    Keeps (Sierra.Heap.read m p n) (Sierra.Heap.read m' p n) :=
  fun _ h => mapM_mono (fun _ => le _) h

private theorem content_mono (le : m.Le m') (v : Sierra.Value) : Keeps (content m v) (content m' v) := by
  unfold content
  split
  · exact read_mono le _ _
  · exact .same _

private theorem info_mono (le : m.Le m') (p : Felt) : Keeps (infoAt m p) (infoAt m' p) := by
  simp only [infoAt, Option.bind_eq_bind]
  refine Keeps.bind (read_mono le _ _) (fun xs => ?_)
  split
  · refine Keeps.bind (read_mono le _ _) (fun block => ?_)
    refine Keeps.bind (read_mono le _ _) (fun ys => ?_)
    split
    · refine Keeps.bind (content_mono le _) (fun _ => ?_)
      refine Keeps.bind (content_mono le _) (fun _ => ?_)
      refine Keeps.bind (content_mono le _) (fun _ => ?_)
      refine Keeps.bind (content_mono le _) (fun _ => ?_)
      refine Keeps.bind (content_mono le _) (fun _ => ?_)
      exact .same _
    · exact .same _
  · exact .same _

private theorem success_mono (le : m.Le m') (op : Sierra.SystemCall) (data : List Sierra.Value) :
    Keeps (success m op data) (success m' op data) := by
  unfold success
  split
  · split
    · exact info_mono le _
    · exact .same _
  · exact fun _ h => mapM_mono (content_mono le) h

private theorem exchange_mono (le : m.Le m') (op : Sierra.SystemCall) (gas : Felt) (args : List Sierra.Value)
    (left flag : Felt) (data : List Sierra.Value) :
    Keeps (exchange m op gas args left flag data) (exchange m' op gas args left flag data) := by
  simp only [exchange, Option.bind_eq_bind]
  refine Keeps.bind (fun _ h => mapM_mono (content_mono le) h) (fun _ => ?_)
  split
  · exact Keeps.bind (success_mono le _ _).map (fun _ => .same _)
  · split
    · split
      · exact Keeps.bind (content_mono le _).map (fun _ => .same _)
      · exact .same _
    · exact .same _

private theorem values_mono (le : m.Le m') (a : Nat) (ns : List Nat) :
    Keeps (values m a ns) (values m' a ns) := by
  induction ns generalizing a with
  | nil => exact .same _
  | cons n ns ih =>
    simp only [values, Option.bind_eq_bind]
    refine Keeps.bind (fun _ h => mapM_mono (fun _ => le _) h) (fun _ => ?_)
    exact Keeps.bind (ih _) (fun _ => .same _)

private theorem record_mono (le : m.Le m') (p : Felt) : Keeps (recordAt m p) (recordAt m' p) := by
  simp only [recordAt, Option.bind_eq_bind]
  refine Keeps.bind (le _) (fun _ => ?_)
  refine Keeps.bind (.same _) (fun _ => ?_)
  refine Keeps.bind (le _) (fun _ => ?_)
  refine Keeps.bind (values_mono le _ _) (fun _ => ?_)
  refine Keeps.bind (le _) (fun _ => ?_)
  refine Keeps.bind (le _) (fun _ => ?_)
  refine Keeps.bind (values_mono le _ _) (fun _ => ?_)
  exact Keeps.bind (exchange_mono le _ _ _ _ _ _) (fun _ => .same _)

private theorem records_mono (le : m.Le m') (z : Felt) (n : Nat) (p : Felt)
    (done_ : (records m z n p).2 = true) : records m' z n p = records m z n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    by_cases eq : p = z
    · simp [records, eq]
    cases h : recordAt m p with
    | none => simp [records, eq, h] at done_
    | some e =>
      simp only [records, eq, ite_false, h] at done_
      simp only [records, eq, ite_false, h, record_mono le _ _ h, ih _ done_]

private theorem outcome_mono (le : m.Le m') (cells : List Felt)
    (read : outcomeOf m cells ≠ unreadable) : outcomeOf m' cells = outcomeOf m cells := by
  unfold outcomeOf at read ⊢
  split
  · next gas sys flag a b h =>
    rw [h] at read
    cases hc : content m [a, b] with
    | none => exact (read (by simp only [hc])).elim
    | some v => rw [content_mono le _ _ hc]
  · rfl

private theorem run_mono (le : m.Le m') (system : Felt) (cells : List Felt)
    (read : (readRun m system cells).2 ≠ unreadable) :
    readRun m' system cells = readRun m system cells := by
  unfold readRun at read ⊢
  cases h : systemOf cells with
  | none => rfl
  | some z =>
    rw [h] at read
    by_cases done_ : (records m z (z - system).val system).2 = true
    · simp only [done_, ite_true] at read
      simp only [records_mono le _ _ _ done_, done_, ite_true, outcome_mono le cells read]
    · exact (read (by simp only [done_, Bool.false_eq_true, ite_false])).elim

/-- If the sparse platform reader decodes a real outcome, adding any further
assignments preserves the exact trace, remaining gas, result and step count. -/
theorem read_extension (le : m.Le m') {F : Trust.AirFns} {i : Frame cap} {s : Seat} {n : Nat} {z : Registers}
    (read : ((platform F p cap).read b i s m n z).2.1 ≠ unreadable) :
    (platform F p cap).read b i s m' n z = (platform F p cap).read b i s m n z := by
  simp only [platform] at read ⊢
  cases hf : (b.find i).bind (home p b.code) with
  | none => rw [hf] at read; exact (read rfl).elim
  | some f =>
    rw [hf] at read
    cases hs : (stackRef (widths p f).sum).eval m z with
    | none => simp only [hs] at read; exact (read rfl).elim
    | some vs =>
      simp only [hs, Option.getD_some] at read
      simp only [hs, HairyCairoSpec.Target.stackRef_mono le hs, Option.getD_some, run_mono le _ _ read]

/-- Every completion has a first arrival, and decoding at any first arrival
gives precisely this observation. No builtin rule is claimed for an arbitrary
completion. Those rules are checked on the selected platform memory. -/
def Determined (F : Trust.AirFns) (p : V1.Sierra) (b : Class Artifact)
    (i : Frame cap) (s : Seat) (image : Array Felt) (written : Nat → Bool) (x : Trace Request Reply × Outcome × Nat) : Prop :=
  ∀ m : Memory, Memory.Le (visible image written) m →
    ∃ z, z.pc = s.layout.fin ∧
      RunS m (fun r => r.pc ≠ s.layout.fin) x.2.2 ((platform F p cap).start b i s) z ∧
      ∀ n u, RunS m (fun r => r.pc ≠ s.layout.fin) n ((platform F p cap).start b i s) u →
        u.pc = s.layout.fin → u = z ∧ (platform F p cap).read b i s m n u = x

/-- Require a full sparse execution and decode the trace and result on the
same partial memory. The sparse reader must also match the platform verdict. -/
def observe (F : Trust.AirFns) (p : V1.Sierra) (a : Class Gas.Costs) (b : Class Artifact)
    (compiled : Complete p b.code) (prices : Priced p a.code b.code)
    (i : Frame cap) (s : Seat) (image : Array Felt) (written : Nat → Bool) (fuel : Nat) :
    Except String {x : Trace Request Reply × Outcome × Nat // Checked F p a b i s image written x ∧
      Determined F p b i s image written x} := do
  let ⟨(x, z), checked, ran, last⟩ ← verifyAt F p a b compiled prices i s image written fuel
  let y := (platform F p cap).read b i s (visible image written) x.2.2 z
  if ok : y.2.1 ≠ unreadable ∧ y = x then
    return ⟨x, checked, by
      intro m le
      have run : RunS m (fun r => r.pc ≠ s.layout.fin) x.2.2 ((platform F p cap).start b i s) z :=
        (ran.extend le).mono fun _ within => within.1
      refine ⟨z, last, run, ?_⟩
      intro n u other halt
      obtain ⟨rfl, rfl⟩ := other.arrival_unique halt run last
      exact ⟨rfl, (read_extension le ok.1).trans ok.2⟩⟩
  throw "HOST-IMAGE: missing return value or system record"

end HairyCairoChecker.V1.Starknet.Concrete
