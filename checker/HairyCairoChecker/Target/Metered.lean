import HairyCairoChecker.SierraCasm.Funded
import HairyCairoChecker.Target.Reflect

/-! # Soundness for accepted memories of gas-metered programs

Loops and recursion are accepted only by the gates that follow the gas counter. They prove a return
family for each entry under one public condition: the counter that enters, plus a fixed headroom,
stays below `2 ^ 64`. Outside that domain a refund could leave the counter type and nothing is
claimed.

`Metered.reflect` is `Contained.reflect` with the condition as a visible premise.
`Metered.callable` shows that the premise can be met at every declared function. Exhaustion inside
the program is one of its returns.
-/

namespace HairyCairoChecker.V1.Target

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.Charged HairyCairoSpec.Math.Charged
open HairyCairoSpec.Target
open Charged (Goal Result Pricing reserve)

variable {p : V1.Sierra} {A : Artifact} {rates : Pricing p A.md} {k : Funded.Policy} {O : Type}

/-- The return family of an entry. -/
def goalOf (rates : Pricing p A.md) (k : Funded.Policy) (f : SFunc) : Option Goal :=
  match k with
  | .netRefund => Charged.post p A.md f
  | .entryReserve => Charged.Network.post rates f

/-- Headroom that the counter needs at an entry. -/
def headroom (rates : Pricing p A.md) (k : Funded.Policy) (f : SFunc) : Nat :=
  k.required (reserve rates f).toNat ((goalOf rates k f).getD .payload)

/-- The solver receipt fixes the amounts of the artifact. -/
theorem priced (rates : Pricing p A.md) : Priced p rates.table A := by
  have digest := Gas.settle_digest rates.solved
  have solved := rates.solved
  rw [← digest] at solved
  have none : rates.table.usages.filter (fun row => row.2.any (· != 0)) = [] := by
    rw [rates.plain.2, List.filter_eq_nil_iff]
    intro row mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    simp
  simp only [Priced, gasOf, solved, Except.map, none, rates.amounts, ← rates.plain.1]

/-- One of the two gates accepted. -/
inductive Paid (rates : Pricing p A.md) : Funded.Policy → Prop where
  /-- One loop. The headroom is the largest net refund. -/
  | loop (ok : Charged.check p A.casm A.cert A.md rates = .ok A.report) : Paid rates .netRefund
  /-- A call graph with recursion. The headroom is the whole solved reserve. -/
  | network (ok : Charged.Network.check p A.casm A.cert A.md rates = .ok A.report) :
      Paid rates .entryReserve

/-- Result sizes of a metered return family. -/
def goalSizes : Goal → List Nat
  | .payload => [2]
  | .user s => 1 :: 1 :: familySizes (.result s.id s.data false)

theorem goal_sizes {g : Goal} {start : Nat} {o : Result} (valid : g.valid start o) (x : Felt) :
    (o.render x).map List.length = goalSizes g := by
  cases g <;> cases o <;> first | contradiction | skip
  · rename_i s a
    have fits : (Post.result s.id s.data false).Admit a.result :=
      (show Allowed s start a from valid).1
    simp only [Result.render, Answer.render, List.map_cons, goalSizes, family_sizes fits x]
    rfl
  · rfl

/-- The declarations agree with the family at every entry, and the counter is not a range-check
pointer. Independent of CASM. -/
def meteredOk (rates : Pricing p A.md) (k : Funded.Policy) : Bool :=
  p.funcs.all fun f => entersOk p f && (goalOf rates k f).map goalSizes == some (widths p f) &&
    (f.params.map Prod.snd)[1]?.all (!isRc p ·)

/-- **The metered class.** -/
structure Metered (p : V1.Sierra) (A : Artifact) (rates : Pricing p A.md) (k : Funded.Policy) :
    Prop where
  /-- Typing with the gas counter. -/
  gate : Paid rates k
  /-- The declarations can be read. -/
  signatures : meteredOk rates k = true
  /-- The control-flow class. -/
  inside : contained p A = true

theorem Paid.complete (h : Paid rates k) : checkComplete p A.casm A.cert A.md = .ok A.report := by
  cases h with
  | loop ok => exact Charged.complete ok
  | network ok => exact Charged.Network.complete ok

theorem Metered.contained (h : Metered p A rates k) : Contained p A :=
  let ok := checkComplete_ok h.gate.complete
  ⟨ok.1, ok.2, h.inside⟩

theorem Metered.signature (h : Metered p A rates k) {f : SFunc} (hf : f ∈ p.funcs) :
    entersOk p f = true ∧ (goalOf rates k f).map goalSizes = some (widths p f) ∧
      ∀ t, (f.params.map Prod.snd)[1]? = some t → isRc p t = false := by
  have ok := List.all_eq_true.mp h.signatures f hf
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨ok.1.1, ok.1.2, fun t ht => by simpa [ht] using ok.2⟩

/-- **Checked metered typing leaves no ill-typed alternative** when the counter has its headroom. -/
theorem Metered.answers (h : Metered p A rates k) (i : Input p)
    (space : Admits (headroom rates k i.f) (counter i.args)) :
    ∃ g o, goalOf rates k i.f = some g ∧ g.valid (counter i.args) o ∧
      Answers p A.md i (o.render ·) := by
  have fits := (h.signature i.declared).2.1
  have pack : ∀ {g : Goal} {o : Result}, goalOf rates k i.f = some g → g.valid (counter i.args) o →
      p.sizesOf (i.f.params.map Prod.snd) = .ok (i.args.map List.length) →
      Charged.Exact (strictMeaning p A.md) i.f.entry
        (Refine.Env.ofList (i.f.params.map Prod.fst) i.args) o.render →
      Answers p A.md i (o.render ·) := fun found valid sizes exact =>
    ⟨sizes, exact.allPaths, exact.exact, fun x => by
      rw [goal_sizes valid x]
      simpa [found] using fits⟩
  cases h.gate with
  | loop ok =>
    obtain ⟨g, found, _⟩ := Charged.reserve_bound ok i.declared
    have room : Admits g.room (counter i.args) := by
      simpa [headroom, goalOf, found, Funded.Policy.required] using space
    obtain ⟨sizes, g', o, post, valid, _, exact, _⟩ :=
      Charged.progress ok i.declared ⟨i.typed, g, found, room⟩
    exact ⟨g', o, post, valid, pack post valid sizes exact⟩
  | network ok =>
    obtain ⟨sizes, g, o, post, valid, _, exact, _⟩ :=
      Charged.Network.progress ok i.declared ⟨i.typed, space⟩
    exact ⟨g, o, post, valid, pack post valid sizes exact⟩

/-- Loops and recursion end, in every context, and have a result. -/
theorem Metered.settles (h : Metered p A rates k) (view : View (Input p) O) (i : Input p)
    (space : Admits (headroom rates k i.f) (counter i.args)) :
    (∃ o, (sierra (meaning p) view).possible rates.table i o) ∧
      ¬ (sierra (meaning p) view).honest rates.table i none := by
  obtain ⟨_, _, _, _, a⟩ := h.answers i space
  exact a.settles (priced rates) view

/-- **Backward preservation for metered programs**, for every memory, placement and view, at every
input whose counter has its headroom. -/
theorem Metered.reflect (h : Metered p A rates k) (view : View (Input p) O) (π : Prover Artifact)
    (i : Input p) (space : Admits (headroom rates k i.f) (counter i.args)) (o : O)
    (run : (casm (abi p) view π).possible A i o) : (sierra (meaning p) view).possible rates.table i o := by
  obtain ⟨_, _, _, _, a⟩ := h.answers i space
  exact h.contained.reflect (priced rates) a view π o run

/-- **The headroom premise can be met at every function**, at every segment base. -/
theorem Metered.callable (h : Metered p A rates k) {f : SFunc} (hf : f ∈ p.funcs) {rc : Nat}
    (bound : rc < 2 ^ 63) :
    ∃ i : Input p, i.f = f ∧ i.rc = rc ∧ Admits (headroom rates k i.f) (counter i.args) := by
  obtain ⟨enters, _, plain⟩ := h.signature hf
  have found : ∃ vs, Automatic.Admissible p f vs ∧ Admits (headroom rates k f) (counter vs) := by
    cases h.gate with
    | loop ok =>
      obtain ⟨vs, typed, g, post, room⟩ := (Charged.nonvacuous ok).2 f hf
      exact ⟨vs, typed, by simpa [headroom, goalOf, post, Funded.Policy.required] using room⟩
    | network ok => exact (Charged.Network.nonvacuous ok).2 f hf
  obtain ⟨vs, typed, room⟩ := found
  obtain ⟨i, rfl, rfl, args⟩ := Input.exists hf enters typed bound
  refine ⟨i, rfl, rfl, ?_⟩
  -- The segment base replaces no counter.
  have less : counter i.args ≤ counter vs := by
    rw [args]
    unfold counter place
    rw [List.getElem?_zipWith]
    split
    · rename_i t v ht hv
      simp [plain t ht, hv]
    · simp [part]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right less _) room

/-- **Decide the metered class.** Acceptance carries the proof, for this code and certificate. -/
def enrollMetered (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) (rates : Pricing p md) :
    Except String {x : Funded.Policy × Report // Metered p ⟨c, cert, md, x.2⟩ rates x.1} := do
  let finish := fun (k : Funded.Policy) (r : Report)
      (gate : Paid (A := ⟨c, cert, md, r⟩) rates k) => do
    let A : Artifact := ⟨c, cert, md, r⟩
    if signatures : meteredOk (A := A) rates k = true then
      if inside : contained p A = true then
        return ⟨(k, r), gate, signatures, inside⟩
      else throw s!"OBL-TARGET: {(outside p A).getD "class"}"
    else throw "OBL-TARGET: signatures"
  match one : Charged.check p c cert md rates with
  | .ok r => finish .netRefund r (.loop one)
  | .error loop =>
    match many : Charged.Network.check p c cert md rates with
    | .ok r => finish .entryReserve r (.network many)
    | .error network => throw s!"{loop} / {network}"

end HairyCairoChecker.V1.Target
