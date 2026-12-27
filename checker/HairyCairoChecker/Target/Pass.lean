import HairyCairoChecker.Matching.Accepted
import HairyCairoChecker.Target.Joined
import HairyCairoChecker.Target.Length
import HairyCairoChecker.Target.Metered
import HairyCairoChecker.Target.Realize
import HairyCairoSpec.Target.EndToEnd

/-! # Compiled programs as passes of the end-to-end statement

From Sierra, or from Lowered blocks, down to accepted runs of the machine.

| Theorem | Claim | For |
| --- | --- | --- |
| `Passes.exact` | `EndToEnd` with exact outcomes | Programs that never panic |
| `Passes.upToPanicData` | `UpToPanicData` | Also programs that can panic |
| `Covered.soundOnly`, `Metered.soundOnly` | `SoundOnly`, at every placement | Every program of a class |
| `Passes.blocksExact`, `Passes.blocksUpToPanicData`, `Covered.blocksSoundOnly` | The same from Lowered blocks | With an accepted relocation witness |

The premises are checks on the program and the artifact (`Passes`, `Covered`, `Metered`). The printed
cost is a bound on the steps, computed from the code (`stepBound`). See
docs/spec/21-target-progress.md section 21.12.
-/

namespace HairyCairoChecker.V1.Target

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Simulation HairyCairoSpec.Source
open HairyCairoSpec.EndToEnd HairyCairoSpec.Target
open HairyCairoChecker.Matching (Blocks blockMachine listing declarationsOf sitesOf Resolved)

/-! ## Readers -/

/-- Is this type the gas counter? -/
def isGas (p : V1.Sierra) (t : Nat) : Bool := (p.types.lookup t).any (·.generic == "GasBuiltin")

/-- The cells of the user's value in a panic result that did not panic: without the selector and the
padding. `sized` is the size of the value. -/
def unwrap (sized : Option Nat) (v : List Felt) : List Felt :=
  match sized with
  | some n => v.drop (v.length - n)
  | none => v

/-- The size of the value inside the panic result `t`, or `none` for any other type. The type must have
the name and the identifier of a corelib panic result: a user enum of the same form is an ordinary
value, whose selector and padding are shown. -/
def wrapped (p : V1.Sierra) (mode : Semantic.Mode) (f : SFunc) (t : Nat) : Option Nat :=
  if (p.types.lookup t).any AutomaticBook.corePanicResult then
    match mode with
    | .deterministic =>
      if (Automatic.domain p t).isSome then none
      else (Automatic.successLayout p t).map fun x => x.1.cells.length
    | .family =>
      match Typing.declaredPost p f with
      | some (.result id data _) | some (.panicking _ (some (id, data))) =>
        if id = t then some data.cells.length else none
      | _ => none
  else none

/-- The returned value, without the range-check pointer, the gas counter and the wrapper of a panic
result. The runner reports the same cells. -/
def returned (p : V1.Sierra) (mode : Semantic.Mode) (f : SFunc) (vs : List Sierra.Value) : List Felt :=
  (f.rets.zip vs).flatMap fun (t, v) =>
    if isRc p t || isGas p t then [] else unwrap (wrapped p mode f t) v

/-- **Only a corelib panic result is unwrapped**, in both modes. Any other type is shown with all its
cells, whatever its form. -/
theorem wrapped_core {p : V1.Sierra} {mode : Semantic.Mode} {f : SFunc} {t n : Nat}
    (h : wrapped p mode f t = some n) : (p.types.lookup t).any AutomaticBook.corePanicResult = true := by
  unfold wrapped at h
  split at h
  · assumption
  · cases h

/-- The gas counter that comes back, or zero for a function without one. -/
def gasLeft (p : V1.Sierra) (f : SFunc) (vs : List Sierra.Value) : Nat :=
  ((f.rets.zip vs).find? fun x => isGas p x.1).elim 0 fun x => (x.2.headD 0).val

/-- The outcome of chapter 19. A panic has no reading here, because its data was not read: it counts as
malformed, so a claim with this reader cannot hold for a program that panics. -/
def exactly (p : V1.Sierra) (i : Input p) : Seen → EndToEnd.Outcome
  | .outcome (.success vs) => ⟨.returned (returned p .deterministic i.f vs), gasLeft p i.f vs⟩
  | _ => ⟨.malformed, 0⟩

/-- The same, where a panic is reported without its data. `.payload` and `.failure` have no gas cell
(`Outcome.render`), so nothing is hidden by the zero for their gas. A `.panic` keeps the leading
results, and the gas counter is read from them. -/
def blurred (p : V1.Sierra) (mode : Semantic.Mode) (i : Input p) : Seen → Blurred
  | .outcome (.success vs) => .exactly ⟨.returned (returned p mode i.f vs), gasLeft p i.f vs⟩
  | .outcome (.emptySpan _ gas _) => .exactly ⟨.returned [], gas.val⟩
  | .outcome (.panic vs _ _) => .panicked (gasLeft p i.f vs)
  | .outcome _ => .panicked 0
  | _ => .exactly ⟨.malformed, 0⟩

/-- Without a panic the two readers agree. -/
theorem blurred_exactly (p : V1.Sierra) (i : Input p) (vs : List Sierra.Value) :
    blurred p .deterministic i (.outcome (.success vs)) = blur (exactly p i (.outcome (.success vs))) := rfl

/-- `exactly` as a view of the cells. -/
abbrev exactView (p : V1.Sierra) : View (Input p) EndToEnd.Outcome :=
  fun i c => exactly p i (readout p .deterministic i c)

/-- `blurred` as a view of the cells. -/
abbrev blurredView (p : V1.Sierra) (mode : Semantic.Mode) : View (Input p) Blurred :=
  fun i c => blurred p mode i (readout p mode i c)

/-- Is this cell an address or an opaque pointer? -/
def opaqueCell : Cell → Bool
  | .handle _ => true
  | _ => false

/-- No function returns an address. A returned box or builtin pointer is only a number for the reader:
the contents are not compared. So the claims below are made for programs without them. -/
def clear (p : V1.Sierra) (mode : Semantic.Mode) : Bool :=
  p.funcs.all fun f => match mode with
    | .deterministic => (Automatic.outputDomains p f).any (·.all (·.cells.all (!opaqueCell ·)))
    | .family => (Typing.declaredPost p f).any fun
      | .payload => true
      | .contract => false
      | .ordinary ts => ts.all (·.cells.all (!opaqueCell ·))
      | .result _ t _ => t.cells.all (!opaqueCell ·)
      | .panicking ts r => ts.all (·.cells.all (!opaqueCell ·)) && r.all (·.2.cells.all (!opaqueCell ·))

/-! ## From Sierra -/

/-- **The class with a complete pass.** Each field is a check that ran on the program and the
artifact, at the gas amounts of the cost table. -/
structure Passes (p : V1.Sierra) (table : Gas.Costs) (A : Artifact) (mode : Semantic.Mode)
    (ns : Array Nat) : Prop where
  /-- Typed, priced by the solver, and contained. -/
  covered : Covered p table A mode
  /-- The reference prover has advice for every statement. -/
  planned : planned p A = true
  /-- The numbers `ns` bound the steps. -/
  paced : paced p A ns = true
  /-- No address is returned. -/
  clear : clear p mode = true

variable {p : V1.Sierra} {table : Gas.Costs} {A : Artifact} {mode : Semantic.Mode} {ns : Array Nat}
  {O Q R : Type}

/-- The printed bound, for each input. -/
abbrev price (p : V1.Sierra) (A : Artifact) (ns : Array Nat) (i : Input p) : Nat := stepBound p A ns i.f

theorem Contained.bounded (h : Contained p A) (pace : Target.paced p A ns = true) :
    Paced (abi p) A (price p A ns) :=
  fun _ entry acc => h.paced pace acc entry

/-- **Under every view**, if the call has one observation under it. In a program whose raw results are
unique this includes the cells themselves (`Passes.raw`). -/
theorem Covered.wholeUnder (h : Covered p table A mode) (ok : Target.planned p A = true)
    (view : View (Input p) O)
    (one : ∀ i x y, (sierra (meaning p) view).possible table i x →
      (sierra (meaning p) view).possible table i y → x = y) : Whole p table A view (prover p) := by
  have entry : ∀ i : Input p, ∃ e, (abi p).entry A i e := fun i =>
    entries_given (check_kernelC h.contained.checked h.contained.complete).2 i.declared
  refine assemble (h.admitted.defined view) (checkComplete_ok h.admitted.gate.complete.1)
    (h.reflect view _) (fun i => ?_) (fun i => ?_) one
  · obtain ⟨_, _, a⟩ := h.admitted.answers i
    obtain ⟨e, entry⟩ := entry i
    obtain ⟨l, honest⟩ := planned_placed ok a.sizes
    obtain ⟨o, run⟩ := planned_completes h.contained ok a view honest entry
    exact ⟨o, l, e, honest, entry, run⟩
  · obtain ⟨_, _, a⟩ := h.admitted.answers i
    obtain ⟨e, entry⟩ := entry i
    rintro ⟨l, honest, none | ⟨e, entry, stuck⟩⟩
    · exact none e entry
    · obtain ⟨o, run⟩ := planned_completes h.contained ok a view honest entry
      exact stuck o run

/-- A reader behind the canonical view keeps the claim. -/
theorem Whole.read {view : View (Input p) O} {V : Type} {π : HairyCairoSpec.Target.Prover Artifact}
    (h : Whole p table A view π) (f : Input p → O → V) : Whole p table A (fun i c => f i (view i c)) π := by
  have := h.through f
  rwa [sierra_through, casm_through] at this

/-- What a covered call shows through the canonical view and a reader. -/
theorem Covered.reads (h : Covered p table A mode) {V : Type} (f : Input p → Seen → V) (i : Input p) :
    ∃ o, Typing.Allowed p i.f o mode ∧ ∀ v,
      (sierra (meaning p) fun i c => f i (readout p mode i c)).possible table i v ↔ v = f i (.outcome o) := by
  obtain ⟨o, allowed, only⟩ := h.admitted.answer i
  refine ⟨o, allowed, fun v => ?_⟩
  rw [← sierra_through]
  constructor
  · rintro ⟨s, run, rfl⟩
    rw [(only s).mp run]
  · rintro rfl
    exact ⟨_, (only _).mpr rfl, rfl⟩

private theorem settled_exact (h : Covered p table A .deterministic) (i : Input p)
    (o : EndToEnd.Outcome) (run : (sierra (meaning p) (exactView p)).possible table i o) :
    o.Settled := by
  obtain ⟨_, ⟨vs, _, rfl, _⟩, only⟩ := h.reads (exactly p) i
  cases (only o).mp run
  trivial

private theorem settled_blurred (h : Covered p table A mode) (i : Input p) (o : Blurred)
    (run : (sierra (meaning p) (blurredView p mode)).possible table i o) : o.Settled := by
  obtain ⟨x, _, only⟩ := h.reads (blurred p mode) i
  cases (only o).mp run
  cases x <;> trivial

/-- **Sierra to CASM for a program that never panics: the full relation.** Against any host interface,
at every honest placement. Outcomes are compared exactly, and every accepted run is within the printed
number of steps. -/
theorem Passes.exact (h : Passes p table A .deterministic ns) (H : Interface (Input p) Q R) :
    EndToEnd H atMost Outcome.Settled
      (tariff (sierra (meaning p) (exactView p)) fun i _ => price p A ns i)
      (platform (abi p) (exactView p) (abi p).honestly) table A :=
  endToEnd ((h.covered.whole h.planned).read (exactly p)) (h.covered.contained.bounded h.paced)
    (settled_exact h.covered) H

/-- **Nothing is hidden by the reader above**: for these programs the claim also holds for the raw
cells, range-check pointer included. -/
theorem Passes.raw (h : Passes p table A .deterministic ns) (H : Interface (Input p) Q R) :
    EndToEnd H atMost (fun c => c.isSome)
      (tariff (sierra (meaning p) fun _ c => c) fun i _ => price p A ns i)
      (platform (abi p) (fun _ c => c) (abi p).honestly) table A := by
  refine endToEnd (h.covered.wholeUnder h.planned _ ?_) (h.covered.contained.bounded h.paced) ?_ H
  · rintro i _ _ ⟨H, vs, run, rfl⟩ ⟨H', vs', run', rfl⟩
    obtain ⟨_, ⟨_, _, rfl, _⟩, a⟩ := h.covered.admitted.answers i
    rw [h.covered.admitted.priced.code] at run run'
    obtain ⟨_, rfl⟩ := (a.exact _ _).mp run
    obtain ⟨_, rfl⟩ := (a.exact _ _).mp run'
    rfl
  · rintro i _ ⟨_, _, _, rfl⟩
    rfl

/-- **Sierra to CASM for a program that can panic, without the data of a panic.** Returned values, the
fact of a panic and the steps are compared. The words of a panic are **not**. -/
theorem Passes.upToPanicData (h : Passes p table A mode ns) (H : Interface (Input p) Q R) :
    UpToPanicData H atMost
      (tariff (sierra (meaning p) (blurredView p mode)) fun i _ => price p A ns i)
      (platform (abi p) (blurredView p mode) (abi p).honestly) table A :=
  endToEnd ((h.covered.whole h.planned).read (blurred p mode)) (h.covered.contained.bounded h.paced)
    (settled_blurred h.covered) H

/-! ## Soundness at every placement -/

/-- **Every accepted run of a covered program is sound**, at every placement that a verifier admits.
No advice is needed and no existence of a run is claimed. -/
theorem Covered.soundOnly (h : Covered p table A mode) {price : Input p → Nat}
    (paced : Paced (abi p) A price) (H : Interface (Input p) Q R) :
    SoundOnly H atMost Blurred.Settled
      (tariff (sierra (meaning p) (blurredView p mode)) fun i _ => price i)
      (platform (abi p) (blurredView p mode) anywhere) (fun _ => True) table A :=
  have d := h.admitted.defined (blurredView p mode)
  sound_everywhere (π := prover p) d.legal (checkComplete_ok h.admitted.gate.complete.1)
    (d.inhabited.elim fun i => ⟨i, trivial⟩)
    (fun i _ => (d.total i).imp fun _ run => (sierra (meaning p) _).honest_possible run)
    (fun i o _ => h.reflect _ _ i o) paced (fun i o _ => settled_blurred h i o) H

/-- The same with exact outcomes, for programs that never panic. -/
theorem Covered.soundOnlyExact (h : Covered p table A .deterministic) {price : Input p → Nat}
    (paced : Paced (abi p) A price) (H : Interface (Input p) Q R) :
    SoundOnly H atMost Outcome.Settled
      (tariff (sierra (meaning p) (exactView p)) fun i _ => price i)
      (platform (abi p) (exactView p) anywhere) (fun _ => True) table A :=
  have d := h.admitted.defined (exactView p)
  sound_everywhere (π := prover p) d.legal (checkComplete_ok h.admitted.gate.complete.1)
    (d.inhabited.elim fun i => ⟨i, trivial⟩)
    (fun i _ => (d.total i).imp fun _ run => (sierra (meaning p) _).honest_possible run)
    (fun i o _ => h.reflect _ _ i o) paced (fun i o _ => settled_exact h i o) H

/-- **Metered programs**, at the inputs whose gas counter has its headroom. The observation is the list
of returned cells, so a panic is seen through its cells and its words are not. The step bound is only
the trace bound of the platform. -/
theorem Metered.soundOnly {rates : Charged.Pricing p A.md} {k : Funded.Policy} (h : Metered p A rates k)
    (H : Interface (Input p) Q R) :
    SoundOnly H atMost (fun c => c.isSome)
      (tariff (sierra (meaning p) fun _ c => c) fun _ _ => 2 ^ 48)
      (platform (abi p) (fun _ c => c) anywhere)
      (fun i => HairyCairoSpec.Math.Charged.Admits (headroom rates k i.f) (HairyCairoSpec.Refine.Charged.counter i.args))
      rates.table A := by
  have ok := checkComplete_ok h.gate.complete
  have callable : p.funcs ≠ [] := by
    cases h.gate with
    | loop ok => exact (Charged.nonvacuous ok).1
    | network ok => exact (Charged.Network.nonvacuous ok).1
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ callable
  obtain ⟨i, _, _, space⟩ := h.callable hf (rc := 0) (by decide)
  have source : (sierra (meaning p) fun _ c => c).admissible rates.table :=
    ⟨callable, _, priced rates⟩
  refine sound_everywhere (π := prover p) source ok ⟨i, space⟩
    (fun i d => (h.settles _ i d).1) (fun i o d => h.reflect _ _ i d o) (Paced.short _ _) ?_ H
  rintro i _ _ ⟨_, _, _, rfl⟩
  rfl

/-! ## From Lowered blocks -/

/-- The blocks at the inputs of `Whole`: every context, no events, and the returned cells. The gas
amounts are those of the cost table for the Sierra program. -/
def lowered (p : V1.Sierra) (md : Meta) (inv : Input p → Nat × List Refine.Value) :
    Machine Blocks (Input p) Empty (List Felt) :=
  blockMachine (sitesOf p md) inv (fun _ _ => True) (fun _ _ => True) (fun _ _ => id)
    (fun _ _ _ _ _ => []) fun vs r => r = vs.flatten

/-- The meaning of the blocks under a view. -/
def loweredMeaning (p : V1.Sierra) (md : Meta) (inv : Input p → Nat × List Refine.Value)
    (view : View (Input p) O) : Semantics Blocks (Input p) O :=
  (lowered p md inv).semantics.through fun i b => view i (some b.2)

variable {b : Blocks} {w : Witness Place} {inv : Input p → Nat × List Refine.Value}

/-- An accepted relocation witness between the blocks and this Sierra program. -/
structure Related (p : V1.Sierra) (b : Blocks) (inv : Input p → Nat × List Refine.Value) : Prop where
  /-- The same declarations. -/
  table : b.decls = declarationsOf p
  /-- Some witness is accepted. -/
  witness : ∃ w, Relocate.checker.refusals b.code (listing p) w = []
  /-- Inputs are given to the function they name. -/
  names : Names p inv

/-- **Lowered blocks to Sierra**, for every covered program and every view. That the blocks are defined
is a conclusion. -/
theorem Covered.blocks (h : Covered p table A mode) (r : Related p b inv) (view : View (Input p) O) :
    Preserves (loweredMeaning p A.md inv view) (sierra (meaning p) view) b table := by
  obtain ⟨w, ok⟩ := r.witness
  have d := h.admitted.defined view
  have := d.inhabited
  have covers : Matching.Covers p A.md inv := fun i => by
    obtain ⟨o, _, a⟩ := h.admitted.answers i
    refine ⟨i.f, (r.names i).1, o, fun H => ?_⟩
    rw [(r.names i).2]
    exact ⟨a.paths H, a.exact H⟩
  have up := (Matching.covered_blocks (legal := fun _ => True) (enforced := fun _ _ => True)
    (reference := fun _ _ => True) (sub := fun _ _ => id) (shown := fun _ _ _ _ _ => ([] : List Empty))
    (decode := fun vs (r : List Felt) => r = vs.flatten) ok r.table covers trivial
    (fun _ => ⟨⟨fun _ => none, 0⟩, trivial⟩) (fun vs => ⟨_, rfl⟩) (.inl fun _ _ => id)
    fun _ _ _ => rfl).through fun i (b : Behaviour Empty (List Felt)) => view i (some b.2)
  exact to_meaning r.names h.admitted.priced up d

/-- The pass in front of the ones above, at the same printed cost. -/
theorem Covered.blocksPass (h : Covered p table A mode) (r : Related p b inv) (view : View (Input p) O)
    (price : Input p → O → Nat) (H : Interface (Input p) Q R) :
    Pass H atMost (tariff (loweredMeaning p A.md inv view) price)
      (tariff (sierra (meaning p) view) price) b table :=
  closed_pass H (h.blocks r view) (fun _ _ => Nat.le_refl _) price

/-- **Lowered blocks to CASM, the full relation**, for a program that never panics. -/
theorem Passes.blocksExact (h : Passes p table A .deterministic ns) (r : Related p b inv)
    (H : Interface (Input p) Q R) :
    EndToEnd H atMost Outcome.Settled
      (tariff (loweredMeaning p A.md inv (exactView p)) fun i _ => price p A ns i)
      (platform (abi p) (exactView p) (abi p).honestly) b A :=
  .compose atMost_trans (h.covered.blocksPass r _ _ H) (h.exact H)

/-- **Lowered blocks to CASM without the data of a panic.** -/
theorem Passes.blocksUpToPanicData (h : Passes p table A mode ns) (r : Related p b inv)
    (H : Interface (Input p) Q R) :
    UpToPanicData H atMost
      (tariff (loweredMeaning p A.md inv (blurredView p mode)) fun i _ => price p A ns i)
      (platform (abi p) (blurredView p mode) (abi p).honestly) b A :=
  .compose atMost_trans (h.covered.blocksPass r _ _ H) (h.upToPanicData H)

/-- **Every accepted run shows a behaviour of the blocks**, at every placement. -/
theorem Covered.blocksSoundOnly (h : Covered p table A mode) (r : Related p b inv)
    {price : Input p → Nat} (paced : Paced (abi p) A price) (H : Interface (Input p) Q R) :
    SoundOnly H atMost Blurred.Settled
      (tariff (loweredMeaning p A.md inv (blurredView p mode)) fun i _ => price i)
      (platform (abi p) (blurredView p mode) anywhere) (fun _ => True) b A :=
  .compose atMost_trans (h.blocksPass r _ _ H) (h.soundOnly paced H)

/-! ## The decision procedures -/

/-- Decide `Passes` for a covered artifact. Acceptance carries the proof. -/
def Covered.passes (h : Covered p table A mode) :
    Except String {ns : Array Nat // Passes p table A mode ns} :=
  let ns := paces p A
  if ok : Target.planned p A = true then
    if pace : Target.paced p A ns = true then
      if plain : Target.clear p mode = true then .ok ⟨ns, h, ok, pace, plain⟩
      else .error "OBL-TARGET: an address is returned"
    else .error "OBL-TARGET: no bound on the steps"
  else .error "OBL-TARGET: no advice"

/-- Decide `Related` for blocks over the declarations of `p` and a proposed witness. -/
def relate (p : V1.Sierra) (code : Listing) (w : Witness Place) :
    Except String (PLift (∃ inv, Related p ⟨declarationsOf p, code⟩ inv)) :=
  if ok : Relocate.checker.refusals code (listing p) w = [] then
    .ok ⟨(Names.exists p).imp fun _ names => ⟨rfl, ⟨w, ok⟩, names⟩⟩
  else .error "OBL-MOVE: witness refused"

end HairyCairoChecker.V1.Target
