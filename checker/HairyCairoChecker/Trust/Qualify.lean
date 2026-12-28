import HairyCairoChecker.Trust.Provenance
import HairyCairoSpec.Trust.Qualify

/-! # Contract qualification of one run (issue #44)

Two results connect the restated cairo-vm-lean builtin rules
(`HairyCairoSpec.Trust.ModelValid`) to the checker:

* `lifted_of_model` composes the provenance theorem `check_sound_under` with
  the reduction `contracts_of_valid`: for a program that passes the
  provenance check, every returning execution in a model-valid run is an
  execution of `contractMeaning`, once the returned pointers are within the
  validated rows (the runner's stop-pointer check).
* `segmentValidB` decides `ModelValid` on a witnessed relocated memory image
  and the declared builtin segments, and `segmentValidB_sound` proves it.
  The uninterpreted Pedersen, Poseidon and EC-op functions are taken from
  the image itself (`fnsOf`): the check therefore establishes functional
  consistency of each segment, never the identity of a hash.

`hc-check qualify` evaluates `segmentValidB` and writes the result into the
separate `contract_qualification` receipt field. It is a proved runtime
checker **for that execution only**: it never removes an obligation stated
for all runs, and no release row is discharged by it alone.
-/

namespace HairyCairoChecker.V1.Qualify

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Trust
open HairyCairoSpec.Sierra (Heap RunContext Builtin)
open HairyCairoChecker.V1 HairyCairoChecker.V1.Lift HairyCairoChecker.V1.Provenance

/-- Sierra values. -/
local notation "Value" => HairyCairoSpec.Sierra.Value

/-! ## Composition with the provenance theorem -/

/-- **`lifted_of_model`.** A provenance-checked program, started with each
tracked pointer at the natural base `b K` of its segment, returns pointers
at instance indices `c`; if the run's memory is model-valid with `n K`
rows and `c K ≤ n K`, the execution is an execution of the strengthened
`contractMeaning`. -/
theorem lifted_of_model {T : Table} {p : Sierra} {md : Meta} (ok : Provenance.check T p md = true)
    {F : AirFns} {ctx : RunContext} {e : Nat} {V : Refine.Env Value} {vs : List Value}
    {b n : Kind → Nat}
    (entry : ∀ K v r, T K e = some (v, r) → V.find? v = some [Felt.ofNat' (b K)])
    (run : Returns (strictMeaning p md) ctx e V vs) (model : ModelValid F ctx.heap b n) :
    ∃ c : Kind → Nat, RetOK T (fun K => Felt.ofNat' (b K)) e vs c ∧
      ((∀ K, c K ≤ n K) → Returns (contractMeaning p md F) ctx e V vs) := by
  obtain ⟨c, rets, lift⟩ := check_sound_under ok F ctx e V vs _ entry run
  exact ⟨c, rets, fun le => lift (contracts_of_valid model le)⟩

/-! ## The model policy id -/

/-- The policy id of the model premise. -/
def modelId : String := "model.builtin_segments"

/-- The contract ids `contracts_of_valid` implies: every AIR kind. The trust
policy's `implies` list is checked against these labels by `make audit-axioms`. -/
def modelImplies : List String := Kind.all.map Kind.contractId

/-- The list leaves no kind out. -/
theorem mem_modelImplies (K : Kind) : K.contractId ∈ modelImplies :=
  List.mem_map_of_mem (Kind.mem_all K)

/-! ## Deciding model validity on a memory image -/

/-- The heap of a dense relocated memory image (address = index). -/
def heapOf (image : Array Felt) : Heap := fun a => image[a]?

theorem bounded_heapOf {image : Array Felt} (h : image.size ≤ 2 ^ 64) : Bounded (heapOf image) := by
  intro a ha
  simp only [heapOf]
  exact Array.getElem?_eq_none (by omega)

/-- The outputs of the first complete row of a record segment whose inputs are
`xs`, or `[]`. This is the function the segment computes, if it is consistent. -/
def pick (H : Heap) (op : Builtin) (base n : Nat) (xs : Value) : Value :=
  match (List.range n).find? (fun j => decide (readN H (base + j * op.width) op.inputs = some xs) &&
      (readN H (base + j * op.width + op.inputs) op.outputs).isSome) with
  | some j => (readN H (base + j * op.width + op.inputs) op.outputs).getD []
  | none => []

/-- The uninterpreted functions, read off the image's own segments. -/
def fnsOf (H : Heap) (b n : Kind → Nat) : AirFns :=
  ⟨pick H .pedersen (b .pedersen) (n .pedersen), pick H .poseidon (b .poseidon) (n .poseidon),
   pick H .ecOp (b .ecOp) (n .ecOp)⟩

/-- Decides `SegmentValid`. -/
def rowsOk (R : Rule) (H : Heap) (base n : Nat) : Bool :=
  (List.range n).all (fun j => R.check H (base + j * R.width)) && R.checkFinal H base n

theorem rowsOk_iff (R : Rule) (H : Heap) (base n : Nat) :
    rowsOk R H base n = true ↔ SegmentValid R H base n := by
  simp only [rowsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, R.check_iff,
    R.checkFinal_iff, SegmentValid]

/-- One kind's segment fits in the image and is valid. -/
def kindOk (image : Array Felt) (b n : Kind → Nat) (K : Kind) : Bool :=
  decide (b K + n K * K.width ≤ image.size) &&
    rowsOk (K.rule (fnsOf (heapOf image) b n)) (heapOf image) (b K) (n K)

/-- **`segmentValidB`.** Decides model validity of a dense relocated image
with segment bases `b` and row counts `n` (an absent kind has `n K = 0`). -/
def segmentValidB (image : Array Felt) (b n : Kind → Nat) : Bool :=
  decide (image.size ≤ 2 ^ 64) && Kind.all.all (kindOk image b n)

/-- **`segmentValidB_sound`.** -/
theorem segmentValidB_sound {image : Array Felt} {b n : Kind → Nat}
    (ok : segmentValidB image b n = true) :
    ModelValid (fnsOf (heapOf image) b n) (heapOf image) b n := by
  simp only [segmentValidB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨size, kinds⟩ := ok
  refine ⟨bounded_heapOf size, fun K => ?_⟩
  have h := kinds K (Kind.mem_all K)
  simp only [kindOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨by omega, (rowsOk_iff _ _ _ _).mp h.2⟩

/-- **One run, end to end.** A successful `segmentValidB` on the image of a
run gives the strengthened semantics of every returning execution of a
provenance-checked program in that heap, within the validated rows. -/
theorem lifted_of_image {T : Table} {p : Sierra} {md : Meta} (ok : Provenance.check T p md = true)
    {image : Array Felt} {b n : Kind → Nat} (valid : segmentValidB image b n = true) {limit e : Nat}
    {V : Refine.Env Value} {vs : List Value}
    (entry : ∀ K v r, T K e = some (v, r) → V.find? v = some [Felt.ofNat' (b K)])
    (run : Returns (strictMeaning p md) ⟨heapOf image, limit⟩ e V vs) :
    ∃ c : Kind → Nat, RetOK T (fun K => Felt.ofNat' (b K)) e vs c ∧
      ((∀ K, c K ≤ n K) →
        Returns (contractMeaning p md (fnsOf (heapOf image) b n)) ⟨heapOf image, limit⟩ e V vs) :=
  lifted_of_model ok entry run (segmentValidB_sound valid)

end HairyCairoChecker.V1.Qualify
