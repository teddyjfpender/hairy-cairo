import HairyCairoChecker.Starknet.OsDispatchChain

/-! # Applying the dispatch proof to a completed memory

The CPU runs on the sparse image. Extending the image cannot change the
positive memory assertions of a transition. Check the handoffs, code and
ordinary records on the exact extension used by the class theorem, while
requiring every modular reference on the original image.
-/

namespace HairyCairoChecker.V1.OsDispatchCompletion

open HairyCairoSpec HairyCairoSpec.Trust HairyCairoSpec.Refine HairyCairoSpec.Starknet
open HairyCairoSpec.Casm (Registers)
open HairyCairoSpec.EndToEnd hiding Artifact
open HairyCairoChecker.V1.Target (Artifact)
open HairyCairoChecker.V1.Starknet
open HairyCairoChecker.V1.Starknet.OsControls
open HairyCairoChecker.V1.OsObserved

variable {image : Array (Option Felt)} {tr : Nat → Registers} {n : Nat} {t : Schedule}
  {F : AirFns} {d : Felt} {c : OsDispatch.Cuts}

/-- Additional observations on the completion. The rule-by-rule chain
checker may be used independently to cross-check this result. -/
def check (F : AirFns) (image : Array (Option Felt)) (d : Felt) (tr : Nat → Registers)
    (n : Nat) (c : OsDispatch.Cuts) (t : Schedule) : Bool :=
  let m := OsTrace.complete image d
  OsDispatch.setup m tr n c t.range && OsDispatch.validCalls m tr c t &&
    OsDispatchChain.check m tr n c t && records F m t

private theorem preserved :
    OsBatch.Completion (sparse image) (OsTrace.complete image d) := by
  constructor
  · intro j
    exact (OsTrace.periodic image d j).symm
  · intro j x found
    exact extendsImage j x ((sparse_completion image).agrees j x found)

private theorem instances (values : records F (OsTrace.complete image d) t = true)
    (mods : batches (sparse image) t = true) (K : Trust.Kind) :
    SegmentRule.Holds F K (OsTrace.complete image d) t.visits.size t.call t.range (t.segment K)
      .whole := by
  have regular (J : Trust.Kind) (mem : J ∈ plain) :
      SegmentRule.Holds F J (OsTrace.complete image d) t.visits.size t.call t.range
        (t.segment J) .whole :=
    (segmentB_iff mem preserved.field .whole).mp (List.all_eq_true.mp values J mem)
  have batch (k : OsBatch.Family) :
      SegmentRule.Holds F k.kind (OsTrace.complete image d) t.visits.size t.call t.range
        (t.segment k.kind) .whole :=
    OsBatch.whole (lo := (t.segment k.kind).base) (hi := (t.segment k.kind).stop)
      (List.all_eq_true.mp mods k (by cases k <;> simp)) preserved F
  cases K
  case addMod => exact batch .add
  case mulMod => exact batch .mul
  all_goals exact regular _ (by decide)

/-- The full chain check follows from the sparse trace, the dispatch and
handoff observations and the independently checked records. -/
theorem total (cpu : OsTrace.mismatch (sparse image) tr 0 n = none)
    (partition : OsWindows.check tr 16377 n 0 t.windows = true)
    (ok : check F image d tr n c t = true) (mods : batches (sparse image) t = true) :
    totalRules F image t d = true := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨head,frames⟩,links⟩,values⟩ := ok
  have trace : Casm.Trace (OsTrace.complete image d) n tr := fun i lt =>
    Casm.Step.mono extendsImage (OsTrace.trace cpu i lt)
  obtain ⟨rc,seg⟩ := OsDispatchChain.chains trace partition head frames links
  simp only [totalRules,OsObserved.valid,Bool.and_eq_true]
  refine ⟨⟨?_,?_⟩,values⟩
  · exact List.all_eq_true.mpr fun x _ => (rangeB_iff x).mpr (osChain_iff.mp rc x)
  · apply List.all_eq_true.mpr
    intro K _
    have valid := seg K F (instances values mods K)
    apply List.all_eq_true.mpr
    intro x _
    unfold pointers
    split
    · rfl
    · rename_i ne
      exact (pointers_iff x ne).mpr (osSegmentChain_iff.mp valid x)

/-- Finished-call evidence from the compiled dispatches. The certificate,
ABI, placement, gas table, outcome and host assumptions remain explicit. -/
theorem checkedCall {p : Sierra} {a : Class Gas.Costs} {b : Class Artifact} {cap : Nat}
    {i : HairyCairoSpec.Starknet.Frame cap} {l : Seat} {j : Nat}
    (cert : Certified p a b) (cpu : OsTrace.mismatch (sparse image) tr 0 n = none)
    (partition : OsWindows.check tr 16377 n 0 t.windows = true)
    (ok : check F image d tr n c t = true) (mods : batches (sparse image) t = true)
    (lt : j < t.visits.size) (here : Is p b i l t.call j t.visits[j].call.stop)
    (enters : HairyCairoChecker.V1.Starknet.turned (b.find i) i = none)
    (fits : (platform F p cap).fits b i l)
    (loaded : ∀ c ∈ (platform F p cap).cells b i l, OsTrace.complete image d c.1 = some c.2)
    (halted : t.visits[j].call.stop.pc = (platform F p cap).halt l)
    (prices : Tabled p b.code.md ⟨OsTrace.complete image d, l.layout.base + b.code.casm.bytecode.toList.length⟩)
    {events : Trace Request Reply} {o : Outcome} {k : Nat}
    (shows : (platform F p cap).read b i l (OsTrace.complete image d) t.visits[j].count
      t.visits[j].call.stop = (events, o, k))
    (conforms : (starknet cap).Conforms i [] events) :
    o.Settled ∧ Accepted F p a i events o := by
  exact OsObserved.checkedCall cert cpu partition (total cpu partition ok mods) mods
    lt here enters fits loaded halted prices shows conforms

end HairyCairoChecker.V1.OsDispatchCompletion
