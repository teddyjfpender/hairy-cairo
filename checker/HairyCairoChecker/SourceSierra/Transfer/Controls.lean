import HairyCairoChecker.SourceSierra.Transfer.Observation

/-!
# Checks on the transfer statement

The samples use a proved run of each branch. Further controls exclude
reversed priority and a trailing panic cell on the recorded observations.
-/

namespace HairyCairoChecker.V1.SourceSierra.Transfer

open HairyCairoSpec

variable {p : V1.Sierra} {src : ByteArray}

/-- This source invocation and a recorded run of the supplied program have this outcome. -/
def Example (src : ByteArray) (p : V1.Sierra) (x y z : Word) (o : EndToEnd.Outcome) : Prop :=
  ∃ (f : SFunc) (j : Call src), ∃ H vs, p.funcs[0]? = some f ∧ j.1.val = invocation x y z ∧
    (source src).possible src j o ∧ Run p 0 x y z H vs ∧ Reads True p .family f H.heap vs o

private theorem sample (proof : Exact src p) (x y z : Word) :
    Example src p x y z (outcome x y z) := by
  obtain ⟨f,_,entry,_,all⟩ := proof.transfers
  obtain ⟨j,called,_,_,_,possible,⟨H,vs,run⟩,agree⟩ := all 0 x y z
  exact ⟨f,j,H,vs,entry,called,possible,run,agree H vs run⟩

/-- Payment, insufficient funds, full recipient and both failures. -/
theorem Exact.examples (proof : Exact src p) :
    let max : Word := 340282366920938463463374607431768211455
    Example src p 9 7 3 ⟨.returned [6,10],0⟩ ∧
    Example src p 2 7 3 ⟨.panicked [debit],0⟩ ∧
    Example src p 1 max 1 ⟨.panicked [credit],0⟩ ∧
    Example src p 0 max 1 ⟨.panicked [debit],0⟩ := by
  intro max
  exact ⟨sample proof 9 7 3, sample proof 2 7 3, sample proof 1 max 1, sample proof 0 max 1⟩

/-- Returning the credit failure first cannot earn this certificate. -/
theorem wrong_order {rc : Fin (2^63)} {x y z : Word} {f : SFunc}
    {H : Sierra.RunContext} {vs : List Sierra.Value} (short : x.val < z.val)
    (entry : p.funcs[0]? = some f) (run : Run p rc x y z H vs)
    (read : Reads True p .family f H.heap vs ⟨.panicked [credit],0⟩) : ¬Exact src p := by
  intro proof
  have eq := proof.only entry run read
  simp only [outcome, short, ite_true] at eq
  exact absurd eq (by decide +kernel)

/-- The same complete data on the source and recorded Sierra sides, for
every input of the checked file. -/
theorem public_agreement {j receipt : Lean.Json} (ok : accept src j = .ok receipt)
    (parsed : V1.Sierra.parse j = .ok p) (base : Fin (2^63))
    (r : CairoTransfer128.Request) (answer : CairoTransfer128.Observation) :
    SourceView src base r answer ↔ SierraView p base r answer := by
  obtain ⟨left,right⟩ := accept_public ok parsed base
  exact left.agree right r answer

/-- Both operations would fail. Neither a credit panic nor a surplus array
element can replace the single debit word. -/
theorem public_overlap {j receipt : Lean.Json} (ok : accept src j = .ok receipt)
    (parsed : V1.Sierra.parse j = .ok p) :
    let r : CairoTransfer128.Request := ⟨0,⟨2^128-1,by decide⟩,1⟩
    SourceView src 0 r (.panicked [CairoTransfer128.debit]) ∧
    SierraView p 0 r (.panicked [CairoTransfer128.debit]) ∧
    ¬SierraView p 0 r (.panicked [CairoTransfer128.credit]) ∧
    ¬SierraView p 0 r (.panicked [CairoTransfer128.debit,0]) := by
  obtain ⟨left,right⟩ := accept_public ok parsed 0
  exact ⟨left.examples.2.2.2.1,right.examples.2.2.2⟩

end HairyCairoChecker.V1.SourceSierra.Transfer
