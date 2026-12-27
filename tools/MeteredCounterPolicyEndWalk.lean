import MeteredCounterPolicyDebitWalk

/-! The original CPU exits. These cover a denied write, an attempted
emission that fails, and a successful event with the final refund. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback.Plan
set_option maxRecDepth 8192
variable {q : Request} {r : Receipt} {amount target g left old : Nat}
local notation "atPC" => opcode (image contract)

-- Each slice checks concrete instructions against the same complete
-- memory with a symbolic suffix and symbolic field words.
set_option maxHeartbeats 2300000 in
theorem writePanic :
    (updating amount old target g left (failedWrite (left+100-5000))).Slice q r
      (reg 929 57 21) (failedWrite (left+100-5000)).path (exitReg (Update.decrease.halt+12)) := by
  intro m c base prog read ys rest
  unfold updating prefixPlan at read
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  let fee := left+100-5000
  simp only [failedWrite,Update.finalPanic,List.cons_append,List.nil_append,checkSteps,
    Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 929) ⟨word 1,ptr 3 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 930) ⟨word 1,ptr 0 293,word 107⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1037) ⟨ptr 0 293,ptr 0 293,word 16⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1039) ⟨ptr 2 7,ptr 2 2,word 5⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1041) ⟨word fee,ptr 3 0,word fee⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 1042) ⟨ptr 3 33,ptr 3 0,word 33⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1044) ⟨word 1,ptr 0 293,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1046) ⟨ptr 32 0,ptr 3 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1047) ⟨ptr 32 1,ptr 3 0,ptr 32 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1048) ⟨ptr 1 7,ptr 0 293,ptr 0 293⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 293) ⟨word 1,ptr 5 0,word 12⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 305) ⟨ptr 2 7,ptr 5 0,ptr 2 7⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 306) ⟨word fee,ptr 5 0,word fee⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 307) ⟨ptr 3 33,ptr 5 0,ptr 3 33⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 308) ⟨word 1,ptr 5 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 310) ⟨ptr 32 0,ptr 5 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 311) ⟨ptr 32 1,ptr 5 0,ptr 32 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 312) ⟨ptr 1 0,ptr 5 0,ptr 5 0⟩ rfl rfl rfl rfl

-- Each slice checks concrete instructions against the same complete
-- memory with a symbolic suffix and symbolic field words.
set_option maxHeartbeats 2300000 in
theorem eventPanic :
    (updating amount old target g left
      (emitting amount (left+100-5000) (failedEvent (left+100-5000-5000)))).Slice q r
      (reg 1008 72 21) (failedEvent (left+100-5000-5000)).path (exitReg (Update.decrease.halt+12)) := by
  intro m c base prog read ys rest
  unfold updating prefixPlan emitting at read
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  let fee := left+100-5000-5000
  simp only [failedEvent,Update.finalPanic,List.cons_append,List.nil_append,checkSteps,
    Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 1008) ⟨word 1,ptr 3 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1009) ⟨word 1,ptr 0 293,word 16⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1025) ⟨ptr 0 293,ptr 0 293,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1027) ⟨ptr 2 7,ptr 2 2,word 5⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1029) ⟨word fee,ptr 3 0,word fee⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 1030) ⟨ptr 3 41,ptr 3 0,word 41⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1032) ⟨word 1,ptr 0 293,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1034) ⟨ptr 32 0,ptr 3 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1035) ⟨ptr 32 1,ptr 3 0,ptr 32 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1036) ⟨ptr 1 7,ptr 0 293,ptr 0 293⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 293) ⟨word 1,ptr 5 0,word 12⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 305) ⟨ptr 2 7,ptr 5 0,ptr 2 7⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 306) ⟨word fee,ptr 5 0,word fee⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 307) ⟨ptr 3 41,ptr 5 0,ptr 3 41⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 308) ⟨word 1,ptr 5 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 310) ⟨ptr 32 0,ptr 5 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 311) ⟨ptr 32 1,ptr 5 0,ptr 32 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 312) ⟨ptr 1 0,ptr 5 0,ptr 5 0⟩ rfl rfl rfl rfl

-- Each slice checks concrete instructions against the same complete
-- memory with a symbolic suffix and symbolic field words.
set_option maxHeartbeats 2300000 in
theorem finishWalk (room : left+100-5000-5000-1000+10 < feltModulus) :
    (updating amount old target g left
      (emitting amount (left+100-5000) (finish (left+100-5000-5000)))).Slice q r
      (reg 1008 72 21) (finish (left+100-5000-5000)).path (exitReg 87) := by
  intro m c base prog read ys rest
  unfold updating prefixPlan emitting at read
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  let fee := left+100-5000-5000-1000
  simp only [finish,List.cons_append,List.nil_append,checkSteps,
    Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 1008) ⟨word 0,ptr 3 0,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1009) ⟨word 0,ptr 0 293,word 16⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1011) ⟨word fee,ptr 3 0,word fee⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 1012) ⟨ptr 2 7,ptr 2 2,word 5⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1014) ⟨word (fee+10),word fee,word 10⟩
      rfl rfl rfl (Route.added _ _ _ _ _ room rfl rfl rfl)
  · exact Route.run base prog read (atPC 1016) ⟨ptr 3 39,ptr 3 0,word 39⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1018) ⟨word 0,ptr 0 293,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1020) ⟨word 0,ptr 0 293,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1022) ⟨word 0,ptr 0 293,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1024) ⟨ptr 1 7,ptr 0 293,ptr 0 293⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 293) ⟨word 0,ptr 5 0,word 12⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 295) ⟨ptr 5 0,ptr 5 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 297) ⟨ptr 2 7,ptr 5 0,ptr 2 7⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 298) ⟨word (fee+10),ptr 5 0,word (fee+10)⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 299) ⟨ptr 3 39,ptr 5 0,ptr 3 39⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 300) ⟨word 0,ptr 5 0,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 302) ⟨ptr 32 0,ptr 5 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 303) ⟨ptr 32 0,ptr 5 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 304) ⟨ptr 1 0,ptr 5 0,ptr 5 0⟩ rfl rfl rfl rfl

#print axioms writePanic
#print axioms eventPanic
#print axioms finishWalk
end MeteredCounter.Callback.Plan
