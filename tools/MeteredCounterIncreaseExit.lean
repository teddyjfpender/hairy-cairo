import MeteredCounterIncreasePlan

/-! Both responses at the last event site. On success the ten-gas
refund is an actual CASM addition and both reply pointers agree. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Increase
set_option maxRecDepth 8192
variable {q : Request} {r : Receipt} {g amount old left : Nat}
local notation "atPC" => opcode (image contract)

theorem refusedEvent (amount old g left : Nat) :
    (begin amount old g ((toWrite old amount (g-5000)).before (emitPlan amount left (error .event left)))).Slice q r
      (reg 698 48 21) (error .event left).path (exitReg (Update.increase.halt+12)) := by
  intro m c base prog read ys rest
  unfold begin emitPlan at read
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  simp only [error,Update.finalPanic,List.cons_append,List.nil_append,checkSteps,
    Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 698) ⟨word 1,ptr 3 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 699) ⟨word 1,ptr 0 177,word 16⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 715) ⟨ptr 0 177,ptr 0 177,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 717) ⟨ptr 2 4,ptr 2 2,word 2⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 719) ⟨word left,ptr 3 0,word left⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 720) ⟨ptr 3 24,ptr 3 0,word 24⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 722) ⟨word 1,ptr 0 177,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 724) ⟨ptr 32 0,ptr 3 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 725) ⟨ptr 32 1,ptr 3 0,ptr 32 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 726) ⟨ptr 1 7,ptr 0 177,ptr 0 177⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 177) ⟨word 1,ptr 5 0,word 12⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 189) ⟨ptr 2 4,ptr 5 0,ptr 2 4⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 190) ⟨word left,ptr 5 0,word left⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 191) ⟨ptr 3 24,ptr 5 0,ptr 3 24⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 192) ⟨word 1,ptr 5 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 194) ⟨ptr 32 0,ptr 5 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 195) ⟨ptr 32 1,ptr 5 0,ptr 32 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 196) ⟨ptr 1 0,ptr 5 0,ptr 5 0⟩ rfl rfl rfl rfl

theorem acceptedWalk (amount old g : Nat) (cap : left-1000+10 < feltModulus) :
    (begin amount old g ((toWrite old amount (g-5000)).before (emitPlan amount left (finish (left-1000))))).Slice q r
      (reg 698 48 21) (finish (left-1000)).path (exitReg 63) := by
  intro m c base prog read ys rest
  unfold begin emitPlan at read
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  simp only [finish,List.cons_append,List.nil_append,checkSteps,
    Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 698) ⟨word 0,ptr 3 0,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 699) ⟨word 0,ptr 0 177,word 16⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 701) ⟨word (left-1000),ptr 3 0,word (left-1000)⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 702) ⟨ptr 2 4,ptr 2 2,word 2⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 704) ⟨word (left-1000+10),word (left-1000),word 10⟩
      rfl rfl rfl (Route.added _ _ _ _ _ cap rfl rfl rfl)
  · exact Route.run base prog read (atPC 706) ⟨ptr 3 22,ptr 3 0,word 22⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 708) ⟨word 0,ptr 0 177,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 710) ⟨word 0,ptr 0 177,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 712) ⟨word 0,ptr 0 177,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 714) ⟨ptr 1 7,ptr 0 177,ptr 0 177⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 177) ⟨word 0,ptr 5 0,word 12⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 179) ⟨ptr 5 0,ptr 5 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 181) ⟨ptr 2 4,ptr 5 0,ptr 2 4⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 182) ⟨word (left-1000+10),ptr 5 0,word (left-1000+10)⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 183) ⟨ptr 3 22,ptr 5 0,ptr 3 22⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 184) ⟨word 0,ptr 5 0,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 186) ⟨ptr 32 0,ptr 5 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 187) ⟨ptr 32 0,ptr 5 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 188) ⟨ptr 1 0,ptr 5 0,ptr 5 0⟩ rfl rfl rfl rfl

#print axioms refusedEvent
#print axioms acceptedWalk
end MeteredCounter.Increase
