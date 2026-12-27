import MeteredCounterIncreasePlan

/-! A paid write progresses to the original event. A private allocation
for each of the two arrays supplies the exact singleton spans. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Increase
set_option maxRecDepth 8192
variable {q : Request} {r : Receipt} {g amount old left : Nat}
local notation "atPC" => opcode (image contract)

-- The complete variant dispatch, dynamic buffers and emitted system
-- arguments use 27 concrete edges over the shared prefix.
set_option maxHeartbeats 1600000 in
theorem eventWalk (amount old g left : Nat) (t : Route) :
    (begin amount old g ((toWrite old amount (g-5000)).before (emitPlan amount left t))).Slice q r
      (reg 619 33 21) (toEvent amount left).path (reg 698 48 21) := by
  intro m c base prog read ys rest
  unfold begin emitPlan at read
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  simp only [toEvent,List.cons_append,List.nil_append,checkSteps,
    Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 619) ⟨word 0,ptr 3 0,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 620) ⟨word 0,ptr 0 177,word 107⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 622) ⟨ptr 0 177,ptr 0 177,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 624) ⟨ptr 0 177,ptr 0 177,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 626) ⟨word 5,ptr 0 177,word 5⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 628) ⟨word amount,ptr 0 177,word amount⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 629) ⟨word 1,ptr 0 177,word 12⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 641) ⟨word 0,ptr 0 177,word 6⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 643) ⟨word 5,ptr 0 177,word 5⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 645) ⟨ptr 0 177,ptr 0 177,word 6⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 651) ⟨word left,ptr 3 0,word left⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 652) ⟨word increasedKey,ptr 0 177,word increasedKey⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 654) ⟨word increasedKey,ptr 33 0,word increasedKey⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 655) ⟨word amount,ptr 34 0,word amount⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 656) ⟨word left,ptr 0 177,word left⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 657) ⟨ptr 33 0,ptr 0 177,ptr 33 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 658) ⟨ptr 33 1,ptr 33 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 660) ⟨ptr 34 0,ptr 0 177,ptr 34 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 661) ⟨ptr 34 1,ptr 34 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 663) ⟨ptr 0 177,ptr 0 177,word 27⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 690) ⟨word (ascii "EmitEvent"),ptr 0 177,word (ascii "EmitEvent")⟩
      rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 692) ⟨word (ascii "EmitEvent"),ptr 3 0,word (ascii "EmitEvent")⟩
      rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 693) ⟨word left,ptr 3 0,word left⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 694) ⟨ptr 33 0,ptr 3 0,ptr 33 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 695) ⟨ptr 33 1,ptr 3 0,ptr 33 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 696) ⟨ptr 34 0,ptr 3 0,ptr 34 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 697) ⟨ptr 34 1,ptr 3 0,ptr 34 1⟩ rfl rfl rfl rfl

theorem refusedWrite (amount old g : Nat) :
    (begin amount old g ((toWrite old amount (g-5000)).before (error .write (g-5000)))).Slice q r
      (reg 619 33 21) (error .write (g-5000)).path (exitReg (Update.increase.halt+12)) := by
  intro m c base prog read ys rest
  unfold begin at read
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  simp only [error,Update.finalPanic,List.cons_append,List.nil_append,checkSteps,
    Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 619) ⟨word 1,ptr 3 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 620) ⟨word 1,ptr 0 177,word 107⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 727) ⟨ptr 0 177,ptr 0 177,word 16⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 729) ⟨ptr 2 4,ptr 2 2,word 2⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 731) ⟨word (g-5000),ptr 3 0,word (g-5000)⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 732) ⟨ptr 3 16,ptr 3 0,word 16⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 734) ⟨word 1,ptr 0 177,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 736) ⟨ptr 32 0,ptr 3 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 737) ⟨ptr 32 1,ptr 3 0,ptr 32 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 738) ⟨ptr 1 7,ptr 0 177,ptr 0 177⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 177) ⟨word 1,ptr 5 0,word 12⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 189) ⟨ptr 2 4,ptr 5 0,ptr 2 4⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 190) ⟨word (g-5000),ptr 5 0,word (g-5000)⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 191) ⟨ptr 3 16,ptr 5 0,ptr 3 16⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 192) ⟨word 1,ptr 5 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 194) ⟨ptr 32 0,ptr 5 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 195) ⟨ptr 32 1,ptr 5 0,ptr 32 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 196) ⟨ptr 1 0,ptr 5 0,ptr 5 0⟩ rfl rfl rfl rfl

#print axioms eventWalk
#print axioms refusedWrite
end MeteredCounter.Increase
