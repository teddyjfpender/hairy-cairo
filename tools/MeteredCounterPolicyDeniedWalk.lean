import MeteredCounterPolicyStage

/-! A return of false bypasses the write and event. It still returns
the metered withdrawal refund, range-check stop and system pointer. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback.Plan
set_option maxRecDepth 8192
variable {q : Request} {r : Receipt} {amount target g left old : Nat}
local notation "atPC" => opcode (image contract)

-- Each slice checks concrete instructions against the same complete
-- memory with a symbolic suffix and symbolic field words.
set_option maxHeartbeats 2300000 in
theorem deniedWalk (room : left+35060 < feltModulus) :
    (prefixPlan amount target g left 0 (denied left)).Slice q r
      (reg 843 40 21) (denied left).path (exitReg 87) := by
  intro m c base prog read ys rest
  unfold prefixPlan at read
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  simp only [denied,List.cons_append,List.nil_append,checkSteps,
    Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 843) ⟨word 0,ptr 0 293,word 8⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 845) ⟨word left,ptr 3 0,word left⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 846) ⟨word left,ptr 0 293,word left⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 847) ⟨word 1,ptr 0 293,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 849) ⟨ptr 0 293,ptr 0 293,word 7⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 856) ⟨word 1,ptr 0 293,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 858) ⟨word 1,word 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 859) ⟨word 0,ptr 0 293,word 12⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 861) ⟨ptr 0 293,ptr 0 293,word 29⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 863) ⟨ptr 2 5,ptr 2 2,word 3⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 865) ⟨word (left+35060),word left,word 35060⟩
      rfl rfl rfl (Route.added _ _ _ _ _ room rfl rfl rfl)
  · exact Route.run base prog read (atPC 867) ⟨ptr 3 17,ptr 3 0,word 17⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 869) ⟨ptr 0 293,ptr 0 293,word 149⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1018) ⟨word 0,ptr 0 293,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1020) ⟨word 0,ptr 0 293,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1022) ⟨word 0,ptr 0 293,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1024) ⟨ptr 1 7,ptr 0 293,ptr 0 293⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 293) ⟨word 0,ptr 5 0,word 12⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 295) ⟨ptr 5 0,ptr 5 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 297) ⟨ptr 2 5,ptr 5 0,ptr 2 5⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 298) ⟨word (left+35060),ptr 5 0,word (left+35060)⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 299) ⟨ptr 3 17,ptr 5 0,ptr 3 17⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 300) ⟨word 0,ptr 5 0,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 302) ⟨ptr 32 0,ptr 5 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 303) ⟨ptr 32 0,ptr 5 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 304) ⟨ptr 1 0,ptr 5 0,ptr 5 0⟩ rfl rfl rfl rfl

#print axioms deniedWalk
end MeteredCounter.Callback.Plan
