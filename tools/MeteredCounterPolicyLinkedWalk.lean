import MeteredCounterPolicyStage

/-! The original decrease instructions from address validation to the
read of the old counter value. The permit path is shared across all
later panics and the successful event. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback.Plan
set_option maxRecDepth 8192
variable {q : Request} {r : Receipt} {amount target g left old : Nat}
local notation "atPC" => opcode (image contract)

private abbrev spanWidth := AddressTest.unit

-- Each slice checks concrete instructions against the same complete
-- memory with a symbolic suffix and symbolic field words.
set_option maxHeartbeats 2300000 in
theorem linkedWalk (valid : target < 2^251) (raw : Nat) (t : Route) :
    (prefixPlan amount target g left raw t).Slice q r
      (reg 797 26 21) (invokeChild target (g-5000) left raw).path (reg 843 40 21) := by
  intro m c base prog read ys rest
  unfold prefixPlan at read
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  obtain ⟨upper,_,_,shift,eq⟩ := AddressTest.limbs valid
  let hi := target / spanWidth
  let lo := target % spanWidth
  have rc : lo+(2^128-spanWidth) < feltModulus := by
    rw [Nat.add_comm]; exact shift.trans (by decide)
  let fee := g-5000
  simp only [invokeChild,List.cons_append,List.nil_append,checkSteps,
    Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 797) ⟨word 1,ptr 0 293,word 14⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 811) ⟨word (hi*spanWidth),word hi,word spanWidth⟩
      rfl rfl rfl (Route.multiplied _ _ _ _ _ _ (upper.trans (by decide)) (by decide) rfl rfl rfl rfl)
  · exact Route.run base prog read (atPC 813) ⟨word target,word (hi*spanWidth),word lo⟩
      rfl rfl rfl (Route.total _ _ _ _ _ _ (valid.trans (by decide)) eq rfl rfl rfl)
  · exact Route.run base prog read (atPC 814) ⟨word hi,ptr 2 2,word hi⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 815) ⟨word lo,ptr 2 2,word lo⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 816) ⟨word ((2^128-spanWidth)+lo),word lo,word (2^128-spanWidth)⟩
      rfl rfl rfl (Route.addLeft _ _ _ _ _ rc rfl rfl rfl)
  · exact Route.run base prog read (atPC 818) ⟨word ((2^128-spanWidth)+lo),ptr 2 2,word ((2^128-spanWidth)+lo)⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 819) ⟨ptr 0 293,ptr 0 293,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 821) ⟨word fee,ptr 3 0,word fee⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 822) ⟨word delegatedSelector,ptr 0 293,word delegatedSelector⟩
      rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 824) ⟨word (ascii "CallContract"),ptr 0 293,word (ascii "CallContract")⟩
      rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 826) ⟨word (ascii "CallContract"),ptr 3 0,word (ascii "CallContract")⟩
      rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 827) ⟨word fee,ptr 3 0,word fee⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 828) ⟨word target,ptr 3 0,word target⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 829) ⟨word delegatedSelector,ptr 3 0,word delegatedSelector⟩
      rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 830) ⟨ptr 4 0,ptr 3 0,ptr 4 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 831) ⟨ptr 4 0,ptr 3 0,ptr 4 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 832) ⟨word 0,ptr 3 0,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 833) ⟨word 0,ptr 0 293,word 270⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 835) ⟨ptr 33 1,ptr 3 0,ptr 33 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 836) ⟨ptr 33 2,ptr 3 0,ptr 33 2⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 837) ⟨ptr 33 2,word 1,ptr 33 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 838) ⟨word 1,ptr 0 293,word 4⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 842) ⟨word raw,ptr 33 1,word raw⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)

-- Each slice checks concrete instructions against the same complete
-- memory with a symbolic suffix and symbolic field words.
set_option maxHeartbeats 2300000 in
theorem allowedWalk (room : left+100 < feltModulus) (t : Route) :
    (prefixPlan amount target g left 1 ((allowed left old).before t)).Slice q r
      (reg 843 40 21) (allowed left old).path (reg 908 51 21) := by
  intro m c base prog read ys rest
  unfold prefixPlan at read
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  simp only [allowed,List.cons_append,List.nil_append,checkSteps,
    Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 843) ⟨word 1,ptr 0 293,word 8⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 851) ⟨word left,ptr 3 0,word left⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 852) ⟨word (left+100),word left,word 100⟩
      rfl rfl rfl (Route.added _ _ _ _ _ room rfl rfl rfl)
  · exact Route.run base prog read (atPC 854) ⟨word 0,ptr 0 293,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 856) ⟨word 1,ptr 0 293,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 858) ⟨word 1,word 1,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 859) ⟨word 1,ptr 0 293,word 12⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 871) ⟨word 0,ptr 0 293,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 873) ⟨word key,ptr 0 293,word key⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 875) ⟨word (ascii "StorageRead"),ptr 0 293,word (ascii "StorageRead")⟩
      rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 877) ⟨word (ascii "StorageRead"),ptr 3 0,word (ascii "StorageRead")⟩
      rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 878) ⟨word (left+100),ptr 3 0,word (left+100)⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 879) ⟨word 0,ptr 3 0,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 880) ⟨word key,ptr 3 0,word key⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 881) ⟨word 0,ptr 3 0,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 882) ⟨word 0,ptr 0 293,word 195⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 884) ⟨word old,ptr 3 0,word old⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 885) ⟨word 1,ptr 0 293,word 22⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 907) ⟨word old,ptr 2 2,word old⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)

#print axioms linkedWalk
#print axioms allowedWalk
end MeteredCounter.Callback.Plan
