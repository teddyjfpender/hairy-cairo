import MeteredCounterUpdateWalk
import MeteredCounterMiss
import MeteredCounterAddress

/-! Honest decrease trace. The argument span is empty at segment 4,
the owner has two independently checked limbs, and the system reply
is returned without copying its variable-length payload. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Decrease
set_option maxRecDepth 8192

private abbrev width := AddressTest.unit

def continuation (target fee left len : Nat) : Route :=
  let hi := target / width
  let lo := target % width
  { stack := ([word hi,word lo,word (hi*width),word ((2^128-width)+lo),word 1,ptr 4 0,
      word fee,word delegatedSelector,word (ascii "CallContract"),word 1] ++
      List.replicate 38 (word 0) ++ Update.returns 5 left 17 len).toArray
    checks := #[hi,lo,(2^128-width)+lo]
    sys := #[word (ascii "CallContract"),word fee,word target,word delegatedSelector,
      ptr 4 0,ptr 4 0,word left,word 1,ptr 32 0,ptr 32 len]
    path := [reg 811 27 21,reg 813 28 21,reg 814 29 21,reg 815 30 21,reg 816 31 21,
      reg 818 31 21,reg 819 31 21,reg 821 32 21,reg 822 33 21,reg 824 34 21,reg 826 35 21,
      reg 827 35 21,reg 828 35 21,reg 829 35 21,reg 830 35 21,reg 831 35 21,reg 832 35 21,
      reg 833 36 21,reg 1103 36 21,reg 1105 74 21,reg 1107 75 21,reg 1108 76 21,
      reg 1110 77 21,reg 1112 78 21,reg 1113 79 21,reg 1114 80 21] ++ Update.decrease.finalPanic }

def route (amount target g fee left len : Nat) : Route :=
  (Update.decrease.start amount g).before
    ((Update.decrease.paid target fee).before (continuation target fee left len))

variable {amount target g fee left len : Nat} {q : Request} {r : Receipt}
local notation "atPC" => opcode (image contract)

-- One pass over 35 concrete edges and 86 stack cells. As for the
-- constructor, allow for the large symbolic range-check immediates.
set_option maxHeartbeats 2500000 in
private theorem walkTail (valid : target < 2^251) :
    (route amount target g fee left len).Slice q r (reg 797 26 21)
      (continuation target fee left len).path (exitReg (Update.decrease.halt+12)) := by
  intro m c base prog read ys rest
  unfold route at read
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  obtain ⟨upper,_,_,shift,eq⟩ := AddressTest.limbs valid
  let hi := target / width
  let lo := target % width
  have rc : lo+(2^128-width) < feltModulus := by
    rw [Nat.add_comm]; exact shift.trans (by decide)
  simp only [continuation,Update.finalPanic,List.cons_append,List.nil_append,checkSteps,
    Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 797) ⟨word 1,ptr 0 293,word 14⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 811) ⟨word (hi*width),word hi,word width⟩
      rfl rfl rfl (Route.multiplied _ _ _ _ _ _ (upper.trans (by decide)) (by decide) rfl rfl rfl rfl)
  · exact Route.run base prog read (atPC 813) ⟨word target,word (hi*width),word lo⟩
      rfl rfl rfl (Route.total _ _ _ _ _ _ (valid.trans (by decide)) eq rfl rfl rfl)
  · exact Route.run base prog read (atPC 814) ⟨word hi,ptr 2 2,word hi⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 815) ⟨word lo,ptr 2 2,word lo⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 816) ⟨word ((2^128-width)+lo),word lo,word (2^128-width)⟩
      rfl rfl rfl (Route.addLeft _ _ _ _ _ rc rfl rfl rfl)
  · exact Route.run base prog read (atPC 818) ⟨word ((2^128-width)+lo),ptr 2 2,word ((2^128-width)+lo)⟩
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
  · exact Route.run base prog read (atPC 832) ⟨word 1,ptr 3 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 833) ⟨word 1,ptr 0 293,word 270⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1103) ⟨ptr 0 293,ptr 0 293,word 38⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1105) ⟨ptr 2 5,ptr 2 2,word 3⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1107) ⟨word left,ptr 3 0,word left⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 1108) ⟨ptr 3 17,ptr 3 0,word 17⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1110) ⟨word 1,ptr 0 293,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1112) ⟨ptr 32 0,ptr 3 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1113) ⟨ptr 32 len,ptr 3 0,ptr 32 len⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 1114) ⟨ptr 1 7,ptr 0 293,ptr 0 293⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 293) ⟨word 1,ptr 5 0,word 12⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 305) ⟨ptr 2 5,ptr 5 0,ptr 2 5⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 306) ⟨word left,ptr 5 0,word left⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 307) ⟨ptr 3 17,ptr 5 0,ptr 3 17⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 308) ⟨word 1,ptr 5 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 310) ⟨ptr 32 0,ptr 5 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 311) ⟨ptr 32 len,ptr 5 0,ptr 32 len⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 312) ⟨ptr 1 0,ptr 5 0,ptr 5 0⟩ rfl rfl rfl rfl

theorem walked (args : q.args = Update.calldata amount) (valid : target < 2^251)
    (bound : g < 2^64) : (route amount target g fee left len).Walked q external228 r := by
  let t := continuation target fee left len
  apply Route.Slice.close
  exact (Update.firstWalk .decrease args bound ((Update.decrease.paid target fee).before t)).trans
    ((Update.paidWalk .decrease amount g target fee t).trans (walkTail valid))

#print axioms walked
end MeteredCounter.Decrease
