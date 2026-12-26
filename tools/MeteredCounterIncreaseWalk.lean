import MeteredCounterIncreasePlan

/-! The original overflow route and the funded normal write request.
Both derive their words from the same two u128 inputs. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Increase
set_option maxRecDepth 8192
variable {q : Request} {r : Receipt} {g amount old left : Nat}
local notation "atPC" => opcode (image contract)

-- As for the constructor, explicitly check all 32 CPU steps under the
-- same store. The 28-edge getter needed more than 1,200,000 heartbeats.
set_option maxHeartbeats 2200000 in
theorem overWalk {s : World} (small : old+amount < feltModulus) (large : 2^128 ≤ old+amount) :
    (begin amount old g (over old amount (g-5000))).Slice q (tooLarge s g)
      (reg 575 26 21) (over old amount (g-5000)).path (exitReg (Update.increase.halt+12)) := by
  intro m c base prog read ys rest
  unfold begin at read
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  simp only [over,Update.finalPanic,List.cons_append,List.nil_append,checkSteps,
    Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 575) ⟨word 1,ptr 0 177,word 22⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 597) ⟨word old,ptr 2 2,word old⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 598) ⟨word (old+amount),word old,word amount⟩
      rfl rfl rfl (Route.added _ _ _ _ _ small rfl rfl rfl)
  · exact Route.run base prog read (atPC 599) ⟨word 0,ptr 0 177,word 7⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 601) ⟨word (old+amount),word (old+amount-2^128),word (2^128)⟩
      rfl rfl rfl (Route.total _ _ _ _ _ _ small (Nat.sub_add_cancel large) rfl rfl rfl)
  · exact Route.run base prog read (atPC 603) ⟨word (old+amount-2^128),ptr 2 2,word (old+amount-2^128)⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 604) ⟨ptr 0 177,ptr 0 177,word 135⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 739) ⟨ptr 0 177,ptr 0 177,word 12⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 741) ⟨ptr 1 21,ptr 0 743,word 411⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1152) ⟨word overflowWord,ptr 0 743,word overflowWord⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1154) ⟨ptr 1 44,ptr 0 1156,word (feltModulus-9)⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1145) ⟨ptr 0 1156,ptr 0 1156,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1147) ⟨word overflowWord,ptr 32 0,word overflowWord⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1148) ⟨ptr 32 0,ptr 0 1156,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1149) ⟨ptr 32 1,ptr 32 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1151) ⟨ptr 1 44,ptr 0 1156,ptr 0 1156⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1156) ⟨ptr 1 21,ptr 0 743,ptr 0 743⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 743) ⟨ptr 2 4,ptr 2 2,word 2⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 745) ⟨word (g-5000),ptr 3 0,word (g-5000)⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 746) ⟨ptr 3 7,ptr 3 0,word 7⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 748) ⟨word 1,ptr 0 177,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 750) ⟨ptr 32 0,ptr 0 177,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 751) ⟨ptr 32 1,ptr 0 177,ptr 32 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 752) ⟨ptr 1 7,ptr 0 177,ptr 0 177⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 177) ⟨word 1,ptr 5 0,word 12⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 189) ⟨ptr 2 4,ptr 5 0,ptr 2 4⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 190) ⟨word (g-5000),ptr 5 0,word (g-5000)⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 191) ⟨ptr 3 7,ptr 5 0,ptr 3 7⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 192) ⟨word 1,ptr 5 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 194) ⟨ptr 32 0,ptr 5 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 195) ⟨ptr 32 1,ptr 5 0,ptr 32 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 196) ⟨ptr 1 0,ptr 5 0,ptr 5 0⟩ rfl rfl rfl rfl

theorem writeWalk (small : old+amount < feltModulus) (t : Route) :
    (begin amount old g ((toWrite old amount (g-5000)).before t)).Slice q r
      (reg 575 26 21) (toWrite old amount (g-5000)).path (reg 619 33 21) := by
  intro m c base prog read ys rest
  unfold begin at read
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  simp only [toWrite,List.cons_append,List.nil_append,checkSteps,
    Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 575) ⟨word 1,ptr 0 177,word 22⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 597) ⟨word old,ptr 2 2,word old⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 598) ⟨word (old+amount),word old,word amount⟩
      rfl rfl rfl (Route.added _ _ _ _ _ small rfl rfl rfl)
  · exact Route.run base prog read (atPC 599) ⟨word 1,ptr 0 177,word 7⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 606) ⟨word (old+amount),ptr 2 2,word (old+amount)⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 607) ⟨word (g-5000),ptr 3 0,word (g-5000)⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 608) ⟨word 0,ptr 0 177,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 610) ⟨word key,ptr 0 177,word key⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 612) ⟨word (ascii "StorageWrite"),ptr 0 177,word (ascii "StorageWrite")⟩
      rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 614) ⟨word (ascii "StorageWrite"),ptr 3 0,word (ascii "StorageWrite")⟩
      rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 615) ⟨word (g-5000),ptr 3 0,word (g-5000)⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 616) ⟨word 0,ptr 3 0,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 617) ⟨word key,ptr 3 0,word key⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 618) ⟨word (old+amount),ptr 3 0,word (old+amount)⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)

#print axioms overWalk
#print axioms writeWalk
end MeteredCounter.Increase
