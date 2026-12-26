import MeteredCounterPolicyStage

/-! A successful subtraction opens the write request. If it was
funded the CPU emits exactly the decreased event key and amount. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback.Plan
set_option maxRecDepth 8192
variable {q : Request} {r : Receipt} {amount target g left old : Nat}
local notation "atPC" => opcode (image contract)

def updating (amount old target g left : Nat) (t : Route) :=
  prefixPlan amount target g left 1
    ((allowed left old).before ((write (old-amount) (left+100-5000)).before t))

-- Each slice checks concrete instructions against the same complete
-- memory with a symbolic suffix and symbolic field words.
set_option maxHeartbeats 2300000 in
theorem writeWalk (valid : old < 2^128) (enough : amount ≤ old) (t : Route) :
    (updating amount old target g left t).Slice q r
      (reg 908 51 21) (write (old-amount) (left+100-5000)).path (reg 929 57 21) := by
  intro m c base prog read ys rest
  unfold updating prefixPlan at read
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  let fee := left+100-5000
  simp only [write,List.cons_append,List.nil_append,checkSteps,
    Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 908) ⟨word old,word (old-amount),word amount⟩
      rfl rfl rfl (Route.total _ _ _ _ _ _ (valid.trans (by decide)) (Nat.sub_add_cancel enough) rfl rfl rfl)
  · exact Route.run base prog read (atPC 909) ⟨word 1,ptr 0 293,word 7⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 916) ⟨word (old-amount),ptr 2 2,word (old-amount)⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 917) ⟨word fee,ptr 3 0,word fee⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 918) ⟨word 0,ptr 0 293,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 920) ⟨word key,ptr 0 293,word key⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 922) ⟨word (ascii "StorageWrite"),ptr 0 293,word (ascii "StorageWrite")⟩
      rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 924) ⟨word (ascii "StorageWrite"),ptr 3 0,word (ascii "StorageWrite")⟩
      rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 925) ⟨word fee,ptr 3 0,word fee⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 926) ⟨word 0,ptr 3 0,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 927) ⟨word key,ptr 3 0,word key⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 928) ⟨word (old-amount),ptr 3 0,word (old-amount)⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)

-- Each slice checks concrete instructions against the same complete
-- memory with a symbolic suffix and symbolic field words.
set_option maxHeartbeats 2300000 in
theorem eventWalk (t : Route) :
    (updating amount old target g left (emitting amount (left+100-5000) t)).Slice q r
      (reg 929 57 21) (emit amount (left+100-5000-5000)).path (reg 1008 72 21) := by
  intro m c base prog read ys rest
  unfold updating prefixPlan emitting at read
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  let fee := left+100-5000-5000
  simp only [emit,List.cons_append,List.nil_append,checkSteps,
    Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 929) ⟨word 0,ptr 3 0,word 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 930) ⟨word 0,ptr 0 293,word 107⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 932) ⟨ptr 0 293,ptr 0 293,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 934) ⟨ptr 0 293,ptr 0 293,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 936) ⟨word 3,ptr 0 293,word 3⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 938) ⟨word amount,ptr 0 293,word amount⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 939) ⟨word 0,ptr 0 293,word 12⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 941) ⟨word 1,ptr 0 293,word 6⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 947) ⟨word 3,ptr 0 293,word 3⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 949) ⟨ptr 0 293,ptr 0 293,word 26⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 975) ⟨word fee,ptr 3 0,word fee⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 976) ⟨word decreasedKey,ptr 0 293,word decreasedKey⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 978) ⟨word decreasedKey,ptr 33 0,word decreasedKey⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 979) ⟨word amount,ptr 34 0,word amount⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 980) ⟨word fee,ptr 0 293,word fee⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 981) ⟨ptr 33 0,ptr 0 293,ptr 33 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 982) ⟨ptr 33 1,ptr 33 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 984) ⟨ptr 34 0,ptr 0 293,ptr 34 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 985) ⟨ptr 34 1,ptr 34 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 987) ⟨ptr 0 293,ptr 0 293,word 13⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1000) ⟨word (ascii "EmitEvent"),ptr 0 293,word (ascii "EmitEvent")⟩
      rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1002) ⟨word (ascii "EmitEvent"),ptr 3 0,word (ascii "EmitEvent")⟩
      rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1003) ⟨word fee,ptr 3 0,word fee⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 1004) ⟨ptr 33 0,ptr 3 0,ptr 33 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1005) ⟨ptr 33 1,ptr 3 0,ptr 33 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1006) ⟨ptr 34 0,ptr 3 0,ptr 34 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1007) ⟨ptr 34 1,ptr 3 0,ptr 34 1⟩ rfl rfl rfl rfl

#print axioms writeWalk
#print axioms eventWalk
end MeteredCounter.Callback.Plan
