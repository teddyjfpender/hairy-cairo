import MeteredCounterPolicyStage

/-! The checked u128 underflow path on the actual counter. It never
issues a write, even when that write would have run out of gas. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback.Plan
set_option maxRecDepth 8192
variable {q : Request} {r : Receipt} {amount target g left old : Nat}
local notation "atPC" => opcode (image contract)

/-- Underflow is represented by the field difference. Both the reverse
assertion at 908 and the shifted range-check assertion at 911 wrap once. -/
private theorem wrapped (r : Registers) (i : DecodedInstruction) (a b z : Nat)
    (next : Registers) (same : a+b = z+feltModulus)
    (how : i.res = .add) (op : i.opcode = .assertEq)
    (exec : updateRegisters r i ⟨word z,word a,word b⟩ (some (word z)) = .ok next) :
    (Execution.Base.finish r i ⟨word z,word a,word b⟩).toOption == some next := by
  refine Route.asserted _ _ _ _ ?_ op exec
  have eq : Felt.add (Felt.ofNat a) (Felt.ofNat b) = Felt.ofNat z := by
    change Felt.toZMod (Felt.add (Felt.ofNat a) (Felt.ofNat b)) = Felt.toZMod (Felt.ofNat z)
    rw [Felt.toZMod_add]
    apply Fin.ext
    change (a % feltModulus + b % feltModulus) % feltModulus = z % feltModulus
    rw [← Nat.add_mod,same,Nat.add_mod_right]
  simp only [Execution.Base.result,how]
  change (Except.ok (some (Value.felt (Felt.add (Felt.ofNat a) (Felt.ofNat b)))) :
    Execution.Base.Outcome (Option Value)) = .ok (some (word z))
  rw [eq]
  rfl

-- The CPU equations alone do not force old < amount. The range check
-- on the shifted difference is proved in the host obligations for
-- precisely the underflow stage.

-- Each slice checks concrete instructions against the same complete
-- memory with a symbolic suffix and symbolic field words.
set_option maxHeartbeats 2300000 in
theorem underflowWalk {s : World} (fits : amount < 2^128) :
    (prefixPlan amount target g left 1
      ((allowed left old).before (underflow amount old (left+100-5000)))).Slice q (shortfall s g left)
      (reg 908 51 21) (underflow amount old (left+100-5000)).path (exitReg (Update.decrease.halt+12)) := by
  intro m c base prog read ys rest
  unfold prefixPlan at read
  rw [Route.Piece.view_eq] at read
  simp only [Route.Piece.before] at read
  let diff := old+feltModulus-amount
  let shifted := old+2^128-amount
  let fee := left+100-5000
  have prime : 2^128 < feltModulus := by decide
  have reverse : diff+amount = old+feltModulus := by unfold diff; omega
  have check : diff+2^128 = shifted+feltModulus := by unfold diff shifted; omega
  simp only [underflow,Update.finalPanic,List.cons_append,List.nil_append,checkSteps,
    Bool.and_eq_true,rest,and_true]
  repeat' apply And.intro
  · exact Route.run base prog read (atPC 908) ⟨word old,word diff,word amount⟩
      rfl rfl rfl (wrapped _ _ _ _ _ _ reverse rfl rfl rfl)
  · exact Route.run base prog read (atPC 909) ⟨word 0,ptr 0 293,word 7⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 911) ⟨word shifted,word diff,word (2^128)⟩
      rfl rfl rfl (wrapped _ _ _ _ _ _ check rfl rfl rfl)
  · exact Route.run base prog read (atPC 913) ⟨word shifted,ptr 2 2,word shifted⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 914) ⟨ptr 0 293,ptr 0 293,word 135⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1049) ⟨ptr 0 293,ptr 0 293,word 12⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1051) ⟨ptr 1 21,ptr 0 1053,word 106⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1157) ⟨word underflowWord,ptr 0 1053,word underflowWord⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1159) ⟨ptr 1 68,ptr 0 1161,word (feltModulus-14)⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1145) ⟨ptr 0 1161,ptr 0 1161,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1147) ⟨word underflowWord,ptr 32 0,word underflowWord⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1148) ⟨ptr 32 0,ptr 0 1161,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1149) ⟨ptr 32 1,ptr 32 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1151) ⟨ptr 1 68,ptr 0 1161,ptr 0 1161⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1161) ⟨ptr 1 21,ptr 0 1053,ptr 0 1053⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1053) ⟨ptr 2 7,ptr 2 2,word 5⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1055) ⟨word fee,ptr 3 0,word fee⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 1056) ⟨ptr 3 24,ptr 3 0,word 24⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1058) ⟨word 1,ptr 0 293,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1060) ⟨ptr 32 0,ptr 0 293,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1061) ⟨ptr 32 1,ptr 0 293,ptr 32 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 1062) ⟨ptr 1 7,ptr 0 293,ptr 0 293⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 293) ⟨word 1,ptr 5 0,word 12⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 305) ⟨ptr 2 7,ptr 5 0,ptr 2 7⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 306) ⟨word fee,ptr 5 0,word fee⟩
      rfl rfl rfl (Route.asserted _ _ _ _ rfl rfl rfl)
  · exact Route.run base prog read (atPC 307) ⟨ptr 3 24,ptr 5 0,ptr 3 24⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 308) ⟨word 1,ptr 5 0,word 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 310) ⟨ptr 32 0,ptr 5 0,ptr 32 0⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 311) ⟨ptr 32 1,ptr 5 0,ptr 32 1⟩ rfl rfl rfl rfl
  · exact Route.run base prog read (atPC 312) ⟨ptr 1 0,ptr 5 0,ptr 5 0⟩ rfl rfl rfl rfl

#print axioms underflowWalk
end MeteredCounter.Callback.Plan
