import MeteredCounterRefusalPlan

/-! Each original instruction of each panic witness is verified with
the same CPU checker used by the accepted frame. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter
set_option maxRecDepth 8192

variable {caller owner budget : Nat} {s : World} {g : Nat}
local notation "query" => request caller owner s budget
local notation "instr" => opcode (image contract)

-- Keep the dynamic value on the right of a large constant to avoid
-- recursing through that literal during definitional equality.
private theorem openAdd (r : Registers) (i : DecodedInstruction) (a b : Nat)
    (next : Registers) (small : a+b < feltModulus)
    (how : i.res = .add) (op : i.opcode = .assertEq)
    (step : updateRegisters r i ⟨word (b+a),word a,word b⟩ (some (word (b+a))) = .ok next) :
    (finish r i ⟨word (b+a),word a,word b⟩).toOption == some next := by
  rw [Nat.add_comm b a] at step ⊢
  exact Route.added r i a b next small how op step

private theorem oneEdge {m : Store} {c : Statement} {cur nxt : Registers}
    (i : DecodedInstruction) (o : Operands) (regs : RegistersValid cur)
    (load : fetch m cur = .ok i) (bound : c.Covers cur i)
    (ext : i.opcodeExtension = .stone) (ops : readOperands m cur i = .ok o)
    (ok : (finish cur i o).toOption == some nxt) : edge c m cur nxt := by
  simp [edge,regs,load,bound,ext,ops]
  exact beq_iff_eq.mp ok

private theorem largeConstant {m : Store} {c : Statement} (small : g < 4480)
    (base : c.programBase = ⟨0,0⟩) (prog : c.program = image contract)
    (read : m.read = (Refusal.withdrawal.plan g).view query (refused .withdrawal s budget)) :
    edge c m (reg 2 8 7) (reg 4 9 7) := by
  rw [Route.fast_eq] at read
  have sm : g+(2^128-4480) < feltModulus := by have : 2^128 < feltModulus := (by decide); omega
  refine oneEdge (instr 2) ⟨word ((2^128-4480)+g),word g,word (2^128-4480)⟩
    (by decide) ?_ ?_ rfl ?_ (openAdd _ _ _ _ _ sm rfl rfl rfl)
  · unfold fetch readCell;rw [read];rfl
  · unfold Statement.Covers;rw [base,prog];decide
  · unfold readOperands readCell;rw [read];rfl
-- As in MeteredCounterPath, reduce the closed edges together and handle
-- open gas arithmetic explicitly. The default is too small for 20 edges.
set_option maxHeartbeats 1600000 in
theorem withdrawal_walk (small : g < 4480) :
    (Refusal.withdrawal.plan g).Walked query entry (refused .withdrawal s budget) := by
  intro m c base prog last read
  have debit := largeConstant small base prog read
  rw [Route.fast_eq] at read
  simp only [Refusal.plan,checkSteps,Bool.and_eq_true,last,beq_iff_eq]
  repeat' apply And.intro
  all_goals
    first
    | exact debit
    | exact True.intro
    | exact Eq.refl (exitReg 23)
    | unfold edge fetch readOperands readCell
      rw [read]
      simp only [Statement.Covers,base,prog]
  · rfl
  · exact Route.asserted (reg 4 9 7) (instr 4)
      ⟨word ((2^128-4480)+g),ptr 2 0,word ((2^128-4480)+g)⟩ (reg 5 9 7) rfl rfl rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Route.asserted (reg 105 18 7) (instr 105)
      ⟨word g,ptr 5 0,word g⟩ (reg 106 19 7) rfl rfl rfl
  all_goals rfl

-- Same reduction limit for the 22-edge walk with the unsuccessful read.
set_option maxHeartbeats 1600000 in
theorem storage_walk (small : g < 5000) :
    (Refusal.storage.plan g).Walked query entry (refused .storage s budget) := by
  intro m c base prog last read
  rw [Route.fast_eq] at read
  simp only [Refusal.plan,checkSteps,Bool.and_eq_true,last,beq_iff_eq]
  repeat' apply And.intro
  all_goals
    first
    | exact True.intro
    | exact Eq.refl (exitReg 20)
    | unfold edge fetch readOperands readCell
      rw [read]
      simp only [Statement.Covers,base,prog]
  · rfl
  · exact openAdd (reg 7 8 7) (instr 7) g 4480 (reg 9 9 7)
      (by have : 5000+4480 < feltModulus := (by decide); omega) rfl rfl rfl
  · exact Route.asserted (reg 9 9 7) (instr 9)
      ⟨word g,ptr 2 0,word g⟩ (reg 10 9 7) rfl rfl rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Route.asserted (reg 33 13 7) (instr 33)
      ⟨word g,ptr 3 0,word g⟩ (reg 34 13 7) rfl rfl rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Route.asserted (reg 93 15 7) (instr 93)
      ⟨word g,ptr 3 0,word g⟩ (reg 94 16 7) rfl rfl rfl
  all_goals rfl

#print axioms withdrawal_walk
#print axioms storage_walk
end MeteredCounter
