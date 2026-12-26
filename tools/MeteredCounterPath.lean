import MeteredCounterWitness

/-! The constructive walk reads all program words and operands from
the same store. Every assertion, branch, stop and return is checked. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter
set_option maxRecDepth 8192

private theorem asserted (r : Registers) (i : DecodedInstruction) (o : Operands)
    (next : Registers) (arith : result i o.op0 o.op1 = .ok (some o.dst))
    (op : i.opcode = .assertEq) (step : updateRegisters r i o (some o.dst) = .ok next) :
    (finish r i o).toOption == some next := by
  have check : assertOpcode r i o (some o.dst) = .ok () := by simp [assertOpcode,op]; rfl
  simp [finish,arith,check,step,bind,Except.bind,Except.toOption]

private theorem addWords (a b : Nat) (small : a+b < feltModulus) :
    Felt.add (Felt.ofNat a) (Felt.ofNat b) = Felt.ofNat (a+b) := by
  have ha : a < feltModulus := by omega
  have hb : b < feltModulus := by omega
  apply Fin.ext
  simp [Felt.add,Felt.ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt small,small]

local notation "atPC" => opcode (image contract)

-- Avoid evaluating an array map of the entire image at each PC.
private def fetchView (g v left : Nat) : MemoryView := fun a =>
  if a.segment = 0 then
    if a.offset = (image contract).size then some (ptr 6 0)
    else ((image contract)[a.offset]?).map Value.felt
  else if a.segment = 1 then
    #[ptr 2 0,word (g+4480),ptr 3 0,ptr 4 0,ptr 4 0,ptr 1 0,ptr 5 0,
      word 1,word g,word 0,word 0,word key,word (ascii "StorageRead"),word 0,
      word v,word 1,word left,ptr 32 0,ptr 2 2,word (left+1640),
      ptr 3 7,word 0,ptr 32 0,ptr 32 1][a.offset]?
  else if a.segment = 3 then
    #[word (ascii "StorageRead"),word g,word 0,word key,word left,word 0,word v][a.offset]?
  else view g v a

private theorem fetchView_eq (g v : Nat) : view g v = fetchView g v (g-5000) := by
  funext a
  rcases a with ⟨s,i⟩
  by_cases h : s = 0
  · subst s
    by_cases hi : i < (image contract).size
    · simp [fetchView,view,segments,hi,ne_of_lt hi,List.getElem?_append_left]
    · have le := Nat.le_of_not_lt hi
      have len : ((image contract).toList.map Value.felt).length ≤ i := by simpa
      rw [show view g v ⟨0,i⟩ =
        ((image contract).toList.map Value.felt ++ [ptr 6 0])[i]? from by
          simp [view,segments], List.getElem?_append_right len]
      by_cases eq : i = (image contract).size
      · simp [fetchView,eq]
      · have pos : 0 < i - (image contract).size := by omega
        simp [fetchView,eq,Array.getElem?_eq_none le,
          List.getElem?_eq_none (show [ptr 6 0].length ≤ i - (image contract).size from pos)]
  · by_cases stack : s = 1
    · subst s; rfl
    by_cases sys : s = 3
    · subst s; rfl
    simp [fetchView,h,stack,sys]

-- Lean 4.23.0-rc2 timed out at PC 7 with the default and at PC 69 with 1,200,000 heartbeats.
-- Keep one complete walk so all instruction obligations use the same memory.
set_option maxHeartbeats 2000000 in
/-- The selected register trace is a checked walk through the actual CASM
for all representable gas values and all stored u128 words. -/
theorem checkedPath {g v : Nat} {m : Store} {c : Statement}
    (base : c.programBase = ⟨0,0⟩) (prog : c.program = image contract)
    (last : c.final = exitReg 24) (read : m.read = view g v) (small : g < 2^64) :
    checkSteps c m (initial entry) rows := by
  rw [fetchView_eq] at read
  have leftBound : g-5000 < 2^64 := (Nat.sub_le ..).trans_lt small
  generalize g-5000 = left at read leftBound
  simp only [rows,checkSteps,Bool.and_eq_true,last,beq_iff_eq]
  repeat' apply And.intro
  all_goals
    first
    | exact True.intro
    | exact Eq.refl (exitReg 24)
    | unfold edge fetch readOperands readCell
      rw [read]
      simp only [Statement.Covers,base,prog]
  · rfl  -- pc 0
  · change ((finish (reg 7 8 7) (atPC 7) ⟨word (g+4480),word g,word 4480⟩).toOption ==
      some (reg 9 9 7)) = true
    refine asserted _ _ _ _ ?_ rfl rfl
    change (Except.ok (some (Value.felt (Felt.add (Felt.ofNat g) (Felt.ofNat 4480)))) :
      Execution.Base.Outcome (Option Value)) = .ok (some (word (g+4480)))
    rw [addWords g 4480 (by have : 2^64+4480 < feltModulus := (by decide); omega)]
    rfl
  · change ((finish (reg 9 9 7) (atPC 9) ⟨word g,ptr 2 0,word g⟩).toOption ==
      some (reg 10 9 7)) = true
    exact asserted _ _ _ _ rfl rfl rfl
  · rfl  -- pc 10
  · rfl  -- pc 11
  · rfl  -- pc 13
  · rfl  -- pc 26
  · rfl  -- pc 28
  · rfl  -- pc 30
  · rfl  -- pc 32
  · change ((finish (reg 33 13 7) (atPC 33) ⟨word g,ptr 3 0,word g⟩).toOption ==
      some (reg 34 13 7)) = true
    exact asserted _ _ _ _ rfl rfl rfl
  · rfl  -- pc 34
  · rfl  -- pc 35
  · rfl  -- pc 36
  · rfl  -- pc 37
  · change ((finish (reg 39 14 7) (atPC 39) ⟨word v,ptr 3 0,word v⟩).toOption ==
      some (reg 40 15 7)) = true
    exact asserted _ _ _ _ rfl rfl rfl
  · rfl  -- pc 40
  · change ((finish (reg 62 16 7) (atPC 62) ⟨word v,ptr 2 0,word v⟩).toOption ==
      some (reg 63 16 7)) = true
    exact asserted _ _ _ _ rfl rfl rfl
  · change ((finish (reg 63 16 7) (atPC 63) ⟨word left,ptr 3 0,word left⟩).toOption ==
      some (reg 64 17 7)) = true
    exact asserted _ _ _ _ rfl rfl rfl
  · rfl  -- pc 64
  · change ((finish (reg 66 18 7) (atPC 66) ⟨word v,ptr 32 0,word v⟩).toOption ==
      some (reg 67 18 7)) = true
    exact asserted _ _ _ _ rfl rfl rfl
  · rfl  -- pc 67
  · change ((finish (reg 69 19 7) (atPC 69)
      ⟨word (left+1640),word left,word 1640⟩).toOption == some (reg 71 20 7)) = true
    refine asserted _ _ _ _ ?_ rfl rfl
    change (Except.ok (some (Value.felt (Felt.add (Felt.ofNat left) (Felt.ofNat 1640)))) :
      Execution.Base.Outcome (Option Value)) = .ok (some (word (left+1640)))
    rw [addWords left 1640 (by have : 2^64+1640 < feltModulus := (by decide); omega)]
    rfl
  · rfl  -- pc 71
  · rfl  -- pc 73
  · rfl  -- pc 75
  · rfl  -- pc 76
  · rfl  -- pc 78

#print axioms checkedPath
end MeteredCounter
