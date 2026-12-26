import MeteredCounterRoute

/-! Progress rules for the CPU path of a counter route. The fast view
avoids mapping the entire class for each instruction lookup. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Route
set_option maxRecDepth 8192

def fast (t : Route) (q : Request) (r : Receipt) : MemoryView := fun a =>
  if a.segment = 0 then
    if a.offset = (image contract).size then some (ptr 6 0)
    else ((image contract)[a.offset]?).map Value.felt
  else t.view q r a

theorem fast_eq (t : Route) (q : Request) (r : Receipt) : t.view q r = t.fast q r := by
  funext a
  rcases a with ⟨s,i⟩
  by_cases h : s = 0
  · subst s
    by_cases hi : i < (image contract).size
    · simp [fast,view,Segments.view,memory,hi,ne_of_lt hi,List.getElem?_append_left]
    · have le := Nat.le_of_not_lt hi
      have len : ((image contract).toList.map Value.felt).length ≤ i := by simpa
      rw [show t.view q r ⟨0,i⟩ =
        ((image contract).toList.map Value.felt ++ [ptr 6 0])[i]? from by
          simp [view,Segments.view,memory], List.getElem?_append_right len]
      by_cases eq : i = (image contract).size
      · simp [fast,eq]
      · have pos : 0 < i - (image contract).size := by omega
        simp [fast,eq,Array.getElem?_eq_none le,
          List.getElem?_eq_none (show [ptr 6 0].length ≤ i - (image contract).size from pos)]
  · simp [fast,h]

theorem asserted (r : Registers) (i : DecodedInstruction) (o : Operands)
    (next : Registers) (arith : result i o.op0 o.op1 = .ok (some o.dst))
    (op : i.opcode = .assertEq) (step : updateRegisters r i o (some o.dst) = .ok next) :
    (finish r i o).toOption == some next := by
  have check : assertOpcode r i o (some o.dst) = .ok () := by simp [assertOpcode,op]; rfl
  simp [finish,arith,check,step,bind,Except.bind,Except.toOption]

theorem added (r : Registers) (i : DecodedInstruction) (a b : Nat)
    (next : Registers) (small : a+b < feltModulus)
    (how : i.res = .add) (op : i.opcode = .assertEq)
    (step : updateRegisters r i ⟨word (a+b),word a,word b⟩ (some (word (a+b))) = .ok next) :
    (finish r i ⟨word (a+b),word a,word b⟩).toOption == some next := by
  refine asserted _ _ _ _ ?_ op step
  have ha : a < feltModulus := by omega
  have hb : b < feltModulus := by omega
  have add : Felt.add (Felt.ofNat a) (Felt.ofNat b) = Felt.ofNat (a+b) := by
    apply Fin.ext
    simp [Felt.add,Felt.ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt small,small]
  simp only [result,how]
  change (Except.ok (some (Value.felt (Felt.add (Felt.ofNat a) (Felt.ofNat b)))) :
      Execution.Base.Outcome (Option Value)) = .ok (some (word (a+b)))
  rw [add]
  rfl

#print axioms fast_eq
#print axioms asserted
#print axioms added
end MeteredCounter.Route
