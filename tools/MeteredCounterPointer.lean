import MeteredCounterFrame

/-! Split a checked base pointer and a nonnegative displacement. This
accounts for a caller passing an interior range-check pointer to a callee. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter

variable {m : Store} {last n pc ap fp : Nat} {words : Array Felt}

/-- The indexed value must agree with the specified cell in a segment.
This covers assignments in either direction, with or without AP increment. -/
theorem relative (program : Program m words) (run : Walk m last n (reg pc ap fp))
    (d x : Nat) (seg : Int) (start offset : Nat) (advance : Bool)
    (base : Read m x (ptr seg start)) (window : Window words pc ap fp d x)
    (indirect : (opcode words pc).op1Addr = .op0)
    (delta : (opcode words pc).off2 = (offset : Int))
    (how : Uses (opcode words pc) .op1 .assertEq .regular
      (if advance then .add1 else .regular) .regular)
    (size : (opcode words pc).size = 1) :
    ∃ v k, Read m d v ∧ m.read ⟨seg,start+offset⟩ = some v ∧
      Walk m last k (reg (pc+1) (ap+advance.toNat) fp) ∧ n = k+1 := by
  obtain ⟨dst,left,right,a,res,⟨p,b,f⟩,k,rd,rl,atRight,ry,hr,ha,hf,hb,hpc,tail,len⟩ :=
    takeStep program run d x window
  simp only [Uses,Prod.mk.injEq] at how
  obtain ⟨result,op,fpu,apu,pcu⟩ := how
  simp only [ResultRule,Asserts,FpRule,ApRule,PcRule,op,fpu,apu,pcu,result] at hr ha hf hb hpc
  rw [stack rl base] at atRight
  simp only [Op1At,indirect,delta,ptr,Value.relocatable.injEq] at atRight
  obtain ⟨_,rfl,_,_,_,off⟩ := atRight
  simp only [← Nat.cast_add,Int.toNat_natCast] at off
  rw [← off] at ry
  obtain rfl : dst = right := Option.some.inj (ha.symm.trans hr)
  have hp : (⟨0,pc + (opcode words pc).size⟩ : Address) = p := hpc.2.2
  have htop : b = ap + advance.toNat := by cases advance; exact hb; exact hb.1
  rw [size] at hp
  rw [← hp,htop,hf] at tail
  exact ⟨_,k,rd,ry,tail,len⟩

/-- Two range checks at the same offset have the same scalar value. -/
theorem bounded {i : Nat} {v : Value}
    (ranges : Ranges m) (rd : m.read ⟨2,i⟩ = some v)
    {f : Felt} (equals : v = .felt f) : f.val < 2^128 := by
  obtain ⟨x,eq,small⟩ := ranges i v rd
  rw [← Value.felt.inj (equals.symm.trans eq)] at small
  exact small

#print axioms relative
#print axioms bounded
end MeteredCounter
