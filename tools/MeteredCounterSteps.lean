import MeteredCounterImage

/-! Eliminate the counter's indexed syscall, range-check and arithmetic
instructions in a trace with arbitrary preassigned memory. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter

variable {m : Store} {last n pc ap fp : Nat} {words : Array Felt}

/-- The indexed value must agree with the specified cell in a segment.
This covers assignments in either direction, with or without AP increment. -/
theorem indexed (program : Program m words) (run : Walk m last n (reg pc ap fp))
    (d x : Nat) (seg : Int) (offset : Nat) (advance : Bool)
    (base : Read m x (ptr seg 0)) (window : Window words pc ap fp d x)
    (indirect : (opcode words pc).op1Addr = .op0)
    (delta : (opcode words pc).off2 = (offset : Int))
    (how : Uses (opcode words pc) .op1 .assertEq .regular
      (if advance then .add1 else .regular) .regular)
    (size : (opcode words pc).size = 1) :
    ∃ v k, Read m d v ∧ m.read ⟨seg,offset⟩ = some v ∧
      Walk m last k (reg (pc+1) (ap+advance.toNat) fp) ∧ n = k+1 := by
  obtain ⟨dst,left,right,a,res,⟨p,b,f⟩,k,rd,rl,atRight,ry,hr,ha,hf,hb,hpc,tail,len⟩ :=
    takeStep program run d x window
  simp only [Uses,Prod.mk.injEq] at how
  obtain ⟨result,op,fpu,apu,pcu⟩ := how
  simp only [ResultRule,Asserts,FpRule,ApRule,PcRule,op,fpu,apu,pcu,result] at hr ha hf hb hpc
  rw [stack rl base] at atRight
  simp only [Op1At,indirect,delta,ptr,Value.relocatable.injEq] at atRight
  obtain ⟨_,rfl,_,_,_,off⟩ := atRight
  simp only [Int.natCast_zero,zero_add,Int.toNat_natCast] at off
  rw [← off] at ry
  obtain rfl : dst = right := Option.some.inj (ha.symm.trans hr)
  have hp : (⟨0,pc + (opcode words pc).size⟩ : Address) = p := hpc.2.2
  have htop : b = ap + advance.toNat := by cases advance; exact hb; exact hb.1
  rw [size] at hp
  rw [← hp,htop,hf] at tail
  exact ⟨_,k,rd,ry,tail,len⟩

/-- Multiplication by a program literal constrains both the type and
the field value of the product. -/
theorem product (program : Program m words) (run : Walk m last n (reg pc ap fp))
    (d x v : Nat) (window : Window words pc ap fp d x)
    (src : source (reg pc ap fp) (opcode words pc) = some (.cell ⟨0,pc+1⟩))
    (imm : m.read ⟨0,pc+1⟩ = some (word v))
    (how : Uses (opcode words pc) .mul .assertEq .regular .add1 .regular)
    (size : (opcode words pc).size = 2) :
    ∃ (z : Felt) (k : Nat), Read m x (.felt z) ∧ Read m d (.felt (z * Felt.ofNat v)) ∧
      Walk m last k (reg (pc+2) (ap+1) fp) ∧ n = k+1 := by
  obtain ⟨dst,left,right,a,res,⟨p,b,f⟩,k,rd,rl,atRight,ry,hr,ha,hf,hb,hpc,tail,len⟩ :=
    takeStep program run d x window
  simp only [Uses,Prod.mk.injEq] at how
  obtain ⟨result,op,fpu,apu,pcu⟩ := how
  simp only [ResultRule,Asserts,FpRule,ApRule,PcRule,op,fpu,apu,pcu,result] at hr ha hf hb hpc
  have hp : (⟨0,pc + (opcode words pc).size⟩ : Address) = p := hpc.2.2
  rw [size] at hp
  rw [← hp,hb.1,hf] at tail
  obtain ⟨z,g,rfl,rfl,mul⟩ := hr
  have eq : g = Felt.ofNat v := Value.felt.inj (fixed (reads src atRight ry) imm)
  rw [Option.some.inj (ha.symm.trans mul),eq] at rd
  exact ⟨z,k,rl,rd,tail,len⟩

/-- An assertion of a sum without an AP increment. -/
theorem plainAdd (program : Program m words) (run : Walk m last n (reg pc ap fp))
    (d x v : Nat) (window : Window words pc ap fp d x)
    (src : source (reg pc ap fp) (opcode words pc) = some (.cell ⟨0,pc+1⟩))
    (imm : m.read ⟨0,pc+1⟩ = some (word v))
    (how : Uses (opcode words pc) .add .assertEq .regular .regular .regular)
    (size : (opcode words pc).size = 2) :
    ∃ dst left k, Read m d dst ∧ Read m x left ∧ ValueSum left (word v) dst ∧
      Walk m last k (reg (pc+2) ap fp) ∧ n = k+1 := by
  obtain ⟨dst,left,right,a,res,⟨p,b,f⟩,k,rd,rl,atRight,ry,hr,ha,hf,hb,hpc,tail,len⟩ :=
    takeStep program run d x window
  simp only [Uses,Prod.mk.injEq] at how
  obtain ⟨result,op,fpu,apu,pcu⟩ := how
  simp only [ResultRule,Asserts,FpRule,ApRule,PcRule,op,fpu,apu,pcu,result] at hr ha hf hb hpc
  have hp : (⟨0,pc + (opcode words pc).size⟩ : Address) = p := hpc.2.2
  rw [size] at hp
  rw [← hp,hb,hf] at tail
  obtain ⟨y,sum,same⟩ := hr
  rw [fixed (reads src atRight ry) imm,Option.some.inj (same.symm.trans ha)] at sum
  exact ⟨dst,left,k,rd,rl,sum,tail,len⟩

/-- An addition to offset zero specifies the new offset exactly. -/
theorem offsetFromZero {s : Int} {a : Nat} {v : Value} (small : a < feltModulus)
    (sum : ValueSum (ptr s 0) (word a) v) : v = ptr s a := by
  obtain ⟨b,h,rfl⟩ := sum
  rw [← h.2.2]
  show (.relocatable ⟨s,(0 + Felt.ofNat a).val⟩ : Value) = _
  rw [zero_add]
  simp [ptr,Felt.ofNat,Nat.mod_eq_of_lt small]

#print axioms indexed
#print axioms product
#print axioms plainAdd
#print axioms offsetFromZero
end MeteredCounter
