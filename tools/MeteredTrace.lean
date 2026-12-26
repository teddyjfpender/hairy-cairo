import MeteredABI

/-! Eliminate an arbitrary accepted trace one instruction at a time. Each
step exposes the VM's own declarative equations. No generated witness or
assumptions on the values of private cells are needed. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base

namespace MeteredTrace

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def reg (pc ap fp : Nat) : Registers := ⟨⟨0,pc⟩,ap,fp⟩
def exitReg (last : Nat) : Registers := ⟨⟨5,0⟩,last,0⟩
def Read (m : Store) (a : Nat) (v : Value) := m.read ⟨1,a⟩ = some v
def Program (m : Store) (code : Array Felt) :=
  ∀ i : Fin code.size, m.read ⟨0,i⟩ = some (.felt code[i])

def Walk (m : Store) (last n : Nat) (r : Registers) : Prop :=
  ∃ (c : Statement) (rs : List Registers), c.programBase = ⟨0,0⟩ ∧ c.final = exitReg last ∧ ExecutionTrace c m r rs ∧ rs.length = n

variable {m : Store} {last n pc ap fp : Nat} {code : Array Felt}

theorem finishWalk (h : Walk m last n (exitReg ap))
    : ap = last ∧ n = 0 := by
  obtain ⟨c,rs,base,endReg,trace,len⟩ := h
  generalize eq : exitReg ap = r at trace
  cases trace with
  | done =>
    rw [endReg] at eq
    exact ⟨congrArg Registers.ap eq,len.symm⟩
  | step inside _ _ =>
    obtain ⟨i,_,covers⟩ := inside
    subst r
    simp [Statement.Covers,base,exitReg] at covers

def opcode (code : Array Felt) (pc : Nat) : DecodedInstruction :=
  (decodeInstruction (code[pc]?.getD 0).val).toOption.getD
    ((decodeInstruction 2345108766317314046).toOption.get (by decide))

structure Window (code : Array Felt) (pc ap fp d x : Nat) : Prop where
  inside : pc < code.size
  decode : decodeInstruction (code[pc]?.getD 0).val = .ok (opcode code pc)
  dst : let i := opcode code pc
        let a := registerAddress (reg pc ap fp) i.dstRegister
        (a.offset + i.off0).toNat = d ∧ a.segment = 1
  left : let i := opcode code pc
         let a := registerAddress (reg pc ap fp) i.op0Register
         (a.offset + i.off1).toNat = x ∧ a.segment = 1

theorem takeStep (program : Program m code) (run : Walk m last n (reg pc ap fp))
    (d x : Nat) (window : Window code pc ap fp d x) :
    let i := opcode code pc
    let r := reg pc ap fp
    ∃ (dst left right : Value) (a : Address) (res : Option Value) (next : Registers) (k : Nat),
      Read m d dst ∧ Read m x left ∧ Op1At r i left a ∧ m.read a = some right ∧
      ResultRule i ⟨dst,left,right⟩ res ∧ Asserts r i ⟨dst,left,right⟩ res ∧
      FpRule r i dst next.fp ∧ ApRule r i res next.ap ∧
      PcRule r i ⟨dst,left,right⟩ res next.pc ∧ Walk m last k next ∧ n = k + 1 := by
  obtain ⟨c,rs,base,endReg,trace,len⟩ := run
  generalize eq : reg pc ap fp = r at trace
  cases trace with
  | done => rw [endReg] at eq; simp [reg,exitReg] at eq
  | @step _ next rest _ cpu tail =>
    subst r
    obtain ⟨_,_,w,i,⟨dst,left,right⟩,res,cell,valid,encoding,_,_,
      ⟨ad,ax,a,hd,hx,rd,rx,atRight,ry⟩,hr,ha,hf,hap,hpc⟩ := cpu
    have wordAt := program ⟨pc,window.inside⟩
    change m.read ⟨0,pc⟩ = some (.felt w) at cell
    have equalWord := Value.felt.inj (Option.some.inj (cell.symm.trans wordAt))
    have hi := (decodeInstruction_ok_iff _ _).mpr ⟨valid,encoding⟩
    have decode := window.decode
    rw [Array.getElem?_eq_getElem window.inside,Option.getD_some] at decode
    rw [equalWord] at hi
    have same := Except.ok.inj (hi.symm.trans decode)
    subst i
    have offset {a b : Address} {j : Int} {k : Nat}
        (h : Offset a j b) (idx : (a.offset + j).toNat = k ∧ a.segment = 1) :
        b = ⟨1,k⟩ := by rw [← h.2.2.2,← idx.1,← idx.2]
    rw [offset hd window.dst] at rd
    rw [offset hx window.left] at rx
    exact ⟨dst,left,right,a,res,next,rest.length,rd,rx,atRight,ry,hr,ha,hf,hap,hpc,
      ⟨c,rest,base,endReg,tail,rfl⟩,len.symm⟩


/-- A direct or zero-displacement indirect operand. -/
inductive Source where
  | cell (address : Address)
  | deref
  deriving DecidableEq

def source (r : Registers) (i : DecodedInstruction) : Option Source :=
  let atBase := fun (a : Address) =>
    some (Source.cell {a with offset := (a.offset + i.off2).toNat})
  match i.op1Addr with
  | .ap => atBase r.apAddr
  | .fp => atBase r.fpAddr
  | .imm => atBase r.pc
  | .op0 => if i.off2 = 0 then some .deref else none

def Source.Holds (s : Source) (mem : Store) (x y : Value) : Prop :=
  match s with
  | .cell a => mem.read a = some y
  | .deref => ∃ a, x = .relocatable a ∧ mem.read a = some y

theorem reads {r : Registers} {i : DecodedInstruction} {src : Source}
    {x y : Value} {a : Address} (bound : source r i = some src)
    (right : Op1At r i x a) (cell : m.read a = some y) : src.Holds m x y := by
  cases op : i.op1Addr <;> simp only [source,op,Op1At,Option.some.injEq] at bound right
  · split at bound
    · rename_i zero
      obtain ⟨b,rfl,offset⟩ := right
      simp [Offset,zero] at offset
      cases bound
      exact ⟨b,rfl,by rw [← offset.2.2] at cell; exact cell⟩
    · contradiction
  · subst src; rw [← right.2.2.2.2] at cell; exact cell
  · subst src; rw [← right.2.2.2] at cell; exact cell
  · subst src; rw [← right.2.2.2] at cell; exact cell

def Uses (i : DecodedInstruction) (res : Res) (op : Opcode) (f : FpUpdate)
    (a : ApUpdate) (p : PcUpdate) : Prop :=
  (i.res,i.opcode,i.fpUpdate,i.apUpdate,i.pcUpdate) = (res,op,f,a,p)

variable {d x : Nat} {src : Source}

def Relation (add : Bool) (left right dst : Value) : Prop :=
  if add then ValueSum left right dst else right = dst

theorem assign (program : Program m code) (run : Walk m last n (reg pc ap fp))
    (d x : Nat) (src : Source) (add : Bool) (window : Window code pc ap fp d x)
    (whereFrom : source (reg pc ap fp) (opcode code pc) = some src)
    (how : Uses (opcode code pc) (if add then .add else .op1) .assertEq .regular .add1 .regular)
    (target : Nat) (size : pc + (opcode code pc).size = target) :
    ∃ dst left right k, Read m d dst ∧ Read m x left ∧ src.Holds m left right ∧
      Relation add left right dst ∧ Walk m last k (reg target (ap+1) fp) ∧ n = k+1 := by
  obtain ⟨dst,left,right,a,res,⟨p,b,f⟩,k,rd,rl,atRight,ry,hr,ha,hf,hb,hpc,tail,len⟩ :=
    takeStep program run d x window
  simp only [Uses,Prod.mk.injEq] at how
  obtain ⟨result,op,fpu,apu,pcu⟩ := how
  simp only [ResultRule,Asserts,FpRule,ApRule,PcRule,op,fpu,apu,pcu,result] at hr ha hf hb hpc
  have hp := hpc.2.2
  change (⟨0,pc + (opcode code pc).size⟩ : Address) = p at hp
  rw [size] at hp
  rw [show p = _ from hp.symm,hb.1,hf] at tail
  refine ⟨dst,left,right,k,rd,rl,reads whereFrom atRight ry,?_,tail,len⟩
  subst res
  cases add
  · exact (Option.some.inj hr).symm
  · obtain ⟨v,hv,eq⟩ := hr
    cases eq
    exact hv

theorem fixed {v w : Value} {a : Address} (h : m.read a = some v)
    (b : m.read a = some w) : v = w := Option.some.inj (h.symm.trans b)

theorem stack {v w : Value} {i : Nat} (h : Read m i v)
    (b : Read m i w) : v = w := fixed h b

theorem val {v w : Nat} (small : v < feltModulus) (small' : w < feltModulus)
    (h : word v = word w) : v = w := by
  have eq := congrArg Fin.val (Value.felt.inj h)
  simpa only [Felt.ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt small'] using eq

theorem appendWord {x y : Nat} {dst : Value} (small : x + y < feltModulus)
    (add : ValueSum (word x) (word y) dst) : dst = word (x+y) := by
  have sx : x < feltModulus := by omega
  have sy : y < feltModulus := by omega
  change dst = .felt (Felt.ofNat x + Felt.ofNat y) at add
  rw [add]
  congr 1
  apply Fin.ext
  simp [Fin.val_add,Felt.ofNat,Nat.mod_eq_of_lt sx,Nat.mod_eq_of_lt sy]

theorem plusOne {a : Address} {v : Value}
    (add : ValueSum (.relocatable a) (word 1) v) :
    v = ptr a.segment (a.offset+1) := by
  obtain ⟨b,h,rfl⟩ := add
  have bound : a.offset < 2^64 := h.1.2.2
  have sm : a.offset+1 < feltModulus := by
    have : 2^64 < feltModulus := by decide
    omega
  rw [← h.2.2]
  simp [ptr,Felt.ofNat,Fin.val_add,Fin.ofNat,Nat.mod_eq_of_lt sm,Nat.mod_eq_of_lt
    (show a.offset < feltModulus by omega)]

theorem immediate (program : Program m code)
    (pc v : Nat) (inside : pc < code.size) (eq : code[pc] = Felt.ofNat v) :
    m.read ⟨0,pc⟩ = some (word v) := by
  rw [← show Value.felt code[pc] = word v from congrArg Value.felt eq]
  exact program ⟨pc,inside⟩

theorem jumpIf (program : Program m code) (run : Walk m last n (reg pc ap fp))
    (d x : Nat) (v : Nat) (inc : Bool)
    (window : Window code pc ap fp d x)
    (whereFrom : source (reg pc ap fp) (opcode code pc) = some (.cell ⟨0,pc+1⟩))
    (value : m.read ⟨0,pc+1⟩ = some (word v))
    (how : Uses (opcode code pc) .unconstrained .nop .regular
      (if inc then .add1 else .regular) .jnz)
    (size : (opcode code pc).size = 2)
    (jump : (Fin.ofNat feltModulus pc + Felt.ofNat v).val = pc + v) :
    ∃ dst k, Read m d dst ∧
      Walk m last k (reg (if dst = word 0 then pc+2 else pc+v) (ap+inc.toNat) fp) ∧ n = k+1 := by
  obtain ⟨dst,left,right,a,res,⟨p,b,f⟩,k,rd,_,atRight,ry,hr,_,hf,hb,hpc,tail,len⟩ :=
    takeStep program run d x window
  have rightEq : right = word v := fixed (reads whereFrom atRight ry) value
  subst right
  simp only [Uses,Prod.mk.injEq] at how
  obtain ⟨result,_,fpu,apu,pcu⟩ := how
  simp only [ResultRule,FpRule,ApRule,PcRule,fpu,apu,pcu,result] at hr hf hb hpc
  have ap' : b = ap + inc.toNat := by cases inc; exact hb; exact hb.1
  have pc' : p = ⟨0,if dst = word 0 then pc+2 else pc+v⟩ := by
    rcases hpc with ⟨zero,advance⟩ | ⟨nonzero,advance⟩
    · rw [if_pos (show dst = word 0 from zero),← size]
      exact advance.2.2.symm
    · rw [if_neg (show dst ≠ word 0 from nonzero),← jump]
      exact advance.2.2.symm
  rw [pc',ap',hf] at tail
  exact ⟨dst,k,rd,tail,len⟩


theorem callRel (program : Program m code) (run : Walk m last n (reg pc ap fp))
    (v : Nat) (window : Window code pc ap fp ap (ap+1))
    (whereFrom : source (reg pc ap fp) (opcode code pc) = some (.cell ⟨0,pc+1⟩))
    (value : m.read ⟨0,pc+1⟩ = some (word v))
    (how : Uses (opcode code pc) .op1 .call .apPlus2 .add2 .jumpRel)
    (size : (opcode code pc).size = 2)
    (jump : (Fin.ofNat feltModulus pc + Felt.ofNat v).val = pc + v) :
    ∃ k, Read m ap (ptr 1 fp) ∧ Read m (ap+1) (ptr 0 (pc+2)) ∧
      Walk m last k (reg (pc+v) (ap+2) (ap+2)) ∧ n = k+1 := by
  obtain ⟨dst,left,right,a,res,⟨p,b,f⟩,k,rd,rl,atRight,ry,hr,ha,hf,hb,hpc,tail,len⟩ :=
    takeStep program run ap (ap+1) window
  have rightEq : right = word v := fixed (reads whereFrom atRight ry) value
  subst right
  simp only [Uses,Prod.mk.injEq] at how
  obtain ⟨result,op,fpu,apu,pcu⟩ := how
  simp only [ResultRule,Asserts,FpRule,ApRule,PcRule,op,fpu,apu,pcu,result] at hr ha hf hb hpc
  obtain ⟨ret,advance,rfl,rfl⟩ := ha
  obtain ⟨u,eq,off⟩ := hpc
  have same : Felt.ofNat v = u := Value.felt.inj (Option.some.inj (hr.symm.trans eq))
  subst u
  have hp : p = ⟨0,pc+v⟩ := by rw [← jump]; exact off.2.2.symm
  have ra : ret = ⟨0,pc+2⟩ := by rw [← size]; exact advance.2.2.symm
  rw [hp,hb.1,hf.1] at tail
  rw [ra] at rl
  exact ⟨k,rd,rl,tail,len⟩

theorem ret (program : Program m code) (run : Walk m last n (reg pc ap fp))
    (d x : Nat) (window : Window code pc ap fp d x)
    (whereFrom : source (reg pc ap fp) (opcode code pc) = some (.cell ⟨1,x⟩))
    (caller : Nat) (target : Address) (saved : Read m d (ptr 1 caller))
    (value : Read m x (.relocatable target))
    (how : Uses (opcode code pc) .op1 .ret .dst .regular .jump) :
    ∃ k, Walk m last k ⟨target,ap,caller⟩ ∧ n = k+1 := by
  obtain ⟨dst,left,right,a,res,⟨p,b,f⟩,k,rd,_,atRight,ry,hr,_,hf,hb,hpc,tail,len⟩ :=
    takeStep program run d x window
  have rightEq : right = .relocatable target := fixed (reads whereFrom atRight ry) value
  have dstEq := stack rd saved
  subst right dst
  simp only [Uses,Prod.mk.injEq] at how
  obtain ⟨result,_,fpu,apu,pcu⟩ := how
  simp only [ResultRule,FpRule,ApRule,PcRule,ptr,fpu,apu,pcu,result] at hr hf hb hpc
  have hp : p = target := Value.relocatable.inj (Option.some.inj (hpc.symm.trans hr))
  rw [hp,hb,hf] at tail
  exact ⟨k,tail,len⟩

theorem jumpRel (program : Program m code) (run : Walk m last n (reg pc ap fp))
    (d x v : Nat) (window : Window code pc ap fp d x)
    (whereFrom : source (reg pc ap fp) (opcode code pc) = some (.cell ⟨0,pc+1⟩))
    (value : m.read ⟨0,pc+1⟩ = some (word v))
    (how : Uses (opcode code pc) .op1 .nop .regular .regular .jumpRel)
    (jump : (Fin.ofNat feltModulus pc + Felt.ofNat v).val = pc + v) :
    ∃ k, Walk m last k (reg (pc+v) ap fp) ∧ n = k+1 := by
  obtain ⟨dst,left,right,a,res,⟨p,b,f⟩,k,_,_,atRight,ry,hr,_,hf,hb,hpc,tail,len⟩ :=
    takeStep program run d x window
  have rightEq : right = word v := fixed (reads whereFrom atRight ry) value
  subst right
  simp only [Uses,Prod.mk.injEq] at how
  obtain ⟨result,_,fpu,apu,pcu⟩ := how
  simp only [ResultRule,FpRule,ApRule,PcRule,fpu,apu,pcu,result] at hr hf hb hpc
  obtain ⟨u,eq,off⟩ := hpc
  have same : Felt.ofNat v = u := Value.felt.inj (Option.some.inj (hr.symm.trans eq))
  subst u
  have hp : p = ⟨0,pc+v⟩ := by rw [← jump]; exact off.2.2.symm
  rw [hp,hb,hf] at tail
  exact ⟨k,tail,len⟩

theorem reserve (program : Program m code) (run : Walk m last n (reg pc ap fp))
    (d x : Nat) (window : Window code pc ap fp d x)
    (whereFrom : source (reg pc ap fp) (opcode code pc) = some (.cell ⟨0,pc+1⟩))
    (value : m.read ⟨0,pc+1⟩ = some (word 1))
    (how : Uses (opcode code pc) .op1 .nop .regular .add .regular)
    (size : (opcode code pc).size = 2)
    (jump : (Fin.ofNat feltModulus ap + Felt.ofNat 1).val = ap + 1) :
    ∃ k, Walk m last k (reg (pc+2) (ap+1) fp) ∧ n = k+1 := by
  obtain ⟨dst,left,right,a,res,⟨p,b,f⟩,k,_,_,atRight,ry,hr,_,hf,hb,hpc,tail,len⟩ :=
    takeStep program run d x window
  have rightEq : right = word 1 := fixed (reads whereFrom atRight ry) value
  subst right
  simp only [Uses,Prod.mk.injEq] at how
  obtain ⟨result,_,fpu,apu,pcu⟩ := how
  simp only [ResultRule,FpRule,ApRule,PcRule,fpu,apu,pcu,result] at hr hf hb hpc
  obtain ⟨v,t,eq,off,apEq⟩ := hb
  have same := Option.some.inj (eq.symm.trans hr)
  subst v
  have hp : p = ⟨0,pc+2⟩ := by rw [← size]; exact hpc.2.2.symm
  have newAp : b = ap+1 := by rw [apEq,← jump]; exact congrArg Address.offset off.2.2.symm
  rw [hp,newAp,hf] at tail
  exact ⟨k,tail,len⟩

theorem copyCell (program : Program m code) (run : Walk m last n (reg pc ap fp))
    (d x : Nat) (a : Address) {v : Value}
    (window : Window code pc ap fp d x)
    (whereFrom : source (reg pc ap fp) (opcode code pc) = some (.cell a))
    (value : m.read a = some v)
    (how : Uses (opcode code pc) .op1 .assertEq .regular .add1 .regular)
    (target : Nat) (size : pc + (opcode code pc).size = target) :
    ∃ k, Read m d v ∧ Walk m last k (reg target (ap+1) fp) ∧ n = k+1 := by
  obtain ⟨dst,left,right,k,rd,_,ry,hr,tail,len⟩ :=
    assign program run d x (.cell a) false window whereFrom how target size
  have eq : right = v := fixed ry value
  have hd : right = dst := hr
  subst right dst
  exact ⟨k,rd,tail,len⟩

theorem addCell (program : Program m code) (run : Walk m last n (reg pc ap fp))
    (d x : Nat) (a : Address) {v : Value}
    (window : Window code pc ap fp d x)
    (whereFrom : source (reg pc ap fp) (opcode code pc) = some (.cell a))
    (value : m.read a = some v)
    (how : Uses (opcode code pc) .add .assertEq .regular .add1 .regular)
    (target : Nat) (size : pc + (opcode code pc).size = target) :
    ∃ dst left k, Read m d dst ∧ Read m x left ∧ ValueSum left v dst ∧
      Walk m last k (reg target (ap+1) fp) ∧ n = k+1 := by
  obtain ⟨dst,left,right,k,rd,rl,ry,hr,tail,len⟩ :=
    assign program run d x (.cell a) true window whereFrom how target size
  have eq : right = v := fixed ry value
  subst right
  exact ⟨dst,left,k,rd,rl,hr,tail,len⟩

theorem indirect (program : Program m code) (run : Walk m last n (reg pc ap fp))
    (d x : Nat) {v : Value} (window : Window code pc ap fp d x)
    (whereFrom : source (reg pc ap fp) (opcode code pc) = some .deref)
    (value : Read m d v)
    (how : Uses (opcode code pc) .op1 .assertEq .regular .regular .regular)
    (size : (opcode code pc).size = 1) :
    ∃ a k, Read m x (.relocatable a) ∧ m.read a = some v ∧
      Walk m last k (reg (pc+1) ap fp) ∧ n = k+1 := by
  obtain ⟨dst,left,right,a,res,⟨p,b,f⟩,k,rd,rl,atRight,ry,hr,ha,hf,hb,hpc,tail,len⟩ :=
    takeStep program run d x window
  obtain ⟨addr,eq,cell⟩ := reads whereFrom atRight ry
  have hd := stack rd value
  subst dst left
  simp only [Uses,Prod.mk.injEq] at how
  obtain ⟨result,op,fpu,apu,pcu⟩ := how
  simp only [ResultRule,Asserts,FpRule,ApRule,PcRule,op,fpu,apu,pcu,result] at hr ha hf hb hpc
  have same := Option.some.inj (hr.symm.trans ha)
  subst right
  have hp : p = ⟨0,pc+1⟩ := by rw [← size]; exact hpc.2.2.symm
  rw [hp,hb,hf] at tail
  exact ⟨addr,k,rl,cell,tail,len⟩

#print axioms finishWalk
#print axioms takeStep
#print axioms reads
#print axioms assign
#print axioms fixed
#print axioms stack
#print axioms val
#print axioms appendWord
#print axioms plusOne
#print axioms immediate
#print axioms jumpIf
#print axioms callRel
#print axioms ret
#print axioms jumpRel
#print axioms reserve
#print axioms copyCell
#print axioms addCell
#print axioms indirect
end MeteredTrace
