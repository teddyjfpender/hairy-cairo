import MeteredTrace

/-! A proof-producing reader for the arithmetic prefix of a metered entry.
It knows only public input cells, the image and the testing runner's prices.
Each cursor carries reachability for every accepted private execution. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredPrice
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

abbrev Test (P : Prop) := Option (PLift P)

def ensure (P : Prop) [Decidable P] : Test P :=
  if h : P then some ⟨h⟩ else none

instance (i : DecodedInstruction) (res : Res) (op : Opcode) (f : FpUpdate)
    (a : ApUpdate) (p : PcUpdate) : Decidable (Uses i res op f a p) := by
  unfold Uses
  infer_instance

variable {q : Class} {e : Entry} {r : Receipt} {w : Witness} {m : Store}

abbrev fp (e : Entry) := e.ports.length+6
abbrev code (q : Class) := image q

def window (c : Array Felt) (pc ap f d x : Nat) : Test (Window c pc ap f d x) := do
  let ⟨inside⟩ ← ensure (pc < c.size)
  let i := opcode c pc
  let ⟨dec⟩ ← ensure ((decodeInstruction (c[pc]?.getD 0).val).toOption = some i)
  let a := registerAddress (reg pc ap f) i.dstRegister
  let b := registerAddress (reg pc ap f) i.op0Register
  let ⟨hd⟩ ← ensure ((a.offset + i.off0).toNat = d ∧ a.segment = 1)
  let ⟨hx⟩ ← ensure ((b.offset + i.off1).toNat = x ∧ b.segment = 1)
  return ⟨⟨inside,by
    cases he : decodeInstruction (c[pc]?.getD 0).val <;> rw [he] at dec
    · contradiction
    · exact congrArg Except.ok (Option.some.inj dec),hd,hx⟩⟩

/-- The reader accepts just a class and an entry. All runtime data,
including the caller, gas, step limit, storage and calldata, stay quantified. -/
structure Run (q : Class) (e : Entry) (r : Receipt) (w : Witness) (m : Store) where
  request : Request
  cls : request.cls = q
  accepted : Certified request e r w m

def program (cert : Run q e r w m) : Program m (code q) := by
  rw [← cert.cls]
  intro i
  have h := cert.accepted.execution.code i
  change m.read ⟨0,0+i.val⟩ = _ at h
  rw [Nat.zero_add] at h
  exact h

def Every (q : Class) (e : Entry) (p : Store → Nat → Prop) :=
  ∀ {r w m}, Run q e r w m → p m w.fixture.final.ap

structure Cursor (q : Class) (e : Entry) where
  pc : Nat
  ap : Nat
  reached : Every q e fun m last => ∃ k, Walk m last k (reg pc ap (fp e))

structure Known (q : Class) (e : Entry) (v : Value) where
  slot : Nat
  bound : Every q e fun m _ => Read m slot v

def Cursor.initial (q : Class) (e : Entry) : Cursor q e :=
  ⟨e.offset,fp e,fun c => ⟨_,_,_,rfl,rfl,c.accepted.execution.steps,rfl⟩⟩

def Cursor.i (s : Cursor q e) := opcode (code q) s.pc
def Cursor.regs (s : Cursor q e) := reg s.pc s.ap (fp e)
def Cursor.win (s : Cursor q e) (d x : Nat) := window (code q) s.pc s.ap (fp e) d x

def imm (q : Class) (pc v : Nat) :
    Test (∀ {m}, Program m (code q) → m.read ⟨0,pc⟩ = some (word v)) := do
  let ⟨inside⟩ ← ensure (pc < (code q).size)
  let ⟨same⟩ ← ensure ((code q)[pc] = Felt.ofNat v)
  return ⟨fun p => immediate p pc v inside same⟩

def nextWord (q : Class) (pc : Nat) := ((code q)[pc+1]?.getD 0).val

/-- The footer call returns the address of the word immediately after
the call. Its fixed displacement locates the real table pointer. -/
def footer (s : Cursor q e) :
    Option (Cursor q e × Known q e (ptr 0 (s.pc+2))) := do
  let delta := nextWord q s.pc
  let ⟨win⟩ ← s.win s.ap (s.ap+1)
  let ⟨src⟩ ← ensure (source s.regs s.i = some (.cell ⟨0,s.pc+1⟩))
  let ⟨value⟩ ← imm q (s.pc+1) delta
  let ⟨how⟩ ← ensure (Uses s.i .op1 .call .apPlus2 .add2 .jumpRel)
  let ⟨sz⟩ ← ensure (s.i.size = 2)
  let ⟨off⟩ ← ensure ((Fin.ofNat feltModulus s.pc + Felt.ofNat delta).val = s.pc + delta)
  let target := s.pc + delta
  let ⟨_endPc⟩ ← ensure (target = q.code.size)
  let ⟨wret⟩ ← window (code q) target (s.ap+2) (s.ap+2) s.ap (s.ap+1)
  let retOp := opcode (code q) target
  let ⟨retSrc⟩ ← ensure (source (reg target (s.ap+2) (s.ap+2)) retOp = some (.cell ⟨1,s.ap+1⟩))
  let ⟨howRet⟩ ← ensure (Uses retOp .op1 .ret .dst .regular .jump)
  return (⟨s.pc+2,s.ap+2,by
    intro r w m c
    obtain ⟨_,run⟩ := s.reached c
    obtain ⟨_,frame,addr,there,_⟩ := callRel (program c) run delta win src (value (program c)) how sz off
    obtain ⟨k,back,_⟩ := ret (program c) there s.ap (s.ap+1) wret retSrc (fp e)
      ⟨0,s.pc+2⟩ frame addr howRet
    exact ⟨k,back⟩⟩,
    ⟨s.ap+1,by
      intro r w m c
      obtain ⟨_,run⟩ := s.reached c
      obtain ⟨_,_,addr,_⟩ := callRel (program c) run delta win src (value (program c)) how sz off
      exact addr⟩)

structure Cell (q : Class) (e : Entry) where
  a : Address
  v : Value
  bound : Every q e fun m _ => m.read a = some v

def cell? (q : Class) (e : Entry) (xs : List (Cell q e)) (a : Address) : Option (Cell q e) := do
  if h : a.segment = 0 ∧ a.offset = q.code.size+1 then
    return ⟨a,ptr 6 0,by
      intro r w m c
      rw [show a = ⟨0,q.code.size+1⟩ by rw [← h.1,← h.2]]
      rw [← c.cls]
      exact c.accepted.footerPtr⟩
  if h : a.segment = 0 ∧ a.offset < (code q).size then
    let idx : Fin (code q).size := ⟨a.offset,h.2⟩
    return ⟨a,.felt (code q)[idx],by
      intro r w m c
      have x := program c ⟨a.offset,h.2⟩
      rw [show a = ⟨0,a.offset⟩ by rw [← h.1]]
      exact x⟩
  if h : a.segment = 6 ∧ a.offset < Profile.cairoTesting222.costs.size then
    let idx : Fin Profile.cairoTesting222.costs.size := ⟨a.offset,h.2⟩
    return ⟨a,word Profile.cairoTesting222.costs[idx],by
      intro r w m c
      have x := c.accepted.prices a.offset
      rw [show c.request.profile = Profile.cairoTesting222 by cases c.request.profile; rfl] at x
      rw [Array.getElem?_eq_getElem h.2,Option.map_some] at x
      rw [show a = ⟨6,a.offset⟩ by rw [← h.1]]
      exact x⟩
  xs.find? (fun x => decide (x.a = a))

def op1 (r : Registers) (i : DecodedInstruction) (v : Value) : Option Address := do
  let base ← match i.op1Addr with
    | .fp => some r.fpAddr
    | .ap => some r.apAddr
    | .imm => some r.pc
    | .op0 => match v with
      | .relocatable b => some b
      | _ => none
  return {base with offset := (base.offset + i.off2).toNat}

theorem locate {r : Registers} {i : DecodedInstruction} {v : Value} {a : Address}
    (h : Op1At r i v a) : op1 r i v = some a := by
  cases kind : i.op1Addr <;> simp only [Op1At,kind] at h
  · obtain ⟨b,rfl,off⟩ := h
    rw [← off.2.2.2]; simp [op1,kind]
  · rw [← h.2.2.2.2]; simp [op1,kind]
  · rw [← h.2.2.2]; simp [op1,kind]
  · rw [← h.2.2.2]; simp [op1,kind]

structure Eval (q : Class) (e : Entry) where
  here : Cursor q e
  cells : List (Cell q e)

private theorem assigned (s : Cursor q e) (x : Nat) (l y : Cell q e) (v : Value)
    (win : Window (code q) s.pc s.ap (fp e) s.ap x)
    (lhs : l.a = ⟨1,x⟩) (rhs : op1 s.regs s.i l.v = some y.a)
    (how : Uses s.i s.i.res .assertEq .regular .add1 .regular)
    (answer : (result s.i l.v y.v).toOption = some (some v))
    (c : Run q e r w m) :
    Read m s.ap v ∧ ∃ k, Walk m w.fixture.final.ap k (reg (s.pc+s.i.size) (s.ap+1) (fp e)) := by
  obtain ⟨_,run⟩ := s.reached c
  obtain ⟨dst,left,right,a,res,⟨p,b,f⟩,k,rd,rl,atRight,ry,hr,ha,hf,hb,hpc,tail,_⟩ :=
    takeStep (program c) run s.ap x win
  have lread := l.bound c
  rw [lhs] at lread
  have lval := fixed rl lread
  subst left
  have addr := Option.some.inj ((locate atRight).symm.trans rhs)
  subst a
  have rval := fixed ry (y.bound c)
  subst right
  simp only [Uses,Prod.mk.injEq] at how
  obtain ⟨_,op,fpu,apu,pcu⟩ := how
  change Asserts s.regs s.i _ _ at ha
  change FpRule s.regs s.i _ f at hf
  change ApRule s.regs s.i _ b at hb
  change PcRule s.regs s.i _ _ p at hpc
  simp only [Asserts,FpRule,ApRule,PcRule,op,fpu,apu,pcu] at ha hf hb hpc
  have computed : result s.i l.v y.v = .ok res :=
    (result_ok_iff s.i ⟨dst,l.v,y.v⟩ res).mpr hr
  rw [computed,ha] at answer
  have dest : dst = v := Option.some.inj (Option.some.inj answer)
  subst dst
  rw [← hpc.2.2,hb.1,hf] at tail
  exact ⟨rd,k,tail⟩

def Eval.advance (st : Eval q e) : Option (Eval q e) := do
  let s := st.here
  let b := registerAddress s.regs s.i.op0Register
  let x := (b.offset+s.i.off1).toNat
  let ⟨win⟩ ← s.win s.ap x
  let l ← cell? q e st.cells ⟨1,x⟩
  let ⟨lhs⟩ ← ensure (l.a = ⟨1,x⟩)
  let a ← op1 s.regs s.i l.v
  let y ← cell? q e st.cells a
  let ⟨rhs⟩ ← ensure (op1 s.regs s.i l.v = some y.a)
  let ⟨how⟩ ← ensure (Uses s.i s.i.res .assertEq .regular .add1 .regular)
  let some value ← (result s.i l.v y.v).toOption | none
  let ⟨answer⟩ ← ensure ((result s.i l.v y.v).toOption = some (some value))
  return ⟨⟨s.pc+s.i.size,s.ap+1,fun c => (assigned s x l y value win lhs rhs how answer c).2⟩,
    ⟨⟨1,s.ap⟩,value,fun c => (assigned s x l y value win lhs rhs how answer c).1⟩ :: st.cells⟩

def Eval.untilBranch (st : Eval q e) : Nat → Option (Eval q e)
  | 0 => none
  | fuel+1 => do
    if st.here.i.pcUpdate == .jnz then return st
    let next ← st.advance
    next.untilBranch fuel

def reserveOne (s : Cursor q e) : Option (Cursor q e) := do
  let ⟨win⟩ ← s.win (s.ap-1) (s.ap-1)
  let ⟨src⟩ ← ensure (source s.regs s.i = some (.cell ⟨0,s.pc+1⟩))
  let ⟨value⟩ ← imm q (s.pc+1) 1
  let ⟨how⟩ ← ensure (Uses s.i .op1 .nop .regular .add .regular)
  let ⟨sz⟩ ← ensure (s.i.size = 2)
  let ⟨off⟩ ← ensure ((Fin.ofNat feltModulus s.ap + Felt.ofNat 1).val = s.ap + 1)
  return ⟨s.pc+2,s.ap+1,by
    intro r w m c
    obtain ⟨_,run⟩ := s.reached c
    obtain ⟨k,tail,_⟩ := reserve (program c) run (s.ap-1) (s.ap-1) win src (value (program c)) how sz off
    exact ⟨k,tail⟩⟩

structure Price (q : Class) (e : Entry) where
  atBranch : Cursor q e
  charge : Nat
  dynamic : Bool
  calculation : dynamic = true →
    Every q e fun m _ => Read m (atBranch.ap-1) (word charge)

def readPrice (q : Class) (e : Entry) : Option (Price q e) := do
  let s := Cursor.initial q e
  if s.i.opcode == .call then
    let (next,addr) ← footer s
    let st : Eval q e := ⟨next,[⟨⟨1,addr.slot⟩,ptr 0 (s.pc+2),addr.bound⟩]⟩
    let done ← st.untilBranch 64
    let some cell := done.cells.head? | none
    let .felt cost := cell.v | none
    let ⟨atCell⟩ ← ensure (cell.a = ⟨1,done.here.ap-1⟩)
    let ⟨computed⟩ ← ensure (cell.v = word cost.val)
    return ⟨done.here,cost.val,true,by
      intro _ r w m c
      have h := cell.bound c
      rw [atCell,computed] at h
      exact h⟩
  let atBranch ← if s.i.pcUpdate == .jnz then some s else reserveOne s
  return ⟨atBranch,nextWord q (atBranch.pc+7),false,by simp⟩

#print axioms readPrice
end MeteredPrice
