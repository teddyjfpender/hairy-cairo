import MeteredGuard

/-! Checked control and data movement for the shared failure epilogue.
The checker reads only the class. The equations apply to every store
satisfying the VM statement, even if the hint allocator chose an alias. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice

namespace MeteredExit
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

def At (m : Store) (last pc ap f : Nat) := ∃ n, Walk m last n (reg pc ap f)

variable {m : Store} {last : Nat}

def Jump (q : Class) (pc ap f amount : Nat) :=
  ∀ {m last}, Program m (code q) → At m last pc ap f → At m last (pc+amount) ap f

def jump (q : Class) (pc ap f : Nat) : Test (Jump q pc ap f (nextWord q pc)) := do
  let i := opcode (code q) pc
  let ⟨win⟩ ← window (code q) pc ap f (f-1) (f-1)
  let ⟨src⟩ ← ensure (source (reg pc ap f) i = some (.cell ⟨0,pc+1⟩))
  let v := nextWord q pc
  let ⟨value⟩ ← imm q (pc+1) v
  let ⟨how⟩ ← ensure (Uses i .op1 .nop .regular .regular .jumpRel)
  let ⟨off⟩ ← ensure ((Fin.ofNat feltModulus pc + Felt.ofNat v).val = pc+v)
  return ⟨by
    rintro m last prog ⟨_,run⟩
    obtain ⟨k,tail,_⟩ := jumpRel prog run (f-1) (f-1) v win src (value prog) how off
    exact ⟨k,tail⟩⟩

def Call (q : Class) (pc ap f amount : Nat) :=
  ∀ {m last}, Program m (code q) → At m last pc ap f →
    Read m ap (ptr 1 f) ∧ Read m (ap+1) (ptr 0 (pc+2)) ∧ At m last (pc+amount) (ap+2) (ap+2)

def call (q : Class) (pc ap f : Nat) : Test (Call q pc ap f (nextWord q pc)) := do
  let i := opcode (code q) pc
  let ⟨win⟩ ← window (code q) pc ap f ap (ap+1)
  let ⟨src⟩ ← ensure (source (reg pc ap f) i = some (.cell ⟨0,pc+1⟩))
  let v := nextWord q pc
  let ⟨value⟩ ← imm q (pc+1) v
  let ⟨how⟩ ← ensure (Uses i .op1 .call .apPlus2 .add2 .jumpRel)
  let ⟨sz⟩ ← ensure (i.size = 2)
  let ⟨off⟩ ← ensure ((Fin.ofNat feltModulus pc + Felt.ofNat v).val = pc+v)
  return ⟨by
    rintro m last prog ⟨_,run⟩
    obtain ⟨k,frame,addr,tail,_⟩ := callRel prog run v win src (value prog) how sz off
    exact ⟨frame,addr,k,tail⟩⟩

def Return (q : Class) (pc ap f d : Nat) :=
  ∀ {m last caller target}, Program m (code q) → At m last pc ap f →
    Read m d (ptr 1 caller) → Read m (d+1) (.relocatable target) →
    ∃ k, Walk m last k ⟨target,ap,caller⟩

def back (q : Class) (pc ap f d : Nat) : Test (Return q pc ap f d) := do
  let i := opcode (code q) pc
  let ⟨win⟩ ← window (code q) pc ap f d (d+1)
  let ⟨src⟩ ← ensure (source (reg pc ap f) i = some (.cell ⟨1,d+1⟩))
  let ⟨how⟩ ← ensure (Uses i .op1 .ret .dst .regular .jump)
  return ⟨by
    rintro m last caller target prog ⟨_,run⟩ frame returnPc
    obtain ⟨k,tail,_⟩ := ret prog run d (d+1) win src caller target frame returnPc how
    exact ⟨k,tail⟩⟩

def Reserve (q : Class) (pc ap f amount : Nat) :=
  ∀ {m last}, Program m (code q) → At m last pc ap f → At m last (pc+2) (ap+amount) f

def space (q : Class) (pc ap f amount : Nat) : Test (Reserve q pc ap f amount) := do
  let i := opcode (code q) pc
  let ⟨win⟩ ← window (code q) pc ap f (f-1) (f-1)
  let ⟨src⟩ ← ensure (source (reg pc ap f) i = some (.cell ⟨0,pc+1⟩))
  let ⟨value⟩ ← imm q (pc+1) amount
  let ⟨how⟩ ← ensure (Uses i .op1 .nop .regular .add .regular)
  let ⟨sz⟩ ← ensure (i.size = 2)
  let ⟨off⟩ ← ensure ((Fin.ofNat feltModulus ap + Felt.ofNat amount).val = ap+amount)
  return ⟨by
    rintro m last prog ⟨_,run⟩
    obtain ⟨dst,left,right,a,res,⟨p,b,z⟩,k,_,_,atRight,ry,hr,_,hf,hb,hpc,tail,_⟩ :=
      takeStep prog run (f-1) (f-1) win
    have read : m.read ⟨0,pc+1⟩ = some right := MeteredTrace.reads src atRight ry
    have rightEq := fixed read (value prog)
    subst right
    dsimp only [i] at how sz
    simp only [Uses,Prod.mk.injEq] at how
    obtain ⟨result,_,fpu,apu,pcu⟩ := how
    simp only [ResultRule,FpRule,ApRule,PcRule,fpu,apu,pcu,result] at hr hf hb hpc
    obtain ⟨v,t,eq,delta,apEq⟩ := hb
    have same := Option.some.inj (eq.symm.trans hr)
    subst v
    have hp : p = ⟨0,pc+2⟩ := by rw [← sz]; exact hpc.2.2.symm
    have newAp : b = ap+amount := by rw [apEq,← off]; exact congrArg Address.offset delta.2.2.symm
    rw [hp,newAp,hf] at tail
    exact ⟨k,tail⟩⟩

def Copy (q : Class) (pc ap f sz : Nat) (a : Address) :=
  ∀ {m last v}, Program m (code q) → At m last pc ap f → m.read a = some v →
    Read m ap v ∧ At m last (pc+sz) (ap+1) f

def copy (q : Class) (pc ap f sz : Nat) (a : Address) : Test (Copy q pc ap f sz a) := do
  let i := opcode (code q) pc
  let ⟨win⟩ ← window (code q) pc ap f ap (f-1)
  let ⟨src⟩ ← ensure (source (reg pc ap f) i = some (.cell a))
  let ⟨how⟩ ← ensure (Uses i .op1 .assertEq .regular .add1 .regular)
  let ⟨size⟩ ← ensure (i.size = sz)
  return ⟨by
    rintro m last v prog ⟨_,run⟩ value
    obtain ⟨k,rd,tail,_⟩ := copyCell prog run ap (f-1) a win src value how (pc+sz) (congrArg (pc + ·) size)
    exact ⟨rd,k,tail⟩⟩

def Increment (q : Class) (pc ap f x : Nat) :=
  ∀ {m last a}, Program m (code q) → At m last pc ap f → Read m x (.relocatable a) →
    Read m ap (ptr a.segment (a.offset+1)) ∧ At m last (pc+2) (ap+1) f

def increment (q : Class) (pc ap f x : Nat) : Test (Increment q pc ap f x) := do
  let i := opcode (code q) pc
  let ⟨win⟩ ← window (code q) pc ap f ap x
  let ⟨src⟩ ← ensure (source (reg pc ap f) i = some (.cell ⟨0,pc+1⟩))
  let ⟨im⟩ ← imm q (pc+1) 1
  let ⟨how⟩ ← ensure (Uses i .add .assertEq .regular .add1 .regular)
  let ⟨size⟩ ← ensure (i.size = 2)
  return ⟨by
    rintro m last a prog ⟨_,run⟩ value
    obtain ⟨_,_,k,rd,rl,add,tail,_⟩ := addCell prog run ap x ⟨0,pc+1⟩ win src
      (im prog) how (pc+2) (congrArg (pc + ·) size)
    rw [stack rl value] at add
    rw [plusOne add] at rd
    exact ⟨rd,k,tail⟩⟩

def StoreAt (q : Class) (pc ap f d x : Nat) :=
  ∀ {m last v}, Program m (code q) → At m last pc ap f → Read m d v →
    ∃ a, Read m x (.relocatable a) ∧ m.read a = some v ∧ At m last (pc+1) ap f

def storeAt (q : Class) (pc ap f d x : Nat) : Test (StoreAt q pc ap f d x) := do
  let i := opcode (code q) pc
  let ⟨win⟩ ← window (code q) pc ap f d x
  let ⟨src⟩ ← ensure (source (reg pc ap f) i = some .deref)
  let ⟨how⟩ ← ensure (Uses i .op1 .assertEq .regular .regular .regular)
  let ⟨sz⟩ ← ensure (i.size = 1)
  return ⟨by
    rintro m last v prog ⟨_,run⟩ rd
    obtain ⟨a,k,ptrCell,cell,tail,_⟩ := indirect prog run d x win src rd how sz
    exact ⟨a,ptrCell,cell,k,tail⟩⟩

abbrev errorWord := 375233589013918064796019

def PanicSpan (q : Class) (pc ap f : Nat) :=
  ∀ {m last}, Program m (code q) → At m last pc ap f →
    ∃ a, Read m (ap+6) (.relocatable a) ∧ Read m (ap+7) (ptr a.segment (a.offset+1)) ∧
      m.read a = some (word errorWord) ∧ At m last (pc+2) (ap+8) f

def panicSpan (q : Class) (pc ap f : Nat) : Test (PanicSpan q pc ap f) := do
  let ⟨first⟩ ← call q pc ap f
  let p := pc + nextWord q pc
  let ⟨err⟩ ← imm q (p+1) errorWord
  let ⟨push⟩ ← copy q p (ap+2) (ap+2) 2 ⟨0,p+1⟩
  let ⟨second⟩ ← call q (p+2) (ap+3) (ap+2)
  let s := p+2 + nextWord q (p+2)
  let ⟨allocate⟩ ← space q s (ap+5) (ap+5) 1
  let ⟨store⟩ ← storeAt q (s+2) (ap+6) (ap+5) (ap+2) (ap+5)
  let ⟨start⟩ ← copy q (s+3) (ap+6) (ap+5) 1 ⟨1,ap+5⟩
  let ⟨stop⟩ ← increment q (s+4) (ap+7) (ap+5) (ap+5)
  let ⟨inner⟩ ← back q (s+6) (ap+8) (ap+5) (ap+3)
  let ⟨outer⟩ ← back q (p+4) (ap+8) (ap+2) ap
  return ⟨by
    intro m last prog run
    obtain ⟨frame,ret1,top⟩ := first prog run
    obtain ⟨data,entered⟩ := push prog top (err prog)
    obtain ⟨frame',ret2,nested⟩ := second prog entered
    obtain ⟨a,atA,written,next⟩ := store prog (allocate prog nested) data
    obtain ⟨lo,more⟩ := start prog next atA
    obtain ⟨hi,done⟩ := stop prog more atA
    have unwind := inner prog done frame' ret2
    exact ⟨a,lo,hi,written,outer prog unwind frame ret1⟩⟩

def Transfer (q : Class) (pc ap f next top : Nat) :=
  ∀ {m last}, Program m (code q) → At m last pc ap f → At m last next top f

/-- A straight-line assertion. Its operands must satisfy the VM transition
but the later proof needs only its exact register effect. -/
def assertion (q : Class) (pc ap f sz : Nat) (inc : Bool) :
    Test (Transfer q pc ap f (pc+sz) (ap+inc.toNat)) := do
  let i := opcode (code q) pc
  let r := reg pc ap f
  let d := ((registerAddress r i.dstRegister).offset + i.off0).toNat
  let x := ((registerAddress r i.op0Register).offset + i.off1).toNat
  let ⟨win⟩ ← window (code q) pc ap f d x
  let ⟨how⟩ ← ensure (Uses i i.res .assertEq .regular (if inc then .add1 else .regular) .regular)
  let ⟨size⟩ ← ensure (i.size = sz)
  return ⟨by
    rintro m last prog ⟨_,run⟩
    obtain ⟨_,_,_,_,_,⟨p,b,z⟩,k,_,_,_,_,_,_,hf,hb,hpc,tail,_⟩ := takeStep prog run d x win
    dsimp only [i] at how size
    simp only [Uses,Prod.mk.injEq] at how
    obtain ⟨_,_,fpu,apu,pcu⟩ := how
    simp only [FpRule,ApRule,PcRule,fpu,apu,pcu] at hf hb hpc
    have hp : p = ⟨0,pc+sz⟩ := by rw [← size]; exact hpc.2.2.symm
    have newAp : b = ap + inc.toNat := by cases inc; exact hb; exact hb.1
    rw [hp,newAp,hf] at tail
    exact ⟨k,tail⟩⟩

structure To (q : Class) (pc ap f : Nat) where
  next : Nat
  top : Nat
  move : Transfer q pc ap f next top

def ports (q : Class) (pc ap f : Nat) : Nat → Option (To q pc ap f)
  | 0 => some ⟨pc,ap,fun _ x => x⟩
  | n+1 => do
    let sz := (opcode (code q) pc).size
    let ⟨advance⟩ ← assertion q pc ap f sz true
    let rest ← ports q (pc+sz) (ap+1) f n
    return ⟨rest.next,rest.top,fun p h => rest.move p (advance p h)⟩

def errorTarget (q : Class) (pc ap f : Nat) (dynamic : Bool) : Option (To q pc ap f) := do
  let s ← (if dynamic then do
    let ⟨sub⟩ ← assertion q pc ap f 1 true
    let ⟨adjust⟩ ← assertion q (pc+1) (ap+1) f 2 true
    let ⟨rc⟩ ← assertion q (pc+3) (ap+2) f 1 false
    pure (⟨pc+4,ap+2,fun p h => rc p (adjust p (sub p h))⟩ : To q pc ap f)
  else do
    let ⟨adjust⟩ ← assertion q pc ap f 2 true
    let ⟨rc⟩ ← assertion q (pc+2) (ap+1) f 1 false
    pure (⟨pc+3,ap+1,fun p h => rc p (adjust p h)⟩ : To q pc ap f))
  let ⟨toFailure⟩ ← jump q s.next s.top f
  let target := s.next + nextWord q s.next
  if (opcode (code q) target).opcode == .call then
    return ⟨target,s.top,fun p h => toFailure p (s.move p h)⟩
  let amount := nextWord q target
  let ⟨gap⟩ ← space q target s.top f amount
  return ⟨target+2,s.top+amount,fun p h => gap p (toFailure p (s.move p h))⟩

variable {q : Class} {e : Entry} {r : Receipt} {w : Witness}

private theorem frameInputs (c : Run q e r w m) :
    Read m (e.ports.length+1) (ptr 3 0) ∧ Read m (e.ports.length+4) (ptr 1 0) ∧
    Read m (e.ports.length+5) (ptr 5 0) := by
  have input (i : Nat) (small : i < 6) :
      Read m (e.ports.length+i)
        (#[word c.request.gas,ptr 3 0,ptr 4 0,ptr 4 c.request.args.size,ptr 1 0,ptr 5 0][i]'(by simpa using small)) := by
    apply c.accepted.execution.inputs ⟨⟨1,e.ports.length+i⟩,_⟩
    refine Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl (Array.mem_append.mpr
      (.inl (Array.mem_append.mpr (.inl ?_)))))))
    refine Array.mem_mapIdx.mpr ⟨e.ports.length+i,by simp; omega,?_⟩
    simp
  exact ⟨input 1 (by decide),input 4 (by decide),input 5 (by decide)⟩

def EndState (m : Store) (last gas : Nat) :=
  Read m (last-5) (word gas) ∧ Read m (last-4) (ptr 3 0) ∧ Read m (last-3) (word 1) ∧
  ∃ a, Read m (last-2) (.relocatable a) ∧ Read m (last-1) (ptr a.segment (a.offset+1)) ∧
    m.read a = some (word errorWord)

def Results (q : Class) (e : Entry) (pc ap : Nat) :=
  ∀ {r w m} (c : Run q e r w m), At m w.fixture.final.ap pc ap (fp e) →
    EndState m w.fixture.final.ap c.request.gas

def results (q : Class) (e : Entry) (pc ap : Nat) : Test (Results q e pc ap) := do
  let b := e.ports.length
  let f := fp e
  let ⟨deliver⟩ ← panicSpan q pc ap f
  let s ← ports q (pc+2) (ap+8) f b
  let ⟨gas⟩ ← copy q s.next s.top f 1 ⟨1,b⟩
  let ⟨sys⟩ ← copy q (s.next+1) (s.top+1) f 1 ⟨1,b+1⟩
  let ⟨tag⟩ ← copy q (s.next+2) (s.top+2) f 2 ⟨0,s.next+3⟩
  let ⟨one⟩ ← imm q (s.next+3) 1
  let ⟨lo⟩ ← copy q (s.next+4) (s.top+3) f 1 ⟨1,ap+6⟩
  let ⟨hi⟩ ← copy q (s.next+5) (s.top+4) f 1 ⟨1,ap+7⟩
  let ⟨ret⟩ ← back q (s.next+6) (s.top+5) f (b+4)
  return ⟨by
    intro r w m c running
    have prog := program c
    obtain ⟨system,frame,addr⟩ := frameInputs c
    obtain ⟨a,start,stop,wordAt,tail⟩ := deliver prog running
    obtain ⟨gasAt,r1⟩ := gas prog (s.move prog tail) c.accepted.entry
    obtain ⟨sysAt,r2⟩ := sys prog r1 system
    obtain ⟨tagAt,r3⟩ := tag prog r2 (one prog)
    obtain ⟨loAt,r4⟩ := lo prog r3 start
    obtain ⟨hiAt,r5⟩ := hi prog r4 stop
    obtain ⟨_,exit⟩ := ret prog r5 frame addr
    have eq := (finishWalk exit).1
    rw [← eq]
    unfold EndState
    simp only [Nat.add_sub_cancel,show s.top+5-4 = s.top+1 by omega,
      show s.top+5-3 = s.top+2 by omega,show s.top+5-2 = s.top+3 by omega,
      show s.top+5-1 = s.top+4 by omega]
    exact ⟨gasAt,sysAt,tagAt,a,loAt,hiAt,wordAt⟩⟩

def Low (q : Class) (e : Entry) (g : MeteredGuard.Gate) :=
  ∀ {r w m} (c : Run q e r w m), c.request.gas < g.cost →
    EndState m w.fixture.final.ap c.request.gas

def verify (q : Class) (e : Entry) (g : MeteredGuard.Gate) : Test (Low q e g) := do
  let ⟨ok⟩ ← ensure (MeteredGuard.recognize q e = some g)
  let target ← errorTarget q (g.pc+2) (g.slot+1) (fp e) g.fromTable
  let ⟨done⟩ ← results q e target.next target.top
  return ⟨by
    intro r w m c low
    have h := (MeteredGuard.sound ok c).2.1
    rw [MeteredGuard.Gate.target, if_pos low] at h
    exact done c (target.move (program c) h)⟩

def validates (q : Class) (e : Entry) (g : MeteredGuard.Gate) := (verify q e g).isSome

/-- The first withdrawal's low branch forces the exact receipt fields below
for every accepted execution. Existence is a separate obligation. -/
theorem failure {g : MeteredGuard.Gate} {request : Request} (verified : validates q e g)
    (cls : request.cls = q) (c : Certified request e r w m) (low : request.gas < g.cost) :
    r.outcome.panic = true ∧ r.outcome.words = [errorWord] ∧ r.remaining = request.gas ∧
    r.ops = [] ∧ r.after = request.before := by
  unfold validates at verified
  obtain ⟨⟨prove⟩,_⟩ := Option.isSome_iff_exists.mp verified
  obtain ⟨paid,sys,tag,a,start,finish,cell⟩ := prove ⟨request,cls,c⟩ low
  have lo : w.lo = a := Value.relocatable.inj (fixed c.start start)
  have hi : w.hi = ⟨a.segment,a.offset+1⟩ := Value.relocatable.inj (fixed c.finish finish)
  have panic : r.outcome.panic = true := by
    have h : word r.outcome.panic.toNat = word 1 := fixed c.tag tag
    generalize r.outcome.panic = status at h ⊢
    revert h; cases status <;> decide
  refine ⟨panic,?_,?_,?_,(c.onPanic panic).1⟩
  · have len := c.span.2
    rw [lo,hi] at len
    have count' : r.outcome.words.length = 1 := Nat.add_left_cancel len
    obtain ⟨v,values⟩ := List.length_eq_one_iff.mp count'
    have eq := c.payload ⟨0,by omega⟩
    have read : scalar m a = some errorWord := by
      unfold scalar
      rw [cell]
      rfl
    simp only [lo,Nat.add_zero,values,read,Option.some.injEq] at eq
    change errorWord = v at eq
    rw [values,eq]
  · have valid := c.valid
    simp only [Request.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
    have small : request.budget < feltModulus := valid.1.1.2.trans (by decide)
    exact val (c.gasBound.trans_lt small) ((Nat.sub_le ..).trans_lt small) (fixed c.gas paid)
  · have stop : r.stop = 0 := congrArg Address.offset (Value.relocatable.inj (fixed c.system sys))
    unfold Receipt.stop at stop
    cases h : r.ops with
    | nil => rfl
    | cons o os =>
      rw [h,List.map_cons,List.sum_cons] at stop
      cases o <;> simp [Op.size] at stop
      split at stop <;> omega

#print axioms failure

/-- Require the proof for every advertised entry, even if no witness for
that entry was submitted. The predicate has no trace or request input. -/
def approved (q : Class) := !q.entries.isEmpty && q.entries.all fun e =>
  match MeteredGuard.recognize q e with
  | some g => validates q e g
  | none => false

/-- A public budget is before precharge. The low case retains all residual
gas. In the high case the first range check contains precisely the
difference, which can still be consumed by later code. -/
theorem typed_class {table : List (Entry × MeteredABI.Signature)} {request : Request}
    (checked : approved request.cls) (accept : MeteredABI.accepts table request e r w) :
    (∃ s, (e,s) ∈ table ∧ MeteredABI.Matches s e) ∧
    10000 ≤ request.budget ∧
    ∃ g m, MeteredGuard.recognize request.cls e = some g ∧ Certified request e r w m ∧
      ((request.budget < 10000 + g.cost ∧ Read m g.slot (word 0) ∧
        r.outcome.panic = true ∧ r.outcome.words = [errorWord] ∧
        r.remaining = request.budget - 10000 ∧ r.ops = [] ∧ r.after = request.before) ∨
       (10000 + g.cost ≤ request.budget ∧ ¬ Read m g.slot (word 0) ∧
        m.read ⟨2,0⟩ = some (word (request.budget - (10000 + g.cost))))) := by
  obtain ⟨sig',m,c,_⟩ := MeteredABI.typed_outcome accept
  have charge : request.profile.charge = 10000 := by cases request.profile; rfl
  have paid := c.charged
  rw [charge] at paid
  have mem : e ∈ request.cls.entries :=
    (List.mem_filter.mp (show e ∈ request.rows by simp [c.dispatch])).1
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 e mem
  cases found : MeteredGuard.recognize request.cls e with
  | none => simp [found] at h
  | some g =>
    simp only [found] at h
    obtain ⟨flag,_,rc⟩ := MeteredGuard.all_witnesses found rfl c
    refine ⟨sig',by omega,g,m,rfl,c,?_⟩
    by_cases low : request.gas < g.cost
    · obtain ⟨tag,words,left,ops,state⟩ := failure h rfl c low
      exact .inl ⟨by omega,flag.mpr low,tag,words,by omega,ops,state⟩
    · rw [if_neg low] at rc
      obtain ⟨f,cell,_,diff⟩ := rc
      refine .inr ⟨by omega,fun zero => low (flag.mp zero),?_⟩
      rw [show request.budget - (10000 + g.cost) = f.val by omega]
      have repr : Felt.ofNat f.val = f := Fin.ext (Nat.mod_eq_of_lt f.isLt)
      simpa only [word,repr] using cell

#print axioms typed_class
end MeteredExit
