import MeteredPrice

/-! A certificate for the first gas decision. Both sides of the branch
are checked statically against the original image. The VM's assigned
range-check cell forces the decision for arbitrary accepted witnesses. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice

namespace MeteredGuard
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable {q : Class} {e : Entry} {r : Receipt} {w : Witness} {m : Store}

abbrev B := 2^128
abbrev U := 2^64

private theorem rcBinding (c : Run q e r w m) {i : Nat}
    (loc : e.ports[i]? = some .rc) :
    Read m i (ptr 2 0) ∧
    ∀ v, m.read ⟨2,0⟩ = some v → ∃ f : Felt, v = .felt f ∧ f.val < B := by
  obtain ⟨inside,which⟩ := List.getElem?_eq_some_iff.mp loc
  constructor
  · apply c.accepted.execution.inputs ⟨⟨1,i⟩,ptr 2 0⟩
    refine Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl (Array.mem_append.mpr
      (.inl (Array.mem_append.mpr (.inl ?_)))))))
    refine Array.mem_mapIdx.mpr ⟨i,by simp; omega,?_⟩
    simp [inside,which]
    rfl
  · have used : i < r.used.length := by rw [c.accepted.arity]; exact inside
    let count := r.used[i]
    let alloc : Builtin.Allocation :=
      ⟨2,count,count,some ⟨1,w.fixture.final.ap-5-e.ports.length+i⟩⟩
    have port : (Builtin.RangeCheck.binding .standard alloc).Valid m.read := by
      apply c.accepted.execution.builtins
      change _ ∈ (bindings e r w.fixture.final.ap).map Prod.snd
      unfold bindings
      rw [List.map_map]
      have bound : i < (e.ports.zip r.used).zipIdx.length := by simp [inside,used]
      apply List.mem_iff_getElem.mpr
      refine ⟨i,by simpa using bound,?_⟩
      rw [List.getElem_map,List.getElem_zipIdx,List.getElem_zip,which,Nat.zero_add]
      rfl
    intro v cell
    have pos : 0 < count := port.2.1.1 cell rfl
    have atZero : Builtin.RangeCheck.Accepts .standard (m.read ⟨2,0⟩) :=
      port.2.2.2.1 ⟨0,by rw [Builtin.RangeCheck.count]; exact pos⟩
    rw [cell] at atZero
    obtain ⟨f,eq,range⟩ := atZero
    exact ⟨f,Option.some.inj eq,range⟩

def Forced (m : Store) (g fee extra : Nat) :=
  ∃ f : Felt, m.read ⟨2,0⟩ = some (.felt f) ∧ f.val < B ∧ f.val + fee = g + extra

private theorem bounds : B + U < feltModulus := by decide

private theorem delta {v : Value} {cost gas : Nat}
    (h : ValueSum v (word cost) (word gas)) :
    ∃ x : Felt, v = .felt x ∧ Felt.ofNat gas = x + Felt.ofNat cost := by
  cases v with
  | relocatable => obtain ⟨_,_,bad⟩ := h; contradiction
  | felt f => exact ⟨f,rfl,Value.felt.inj h⟩

private theorem smallSum {f : Felt} {cost gas extra : Nat}
    (good : f.val < B) (price : cost < U) (bound : gas < U) (offset : extra ≤ B)
    (eq : f + Felt.ofNat cost = Felt.ofNat gas + Felt.ofNat extra) :
    f.val + cost = gas + extra := by
  have := bounds
  have a : cost < feltModulus := by omega
  have b : gas < feltModulus := by omega
  have c : extra < feltModulus := by omega
  have d : f.val + cost < feltModulus := by omega
  have h : gas + extra < feltModulus := by omega
  have equal := congrArg Fin.val eq
  simpa only [Felt.ofNat,Fin.val_add,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,
    Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt h] using equal

private theorem counted {cost gas : Nat} {v y : Value} {f : Felt}
    (good : f.val < B) (price : cost < U) (bound : gas < U)
    (sub : ValueSum v (word cost) (word gas)) (inc : ValueSum v (word B) y)
    (isFelt : y = .felt f) : f.val + cost = gas + B := by
  obtain ⟨x,rfl,diff⟩ := delta sub
  subst y
  have plus : f = x + Felt.ofNat B := Value.felt.inj inc
  apply smallSum good price bound le_rfl
  rw [plus,diff,add_right_comm]

def Reaches (m : Store) (last : Nat) (e : Entry) (pc ap : Nat) :=
  ∃ k, Walk m last k (reg pc ap (fp e))

def Compares (q : Class) (e : Entry) (pc ap cost extra : Nat) :=
  ∀ {r w m} (c : Run q e r w m), Reaches m w.fixture.final.ap e pc ap →
    Forced m c.request.gas cost extra

def RC (q : Class) (e : Entry) (pc ap slot : Nat) :=
  ∀ {r w m v}, Run q e r w m → Reaches m w.fixture.final.ap e pc ap →
    Read m slot v → m.read ⟨2,0⟩ = some v ∧ ∃ f : Felt, v = .felt f ∧ f.val < B

def rangeCheck (q : Class) (e : Entry) (pc ap slot : Nat) : Test (RC q e pc ap slot) := do
  let i := e.ports.idxOf .rc
  let ⟨loc⟩ ← ensure (e.ports[i]? = some .rc)
  let op := opcode (code q) pc
  let ⟨win⟩ ← window (code q) pc ap (fp e) slot i
  let ⟨src⟩ ← ensure (source (reg pc ap (fp e)) op = some .deref)
  let ⟨how⟩ ← ensure (Uses op .op1 .assertEq .regular .regular .regular)
  let ⟨sz⟩ ← ensure (op.size = 1)
  return ⟨by
    intro r w m v c reached value
    obtain ⟨_,run⟩ := reached
    obtain ⟨a,_,ptrCell,cell,_⟩ := indirect (program c) run slot i win src value how sz
    obtain ⟨base,bound⟩ := rcBinding c loc
    have ha : a = ⟨2,0⟩ := Value.relocatable.inj (stack ptrCell base)
    subst a
    exact ⟨cell,bound v cell⟩⟩

def Add (q : Class) (e : Entry) (pc ap d x : Nat) (cost : Nat) (size : Nat) :=
  ∀ {r w m}, Run q e r w m → Reaches m w.fixture.final.ap e pc ap →
    ∃ dst left, Read m d dst ∧ Read m x left ∧ ValueSum left (word cost) dst ∧
      Reaches m w.fixture.final.ap e (pc+size) (ap+1)

def readAdd (q : Class) (e : Entry) (pc ap d x cost size : Nat) (a : Address)
    (valAt : Every q e (fun m _ => m.read a = some (word cost))) :
    Test (Add q e pc ap d x cost size) := do
  let op := opcode (code q) pc
  let ⟨win⟩ ← window (code q) pc ap (fp e) d x
  let ⟨src⟩ ← ensure (source (reg pc ap (fp e)) op = some (.cell a))
  let ⟨how⟩ ← ensure (Uses op .add .assertEq .regular .add1 .regular)
  let ⟨sz⟩ ← ensure (op.size = size)
  return ⟨by
    intro r w m c reached
    obtain ⟨_,run⟩ := reached
    obtain ⟨dst,left,k,rd,rl,sum,tail,_⟩ := addCell (program c) run d x a win src
      (valAt c) how (pc+size) (congrArg (pc + ·) sz)
    exact ⟨dst,left,rd,rl,sum,k,tail⟩⟩

def readImmediate (q : Class) (e : Entry) (pc ap d x cost : Nat) :
    Test (Add q e pc ap d x cost 2) := do
  let ⟨atWord⟩ ← imm q (pc+1) cost
  readAdd q e pc ap d x cost 2 ⟨0,pc+1⟩ (fun c => atWord (program c))

private theorem gasBound (c : Run q e r w m) : c.request.gas < U := by
  have h := c.accepted.valid
  simp only [Request.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (Nat.sub_le ..).trans_lt h.1.1.2

def enough (q : Class) (e : Entry) (pc ap cost size : Nat)
    (small : cost < U) (sub : Add q e pc ap e.ports.length ap cost size) :
    Test (Compares q e pc ap cost 0) := do
  let ⟨rc⟩ ← rangeCheck q e (pc+size) (ap+1) ap
  return ⟨by
    intro r w m c start
    obtain ⟨_,_,rd,rl,sum,tail⟩ := sub c start
    rw [stack rd c.accepted.entry] at sum
    obtain ⟨cell,f,eq,good⟩ := rc c tail rl
    obtain ⟨x,equal,diff⟩ := delta sum
    have same := Value.felt.inj (eq.symm.trans equal)
    subst x
    rw [eq] at cell
    refine ⟨f,cell,good,smallSum good small (gasBound c) (Nat.zero_le B) ?_⟩
    rw [diff,show Felt.ofNat 0 = 0 from rfl,add_zero]⟩

def staticLow (q : Class) (e : Entry) (pc ap cost : Nat) (small : cost < U) :
    Test (Compares q e pc ap cost B) := do
  let ⟨add⟩ ← readImmediate q e pc ap ap e.ports.length (B-cost)
  let ⟨rc⟩ ← rangeCheck q e (pc+2) (ap+1) ap
  return ⟨by
    intro r w m c start
    obtain ⟨_,_,rd,rl,sum,tail⟩ := add c start
    rw [stack rl c.accepted.entry] at sum
    have safe : c.request.gas+(B-cost) < feltModulus := by
      have := bounds
      have := gasBound c
      omega
    rw [appendWord safe sum] at rd
    obtain ⟨cell,f,eq,good⟩ := rc c tail rd
    rw [eq] at cell
    have value := congrArg Fin.val (Value.felt.inj eq)
    simp only [Felt.ofNat,Nat.mod_eq_of_lt safe] at value
    have : U ≤ B := by decide
    exact ⟨f,cell,good,by omega⟩⟩

def dynamicLow (q : Class) (e : Entry) (pc ap cost : Nat) (small : cost < U)
    (sub : Add q e pc ap e.ports.length ap cost 1) :
    Test (Compares q e pc ap cost B) := do
  let ⟨inc⟩ ← readImmediate q e (pc+1) (ap+1) (ap+1) ap B
  let ⟨rc⟩ ← rangeCheck q e (pc+1+2) (ap+1+1) (ap+1)
  return ⟨by
    intro r w m c start
    obtain ⟨_,_,rd,rl,diff,tail⟩ := sub c start
    rw [stack rd c.accepted.entry] at diff
    obtain ⟨_,_,rv,rx,add,rest⟩ := inc c tail
    rw [stack rx rl] at add
    obtain ⟨cell,f,eq,good⟩ := rc c rest rv
    rw [eq] at cell
    exact ⟨f,cell,good,counted good small (gasBound c) diff add eq⟩⟩

structure Gate where
  pc : Nat
  slot : Nat
  cost : Nat
  fromTable : Bool
  deriving DecidableEq, Repr

def Gate.target (g : Gate) (gas : Nat) :=
  if gas < g.cost then g.pc+2 else g.pc+(if g.fromTable then 8 else 7)

/-- For every accepted private execution the hint word, successor and
actual range-check cell all agree with the public 64-bit comparison. -/
def Agrees (q : Class) (e : Entry) (g : Gate) :=
  ∀ {r w m} (c : Run q e r w m),
    (Read m g.slot (word 0) ↔ c.request.gas < g.cost) ∧
    Reaches m w.fixture.final.ap e (g.target c.request.gas) (g.slot+1) ∧
    Forced m c.request.gas g.cost (if c.request.gas < g.cost then B else 0)

structure Proof (q : Class) (e : Entry) where
  gate : Gate
  agrees : Agrees q e gate

def certify (q : Class) (e : Entry) : Option (Proof q e) := do
  let price ← readPrice q e
  let s := price.atBranch
  let cost := price.charge
  let ⟨small⟩ ← ensure (cost < U)
  let off := if price.dynamic then 8 else 7
  let ⟨win⟩ ← s.win s.ap (fp e-1)
  let ⟨src⟩ ← ensure (source s.regs s.i = some (.cell ⟨0,s.pc+1⟩))
  let ⟨im⟩ ← imm q (s.pc+1) off
  let ⟨how⟩ ← ensure (Uses s.i .unconstrained .nop .regular .add1 .jnz)
  let ⟨sz⟩ ← ensure (s.i.size = 2)
  let ⟨jump⟩ ← ensure ((Fin.ofNat feltModulus s.pc + Felt.ofNat off).val = s.pc+off)
  let ⟨low⟩ ← (if dyn : price.dynamic then do
      let ⟨sub⟩ ← readAdd q e (s.pc+2) (s.ap+1) e.ports.length (s.ap+1) cost 1
        ⟨1,s.ap-1⟩ (price.calculation dyn)
      dynamicLow q e (s.pc+2) (s.ap+1) cost small sub
    else staticLow q e (s.pc+2) (s.ap+1) cost small)
  let ⟨high⟩ ← (if dyn : price.dynamic then do
      let ⟨sub⟩ ← readAdd q e (s.pc+off) (s.ap+1) e.ports.length (s.ap+1) cost 1
        ⟨1,s.ap-1⟩ (price.calculation dyn)
      enough q e (s.pc+off) (s.ap+1) cost 1 small sub
    else do
      let ⟨sub⟩ ← readImmediate q e (s.pc+off) (s.ap+1) e.ports.length (s.ap+1) cost
      enough q e (s.pc+off) (s.ap+1) cost 2 small sub)
  return ⟨⟨s.pc,s.ap,cost,price.dynamic⟩,by
    intro r w m c
    obtain ⟨_,run⟩ := s.reached c
    obtain ⟨flag,k,cell,tail,_⟩ := jumpIf (program c) run s.ap (fp e-1) off true win src
      (im (program c)) how sz jump
    change (Read m s.ap (word 0) ↔ c.request.gas < cost) ∧
      Reaches m w.fixture.final.ap e (if c.request.gas < cost then s.pc+2 else s.pc+off) (s.ap+1) ∧
      Forced m c.request.gas cost (if c.request.gas < cost then B else 0)
    split at tail
    · rename_i zero
      subst flag
      have check := low c ⟨k,tail⟩
      have lt : c.request.gas < cost := by
        obtain ⟨_,_,bound,eq⟩ := check
        omega
      rw [if_pos lt,if_pos lt]
      exact ⟨iff_of_true cell lt,⟨k,tail⟩,check⟩
    · rename_i nonzero
      have check := high c ⟨k,tail⟩
      have ge : ¬c.request.gas < cost := by
        obtain ⟨_,_,_,eq⟩ := check
        omega
      rw [if_neg ge,if_neg ge]
      exact ⟨iff_of_false (fun h => nonzero (stack cell h)) ge,⟨k,tail⟩,check⟩⟩

def recognize (q : Class) (e : Entry) := (certify q e).map Proof.gate

theorem sound {g : Gate} (ok : recognize q e = some g) : Agrees q e g := by
  obtain ⟨proof,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact proof.agrees

theorem all_witnesses {g : Gate} (ok : recognize q e = some g)
    {request : Request} (cls : request.cls = q) (c : Certified request e r w m) :
    (Read m g.slot (word 0) ↔ request.gas < g.cost) ∧
    Reaches m w.fixture.final.ap e (g.target request.gas) (g.slot+1) ∧
    Forced m request.gas g.cost (if request.gas < g.cost then B else 0) :=
  sound ok ⟨request,cls,c⟩

#print axioms sound
#print axioms all_witnesses
end MeteredGuard
