import MeteredExit

/-! Equations forced by one assigned CPU step. The checker is given only
the public image and register locations. In particular a dereference may
alias any other segment permitted by the upstream memory relation. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice MeteredExit

namespace MeteredPayment

/-- Stack projection for already assigned operands. The fallback is immaterial:
every equation below uses a slot read by the VM in this very step. -/
def slot (m : Store) (d : Nat) := (m.read ⟨1,d⟩).getD (word 0)

theorem slot_eq {m : Store} {d : Nat} {v : Value} (h : Read m d v) : slot m d = v := by
  exact congrArg (fun (o : Option Value) => o.getD (word 0)) h

/-- The memory at the given displacement must be assigned, even for zero. -/
def Fetch (m : Store) (x : Value) (n : Nat) (v : Value) :=
  match x with
  | .relocatable p => m.read ⟨p.segment,p.offset+n⟩ = some v
  | _ => False

/-- Supported ASSERT_EQ equations, indexed by absolute stack slots. -/
inductive Fact where
  | lit (d c : Nat)
  | copy (d x : Nat)
  | load (d x n : Nat)
  | sum (d x y : Nat)
  | plus (d x c : Nat)
  | scale (d x c : Nat)
  deriving DecidableEq, Repr

def Fact.Holds (m : Store) : Fact → Prop
  | .lit d k => slot m d = word k
  | .copy d x => slot m d = slot m x
  | .load d x n => Fetch m (slot m x) n (slot m d)
  | .sum d x y => ValueSum (slot m x) (slot m y) (slot m d)
  | .plus d x k => ValueSum (slot m x) (word k) (slot m d)
  | .scale d x k => ∃ a : Felt, slot m x = .felt a ∧ slot m d = .felt (a * Felt.ofNat k)

def All (m : Store) (fs : List Fact) := ∀ e ∈ fs, e.Holds m

variable {m : Store} {fs : List Fact} {q : Class} {pc ap fp d x : Nat}

theorem cons {e : Fact} (hs : All m fs) (h : e.Holds m) : All m (e :: fs) := by
  intro a mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact h
  · exact hs _ mem

theorem incompatible {d : Nat} (h : All m fs) (a : Fact.lit d 1 ∈ fs)
    (b : slot m d = word 0) : False := by
  have one : slot m d = word 1 := h _ a
  exact (show word 1 ≠ word 0 by decide) (one.symm.trans b)

/-- A path through the compiler's impossible branch would have to make
a stack entry equal its own successor. No such field or pointer exists. -/
theorem noSuccessor {v : Value} (h : ValueSum v (word 1) v) : False := by
  cases v with
  | relocatable a =>
    have h' := congrArg Address.offset (Value.relocatable.inj (plusOne h))
    exact Nat.ne_of_lt (Nat.lt_succ_self a.offset) h'
  | felt a =>
    have h' : a + 0 = a + Felt.ofNat 1 :=
      (add_zero a).trans (Value.felt.inj h)
    exact (show (0 : Felt) ≠ Felt.ofNat 1 by decide) (add_left_cancel h')

private def Has (q : Class) (pc ap fp d x : Nat) (add : Bool) (e : Fact) :=
  ∀ {m a v}, Program m (code q) →
    Op1At (reg pc ap fp) (opcode (code q) pc) (slot m x) a →
    m.read a = some v → Relation add (slot m x) v (slot m d) → e.Holds m

private structure Operand (q : Class) (pc ap fp d x : Nat) (add : Bool) where
  fact : Fact
  forced : Has q pc ap fp d x add fact

private def operand (q : Class) (pc ap fp d x : Nat) (add : Bool) :
    Option (Operand q pc ap fp d x add) := do
  let r := reg pc ap fp
  let i := opcode (code q) pc
  if hi : i.op1Addr = .op0 then
    let n := i.off2.toNat
    let ⟨off⟩ ← ensure (i.off2 = Int.ofNat n)
    let ⟨noAdd⟩ ← ensure (add = false)
    return ⟨.load d x n,by
      intro m a v _ atRight cell rel
      have ptr := atRight
      dsimp only [i] at hi off
      simp only [Op1At,hi] at ptr
      obtain ⟨p,read,offset⟩ := ptr
      simp only [Relation,noAdd,Bool.false_eq_true,↓reduceIte] at rel
      simp only [Fact.Holds,read,Fetch,← rel]
      rw [← offset.2.2.2,off] at cell
      simpa using cell⟩
  if hi : i.op1Addr = .imm then
    let ⟨sourceEq⟩ ← ensure (source r i = some (.cell ⟨0,pc+1⟩))
    let k := nextWord q pc
    let ⟨valAt⟩ ← imm q (pc+1) k
    return ⟨if add then .plus d x k else .lit d k,by
      intro m a v prog atRight cell rel
      have eq : v = word k := fixed (reads sourceEq atRight cell) (valAt prog)
      subst v
      cases add
      · exact Eq.symm rel
      · exact rel⟩
  let idx := (if i.op1Addr == .ap then ap else fp)
  let y := (Int.ofNat idx + i.off2).toNat
  let ⟨sourceEq⟩ ← ensure (source r i = some (.cell ⟨1,y⟩))
  return ⟨if add then .sum d x y else .copy d y,by
    intro m a v _ atRight cell rel
    have eq : slot m y = v := slot_eq (reads sourceEq atRight cell)
    rw [← eq] at rel
    cases add
    · exact Eq.symm rel
    · exact rel⟩

structure Assertion (q : Class) (pc ap fp : Nat) where
  fact : Fact
  forced : ∀ {m last}, Program m (code q) → At m last pc ap fp → fact.Holds m

/-- Capture the immutable multiplier used for the address decomposition. -/
def scaled (q : Class) (pc ap fp : Nat) : Option (Assertion q pc ap fp) := do
  let i := opcode (code q) pc
  let r := reg pc ap fp
  let d := ((registerAddress r i.dstRegister).offset + i.off0).toNat
  let x := ((registerAddress r i.op0Register).offset + i.off1).toNat
  let ⟨win⟩ ← window (code q) pc ap fp d x
  let ⟨op⟩ ← ensure (i.opcode = .assertEq ∧ i.res = .mul)
  let ⟨src⟩ ← ensure (source r i = some (.cell ⟨0,pc+1⟩))
  let k := nextWord q pc
  let ⟨atK⟩ ← imm q (pc+1) k
  return ⟨.scale d x k,by
    rintro m last prog ⟨_,walk⟩
    obtain ⟨u,v,y,a,b,_,_,hu,hv,atRight,cell,res,check,_⟩ := takeStep prog walk d x win
    have coeff : y = word k := fixed (reads src atRight cell) (atK prog)
    dsimp only [i] at op
    simp only [Asserts,op.1] at check
    simp only [ResultRule,op.2] at res
    obtain ⟨z,t,rfl,rfl,eq⟩ := res
    have fixedK : t = Felt.ofNat k := Value.felt.inj coeff
    exact ⟨z,slot_eq hv,(slot_eq hu).trans (fixedK ▸ Option.some.inj (check.symm.trans eq))⟩⟩

/-- Extract the copies, sums and indirect loads used by the wrapper and body. -/
def asserted (q : Class) (pc ap fp : Nat) : Option (Assertion q pc ap fp) := do
  let i := opcode (code q) pc
  let r := reg pc ap fp
  let d := ((registerAddress r i.dstRegister).offset + i.off0).toNat
  let x := ((registerAddress r i.op0Register).offset + i.off1).toNat
  let add := i.res == .add
  let ⟨win⟩ ← window (code q) pc ap fp d x
  let ⟨op⟩ ← ensure (i.opcode = .assertEq ∧ i.res = (if add then .add else .op1))
  let src ← operand q pc ap fp d x add
  return ⟨src.fact,by
    rintro m last prog ⟨_,walk⟩
    obtain ⟨u,v,y,a,b,_,_,hu,hv,atRight,cell,res,check,_⟩ := takeStep prog walk d x win
    let aux : Relation add v y u := by
      have how : (opcode (code q) pc).opcode = .assertEq := op.1
      have mode : (opcode (code q) pc).res = if add then .add else .op1 := op.2
      simp only [Asserts,how] at check
      subst b
      simp only [ResultRule,mode] at res
      unfold Relation
      split <;> rename_i eq
      · rw [if_pos eq] at res
        obtain ⟨z,h,he⟩ := res
        exact (Option.some.inj he).symm ▸ h
      · rw [if_neg eq] at res
        exact (Option.some.inj res).symm
    apply src.forced prog _ cell
    · rw [slot_eq hv,slot_eq hu]
      exact aux
    · rw [slot_eq hv]
      exact atRight⟩

end MeteredPayment
