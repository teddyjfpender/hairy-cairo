import MeteredOZSpendFlow

/-! Relate the two builtin segments to the instructions of the metered OZ
token. Storage mapping uses the ordinary VM Pedersen function, without
assuming distinct keys. Disjointness is checked at the application layer. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace MeteredPrice MeteredPayment

namespace MeteredOZ.Spend

abbrev Table := List (Entry × MeteredABI.Signature)
abbrev limb := 2^128
abbrev bound := 2^251-256

def balanceBase := 1648309034483306940318020057553480881073352647889682838905012914068126451082
def grantBase := 1711163456665081073580914249687599371093043615922190105609691201034487595172
def supplyKey := 482148859801725464274198147480840119334382080162606228723774290742111978842
def sent := 271746229759260285552388728919865295615886751538523744128730118297934206697
def approved := 544914742286571513055574265148471203182105283038408585630116262969508767999

def balance (a : Nat) :=
  (Builtin.Pedersen.hash (Felt.ofNat balanceBase) (Felt.ofNat a)).val % bound

def grant (a b : Nat) :=
  (Builtin.Pedersen.hash (Builtin.Pedersen.hash (Felt.ofNat grantBase)
    (Felt.ofNat a)) (Felt.ofNat b)).val % bound

theorem balance_lt (a : Nat) : balance a < bound := Nat.mod_lt _ (by decide)
theorem grant_lt (a b : Nat) : grant a b < bound := Nat.mod_lt _ (by decide)

/-- Builtin pointers before gas, System and user arguments in all three wrappers. -/
def spendPorts := [Port.pedersen,Port.rc]

def PedersenRows (m : Store) :=
  ∀ (i : Nat) (x y : Felt) (v : Value), m.read ⟨8,i*3⟩ = some (.felt x) →
    m.read ⟨8,i*3+1⟩ = some (.felt y) → m.read ⟨8,i*3+2⟩ = some v →
    v = .felt (Builtin.Pedersen.hash x y)

structure Inputs (m : Store) : Prop where
  pedersen : slot m 0 = ptr 8 0
  rc : slot m 1 = ptr 2 0
  system : slot m 3 = ptr 3 0
  calldata : slot m 4 = ptr 4 0
  narrow : Narrow m
  rows : PedersenRows m

variable {m : Store} {q : Request} {r : Receipt} {e : Entry} {w : Witness}

private theorem ports (c : Certified q e r w m) (order : e.ports = spendPorts) :
    Narrow m ∧ PedersenRows m := by
  have arity := c.arity
  rw [order] at arity
  obtain ⟨p,u,used⟩ := List.length_eq_two.mp (show r.used.length = 2 from arity)
  let b := Builtin.Pedersen.binding ⟨8,p,p,some ⟨1,w.fixture.final.ap-5-2+0⟩⟩
  let z := Builtin.RangeCheck.binding .standard ⟨2,u,u,some ⟨1,w.fixture.final.ap-5-2+1⟩⟩
  have valid : b.Valid m.read ∧ z.Valid m.read := by
    constructor
    · apply c.execution.builtins
      change _ ∈ (bindings e r w.fixture.final.ap).map Prod.snd
      rw [bindings,order,used]
      exact List.mem_cons_self
    · apply c.execution.builtins
      change _ ∈ (bindings e r w.fixture.final.ap).map Prod.snd
      rw [bindings,order,used]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨hb,hz⟩ := valid
  constructor
  · intro i v cell
    have pos : i < u := hz.2.1.1 cell rfl
    have checked : Builtin.RangeCheck.Accepts .standard (m.read ⟨2,i⟩) := by
      have h := hz.2.2.2.1 ⟨i,by rw [Builtin.RangeCheck.count]; exact pos⟩
      rw [Builtin.RangeCheck.base] at h
      exact h
    rw [cell] at checked
    obtain ⟨f,eq,range⟩ := checked
    exact ⟨⟨f.val,range⟩,by rw [Option.some.inj eq]; simp [word,Felt.ofNat,Nat.mod_eq_of_lt f.isLt]⟩
  · intro i x y v a d z
    have pos : i*3+2 < p := hb.2.1.1 z rfl
    have n : i < b.count := by
      change i < (p-0+(3-1))/3
      omega
    have inst : Builtin.Pedersen.ValidInstance m.read ⟨8,i*3⟩ := by
      have h := hb.2.2.2.1 ⟨i,n⟩
      change Builtin.Pedersen.ValidInstance m.read ⟨8,0+i*3⟩ at h
      rwa [Nat.zero_add] at h
    have given := (Builtin.Pedersen.inputs_iff m.read ⟨8,i*3⟩ x y).mpr ⟨a,d⟩
    obtain ⟨x',y',found,agrees⟩ := inst
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (given.symm.trans found))
    exact agrees v z

theorem start (c : Certified q e r w m) (order : e.ports = spendPorts) :
    Inputs m ∧ Point.Live ⟨e.offset,8,8,[]⟩ m w.fixture.final.ap := by
  have input (i : Nat) (v : Value) (present : [ptr 8 0,ptr 2 0,word q.gas,
      ptr 3 0,ptr 4 0,ptr 4 q.args.size,ptr 1 0,ptr 5 0][i]? = some v) : Read m i v := by
    apply c.execution.inputs ⟨⟨1,i⟩,v⟩
    refine Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl (Array.mem_append.mpr
      (.inl (Array.mem_append.mpr (.inl ?_)))))))
    obtain ⟨lt,h⟩ := List.getElem?_eq_some_iff.mp present
    rw [order]
    refine Array.mem_mapIdx.mpr ⟨i,by simpa using lt,?_⟩
    change (⟨⟨1,0+i⟩,_⟩ : Trace.Binding) = _
    rw [Nat.zero_add]
    exact congrArg (Trace.Binding.mk ⟨1,i⟩) h
  obtain ⟨narrow,rows⟩ := ports c order
  have initialEq : initial e = reg e.offset 8 8 := by simp [initial,reg,order,spendPorts]
  refine ⟨⟨slot_eq (input 0 _ rfl),slot_eq (input 1 _ rfl),slot_eq (input 3 _ rfl),
    slot_eq (input 4 _ rfl),narrow,rows⟩,⟨input 6 _ rfl,input 7 _ rfl⟩,?_⟩
  change MeteredExit.At m _ e.offset 8 8
  unfold MeteredExit.At
  rw [← initialEq]
  exact ⟨_,_,_,rfl,rfl,c.execution.steps,rfl⟩

def Range (m : Store) (i : Nat) := ∃ j, slot m i = ptr 2 j
def Hash (m : Store) (i : Nat) := ∃ j, slot m i = ptr 8 (j*3)

variable {i j k n : Nat} {v : Value}

theorem small (a : Small) : a.val < feltModulus := a.isLt.trans (by decide)

theorem advance {a : Address} (step : ValueSum (.relocatable a) (word n) v) (h : n ≤ 64) :
    v = ptr a.segment (a.offset+n) := by
  obtain ⟨_,delta,rfl⟩ := step
  have lt : a.offset < 2^64 := delta.1.2.2
  have room : a.offset+n < feltModulus := by
    have : 2^64+64 < feltModulus := by decide
    omega
  rw [← delta.2.2]
  simp [ptr,Felt.ofNat,Fin.val_add,Fin.ofNat,Nat.mod_eq_of_lt room,
    Nat.mod_eq_of_lt (show n < feltModulus by omega),
    Nat.mod_eq_of_lt (show a.offset < feltModulus by omega)]

theorem Range.add (x : Range m i) (h : ValueSum (slot m i) (word n) (slot m j)) (s : n ≤ 64) :
    Range m j := by
  obtain ⟨a,r⟩ := x
  rw [r] at h
  exact ⟨a+n,advance h s⟩

theorem Range.residue (x : Range m i) (h : Fetch m (slot m i) n v) (r : Narrow m) :
    ∃ a : Small, v = word a.val := by
  obtain ⟨j,t⟩ := x
  rw [t] at h
  exact r (j+n) _ h

theorem Hash.add (x : Hash m i) (h : ValueSum (slot m i) (word 6) (slot m j)) :
    Hash m j := by
  obtain ⟨a,r⟩ := x
  rw [r] at h
  exact ⟨a+2,by rw [show (a+2)*3 = a*3+6 by omega]; exact advance h (by decide)⟩

theorem Hash.read (x : Hash m i) (rows : PedersenRows m) {a b : Felt}
    (h : Fetch m (slot m i) n (.felt a)) (d : Fetch m (slot m i) (n+1) (.felt b))
    (out : Fetch m (slot m i) (n+2) v) (off : n = 0 ∨ n = 3) :
    v = .felt (Builtin.Pedersen.hash a b) := by
  obtain ⟨j,t⟩ := x
  rw [t] at h d out
  simp only [Fetch,ptr] at h d out
  let k := j + n/3
  have left : k*3 = j*3+n := by unfold k; omega
  apply rows k a b
  · rwa [left]
  · rwa [left,Nat.add_assoc]
  · rwa [left,Nat.add_assoc]

/-- The low and high normalization arms share a split and three range
cells. Each bound is forced by the immutable multipliers in its own arm. -/
def splitRows (u rc mul bias lo hi shifted : Nat) : List Fact :=
  [.scale (u+3) (u+1) mul,.sum (u+7) (u+3) (u+2),
   .load (u+1) rc hi,.load (u+2) rc lo,.plus (u+4) (u+2) bias,.load (u+4) rc shifted]

def normalize (u rc : Nat) : Need :=
  (.equations (.copy (u+7) u :: .plus (u+1) (u+5) (limb-1) ::
     splitRows u rc (2^123) (limb-2*2^123+256) 0 2 1) ⋏ₛ .nonzero (u+5)) ⋎ₛ
  .equations (.plus u (u+7) bound ::
     splitRows u rc (17*2^64) (limb-17*2^64-257) 1 0 2)

private theorem decompose {u rc mul bias lo hi shifted : Nat}
    (rows : All m (splitRows u rc mul bias lo hi shifted))
    (points : Range m rc) (narrow : Narrow m) (b : bias < limb) :
    ∃ x y : Small, slot m (u+1) = word x.val ∧ y.val+bias < limb ∧
      ValueSum (word (x.val*mul)) (word y.val) (slot m (u+7)) := by
  simp only [splitRows,head,Fact.Holds] at rows
  obtain ⟨⟨f,src,out⟩,sum,h,l,shift,biased,_⟩ := rows
  obtain ⟨x,hx⟩ := points.residue h narrow
  obtain ⟨y,hy⟩ := points.residue l narrow
  obtain ⟨z,hz⟩ := points.residue biased narrow
  have eq : f = Felt.ofNat x.val := Value.felt.inj (src.symm.trans hx)
  rw [eq] at out
  have scale : slot m (u+3) = word (x.val*mul) := by
    rw [out]
    apply congrArg Value.felt
    apply Fin.ext
    simp only [Felt.ofNat,Fin.val_mul]
    exact (Nat.mul_mod ..).symm
  have room : y.val+bias < feltModulus := by
    have : limb+limb < feltModulus := by decide
    have small : y.val < limb := y.isLt
    omega
  rw [scale,hy] at sum
  rw [hy,hz] at shift
  have ys := val (small z) room (appendWord room shift)
  exact ⟨x,y,hx,ys ▸ z.isLt,sum⟩

private theorem zero_on_equal {v : Value} {x : Small}
    (eq : ValueSum v (word (limb-1)) (word x.val))
    (maximal : x.val = limb-1) : v = word 0 := by
  rw [maximal] at eq
  cases v with
  | relocatable => obtain ⟨_,_,bad⟩ := eq; contradiction
  | felt n =>
    have add : n + Felt.ofNat (limb-1) = 0 + Felt.ofNat (limb-1) := by
      rw [zero_add]; exact (Value.felt.inj eq).symm
    exact congrArg Value.felt (add_right_cancel add)

theorem normalized {u rc : Nat} {a : Felt}
    (raw : slot m u = .felt a) (points : Range m rc) (narrow : Narrow m)
    (need : (normalize u rc).Holds m) : slot m (u+7) = word (a.val % bound) := by
  have nat : slot m u = word a.val := by
    rw [raw]; simp [word,Felt.ofNat,Nat.mod_eq_of_lt a.isLt]
  simp only [normalize,Need.Holds,head] at need
  rcases need with ⟨⟨copy,cmp,rows⟩,nonmax⟩ | ⟨offset,rows⟩
  · obtain ⟨x,y,hx,hy,add⟩ := decompose rows points narrow (by decide)
    simp only [Fact.Holds] at copy cmp
    rw [hx] at cmp
    have hi : x.val ≠ limb-1 := fun h => nonmax (zero_on_equal cmp h)
    have h : x.val < limb := x.isLt
    have fits : x.val*2^123 + y.val < bound := by
      unfold limb at hi h hy
      unfold bound
      omega
    have lt := fits.trans (by decide : bound < feltModulus)
    have z := val a.isLt lt ((copy.trans nat).symm.trans (appendWord lt add))
    exact (copy.trans nat).trans (congrArg word (Nat.mod_eq_of_lt (z.symm ▸ fits)).symm)
  · obtain ⟨x,y,_,hy,add⟩ := decompose rows points narrow (by decide)
    let z := x.val*(17*2^64)+y.val
    have h : x.val < limb := x.isLt
    have fits : z + bound < feltModulus := by
      unfold z bound feltModulus
      unfold limb at h hy
      omega
    have lower : z < bound := by
      have : feltModulus < bound+bound := by decide
      omega
    have result := appendWord (show z < feltModulus by omega) add
    simp only [Fact.Holds] at offset
    rw [result,nat] at offset
    have hz := val a.isLt fits (appendWord fits offset)
    rw [hz,Nat.add_mod_right,Nat.mod_eq_of_lt lower]
    exact result

#print axioms start
#print axioms Hash.read
#print axioms normalized
end MeteredOZ.Spend
