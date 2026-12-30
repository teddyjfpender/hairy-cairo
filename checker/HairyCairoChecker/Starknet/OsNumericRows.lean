import HairyCairoChecker.Starknet.OsOutputCompletion

/-! # Complete numeric instances on a supplied extension

The general per-pointer contract is conditional on a record being present.
For an actual replay, require a concrete record at every aligned pointer,
with all input cells already assigned in the original PIE. The ordinary
output functions can still be finite tables, fixed across the comparison.
-/

namespace HairyCairoChecker.V1.OsNumericRows

open HairyCairoSpec HairyCairoSpec.Trust HairyCairoSpec.Sierra
open HairyCairoSpec.Casm (Memory)
open OsObserved (Schedule sparse)
open OsOutputCompletion (kind)

/-- Read a complete tuple, returning none at the first missing cell. -/
def read (m : Memory) (a : Nat) : Nat → Option (List Felt)
  | 0 => some []
  | n+1 => do
    let v ← m a
    let vs ← read m (a+1) n
    return v :: vs

private theorem reads {m : Memory} {a n : Nat} {vs : List Felt}
    (ok : read m a n = some vs) : vs.length = n ∧ Heap.Cells m a vs := by
  induction n generalizing a vs with
  | zero =>
    simp only [read,Option.some.injEq] at ok
    subst vs
    exact ⟨rfl,trivial⟩
  | succ n ih =>
    simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨x,hx,xs,hxs,rfl⟩ := ok
    obtain ⟨len,cells⟩ := ih hxs
    exact ⟨by rw [List.length_cons,len], hx, cells⟩

private theorem keep {m m' : Memory} {a : Nat} {xs : List Felt}
    (le : m.Le m') (old : Heap.Cells m a xs) : Heap.Cells m' a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons _ xs ih => exact ⟨le _ _ old.1, ih old.2⟩

/-- Use precisely the functions of the per-kind specification. -/
def outputs (F : AirFns) : Builtin → List Felt → List Felt
  | .pedersen => F.pedersen
  | .poseidon => F.poseidon
  | .bitwise => bitwiseOutputs
  | .ecOp => F.ecOp

private def row (F : AirFns) (m m' : Memory) (op : Builtin) (base : Felt) (j : Nat) : Bool :=
  let p := Chain op.width base j
  p.val == base.val + j*op.width &&
    match read m p.val op.inputs, read m' (p.val + op.inputs) op.outputs with
    | some xs, some ys => ys == outputs F op xs
    | _, _ => false

private def segment (F : AirFns) (m m' : Memory) (t : Schedule) (op : Builtin) : Bool :=
  let s := t.segment (kind op)
  let size := s.stop.val - s.base.val
  decide (s.base.val ≤ s.stop.val) && size % op.width == 0 &&
    (List.range (size / op.width)).all (row F m m' op s.base)

private def dense (m : Memory) (a bound : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (m (a+n)).any (fun x => decide (x.val < bound)) && dense m a bound n

private def range (m : Memory) (lo hi : Felt) (bound : Nat) : Bool :=
  decide (lo.val ≤ hi.val) && dense m lo.val bound (hi.val - lo.val)

/-- Require every input and both range segments on the untouched PIE,
and the expected output tuple on every complete ordinary record. -/
def check (F : AirFns) (m m' : Memory) (t : Schedule) : Bool :=
  range m t.range.base t.range.stop (2^128) &&
  range m (t.segment .rc96).base (t.segment .rc96).stop (2^96) &&
  [Builtin.pedersen,.poseidon,.bitwise,.ecOp].all (segment F m m' t)

variable {F : AirFns} {m m' : Memory} {t : Schedule} {op : Builtin} {j : Nat}

private theorem occupied {a b n k : Nat} (ok : dense m a b n = true) (lt : k < n) :
    ∃ v, m (a+k) = some v ∧ v.val < b := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [dense,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
    by_cases eq : k = n
    · subst k; exact ok.1
    · exact ih ok.2 (by omega)

/-- Every original range cell is occupied and satisfies its actual bound. -/
theorem ranges (ok : check F m m' t = true) :
    (∀ a, t.range.base.val ≤ a → a < t.range.stop.val → ∃ v, m a = some v ∧ v.val < 2^128) ∧
    (∀ a, (t.segment .rc96).base.val ≤ a → a < (t.segment .rc96).stop.val →
      ∃ v, m a = some v ∧ v.val < 2^96) := by
  simp only [check,range,Bool.and_eq_true] at ok
  constructor
  · intro a lo hi
    simpa only [Nat.add_sub_cancel' lo] using
      occupied (k := a-t.range.base.val) ok.1.1.2 (by omega)
  · intro a lo hi
    simpa only [Nat.add_sub_cancel' lo] using
      occupied (k := a-(t.segment .rc96).base.val) ok.1.2.2 (by omega)

/-- Number of whole instances in the proposed interval. -/
def count (t : Schedule) (op : Builtin) : Nat :=
  let s := t.segment (kind op)
  (s.stop.val - s.base.val) / op.width

private theorem checked (ok : check F m m' t = true) (op : Builtin) :
    segment F m m' t op = true :=
  by
    simp only [check,Bool.and_eq_true] at ok
    exact List.all_eq_true.mp ok.2 op (by cases op <;> decide)

/-- The endpoint equals the last complete record boundary. -/
theorem extent (ok : check F m m' t = true) (op : Builtin) :
    (t.segment (kind op)).base.val + count t op * op.width = (t.segment (kind op)).stop.val := by
  have h := checked ok op
  simp only [segment,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  unfold count
  dsimp only
  rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.1.2), Nat.add_sub_cancel' h.1.1]

/-- A concrete record exists, is unwrapped, and computes its expected result.
The record's arguments are read independently on the original memory. -/
theorem instance_at (ok : check F m m' t = true) (le : m.Le m') (lt : j < count t op) :
    let base := (t.segment (kind op)).base
    let p := Chain op.width base j
    p.val = base.val + j*op.width ∧
    ∃ xs, read m p.val op.inputs = some xs ∧ op.Record m' p xs (outputs F op xs) := by
  have seg := checked ok op
  simp only [segment,Bool.and_eq_true] at seg
  have h := List.all_eq_true.mp seg.2 j (List.mem_range.mpr lt)
  simp only [row,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨pos,value⟩ := h
  refine ⟨pos,?_⟩
  split at value
  · rename_i xs ys hx hy
    obtain ⟨lx,cx⟩ := reads hx
    obtain ⟨ly,cy⟩ := reads hy
    have eq := beq_iff_eq.mp value
    subst ys
    refine ⟨xs,hx,lx,ly,Chain op.width (t.segment (kind op)).base j,0,by cases op <;> decide,?_,keep le cx,cy⟩
    rw [Felt.ofInt_natCast, Felt.add_ofNat'_zero]
  all_goals contradiction
private theorem outputCells (ok : check F m m' t = true) (lt : j < count t op) :
    let base := (t.segment (kind op)).base
    let a := base.val + j*op.width
    ∃ xs, read m a op.inputs = some xs ∧ (outputs F op xs).length = op.outputs ∧
      Heap.Cells m' (a + op.inputs) (outputs F op xs) := by
  have seg := checked ok op
  simp only [segment,Bool.and_eq_true] at seg
  have h := List.all_eq_true.mp seg.2 j (List.mem_range.mpr lt)
  simp only [row,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨pos,value⟩ := h
  rw [pos] at value
  split at value
  · rename_i xs ys hx hy
    have eq := beq_iff_eq.mp value
    subst ys
    exact ⟨xs,hx,reads hy⟩
  all_goals contradiction

private theorem sameCells {u v : Memory} {xs : List Felt} {a i : Nat} (left : Heap.Cells u a xs)
    (right : Heap.Cells v a xs) (lt : i < xs.length) : u (a+i) = v (a+i) := by
  induction xs generalizing a i with
  | nil => simp at lt
  | cons x xs ih =>
    cases i with
    | zero => exact left.1.trans right.1.symm
    | succ i =>
      rw [show a+i.succ = a+1+i by omega]
      exact ih left.2 right.2 (Nat.lt_of_succ_lt_succ lt)

private theorem sameOutput {u v : Memory} {a : Nat} (first : check F m u t = true)
    (second : check F m v t = true) (lane : OsOutputCompletion.Lane t a op) : u a = v a := by
  let base := (t.segment (kind op)).base.val
  let w := op.width
  let q := (a-base)/w
  let r := (a-base)%w
  have pos : 0 < w := by unfold w; cases op <;> decide
  obtain ⟨lo,hi,_,offset⟩ := lane
  have lt : q < count t op := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    have end_at := extent first op
    change a - base < count t op * op.width
    unfold base
    omega
  obtain ⟨xs,readA,len,left⟩ := outputCells first lt
  obtain ⟨ys,readB,_,right⟩ := outputCells second lt
  rw [Option.some.inj (readB.symm.trans readA)] at right
  have off : op.inputs ≤ r := offset
  have bound : r < op.width := Nat.mod_lt _ pos
  have inner : r-op.inputs < (outputs F op xs).length := by
    rw [len]
    rw [Builtin.width] at bound
    omega
  have at_cell : base + q*op.width + op.inputs + (r-op.inputs) = a := by
    have decomp : r + q * op.width = a-base := by
      rw [Nat.mul_comm q]
      exact Nat.mod_add_div _ _
    have lower : base ≤ a := lo
    omega
  have agree := sameCells left right inner
  change u (base + q*op.width + op.inputs + (r-op.inputs)) =
    v (base + q*op.width + op.inputs + (r-op.inputs)) at agree
  rw [at_cell] at agree
  exact agree

/-- With a fixed schedule and fixed functions there is at most one
admissible sparse extension. This includes holes outside all four
segments and accounts for aliases modulo the field prime. -/
theorem unique {x y z : Array (Option Felt)}
    (xy : OsOutputCompletion.check t x y = true) (xz : OsOutputCompletion.check t x z = true)
    (left : check F (sparse x) (sparse y) t = true)
    (right : check F (sparse x) (sparse z) t = true) : sparse y = sparse z := by
  funext a
  by_cases h : sparse x a = sparse y a
  · by_cases k : sparse x a = sparse z a
    · exact h.symm.trans k
    obtain ⟨_,_,op,_,lane⟩ := OsOutputCompletion.changed xz k
    simpa only [sparse,Nat.mod_mod] using sameOutput left right lane
  obtain ⟨_,_,op,_,lane⟩ := OsOutputCompletion.changed xy h
  simpa only [sparse,Nat.mod_mod] using sameOutput left right lane

end HairyCairoChecker.V1.OsNumericRows
