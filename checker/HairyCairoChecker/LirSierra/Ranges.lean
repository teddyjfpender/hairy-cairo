import HairyCairoChecker.LirSierra

/-! # Explicit integer range checks

The input and output arithmetic in these lemmas is that of the selected
Sierra registry instance. The target layouts use the same closed intervals
as Lowered replay. Each theorem identifies the live range-check cursor on
both success and failure whenever the operation has one. -/

namespace HairyCairoChecker.LirSierra

open HairyCairoSpec HairyCairoSpec.Core.Lir
open HairyCairoSpec.Sierra (RunContext asInt ofInt_asInt)

/-- A single output cell fits the checked Lowered interval. -/
def Fits (r : Interval) (x : Felt) : Prop :=
  (Representation.bounded r).realizes [x]

private theorem fromUnsigned {r : Interval} {x : Felt}
    (bound : r.contains x.val) : Fits r x := by
  refine ⟨x.val,bound,Fin.ext ?_⟩
  have below : (x.val : Int) < PRIME := by have := x.isLt; omega
  rw [Felt.val_ofInt_of_nonneg (by omega) below, Int.toNat_natCast]

/-- An explicit range check interprets the operand as an arbitrary field
residue, a signed machine integer or an unsigned integer. -/
inductive Reading where
  /-- The interval modulo the field characteristic. -/
  | residue
  /-- A machine integer represented in the field. -/
  | signed
  /-- A nonnegative integer equal to the canonical field representative. -/
  | unsigned

/-- The membership test chosen for the input representation. -/
def Reading.accepts (mode : Reading) (r : Interval) (x : Felt) : Prop :=
  match mode with
  | .residue => Fits r x
  | .signed => r.contains (asInt x)
  | .unsigned => r.contains x.val

/-- Every successful reading gives a valid encoding, even if the
destination uses a different numerical representation. -/
theorem Reading.fits {mode : Reading} {r : Interval} {x : Felt}
    (ok : mode.accepts r x) : Fits r x := by
  cases mode with
  | residue => exact ok
  | signed => exact ⟨_,ok,(ofInt_asInt x).symm⟩
  | unsigned => exact fromUnsigned ok

/-- Exact comparison and cursor increments of a registry downcast.
The two felt arguments are costs on the success and failure branches. -/
inductive Narrowing : Impl → Reading → Interval → Felt → Felt → Prop where
  /-- Arbitrary field operand. -/
  | field (lo hi : Int) :
    Narrowing (.fieldDowncast lo hi) .residue ⟨lo,hi-1⟩ (Felt.ofNat' 2) (Felt.ofNat' 3)
  /-- Signed bounds on both sides. -/
  | both (lo hi : Int) :
    Narrowing (.downcastBoth lo hi) .signed ⟨lo,hi-1⟩ (Felt.ofNat' 2) 1
  /-- Negative inputs fail the unsigned conversion. -/
  | nonnegative (hi : Int) :
    Narrowing (.downcastNonnegative hi) .signed ⟨0,hi-1⟩ 1 1
  /-- The source is unsigned so only the upper endpoint can fail. -/
  | unsigned (n hi : Nat) (lo : Int) (lower : lo ≤ 0) :
    Narrowing (.downcast n hi) .unsigned ⟨lo,(hi : Int)-1⟩ 1 1
  /-- A common lower bound is already established on the source. -/
  | positive (lo n hi : Nat) :
    Narrowing (.positiveCast lo n hi) .unsigned ⟨lo,(hi : Int)-1⟩ 1 1

private theorem represents {lo hi : Int} {x : Felt} :
    Sierra.represents x lo hi ↔ Fits ⟨lo,hi-1⟩ x := by
  constructor
  · rintro ⟨i,left,right,same⟩
    exact ⟨i,⟨left,by change i ≤ hi-1; omega⟩,same⟩
  · rintro ⟨i,inRange,same⟩
    change lo ≤ i ∧ i ≤ hi-1 at inRange
    exact ⟨i,inRange.1,by omega,same⟩

/-- A successful narrowing preserves the exact input cell. Failure
discharges the required cursor increment without manufacturing a value. -/
theorem Narrowing.branches {impl : Impl} {mode : Reading} {r : Interval} {yes no : Felt}
    (op : Narrowing impl mode r yes no) {h : RunContext} {p x : Felt}
    {b : Nat} {ys : List Refine.Value}
    (rel : (impl.sem h).rel b [[p],[x]] ys) :
    (b = 0 ∧ ys = [[p+yes],[x]] ∧ mode.accepts r x) ∨
    (b = 1 ∧ ys = [[p+no]] ∧ ¬mode.accepts r x) := by
  cases op with
  | field =>
    obtain ⟨_,_,same,arms⟩ := rel
    cases same
    exact arms.imp (fun t => ⟨t.1,t.2.1,represents.mp t.2.2⟩)
      (fun t => ⟨t.1,t.2.1,fun ok => t.2.2 (represents.mpr ok)⟩)
  | both | nonnegative =>
    obtain ⟨_,_,same,arms⟩ := rel
    cases same
    rcases arms with ⟨rfl,low,high,rfl⟩ | ⟨rfl,failed,rfl⟩
    · exact .inl ⟨rfl,rfl,by simp only [Reading.accepts, Interval.contains]; omega⟩
    · exact .inr ⟨rfl,rfl,by simp only [Reading.accepts, Interval.contains]; omega⟩
  | unsigned =>
    obtain ⟨_,_,same,arms⟩ := rel
    cases same
    rcases arms with ⟨rfl,high,rfl⟩ | ⟨rfl,failed,rfl⟩
    · exact .inl ⟨rfl,rfl,by simp only [Reading.accepts, Interval.contains]; omega⟩
    · exact .inr ⟨rfl,rfl,by simp only [Reading.accepts, Interval.contains]; omega⟩
  | positive =>
    obtain ⟨_,_,same,low,arms⟩ := rel
    cases same
    rcases arms with ⟨rfl,high,rfl⟩ | ⟨rfl,failed,rfl⟩
    · exact .inl ⟨rfl,rfl,by simp only [Reading.accepts, Interval.contains]; omega⟩
    · exact .inr ⟨rfl,rfl,by simp only [Reading.accepts, Interval.contains]; omega⟩

/-- The selected destination has a unique integer interpretation when
the explicit check succeeds and the interval passed validation. -/
theorem Narrowing.unique {impl : Impl} {mode : Reading} {r : Interval} {yes no : Felt}
    (op : Narrowing impl mode r yes no) (valid : r.valid = true)
    {h : RunContext} {p x : Felt} {ys : List Refine.Value}
    (rel : (impl.sem h).rel 0 [[p],[x]] ys) :
    ys = [[p+yes],[x]] ∧ ∃ n, r.contains n ∧ x = Felt.ofInt n ∧
      ∀ m, r.contains m → x = Felt.ofInt m → m = n := by
  rcases op.branches rel with ⟨_,out,accepted⟩ | ⟨bad,_⟩
  · obtain ⟨n,hn,same⟩ := Reading.fits accepted
    exact ⟨out,n,hn,same,fun _ hm encoded =>
      Interval.decode_unique valid hm hn (encoded.symm.trans same)⟩
  · contradiction

/-- Splitting a machine interval preserves the operand in both arms
and establishes the selected half of the interval. -/
theorem split_result {a : Interval} {x p : Felt} {k : Int}
    (operand : a.contains (asInt x)) {h : RunContext} {b : Nat} {ys : List Refine.Value}
    (rel : ((Impl.constrainInt k).sem h).rel b [[p],[x]] ys) :
    ys = [[p+1],[x]] ∧
    ((b = 0 ∧ Fits (a.splitAt k).1 x) ∨ (b = 1 ∧ Fits (a.splitAt k).2 x)) := by
  obtain ⟨_,_,same,out,choice⟩ := rel
  cases same
  have bounds := Interval.split_contains operand k
  refine ⟨out,?_⟩
  rcases choice with ⟨rfl,left⟩ | ⟨rfl,right⟩
  · exact .inl ⟨rfl,_,bounds.1 left,(ofInt_asInt _).symm⟩
  · exact .inr ⟨rfl,_,bounds.2 right,(ofInt_asInt _).symm⟩

/-- On the excluded arm the input equals the trimmed endpoint as an
integer. On the other arm the surviving cell fits the reduced interval. -/
theorem trim_result {a : Interval} {n : Int} (upper : Bool) (valid : a.valid = true)
    (operand : a.contains n) {h : RunContext} {b : Nat} {ys : List Refine.Value}
    (rel : ((Impl.trim (if upper then a.hi else a.lo)).sem h).rel b [[Felt.ofInt n]] ys) :
    (b = 0 ∧ ys = [] ∧ n = (if upper then a.hi else a.lo)) ∨
    (b = 1 ∧ ys = [[Felt.ofInt n]] ∧ Fits (a.trim upper) (Felt.ofInt n)) := by
  obtain ⟨_,same,choice⟩ := rel
  cases same
  rcases choice with ⟨rfl,eq,rfl⟩ | ⟨rfl,ne,rfl⟩
  · refine .inl ⟨rfl,rfl,Interval.decode_unique valid operand ?_ eq⟩
    cases upper <;> simp [Interval.contains] at * <;> omega
  · have bound := Interval.trim_contains operand upper (fun e => ne (congrArg Felt.ofInt e))
    exact .inr ⟨rfl,rfl,n,bound,rfl⟩

/-- Number of range-check cells consumed by each division strategy. -/
inductive Division : Impl → Felt → Prop where
  /-- Small unsigned integer. -/
  | small (limit : Nat) : Division (.divmod limit) 3
  /-- Separate dividend and divisor bounds. -/
  | bounded (n d : Nat) : Division (.boundedDiv n d) 3
  /-- A positive singleton divisor. -/
  | singleton (n d : Nat) : Division (.constantDiv n d) 3
  /-- A fourth check constrains either a quotient or a selected factor. -/
  | wide (n d : Nat) (split : Bool) (limit : Nat) :
    Division (.wideDiv n d split limit) (Felt.ofNat' 4)
  /-- Full-width unsigned division. -/
  | word : Division .uint128Divmod (Felt.ofNat' 4)

/-- The exact quotient and remainder each fit their inferred interval.
The divisor is required to be strictly positive and may have an underlying
type whose lower bound is zero. -/
theorem Division.result {impl : Impl} {charge : Felt} (strategy : Division impl charge)
    {a c : Interval} {p x y : Felt} (ha : 0 ≤ a.lo) (hc : 0 ≤ c.lo)
    (hx : a.contains x.val) (hy : c.contains y.val) (nz : y.val ≠ 0)
    {h : RunContext} {b : Nat} {ys : List Refine.Value}
    (rel : (impl.sem h).rel b [[p],[x],[y]] ys) :
    b = 0 ∧ ∃ q r : Felt, ys = [[p+charge],[q],[r]] ∧
      q.val = x.val/y.val ∧ r.val = x.val%y.val ∧
      Fits (a.quotient c) q ∧ Fits c.remainder r := by
  have bounds := Interval.div_rem_contains ha hc hx hy (by omega)
  have facts : ∀ q r : Felt, q.val = x.val/y.val → r.val = x.val%y.val →
      Fits (a.quotient c) q ∧ Fits c.remainder r := by
    intro q r hq hr
    constructor
    · apply fromUnsigned
      rw [hq,Int.natCast_ediv]
      exact bounds.1
    · apply fromUnsigned
      rw [hr,Int.natCast_emod]
      exact bounds.2
  cases strategy <;>
    obtain ⟨rfl,_,_,_,q,r,same,rfl,hq,hr⟩ := rel <;>
    cases same <;>
    exact ⟨rfl,q,r,rfl,hq,hr,facts q r hq hr⟩

/-- A successful u32 guarantee verification establishes the bound from
the verifier relation, without any input bound on the token. -/
theorem guarantee_result {p x : Felt} {h : RunContext} {b : Nat} {ys : List Refine.Value}
    (rel : (Impl.verifyU32.sem h).rel b [[p],[x]] ys) :
    b = 0 ∧ ys = [[p + Felt.ofNat' 2]] ∧ Fits ⟨0,2^32-1⟩ x := by
  obtain ⟨rfl,_,_,same,rfl,limit⟩ := rel
  cases same
  refine ⟨rfl,rfl,fromUnsigned ?_⟩
  simp only [Interval.contains]
  omega

end HairyCairoChecker.LirSierra
