import HairyCairoSpec.Trust.OsBatch

/-! # Circuit records inside one OS call

Check the descriptor supplied by the Sierra layout, both headers and the
constant one in a single observed heap. Count the entire advance against the
call's slice, including the last row. The equation proof uses the full
segments. It never completes an absent record with a default value.

A record is a witness to the Sierra relation. Proving which code wrote the
record and assigning these intervals to an executed call are separate steps.
-/

namespace HairyCairoSpec.Trust.OsBatchVisit

open HairyCairoSpec.Sierra HairyCairoSpec.Sierra.Circuit OsBatch

/-- A call's half-open interval within the relocated seven-word segment. -/
structure Span where
  /-- Start of the whole segment. -/
  base : Nat
  /-- One past the whole segment. -/
  stop : Nat
  /-- Incoming call pointer. -/
  first : Nat
  /-- Returned call pointer. -/
  last : Nat

/-- All offsets use natural addresses. A matching residue in the field does
not suffice. A zero advance need not designate a nonempty row. -/
def Span.covers (s : Span) (p : Felt) (n : Nat) : Bool :=
  decide (s.base ≤ s.first ∧ s.first ≤ p.val ∧ p.val + 7*n ≤ s.last ∧ s.last ≤ s.stop ∧
    (s.first-s.base)%7 = 0 ∧ (p.val-s.first)%7 = 0 ∧ (s.last-s.first)%7 = 0)

variable {a b : Span} {q : Query} {l : Layout} {actual : Felt} {image H : Heap}

/-- A nonempty covered batch uses a checked header at an aligned address. -/
theorem Span.checked {s : Span} {p : Felt} {n : Nat} {k : Family}
    (whole : check k image s.base s.stop) (inside : s.covers p n) (pos : 0 < n) :
    checkAt k image s.base s.stop p := by
  simp only [Span.covers,decide_eq_true_eq] at inside
  simp only [checkAt,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨by omega,by omega⟩,whole⟩

/-- Every cell of a successful read is preserved in each compatible completion. -/
theorem read_cells {addr n : Nat} {xs : Value} (c : Completion image H)
    (read : readN (observed image) addr n = some xs) : H.Cells addr xs := by
  have cells := (readN_iff.mp read).2
  clear read
  induction xs generalizing addr with
  | nil => trivial
  | cons x xs ih => exact ⟨c.agrees _ _ cells.1,ih cells.2⟩

/-- Direct seven-cell records require no field wrap or address alias. -/
theorem read_header {p : Felt} {xs : Value} (c : Completion image H)
    (read : readN (observed image) p.val 7 = some xs) : Region H p xs := by
  exact ⟨p,0,by rw [(readN_iff.mp read).1]; decide,
    by rw [show Felt.ofInt (0 : Nat) = 0 by decide,Fin.add_zero],read_cells c read⟩

/-- Check both requested counts, all descriptor words and the observed count
in the multiplication header. Only the latter can differ on failure. -/
def records (image : Heap) (a b : Span) (l : Layout) (q : Query) (actual : Felt) : Bool :=
  let h := observed image
  decide (q.m.length = 4 ∧ Small q.m ∧ 1 < word q.m ∧
    q.header = l.header q.adds ∧ l.words.length < 2^96 ∧ q.adds.val + l.words.length < PRIME ∧
    readN h q.adds.val l.words.length = some (l.words.map Felt.ofInt) ∧
    readN h (q.base l).val 4 = some [1,0,0,0] ∧
    (0 < l.adds.length → a.covers q.add l.adds.length = true ∧
      readN h q.add.val 7 = some (q.m ++ [q.base l,q.adds,q.na])) ∧
    0 < actual.val ∧ b.covers q.mul actual.val = true ∧
    readN h q.mul.val 7 = some (q.m ++ [q.base l,q.muls,actual]))

/-- The two local libfunc relations and the information needed to
interpret them. The descriptor and all operands use the same memory. -/
structure Witness (H : Heap) (a b : Span) (l : Layout) (q : Query) (actual : Felt) : Prop where
  /-- The descriptor was loaded at the named address. -/
  descriptor : (Circuit.descriptor l H).rel 0 [] [q.header]
  /-- No word of the descriptor wraps around the field. -/
  bound : q.adds.val + l.words.length < PRIME
  /-- Declared size fits the bound required by the equation proof. -/
  size : l.words.length < 2^96
  /-- Four modulus limbs. -/
  width : q.m.length = 4
  /-- Every modulus limb has 96 bits or fewer. -/
  small : Small q.m
  /-- Nontrivial modulus. -/
  modulus : 1 < word q.m
  /-- Constant one and both headers with the actual count. -/
  data : q.records l H actual
  /-- When present, the entire addition batch is inside the visit. -/
  add : 0 < l.adds.length → a.covers q.add l.adds.length
  /-- A nonempty multiplication prefix was checked. -/
  positive : 0 < actual.val
  /-- The returned count fits the same visit. -/
  mul : b.covers q.mul actual.val

/-- Positive observations suffice independently of how absent cells are filled. -/
theorem witness (c : Completion image H) (ok : records image a b l q actual) :
    Witness H a b l q actual := by
  simp only [records,decide_eq_true_eq] at ok
  obtain ⟨width,small,modulus,header,size,bound,decl,one,add,pos,mul,product⟩ := ok
  exact ⟨⟨rfl,rfl,_,by rw [header],read_cells c decl⟩,bound,size,width,small,modulus,
    ⟨read_cells c one,fun h => read_header c (add h).2,read_header c product⟩,
    fun h => (add h).1,pos,mul⟩

/-- A matching count supplies the evaluator's success relation and every
equation of the supplied layout. Empty addition tables need no AddMod row. -/
theorem success (c : Completion image H) (ok : records image a b l q q.nm)
    (add : check .add image a.base a.stop) (mul : check .mul image b.base b.stop) :
    (evaluate l H).rel 0 q.args (q.outputs l) ∧
    H.Cells (q.base l).val [1,0,0,0] ∧
    (∀ t ∈ l.adds, Equation (· + ·) H (q.base l) q.m t.row) ∧
    (∀ t ∈ l.muls, Equation (· * ·) H (q.base l) q.m t.row) := by
  have w := witness c ok
  have run : (evaluate l H).rel 0 q.args (q.outputs l) :=
    ⟨q,rfl,w.width,.inl ⟨rfl,w.data,rfl⟩⟩
  exact ⟨run,(OsBatch.evaluated c w.descriptor w.bound w.size run w.small w.modulus
    (fun pos => Span.checked add (w.add pos) pos)
    (fun _ => Span.checked mul w.mul w.positive)).2⟩

/-- A different observed multiplication count produces the failure token
for that exact index. This alone says nothing about invertibility. -/
theorem partial_eval (c : Completion image H) (ok : records image a b l q actual)
    (short : actual ≠ q.nm) :
    (evaluate l H).rel 1 q.args (q.failure l actual) :=
  let w := witness c ok
  ⟨q,rfl,w.width,.inr ⟨rfl,actual,short,w.data,rfl⟩⟩

end HairyCairoSpec.Trust.OsBatchVisit
