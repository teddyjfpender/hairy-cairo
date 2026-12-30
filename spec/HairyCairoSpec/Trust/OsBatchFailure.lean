import HairyCairoSpec.Trust.OsBatchVisit

/-! # Interpreting an observed failed inverse

Reconstruct the failure record and the v2 comparison from actual cells.
The failed multiplication must be the first missing gate of the original
descriptor. The additional product has its own header and its output
points to the four zeros in the supplied RangeCheck96 interval.
-/

namespace HairyCairoSpec.Trust.OsBatchVisit

open HairyCairoSpec.Sierra HairyCairoSpec.Sierra.Circuit OsBatch

/-- Compare the most significant limbs first. Equality all the way down
does not produce a comparison witness. -/
def difference : Value → Value → Option Felt
  | x :: xs, y :: ys => if x = y then difference xs ys else some (y-x)
  | _, _ => none

variable {image H : Heap} {a b : Span} {q : Query} {l : Layout} {actual : Felt}

private theorem strict_of_diff {r d : Felt} {xs ys : Value}
    (eq : xs.length = ys.length) (diff : difference xs ys = some d)
    (read : H r.val = some d) :
    Strict H r xs.length (xs.reverse ++ ys.reverse) := by
  induction xs generalizing ys with
  | nil => cases ys <;> cases diff
  | cons x xs ih =>
    cases ys with
    | nil => cases eq
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at eq
      rw [List.reverse_cons,List.reverse_cons,List.length_cons]
      rw [difference] at diff
      split at diff
      · rename_i same
        exact .more ⟨_,_,x,y,rfl,by simp,by simp [eq],.inl ⟨rfl,same,rfl⟩⟩ (ih eq diff)
      · rename_i ne
        cases diff
        exact .done ⟨_,_,x,y,rfl,by simp,by simp [eq],.inr ⟨rfl,ne,rfl⟩⟩
          ⟨r,0,by decide,by rw [show Felt.ofInt (0 : Nat) = 0 by decide,Fin.add_zero],read⟩

private theorem at_range {r x : Felt} (c : Completion image H)
    (read : H r.val = some x) (small : x.val < 2^96) : Contract96 H r := by
  intro y recd
  obtain ⟨p,k,_,rfl,known⟩ := recd
  rw [c.field (p.val+k)] at known
  rw [Felt.ofInt_natCast,Felt.val_add,Felt.val_ofNat',Nat.add_mod_mod] at read
  cases known.symm.trans read
  exact small

/-- Observations for the failure verifier. The current multiplication pointer
and the failed gate's location come from the query, not this witness. -/
structure Rejection where
  /-- First address and stop of the call's RC96 slice. -/
  first : Nat
  /-- One past the last RC96 cell. -/
  last : Nat
  /-- Six cells from the verifier. -/
  rc : Felt
  /-- Address used for the strict comparison. -/
  cmp : Felt
  /-- Recorded difference at the first unequal limb. -/
  delta : Felt
  /-- Address of the extra offsets table. -/
  extra : Felt
  /-- Offset of the nullifier. -/
  left : Felt
  /-- Offset of the operand of the failed inverse. -/
  right : Felt
  /-- Four limbs of the nullifier. -/
  limbs : Value

/-- The entire additional multiplication and both RC96 uses must be inside
the indicated slices. A strict comparison consumes a subsequent cell. -/
def reject (image : Heap) (b : Span) (l : Layout) (q : Query) (actual : Felt)
    (v : Rejection) : Bool :=
  let h := observed image
  let f := q.asFailure l actual v.rc
  decide (actual ≠ q.nm ∧ v.first ≤ v.rc.val ∧ v.rc.val + 6 ≤ v.cmp.val ∧
    v.cmp.val < v.last ∧ v.last < 2^64 ∧
    b.covers f.mul 1 = true ∧
    readN h f.gate.val 3 = some [v.left,v.right,0] ∧
    readN h v.rc.val 6 = some [0,0,0,0,actual,q.nm-actual] ∧
    actual.val < 2^96 ∧ (q.nm-actual).val < 2^96 ∧
    readN h v.extra.val 3 = some (f.extra v.left v.right).cells ∧
    readN h f.mul.val 7 = some (q.m ++ [q.base l,v.extra,1]) ∧
    readN h (q.base l + v.left).val 4 = some v.limbs ∧ 0 < word v.limbs ∧
    difference v.limbs.reverse q.m.reverse = some v.delta ∧
    h v.cmp.val = some v.delta ∧ v.delta.val < 2^96)

/-- The observed prefix, extra MulMod header, descriptor, failure token,
and nonzero strict comparison now suffice without an assumed Sierra branch
or an assumed non-invertibility result. -/
theorem failure (c : Completion image H) (ok : records image a b l q actual)
    {v : Rejection} (bad : reject image b l q actual v)
    (mul : check .mul image b.base b.stop) :
    (evaluate l H).rel 1 q.args (q.failure l actual) ∧
    ∃ (lt : actual.val < l.muls.length) (ys : Value),
      l.muls[actual.val].row.out = 0 ∧ LimbValue H (q.base l) l.muls[actual.val].row.right ys ∧
      ¬∃ z, (word ys * z) % word q.m = 1 := by
  have w := witness c ok
  simp only [reject,decide_eq_true_eq] at bad
  obtain ⟨short,_,space,cap,limit,inside,gate,rc,lo,hi,extra,header,limbs,pos,diff,cell,small⟩ := bad
  have len := (readN_iff.mp limbs).1
  let f := q.asFailure l actual v.rc
  have run := partial_eval c ok short
  have ver : (Circuit.failure H).rel 0 f.args (f.outputs (v.limbs ++ q.m)) :=
    ⟨rfl,f,v.left,v.right,v.extra,v.limbs,rfl,w.width,
      ⟨read_cells c gate,read_cells c rc,read_cells c extra,read_header c header,
       read_cells c limbs,len,pos⟩,rfl⟩
  have cmp := c.agrees _ _ cell
  have strict := strict_of_diff (by simp [len,w.width]) diff cmp
  rw [List.length_reverse,len,List.reverse_reverse,List.reverse_reverse] at strict
  have rows := read_cells c rc
  have prime := two_pow_64_lt_PRIME
  have idx : H (v.rc + Felt.ofInt (4 : Nat)).val = some actual := by
    rw [lift_val (base := v.rc) (k := 4) (by omega)]
    exact rows.2.2.2.2.1
  have gap : H (v.rc + Felt.ofInt (5 : Nat)).val = some (q.nm-actual) := by
    rw [lift_val (base := v.rc) (k := 5) (by omega)]
    exact rows.2.2.2.2.2.1
  exact ⟨run,OsBatch.failed c w.descriptor w.bound w.size run ver
    (at_range c idx lo) (at_range c gap hi) strict (at_range c cmp small) w.small w.modulus
    (Span.checked mul inside (by decide))⟩

end HairyCairoSpec.Trust.OsBatchVisit
