import HairyCairoSpec.Opt.Sort
import HairyCairoSpec.Refine.Field

/-! # Sorting with a prefix scan and two nonempty recursive children

The abstract machine below counts executed instructions, range-check cells,
fresh segments and writes to those segments. Its block boundaries are those
of Opt.Fold.Merge. The public empty-input path delegates to the original
body, so its cost is not bounded here. Allocated cells do not measure holes.
The link from concrete pointers and branch offsets to these rules remains
a separate obligation. No wallet prices enter these theorems. -/

namespace HairyCairoSpec.Opt.MergeCost

/-- A range check at right minus left permits equality. -/
theorem compare_left {x y diff : Felt} (hx : x.val < 2^128)
    (eq : y = diff + x) (rc : diff.val < 2^128) : x.val ≤ y.val := by
  have prime := two_pow_251_lt_PRIME
  rw [eq, Felt.val_add_of_lt (by omega)]
  omega

/-- The alternative check excludes equality, including at the wrap boundary. -/
theorem compare_right {x y diff : Felt} (hx : x.val < 2^128) (hy : y.val < 2^128)
    (eq : y = diff + x) (rc : (diff + Felt.ofInt (2^128)).val < 2^128) :
    y.val < x.val := by
  have prime := two_pow_251_lt_PRIME
  have imm : (Felt.ofInt (2^128)).val = 2^128 := by decide
  have swap : x + Felt.ofInt (2^128) = Felt.ofInt (2^128) + x := by
    apply Fin.ext
    rw [Felt.val_add, Felt.val_add, Nat.add_comm]
  have shifted : y + Felt.ofInt (2^128) = (diff + Felt.ofInt (2^128)) + x := by
    rw [eq, Felt.add_assoc', swap, Felt.add_assoc']
  have h := congrArg Fin.val shifted
  rw [Felt.val_add_of_lt (by omega), Felt.val_add_of_lt (by omega)] at h
  omega

/-- The quotient range check, remainder fixed point and reconstruction
constrain the hinted split. In particular the two slices stay nonempty. -/
theorem split_exact {n q r : Felt} (large : 2 ≤ n.val) (rc : q.val < 2^128)
    (bit : r = r*r) (eq : n = q * Felt.ofInt 2 + r) :
    q.val = n.val / 2 ∧ r.val = n.val % 2 ∧ 0 < q.val ∧
    q.val ≤ n.val - q.val ∧ n.val - q.val ≤ q.val + 1 := by
  have prime := two_pow_251_lt_PRIME
  have hr : r.val < 2 := by
    rcases Refine.CairoPrime.idempotent bit with h|h <;> rw [h] <;> decide
  have twice : (q * Felt.ofInt 2).val = q.val*2 := by
    rw [Felt.val_mul, show (Felt.ofInt 2).val = 2 by decide, Nat.mod_eq_of_lt (by omega)]
  have h := congrArg Fin.val eq
  rw [Felt.val_add, twice, Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- The compare loop writes one element per comparison. When one input
is exhausted the copy loop drains the nonempty remainder without checking it.
Indices after the output are steps and range-check cells. -/
inductive Drain : List Nat → List Nat → List Nat → Nat → Nat → Prop
  /-- Exit the first test, enter copy, then return. -/
  | leftEmpty (y ys) : Drain [] (y::ys) (y::ys) (14 + 9*(ys.length+1)) 0
  /-- Exit the second test. -/
  | rightEmpty (x xs) : Drain (x::xs) [] (x::xs) (16 + 9*(xs.length+1)) 0
  /-- A tie copies the left head. -/
  | left {x y xs ys out s c} (le : x ≤ y) (rest : Drain xs (y::ys) out s c) :
      Drain (x::xs) (y::ys) (x::out) (15+s) (1+c)
  /-- Strictly smaller right head, with the extra offset instruction. -/
  | right {x y xs ys out s c} (lt : y < x) (rest : Drain (x::xs) ys out s c) :
      Drain (x::xs) (y::ys) (y::out) (16+s) (1+c)

/-- The copy and compare paths implement the same stable merge. -/
theorem Drain.answer {l r out s c} (run : Drain l r out s c) :
    out = l.merge r (fun x y => decide (x ≤ y)) := by
  induction run with
  | leftEmpty => rw [List.nil_merge]
  | rightEmpty => rw [List.merge_right]
  | left le _ ih => rw [List.merge, ite_eq_left (by simpa using le), ih]
  | right lt _ ih => rw [List.merge, ite_eq_right (by simpa using lt), ih]

/-- The last copied element never needs a comparison. -/
theorem Drain.bound {l r out s c} (run : Drain l r out s c) :
    s ≤ 16 * (l.length + r.length) + 16 ∧ c + 1 ≤ l.length + r.length := by
  induction run <;> simp only [List.length_cons, List.length_nil] at * <;> omega

/-- A run exists for any two runs with nonempty concatenation. -/
theorem Drain.total (l r : List Nat) (pos : 0 < l.length + r.length) :
    ∃ out s c, Drain l r out s c := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => simp at pos
    | cons y ys => exact ⟨_,_,_,.leftEmpty y ys⟩
  | cons x xs ih =>
    induction r with
    | nil => exact ⟨_,_,_,.rightEmpty x xs⟩
    | cons y ys jr =>
      by_cases h : x ≤ y
      · obtain ⟨_,_,_,run⟩ := ih (y::ys) (by simp only [List.length_cons]; omega)
        exact ⟨_,_,_,.left h run⟩
      · obtain ⟨_,_,_,run⟩ := jr (by simp only [List.length_cons]; omega)
        exact ⟨_,_,_,.right (Nat.lt_of_not_ge h) run⟩

/-- Recursive entry. The last four indices are instructions, range checks,
allocated segments and writes to fresh segment cells, respectively. -/
inductive Tree : List Nat → List Nat → Nat → Nat → Nat → Nat → Prop
  /-- A singleton is returned by reference to the parent. -/
  | leaf (x) : Tree [x] [x] 8 0 0 0
  /-- Three prologue instructions plus twenty-one in the split block,
including both calls. The child runs count their own returns. -/
  | split {a b : List Nat} {l r out s₁ c₁ a₁ w₁ s₂ c₂ a₂ w₂ s c}
      (pos : 0 < b.length) (lo : b.length ≤ a.length) (hi : a.length ≤ b.length+1)
      (left : Tree a l s₁ c₁ a₁ w₁) (right : Tree b r s₂ c₂ a₂ w₂)
      (drain : Drain l r out s c) :
      Tree (a++b) out (24+s₁+s₂+s) (1+c₁+c₂+c) (1+a₁+a₂)
        (w₁+w₂+a.length+b.length)

/-- Balanced splitting as constrained by the hint gives the canonical result. -/
theorem Tree.answer {xs out s c a w} (run : Tree xs out s c a w) :
    out = xs.mergeSort (fun x y => decide (x ≤ y)) := by
  induction run with
  | leaf => rw [List.mergeSort_singleton]
  | split _ lo hi _ _ drain ih jh =>
    rw [List.mergeSort_append _ _ lo hi, ← ih, ← jh, drain.answer]

/-- Each parent writes exactly the sum of the lengths returned by its children. -/
theorem Tree.size {xs out s c a w} (run : Tree xs out s c a w) :
    out.length = xs.length := by rw [run.answer, List.length_mergeSort]

/-- The constant forty pays for the next split and merge exit. -/
theorem Tree.bound {xs out s c a w} (run : Tree xs out s c a w) (d : Nat)
    (cover : xs.length ≤ 2^d) :
    s + 40 ≤ 48*xs.length + 16*(d*xs.length) ∧ c ≤ d*xs.length ∧
    a + 1 = xs.length ∧ w ≤ d*xs.length := by
  induction run generalizing d with
  | leaf => simp
  | split pos lo hi left right drain ih jh =>
    simp only [List.length_append] at cover ⊢
    cases d with
    | zero => simp only [Nat.pow_zero] at cover; omega
    | succ d =>
      rw [Nat.pow_succ] at cover
      have lm := ih d (by omega)
      have rm := jh d (by omega)
      have dm := drain.bound
      rw [left.size, right.size] at dm
      simp only [Nat.succ_mul, Nat.mul_add]
      omega

/-- Repeatedly halving a nonempty input always reaches singletons. -/
theorem Tree.total (d : Nat) (xs : List Nat) (pos : 0 < xs.length)
    (cover : xs.length ≤ 2^d) : ∃ out s c a w, Tree xs out s c a w := by
  induction d generalizing xs with
  | zero =>
    simp only [Nat.pow_zero] at cover
    match xs with
    | [] => simp at pos
    | [x] => exact ⟨_,_,_,_,_,.leaf x⟩
    | _::_::_ => simp at cover
  | succ d ih =>
    match xs with
    | [] => simp at pos
    | [x] => exact ⟨_,_,_,_,_,.leaf x⟩
    | x::y::ys =>
      let cut := ((x::y::ys).length + 1) / 2
      let l := (x::y::ys).take cut
      let r := (x::y::ys).drop cut
      have ll : l.length = cut := by
        simp only [l, List.length_take, cut]
        omega
      have rr : r.length = (x::y::ys).length - cut := List.length_drop
      rw [Nat.pow_succ] at cover
      have large : 2 ≤ (x::y::ys).length := by simp
      have half : cut = ((x::y::ys).length + 1) / 2 := rfl
      obtain ⟨u,_,_,_,_,left⟩ := ih l (by omega) (by omega)
      obtain ⟨v,_,_,_,_,right⟩ := ih r (by omega) (by omega)
      obtain ⟨_,_,_,drain⟩ := Drain.total u v (by rw [left.size, right.size]; omega)
      have eq : l ++ r = x::y::ys := List.take_append_drop _ _
      rw [← eq]
      exact ⟨_,_,_,_,_,.split (by omega) (by omega) (by omega) left right drain⟩

/-- The prefix scan stops on the first strict inversion. Indices are
the retry flag and number of successful comparisons before exiting. -/
inductive Scan : Nat → List Nat → Bool → Nat → Prop
  /-- Reached the end. -/
  | done (x) : Scan x [] false 0
  /-- Stop before copying the first out-of-order element. -/
  | stop {x y ys} (lt : y < x) : Scan x (y::ys) true 0
  /-- Copy the next element, which may be equal. -/
  | next {x y ys f k} (le : x ≤ y) (rest : Scan y ys f k) : Scan x (y::ys) f (k+1)

/-- A scan counts only comparisons actually executed. -/
theorem Scan.total (x : Nat) (xs : List Nat) : ∃ f k, Scan x xs f k := by
  induction xs generalizing x with
  | nil => exact ⟨_,_,.done x⟩
  | cons y ys ih =>
    by_cases h : x ≤ y
    · obtain ⟨_,_,run⟩ := ih y
      exact ⟨_,_,.next h run⟩
    · exact ⟨_,_,.stop (Nat.lt_of_not_ge h)⟩

private theorem Scan.result {x xs f k} (scan : Scan x xs f k) :
    (f = false → k = xs.length ∧ (x::xs).Pairwise (· ≤ ·)) ∧
    (f = true → k < xs.length) := by
  induction scan with
  | done => simp
  | stop => simp
  | @next x y ys f k le _ ih =>
    constructor
    · intro clean
      obtain ⟨count, sorted⟩ := ih.1 clean
      refine ⟨by rw [count, List.length_cons], List.pairwise_cons.mpr ⟨?_,sorted⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | member
      · exact le
      · exact Nat.le_trans le ((List.pairwise_cons.mp sorted).1 z member)
    · intro inv
      exact Nat.succ_lt_succ (ih.2 inv)

/-- The public nonempty path. The initial scan copies to a new segment.
A failed scan leaves that prefix allocated and restarts on the full input. -/
inductive Entry : List Nat → List Nat → Nat → Nat → Nat → Nat → Prop
  /-- Eight setup, twelve per successful comparison and seven exit instructions. -/
  | sorted {x xs k} (scan : Scan x xs false k) :
      Entry (x::xs) (x::xs) (8+12*k+7) k 1 (k+1)
  /-- Five instructions to reach the inversion block and eight more around the call. -/
  | rerun {x xs k out s c a w} (scan : Scan x xs true k)
      (tree : Tree (x::xs) out s c a w) :
      Entry (x::xs) out (8+12*k+13+s) (k+1+c) (1+a) (k+1+w)

/-- The clean fast path and the full restart both preserve the output of
every terminating repeated-sweep run, including all duplicates. -/
theorem Entry.agree {xs out s c a w zs} (run : Entry xs out s c a w)
    (source : Sort.Runs xs zs) : out = zs := by
  rw [← Sort.equivalent source]
  cases run with
  | sorted scan =>
    symm
    apply List.mergeSort_of_pairwise
    simpa only [decide_eq_true_eq] using (scan.result.1 rfl).2
  | rerun _ tree => exact tree.answer

/-- A bound for each nonempty execution, including the failed prefix and
the unused writes on that path. Choose the least d with length ≤ 2^d. -/
theorem Entry.bound {xs out s c a w} (run : Entry xs out s c a w) (d : Nat)
    (cover : xs.length ≤ 2^d) :
    s ≤ 60*xs.length + 16*(d*xs.length) ∧ c ≤ (d+1)*xs.length ∧
    a ≤ xs.length ∧ w ≤ (d+1)*xs.length := by
  cases run with
  | sorted scan =>
    have count := (scan.result.1 rfl).1
    simp only [Nat.succ_mul, List.length_cons]
    omega
  | rerun scan tree =>
    have count := scan.result.2 rfl
    have cost := tree.bound d cover
    simp only [Nat.succ_mul, List.length_cons] at cost ⊢
    omega

/-- Non-vacuity and refinement with a resource bound in the same witness.
The proof does not assume a successful scan, or supply a sorted output. -/
theorem refine (xs : List Nat) (pos : 0 < xs.length) (d : Nat) (cover : xs.length ≤ 2^d) :
    ∃ out s c a w, Entry xs out s c a w ∧ Sort.Runs xs out ∧
      s ≤ 60*xs.length + 16*(d*xs.length) ∧ c ≤ (d+1)*xs.length ∧
      a ≤ xs.length ∧ w ≤ (d+1)*xs.length := by
  have total : ∃ out s c a w, Entry xs out s c a w := by
    cases xs with
    | nil => simp at pos
    | cons x xs =>
      obtain ⟨f,k,scan⟩ := Scan.total x xs
      cases f with
      | false => exact ⟨_,_,_,_,_,.sorted scan⟩
      | true =>
        obtain ⟨_,_,_,_,_,tree⟩ := Tree.total d (x::xs) pos cover
        exact ⟨_,_,_,_,_,.rerun scan tree⟩
  obtain ⟨_,_,_,_,_,run⟩ := total
  obtain ⟨zs,source⟩ := Sort.terminates xs
  exact ⟨_,_,_,_,_,run,by rw [run.agree source]; exact source,run.bound d cover⟩

end HairyCairoSpec.Opt.MergeCost
