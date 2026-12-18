import HairyCairoSpec.Sierra.Libfuncs.Evaluate
import HairyCairoSpec.Sierra.Libfuncs.System

/-! # Failed inverse verification

The failed gate has a nonzero nullifier. A new multiplication record
constrains its product with the input to zero modulo the modulus. A
separate, strict comparison is essential to prove that this nullifier
is below the modulus. The v1 final-limb check alone is insufficient.
-/

namespace HairyCairoSpec.Sierra.Circuit

/-- Failure information including the actual pointers where the verifier
will write the six RangeCheck96 cells and one additional MulMod record. -/
structure Failure where
  /-- RangeCheck96 start. -/
  rc : Felt
  /-- MulMod start. -/
  mul : Felt
  /-- Offset table of the original multiplication batch. -/
  table : Felt
  /-- Requested count. -/
  count : Felt
  /-- Actual count. -/
  index : Felt
  /-- Original values buffer. -/
  base : Felt
  /-- Original modulus. -/
  m : Value

/-- Runtime argument including zero and one. -/
def Failure.args (f : Failure) : List Value :=
  [[f.rc], [f.mul], [f.table, f.count, f.index, f.base] ++ f.m, [0], [1]]

/-- Address of the first unexecuted gate in the multiplication descriptor. -/
def Failure.gate (f : Failure) : Felt := f.table + f.index * Felt.ofInt 3

/-- The new row reuses both inputs and selects the four zeros just written. -/
def Failure.extra (f : Failure) (a b : Felt) : Row := ⟨a,b,f.rc-f.base⟩

/-- Exact records of the failure verifier, including the segment written
after AllocSegment and the actual nullifier value. -/
def Failure.records (f : Failure) (H : Heap) (a b ptr : Felt) (xs : Value) : Prop :=
  H.Cells f.gate.val [a,b,0] ∧
  H.Cells f.rc.val [0,0,0,0,f.index,f.count-f.index] ∧
  H.Cells ptr.val (f.extra a b).cells ∧
  Region H f.mul (f.m ++ [f.base,ptr,1]) ∧
  H.Cells (f.base+a).val xs ∧ xs.length = 4 ∧ 0 < word xs

/-- The six range-check writes and seven-cell multiplication record
advance their respective pointers. The result is a fresh comparison token. -/
def Failure.outputs (f : Failure) (token : Value) : List Value :=
  [[f.rc + Felt.ofNat' 6], [f.mul + Felt.ofNat' 7], token]

/-- The verified records are independent of the host allocation policy.
The arithmetic interpretation below has separate builtin premises. -/
def failure : HeapSem := fun H =>
  { branches := 1
    pre := fun vs => vs[3]? = some [0] ∧ vs[4]? = some [1]
    rel := fun b vs ws => b = 0 ∧ ∃ (f : Failure) (a b ptr : Felt) (xs : Value),
      vs = f.args ∧ f.m.length = 4 ∧ f.records H a b ptr xs ∧ ws = f.outputs (xs ++ f.m) }

theorem Failure.args_inj {f g : Failure} (h : f.args = g.args) : f = g := by
  cases f
  cases g
  simp only [args, List.cons_append, List.nil_append, List.cons.injEq, and_true] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

/-- The missing count and the actual count both lie in the range-check
segment. With unequal counts this identifies an in-bounds gate. -/
theorem Failure.index_lt {H : Heap} {f : Failure} {a b ptr : Felt} {xs : Value}
    (h : f.records H a b ptr xs) (ne : f.index ≠ f.count)
    (lo : Contract96 H (f.rc + Felt.ofInt 4)) (hi : Contract96 H (f.rc + Felt.ofInt 5)) :
    f.index.val < f.count.val := by
  obtain ⟨-, ⟨-, -, -, -, hc, hd, -⟩, -⟩ := h
  have x := lo f.index ⟨f.rc,4,by decide,rfl,hc⟩
  have d := hi (f.count-f.index) ⟨f.rc,5,by decide,rfl,hd⟩
  have lt := f.count.isLt
  have neq : f.index.val ≠ f.count.val := fun e => ne (Fin.ext e)
  simp only [Felt.val_sub, PRIME_eq] at d lt
  omega

/-- A nonzero nullifier below the modulus rules out any inverse. -/
theorem no_inverse {x y m : Nat} (positive : 0 < x) (lt : x < m) (zero : (x*y) % m = 0) :
    ¬∃ z, (y*z) % m = 1 := by
  rintro ⟨z, inv⟩
  have h : ((x*y)*z) % m = 0 := by rw [Nat.mul_mod, zero, Nat.zero_mul, Nat.zero_mod]
  rw [Nat.mul_assoc, Nat.mul_mod x, inv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt lt] at h
  omega

/-- The verifier constrains a concrete product with a positive nullifier.
The strict token is consumed separately before concluding non-invertibility. -/
theorem Failure.invalid {H : Heap} {f : Failure} {token : Value} {r : Felt}
    (run : (failure H).rel 0 f.args (f.outputs token))
    (strict : Strict H r 4 token) (range : Contract96 H r)
    (modSmall : Small f.m) (modulus : 1 < word f.m)
    (batch : BatchContract (· * ·) H f.mul) :
    ∃ a b xs ys, H.Cells f.gate.val [a,b,0] ∧
      LimbValue H f.base a xs ∧ LimbValue H f.base b ys ∧
      0 < word xs ∧ word xs < word f.m ∧
      (word xs * word ys) % word f.m = 0 ∧ ¬∃ z, (word ys * z) % word f.m = 1 := by
  obtain ⟨-, g, a, b, ptr, xs, args, width, records, out⟩ := run
  cases Failure.args_inj args
  simp only [Failure.outputs, List.cons.injEq, and_true, true_and] at out
  subst token
  obtain ⟨gate, rc, extra, recMul, value, len, pos⟩ := records
  have row : Equation (· * ·) H f.base f.m (f.extra a b) :=
    batch f.base ptr f.m [f.extra a b] width modSmall modulus (by change 1 < 2^96; decide)
      recMul (by simpa [Row.cells, Failure.extra] using extra) _ (by simp)
  obtain ⟨vs,ys,z,v,y,⟨nz,hz,-⟩,mul⟩ := row
  have eq : vs = xs := Heap.Cells.unique v.2.1 value (v.1.trans len.symm)
  subst vs
  change H.Cells (f.base + (f.rc-f.base)).val z at hz
  rw [show f.base + (f.rc-f.base) = f.rc by grind] at hz
  have zeros : H.Cells f.rc.val [0,0,0,0] := ⟨rc.1,rc.2.1,rc.2.2.1,rc.2.2.2.1,trivial⟩
  have zero : z = [0,0,0,0] := Heap.Cells.unique hz zeros nz
  have lt := strict.lt range len width v.2.2 modSmall
  rw [zero, show word [0,0,0,0] = 0 by decide, Nat.zero_mod] at mul
  exact ⟨a,b,xs,ys,gate,v,y,pos,lt,mul,no_inverse pos lt mul⟩

/-- The failure tuple returned by an evaluator with the supplied
RangeCheck96 pointer and the exact advanced multiplication pointer. -/
def Query.asFailure (q : Query) (l : Layout) (actual rc : Felt) : Failure :=
  ⟨rc, q.mul + actual * Felt.ofInt 7, q.muls, q.nm, actual, q.base l, q.m⟩

theorem Query.failed_count {H : Heap} {l : Layout} {q : Query} {actual : Felt}
    (run : (evaluate l H).rel 1 q.args (q.failure l actual)) : actual ≠ q.nm := by
  obtain ⟨q', eq, _, ⟨bad, -⟩ | ⟨-, n, ne, -, he⟩⟩ := run
  · cases bad
  cases Query.args_inj eq
  have count := congrArg (fun xs : List Value => xs[3]? >>= fun token => token[2]?) he
  change some actual = some n at count
  cases count
  exact ne

theorem table_at {H : Heap} {ts : List Triple} {p i : Nat}
    (h : H.Cells p ((ts.map Triple.row).flatMap Row.cells)) (lt : i < ts.length) :
    H.Cells (p + 3*i) ts[i].row.cells := by
  induction ts generalizing i p with
  | nil => cases lt
  | cons t ts ih =>
    rw [List.map_cons, List.flatMap_cons] at h
    obtain ⟨first, rest⟩ := split_cells h
    cases i with
    | zero => exact first
    | succ i =>
      have sub := ih rest (Nat.lt_of_succ_lt_succ lt)
      rw [show t.row.cells.length = 3 from rfl, show p + 3 + 3*i = p + 3*(i+1) by omega] at sub
      exact sub

/-- Compose the descriptor, count mismatch, verifier, RC96 segment,
strict comparison and extra MulMod instance. This identifies the exact
failed gate of the declared circuit and shows its operand has no inverse.
The bound on the static data segment precludes any pointer wrap. -/
theorem failed_gate {H : Heap} {l : Layout} {q : Query} {actual r rc : Felt} {token : Value}
    (desc : (descriptor l H).rel 0 [] [q.header])
    (bounded : q.adds.val + l.words.length < PRIME) (length : l.words.length < 2^96)
    (run : (evaluate l H).rel 1 q.args (q.failure l actual))
    (verified : (failure H).rel 0 (q.asFailure l actual rc).args
      ((q.asFailure l actual rc).outputs token))
    (lo : Contract96 H (rc + Felt.ofInt 4)) (hi : Contract96 H (rc + Felt.ofInt 5))
    (strict : Strict H r 4 token) (range : Contract96 H r)
    (small : Small q.m) (modulus : 1 < word q.m)
    (batch : BatchContract (· * ·) H (q.mul + actual * Felt.ofInt 7)) :
    ∃ (lt : actual.val < l.muls.length) (ys : Value),
      l.muls[actual.val].row.out = 0 ∧ LimbValue H (q.base l) l.muls[actual.val].row.right ys ∧
      ¬∃ z, (word ys * z) % word q.m = 1 := by
  have noInv := Failure.invalid verified strict range small modulus batch
  obtain ⟨-, f, a, b, ptr, xs, args, -, records, -⟩ := verified
  cases Failure.args_inj args
  have lt : actual.val < q.nm.val :=
    Failure.index_lt records (Query.failed_count run) lo hi
  obtain ⟨-, -, p, hp, data⟩ := desc
  simp only [Query.header, Layout.header, List.cons.injEq, and_true] at hp
  obtain ⟨rfl, -, mPtr, mCount⟩ := hp
  have cap := l.wordCount
  have slots : l.muls.length < PRIME := by
    have limit : 2^96 < PRIME := by decide
    omega
  rw [mCount, Felt.val_ofNat', Nat.mod_eq_of_lt slots] at lt
  have mulAddr : q.muls.val = q.adds.val + 3*l.adds.length := by
    rw [mPtr, Felt.val_add, Felt.val_ofNat', Nat.mod_eq_of_lt (show 3*l.adds.length < PRIME by omega),
      Nat.mod_eq_of_lt (by omega)]
  have addr : (q.asFailure l actual rc).gate.val = q.muls.val + 3*actual.val := by
    change (q.muls + actual * Felt.ofInt 3).val = _
    rw [Felt.val_add, Felt.val_mul, show (Felt.ofInt 3).val = 3 by decide,
      Nat.mod_eq_of_lt (show actual.val*3 < PRIME by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [Layout.words, List.flatMap_append, List.map_append, ← rows_words] at data
  obtain ⟨-,ms⟩ := split_cells data
  rw [rows_size, ← mulAddr] at ms
  obtain ⟨a,b,_,ys,gate,-,limbs,-,-,-,bad⟩ := noInv
  rw [addr] at gate
  have cells := Heap.Cells.unique (table_at ms lt) gate rfl
  simp only [Row.cells, List.cons.injEq, and_true] at cells
  refine ⟨lt,ys,cells.2.2,?_,bad⟩
  rw [cells.2.1]
  exact limbs

end HairyCairoSpec.Sierra.Circuit
