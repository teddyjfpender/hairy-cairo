import HairyCairoSpec.Refine.Libfuncs.FromFelt

/-! # Range reduction for felt252

The successful and unsuccessful branches prove complementary intervals.
A LinearSplit hint need not have a unique decomposition. Bounding both
components is sufficient to constrain the branch and all outputs.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The split v = x * (limit / M) + y, with x ≤ M and y < limit % M,
puts v below limit. The proof also holds when M does not divide limit. -/
theorem split_bound {v x y : Felt} {limit M : Nat}
    (eq : v = x * Felt.ofInt (limit / M : Nat) + y)
    (hx : x.val ≤ M) (hy : y.val < limit % M) : v.val < limit := by
  have h₁ : (Felt.ofInt (limit / M : Nat)).val ≤ limit / M := by
    rw [Felt.ofInt_natCast, Felt.val_ofNat']
    apply Nat.mod_le
  have h₂ := Nat.mul_le_mul hx h₁
  have h₃ := Nat.add_lt_add_of_le_of_lt h₂ hy
  rw [Nat.div_add_mod] at h₃
  rw [eq, Felt.val_add, Felt.val_mul]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.mod_le _ _) _) h₃)

/-- A bound on the shifted value constrains the rejected side of an interval. -/
theorem complement {v : Felt} {shift len : Nat} (hs : shift ≤ len) (hl : len < PRIME)
    (h : (v - Felt.ofInt (len - shift : Nat)).val < PRIME - len) :
    len ≤ (v + Felt.ofInt shift).val := by
  have hv := v.isLt
  rw [Felt.val_sub, Felt.val_ofInt_of_nonneg (by omega) (by omega)] at h
  rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by omega)]
  simp only [PRIME_eq] at h hv hl ⊢
  omega

/-- First split scheme. The maximum permitted x is 2^128 - 1. -/
def splitOne (rc : CellRef) (k : Nat) (a : CellRef) (limit : Nat)
    (inc : Bool := false) (start : Nat := 0) : Checks :=
  let M := 2 ^ 128 - 1
  [times (tmp (start+2)) (tmp start) (.imm (limit / M : Nat)),
   plus a (tmp (start+2)) (.deref (tmp (start+1))),
   atPtr (tmp start) rc k true, atPtr (tmp (start+1)) rc (k+1) true,
   plus (tmp (start+3)) (tmp (start+1)) (.imm (2 ^ 128 - (limit % M : Nat) : Int)) inc,
   atPtr (tmp (start+3)) rc (k+2)]

/-- Second split scheme. A final nonzero test excludes 2^128 - 1 as x. -/
def splitTwo (rc : CellRef) (k : Nat) (a : CellRef) (limit start : Nat) : Checks :=
  let M := 2 ^ 128 - 2
  let x := tmp start
  let y := tmp (start+1)
  let part := tmp (start+2)
  let shifted := tmp (start+3)
  [times part x (.imm (limit / M : Nat)), plus a part (.deref y), atPtr y rc k true,
   plus shifted y (.imm (2 ^ 128 - (limit % M : Nat) : Int)),
   atPtr shifted rc (k+1) true, atPtr x rc (k+2),
   diff (tmp (start+4)) x (.imm (2 ^ 128 - 1)) false]

variable {mem : Memory} {s : Registers} {vs : List Value} {ins : List RefExpr}
    {sem : LibfuncSem} {rc a : CellRef} {k limit : Nat} {p v : Felt}

theorem splitOne_bound {inc : Bool} {start : Nat} (e : Entry mem s sem ins vs (some (rc, k)) 3)
    (hp : rc.read mem s = some p) (hv : a.read mem s = some v)
    (checks : (splitOne rc k a limit inc start).Holds mem s) : v.val < limit := by
  obtain ⟨x, hx⟩ := read_tmp s start e.total
  obtain ⟨y, hy⟩ := read_tmp s (start+1) e.total
  obtain ⟨mul, sum, rx, ry, add, rf, -⟩ := checks
  have eq := Option.some.inj (hv.symm.trans (read_plus sum (read_times mul hx rfl) hy))
  have h₁ := check_bound e hp rx hx
  have h₂ := check_bound e hp ry hy
  have h₃ := check_bound e hp rf (read_plus add hy rfl)
  have m := Nat.mod_lt limit (show 0 < 2 ^ 128 - 1 by decide)
  exact split_bound (M := 2 ^ 128 - 1) eq (by omega) (shifted_bound (by omega) h₂ h₃)

theorem splitTwo_bound {start : Nat} (e : Entry mem s sem ins vs (some (rc, k)) 3)
    (hp : rc.read mem s = some p) (hv : a.read mem s = some v)
    (checks : (splitTwo rc k a limit start).Holds mem s)
    (nz : (tmp (start+4)).read mem s ≠ some 0) : v.val < limit := by
  obtain ⟨x, hx⟩ := read_tmp s start e.total
  obtain ⟨y, hy⟩ := read_tmp s (start+1) e.total
  obtain ⟨mul, sum, ry, add, rf, rx, sub, -⟩ := checks
  have eq := Option.some.inj (hv.symm.trans (read_plus sum (read_times mul hx rfl) hy))
  have h₁ := check_bound e hp rx hx
  have h₂ := check_bound e hp ry hy
  have h₃ := check_bound e hp rf (read_plus add hy rfl)
  have ne : x.val ≠ 2 ^ 128 - 1 := by
    intro he
    apply nz
    rw [read_diff sub hx rfl]
    exact congrArg some (Fin.ext (by rw [Felt.val_sub, he]; decide))
  have m := Nat.mod_lt limit (show 0 < 2 ^ 128 - 2 by decide)
  exact split_bound (M := 2 ^ 128 - 2) eq (by omega) (shifted_bound (by omega) h₂ h₃)

/-- The two linear splits for bytes31 and Starknet addresses. -/
def wideInterval (rc : CellRef) (k : Nat) (a : CellRef) (len : Nat) : Choice :=
  { start := []
    flag := tmp 4
    inc := true
    ok := ⟨splitOne rc k a len, [advance rc k 3, [.deref a]]⟩
    fail := ⟨diff (tmp 5) a (.imm len) :: splitOne rc k (tmp 5) (PRIME - len),
      [advance rc k 3]⟩ }

/-- Unsigned narrowing to more than 128 bits. -/
def wideIntervalImpl (len : Nat) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    (wideInterval rc k a len).build T (some (rc, k)) 3
  | _ => none

theorem wideIntervalImpl_sound {len : Nat} {T : Int} {ins : List RefExpr} {c : Compiled}
    (hl : len < PRIME) (h : wideIntervalImpl len T ins = some c) :
    c.Implements (intoInterval 0 len 3 3) ins := by
  unfold wideIntervalImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, a, ha, h⟩ := h
  apply Choice.sound (sem := fun _ => intoInterval 0 len 3 3) h
  intro mem s vs e _ _ _
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, vs, hx, h₂, rfl⟩ := inputCell ha h₁
  cases h₂
  constructor
  · intro _ checks
    refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 3], [x]], ?_,
      p + Felt.ofInt k, x, rfl, Or.inl ⟨rfl, rfl, ?_⟩⟩
    · simp [wideInterval, evalRefs, eval_advance _ _ hp]
      simp [RefExpr.eval, CellExpr.eval, hx]
    · rw [show Felt.ofInt (0 : Nat) = 0 by decide, Fin.add_zero]
      exact splitOne_bound e hp hx checks
  · intro _ checks
    refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 3]], by simp [wideInterval, evalRefs, eval_advance _ _ hp],
      p + Felt.ofInt k, x, rfl, Or.inr ⟨rfl, rfl, ?_⟩⟩
    exact complement (Nat.zero_le _) hl
      (splitOne_bound e hp (read_diff checks.1 hx rfl) checks.2)

/-- Number of range-check cells used on successful narrow conversions. -/
def narrowUses (len : Nat) : Nat := if len = 2 ^ 128 then 1 else 2

/-- Signed conversions canonicalize by adding shift. Unsigned ones use
the input directly. At the full range-check width one check suffices. -/
def narrowChecks (rc : CellRef) (k : Nat) (a : CellRef) (shift len : Nat) : Checks :=
  let fix := DerefOrImm.imm (2 ^ 128 - (len - shift : Nat) : Int)
  if shift = 0 then
    [atPtr a rc k, plus (tmp 1) a fix, atPtr (tmp 1) rc (k+1)]
  else if len = 2 ^ 128 then
    [plus (tmp 1) a (.imm shift), atPtr (tmp 1) rc k]
  else
    [plus (tmp 1) a (.imm shift), atPtr (tmp 1) rc k, plus (tmp 2) a fix, atPtr (tmp 2) rc (k+1)]

theorem narrow_bound {shift len : Nat} (hs : shift ≤ len) (hl : len ≤ 2 ^ 128)
    (unsigned : shift = 0 → len < 2 ^ 128)
    (e : Entry mem s sem ins vs (some (rc, k)) (narrowUses len))
    (hp : rc.read mem s = some p) (hv : a.read mem s = some v)
    (checks : (narrowChecks rc k a shift len).Holds mem s) :
    (v + Felt.ofInt shift).val < len := by
  have one : 1 ≤ narrowUses len := by unfold narrowUses; split <;> omega
  have two : len ≠ 2 ^ 128 → narrowUses len = 2 := fun ne => by simp only [narrowUses, ne, ite_false]
  unfold narrowChecks at checks
  split at checks
  · rename_i hz
    subst shift
    have := two (Nat.ne_of_lt (unsigned rfl))
    obtain ⟨lo, add, hi, -⟩ := checks
    rw [show Felt.ofInt (0 : Nat) = 0 by decide, Fin.add_zero]
    exact shifted_bound hl (check_bound e hp lo hv) (check_bound e hp hi (read_plus add hv rfl))
  split at checks
  · rename_i full
    subst len
    exact check_bound e hp checks.2.1 (read_plus checks.1 hv rfl)
  · rename_i narrow
    have := two narrow
    obtain ⟨add₁, lo, add₂, hi, -⟩ := checks
    have h₁ := check_bound e hp lo (read_plus add₁ hv rfl)
    have h₂ := check_bound e hp hi (read_plus add₂ hv rfl)
    apply shifted_bound hl h₁
    rw [Felt.add_assoc', show Felt.ofInt shift + Felt.ofInt (2 ^ 128 - (len : Int)) =
      Felt.ofInt (2 ^ 128 - (len - shift : Nat) : Int) from ?_]
    · exact h₂
    · apply Fin.ext
      have := two_pow_251_lt_PRIME
      rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by omega),
          Felt.val_ofInt_of_nonneg (by omega) (by omega), Felt.val_ofInt_of_nonneg (by omega) (by omega),
          Nat.mod_eq_of_lt (by omega)]
      omega

/-- The guarded split proves the complement of the accepted narrow interval. -/
def narrowInterval (rc : CellRef) (k : Nat) (a : CellRef) (shift len : Nat) : Guarded :=
  { flag := tmp 0
    ok := ⟨narrowChecks rc k a shift len, [advance rc k (narrowUses len), [.deref a]]⟩
    pre := diff (tmp 1) a (.imm (len - shift : Nat)) :: splitTwo rc k (tmp 1) (PRIME - len) 2
    middle := .empty
    fail := ⟨[], [advance rc k 3]⟩
    guard := tmp 6 }

/-- Signed and unsigned field narrowing. Exclude unsigned 128-bit, which
uses a separate split into two limbs. An accepted input checks and hands on
`narrowUses len` cells, a rejected one three. -/
def narrowIntervalImpl (shift len : Nat) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    if shift ≤ len ∧ len ≤ 2 ^ 128 ∧ (shift = 0 → len < 2 ^ 128) then
      (narrowInterval rc k a shift len).build T (some (rc, k)) (.test (tmp 0) 3 (narrowUses len))
    else none
  | _ => none

theorem narrowIntervalImpl_sound {shift len : Nat} {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : narrowIntervalImpl shift len T ins = some c) :
    c.Implements (intoInterval shift len (narrowUses len) 3) ins := by
  unfold narrowIntervalImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, a, ha, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i limits
  obtain ⟨hs, hl, unsigned⟩ := limits
  apply Guarded.sound (sem := fun _ => intoInterval shift len (narrowUses len) 3) h
  intro mem s vs e
  obtain ⟨p, vs, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, vs, hx, h₂, rfl⟩ := inputCell ha h₁
  cases h₂
  constructor
  · intro flag checks
    rw [RcUses.eval_nonzero (cell := tmp 0) flag] at e
    refine ⟨[[p + Felt.ofInt k + Felt.ofNat' (narrowUses len)], [x]], ?_,
      p + Felt.ofInt k, x, rfl, Or.inl ⟨rfl, rfl, narrow_bound hs hl unsigned e hp hx checks⟩⟩
    simp [narrowInterval, evalRefs, eval_advance _ _ hp]
    simp [RefExpr.eval, CellExpr.eval, hx]
  · intro flag checks _ _ nz
    rw [RcUses.eval_zero (cell := tmp 0) flag] at e
    refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 3]], ?_,
      p + Felt.ofInt k, x, rfl, Or.inr ⟨rfl, rfl, ?_⟩⟩
    · simp [narrowInterval, evalRefs, eval_advance _ _ hp]
    · have := two_pow_251_lt_PRIME
      exact complement hs (by omega)
        (splitTwo_bound e hp (read_diff checks.1 hx rfl) checks.2 nz)

/-! ## Standalone signed and unsigned narrowing from a field element -/

open LocalWitness

/-- Cells for the input, the flag and one of the two arms. -/
private abbrev NarrowRun (shift len : Nat) (x : Felt) : Prop :=
  let a := narrowInterval ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩ shift len
  ∃ cells checks, (∀ v ∈ checks, v.val < 2 ^ 128) ∧
    evalRefs (image (a.code 1000) cells checks) start unary = some [[pointer], [x]] ∧
    a.Path (image (a.code 1000) cells checks) start

private theorem narrowConstruct {shift len : Nat} {x : Felt}
    (limits : shift ≤ len ∧ len ≤ 2^128 ∧ (shift = 0 → len < 2^128)) (run : NarrowRun shift len x) :
    ∃ c, narrowIntervalImpl shift len 1000 unary = some c ∧ Constructed c unary [[pointer], [x]] := by
  simp only [narrowIntervalImpl, unary, binary, List.take, RefExpr.asBuffer, RefExpr.asDeref,
    Option.bind_eq_bind, Option.bind_some]
  rw [ite_eq_left limits]
  obtain ⟨cells, checks, range, inputs, path⟩ := run
  refine Guarded.construct cells checks (Guarded.valid_code 7 rfl ?_ rfl rfl ?_) rfl ?_ range inputs path
  · simp only [Guarded.first, narrowInterval, splitTwo, Checks.emit, diff, times, plus, atPtr]
    rfl
  all_goals
    simp only [Guarded.code, Guarded.good, narrowInterval, narrowChecks]
    split <;> try split
  all_goals rfl

/-- Both encodings share the rejecting arm. The first immediate is the upper endpoint of the
interval, while the split parameters use its full length. -/
private theorem narrowRejected (x : Felt) {len bias : Nat}
    (hlen : len ≤ 2^64 ∨ len = 2^128)
    (reject : len - bias ≤ x.val ∧ x.val - (len - bias) < PRIME - len) : NarrowRun bias len x := by
  have hp := two_pow_251_lt_PRIME
  have hx := x.isLt
  let M := 2^128 - 2
  let v := Felt.ofNat' (x.val - (len - bias))
  let Q := (PRIME - len) / M
  let q := Felt.ofInt Q
  let shift := Felt.ofInt (2^128 - ((PRIME - len) % M : Nat) : Int)
  let stop := Felt.ofInt (2^128 - 1)
  -- The full-width quotient is top128 - 1. In both cases the permitted
  -- remainder covers a complete quotient block and the final short tail.
  have room : 0 < Q ∧ Q ≤ (PRIME - len) % M ∧ (PRIME - len) % M < 2^128 := by
    rcases hlen with small | rfl
    · have hdiv : (PRIME - len) / M = top128 := by
        apply Nat.div_eq_of_lt_le <;> simp only [M, PRIME_eq, top128] <;> omega
      unfold Q
      rw [Nat.mod_eq_sub_mul_div, hdiv]
      simp only [M, PRIME_eq, top128]
      omega
    · decide
  have hv : v.val = x.val - (len - bias) :=
    Nat.mod_eq_of_lt (by omega : x.val - (len - bias) < PRIME)
  have subtract : v + Felt.ofInt (len - bias : Nat) = x := by
    have hw : (Felt.ofInt (len - bias : Nat)).val = len - bias := by
      rw [Felt.ofInt_natCast, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
    apply Fin.ext
    rw [Felt.val_add_of_lt (by omega)]
    omega
  obtain ⟨a, b, ha, hb, decomposition⟩ : ∃ a b : Nat,
      a ≤ M ∧ b < (PRIME - len) % M ∧ a * Q + b = v.val := by
    by_cases last : M * Q ≤ v.val
    · refine ⟨M, v.val - M * Q, Nat.le_refl _, ?_, by omega⟩
      have limit := Nat.div_add_mod (PRIME - len) M
      omega
    · refine ⟨v.val / Q, v.val % Q,
        Nat.le_of_lt ((Nat.div_lt_iff_lt_mul room.1).mpr (Nat.lt_of_not_ge last)),
        Nat.lt_of_lt_of_le (Nat.mod_lt _ room.1) room.2.1, ?_⟩
      rw [Nat.mul_comm, Nat.div_add_mod]
  let z := Felt.ofNat' a
  let y := Felt.ofNat' b
  have hz : z.val = a := Nat.mod_eq_of_lt (by unfold M at ha; omega : a < PRIME)
  have hy : y.val = b := Nat.mod_eq_of_lt (by omega : b < PRIME)
  have hq : q.val = Q := by
    unfold q
    rw [Felt.ofInt_natCast, Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hzy : z.val < 2^128 - 1 ∧ y.val < 2^128 := by
    unfold M at ha
    omega
  have part : z * q + y = v := by
    apply Fin.ext
    rw [Felt.val_add, Felt.val_mul, hz, hq, hy,
      Nat.mod_eq_of_lt (by omega : a * Q < PRIME), decomposition, Nat.mod_eq_of_lt v.isLt]
  have shifted : (y + shift).val < 2^128 := by
    have hs : shift.val = 2^128 - (PRIME - len) % M := by
      unfold shift
      rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]
      omega
    rw [Felt.val_add_of_lt (by omega)]
    omega
  have guardEq : z - stop + stop = z := by grind
  have nz : z - stop ≠ 0 := by
    intro e
    rw [e, Fin.zero_add] at guardEq
    have hs : stop.val = 2^128 - 1 := by unfold stop; decide
    rw [guardEq] at hs
    omega
  generalize fix : y + shift = f at shifted
  refine ⟨[x, 0, 0, v, z, y, z * q, f, z - stop], [y, f, z], ?_, rfl, .inr ⟨rfl,
    ⟨⟨_, rfl, congrArg some subtract⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, congrArg some part⟩, checked rfl rfl,
      ⟨_, rfl, congrArg some fix⟩, checked rfl rfl, checked rfl rfl, ⟨_, rfl, congrArg some guardEq⟩,
      trivial⟩, trivial, trivial, z - stop, rfl, nz⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl) <;> omega

/-- An actual execution for every felt at all four smaller unsigned widths.
Both exits use the same code. The success path requires two range cells. -/
theorem narrowFromFelt_constructed (x : Felt) {len : Nat} (hlen : len ≤ 2^64) :
    ∃ c, narrowIntervalImpl 0 len 1000 unary = some c ∧ Constructed c unary [[pointer], [x]] := by
  refine narrowConstruct (by omega) ?_
  have hp := two_pow_251_lt_PRIME
  by_cases small : x.val < len
  case neg => exact narrowRejected x (.inl hlen) (by have := x.isLt; omega)
  have fits : (x + Felt.ofInt (2^128 - (len : Int))).val < 2^128 := by
    have hk : (Felt.ofInt (2^128 - (len : Int))).val = 2^128 - len := by
      rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]
      omega
    rw [Felt.val_add_of_lt (by omega)]
    omega
  generalize eq : x + Felt.ofInt (2^128 - (len : Int)) = y at fits
  exact ⟨[x, 0, 1, y], [x, y], List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr fits⟩, rfl,
    .inl ⟨1, rfl, by decide, checked rfl rfl, ⟨_, rfl, congrArg some eq⟩, checked rfl rfl, trivial⟩⟩

/-- Executions at every field operand for i8, i16, i32, i64 and i128
narrowing. Use shift = 2^(bits-1) and len = 2^bits. At the full width one check is enough.
Smaller widths also check x + (2^128 - upper) against the next range-check cell. -/
theorem signedFromFelt_constructed (x : Felt) {shift len : Nat}
    (bounds : 0 < shift ∧ shift ≤ len ∧ (len ≤ 2^64 ∨ len = 2^128)) :
    ∃ c, narrowIntervalImpl shift len 1000 unary = some c ∧ Constructed c unary [[pointer], [x]] := by
  refine narrowConstruct (by omega) ?_
  have hp := two_pow_251_lt_PRIME
  have hx := x.isLt
  by_cases small : (x + Felt.ofInt shift).val < len
  case neg =>
    refine narrowRejected x bounds.2.2 ?_
    rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by omega)] at small
    simp only [PRIME_eq] at small hx ⊢
    omega
  have fits : (x + Felt.ofInt (2^128 - (len - shift : Nat) : Int)).val < 2^128 := by
    rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by omega)] at small ⊢
    simp only [PRIME_eq] at small hx ⊢
    omega
  generalize lower : x + Felt.ofInt shift = a at small
  generalize upper : x + Felt.ofInt (2^128 - (len - shift : Nat) : Int) = b at fits
  refine ⟨[x, 0, 1, a, b], [a, b], List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr fits⟩,
    rfl, .inl ⟨1, rfl, by decide, ?_⟩⟩
  simp only [narrowInterval, narrowChecks]
  rw [ite_eq_right (Nat.ne_of_gt bounds.1)]
  split
  · exact ⟨⟨_, rfl, congrArg some lower⟩, checked rfl rfl, trivial⟩
  · exact ⟨⟨_, rfl, congrArg some lower⟩, checked rfl rfl, ⟨_, rfl, congrArg some upper⟩,
      checked rfl rfl, trivial⟩

/-! ## The encoded words of both forms

Only the immediate operands depend on the interval. The word lists are written out from one
concrete width, so the emitted code cannot place an operand in another word. -/

private def narrowCompiled (len : Nat) (shift : Nat := 0) : Compiled :=
  let g := narrowInterval ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩ shift len
  ⟨g.code 1000, [g.success, g.failure 1000], .test (tmp 0) 3 (narrowUses len),
    some (⟨.fp, 0⟩, 0)⟩

-- The immediate words are the interval width, the two split parameters
-- and the bias for the successful range check. All other words are fixed.
private def narrowWords (len : Nat) : List Int :=
  let M := 2^128 - 2
  let base := wordsOf (narrowCompiled 256).code
  let code := (base.set 3 len).set 5 ((PRIME - len) / M : Nat)
  (code.set 9 (2^128 - ((PRIME - len) % M : Nat) : Int)).set 20 (2^128 - (len : Int))

private theorem narrowWords_eq (len : Nat) : wordsOf (narrowCompiled len).code = narrowWords len := by
  let g := narrowInterval ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩ 0 len
  change wordsOf (g.code 1000) = _
  have j : g.j = 14 := by rfl
  have ap : g.ap = 7 := by rfl
  unfold Guarded.code Guarded.test Guarded.go
  rw [j, ap]
  simp only [g, Guarded.first, Guarded.last, Guarded.good, narrowInterval, narrowChecks, ite_true,
    splitTwo, Middle.code, Checks.emit, diff, times, plus, atPtr, Check.emit,
    adjust, DerefOrImm.shift, List.nil_append, List.cons_append, narrowWords]
  simp only [wordsOf, List.flatMap_cons, List.flatMap_nil, Instr.words,
    Instr.repr, ResOperand.desc, DerefOrImm.toRes, List.nil_append, List.cons_append, unsafePanicInstr]
  rfl

-- The signed success block adds the lower bias before the first check.
-- At the full 128-bit width this completes the fragment. Smaller widths
-- also check x + (2^128 - upper) against the next range-check cell.
private def signedWords (len bias : Nat) : List Int :=
  let tail := (wordsOf (narrowCompiled 256 128).code).drop 18
  let first := (tail.take 3).set 1 bias
  let second := (tail.drop 3).set 1 (2^128 - (len - bias : Nat) : Int)
  ((narrowWords len).set 3 (len - bias : Nat)).take 18 ++
    (first ++ if len = 2^128 then [] else second)

private theorem signedWords_eq {len bias : Nat} (hb : bias ≠ 0) :
    wordsOf (narrowCompiled len bias).code = signedWords len bias := by
  let g := narrowInterval ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩ bias len
  change wordsOf (g.code 1000) = _
  have j : g.j = 14 := by rfl
  have ap : g.ap = 7 := by rfl
  unfold Guarded.code Guarded.test Guarded.go
  rw [j, ap]
  simp only [g, Guarded.first, Guarded.last, Guarded.good, narrowInterval, narrowChecks, ite_eq_right hb,
    splitTwo, Middle.code, Checks.emit, diff, times, plus, atPtr, Check.emit,
    adjust, DerefOrImm.shift, List.nil_append, List.cons_append, signedWords]
  split <;> simp only [wordsOf, List.flatMap_cons, List.flatMap_nil, Instr.words,
    Instr.repr, ResOperand.desc, DerefOrImm.toRes, List.nil_append, List.cons_append, unsafePanicInstr,
    Checks.emit, Check.emit, adjust, DerefOrImm.shift] <;> rfl

end HairyCairoSpec.Refine
