import HairyCairoSpec.Refine.Libfuncs.FromFelt
import HairyCairoSpec.Refine.LocalWitness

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

private def narrowCompiled (len : Nat) (shift : Nat := 0) : Compiled :=
  let g := narrowInterval ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩ shift len
  ⟨g.code 1000, [g.success, g.failure 1000], .test (tmp 0) 3 (narrowUses len),
    some (⟨.fp, 0⟩, 0)⟩

private theorem narrowSize (len shift : Nat) :
    (narrowCompiled len shift).size = if shift = 0 then 22 else if len = 2^128 then 21 else 24 := by
  unfold narrowCompiled Compiled.size
  rw [Guarded.size]
  simp only [Guarded.good, narrowInterval, narrowChecks]
  split
  · rfl
  split <;> rfl

private theorem narrowBuild {len shift : Nat}
    (limits : shift ≤ len ∧ len ≤ 2^128 ∧ (shift = 0 → len < 2^128)) :
    narrowIntervalImpl shift len 1000 unary = some (narrowCompiled len shift) := by
  change (if shift ≤ len ∧ len ≤ 2^128 ∧ (shift = 0 → len < 2^128) then
    (narrowInterval ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩ shift len).build 1000 (some (⟨.fp, 0⟩, 0))
      (.test (tmp 0) 3 (narrowUses len))
    else none) = _
  rw [ite_eq_left limits]
  let g := narrowInterval ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩ shift len
  have valid : (g.code 1000).all Instr.valid = true := by
    simp only [Guarded.code, List.all_cons, List.all_append, Bool.and_eq_true]
    refine ⟨by rfl, ?_, by rfl, by rfl, by rfl, by rfl, ?_⟩
    · simp only [g, Guarded.first, narrowInterval, splitTwo, Checks.emit, diff, times, plus, atPtr,
        Check.emit, List.all_cons, List.all_nil, Instr.valid, Instr.rawOffsets,
        adjust, DerefOrImm.shift, ResOperand.desc]
      decide
    · simp only [g, Guarded.good, narrowInterval, narrowChecks]
      split
      · rfl
      split <;> rfl
  have short : decide (codeSize (g.code 1000) < 2^32) = true := by
    change decide ((narrowCompiled len shift).size < 2^32) = true
    rw [narrowSize]; split <;> first | rfl | split <;> rfl
  have join : g.middle.joins g.d = true := by rfl
  unfold Guarded.build
  simp only [g] at valid short join
  rw [valid, short, join]
  rfl

private theorem narrowLayout (len shift : Nat) :
    let c := narrowCompiled len shift
    (18 ≤ c.size ∧ c.size ≤ 24) ∧ (wordsOf c.code).length ≤ 24 ∧
    ∀ b ∈ c.branches, ¬ InRange start.pc c.size (b.exit.pc start.pc c.size) := by
  intro c
  have bounds : 18 ≤ c.size ∧ c.size ≤ 24 := by
    rw [show c.size = _ from narrowSize len shift]
    split <;> first | decide | split <;> decide
  refine ⟨bounds, ?_, ?_⟩
  · have count (code : List Instr) : (wordsOf code).length = codeSize code := by
      induction code with
      | nil => rfl
      | cons i is ih => simp [wordsOf, codeSize_cons, Instr.words_length, ← ih]
    rw [count]
    exact bounds.2
  intro b hb
  cases hb with
  | head => exact fun h => Nat.lt_irrefl _ h.2
  | tail _ ht =>
    cases ht with
    | head =>
      let a := narrowInterval ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩ shift len
      change ¬ InRange 0 c.size ((Exit.jump a.j (1000 - a.j)).pc 0 c.size)
      have j : a.j = 14 := by rfl
      rw [j]
      change ¬ InRange 0 c.size 1000
      unfold InRange
      omega
    | tail _ he => cases he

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

-- Headers do not depend on the immediate operands. The fetch and operand
-- premises below compare every read to the memory built with the actual len.
private def narrowWord (pc : Fin 22) : Felt :=
  Felt.ofInt ((wordsOf (narrowCompiled 256).code)[pc.val]'pc.isLt)

private def narrowInstr (i : Fin 14) : Instruction :=
  ((narrowCompiled 256).code[i.val]'i.isLt).repr.1

-- Both encodings share the failure block. Its first immediate is the upper
-- endpoint of the interval, while the split parameters use its full length.
private theorem narrowRejected (x : Felt) {len bias : Nat}
    (hlen : len ≤ 2^64 ∨ len = 2^128)
    (reject : len - bias ≤ x.val ∧ x.val - (len - bias) < PRIME - len)
    (front : (wordsOf (narrowCompiled len bias).code).take 18 =
      ((narrowWords len).set 3 (len - bias : Nat)).take 18) :
    Constructed (narrowCompiled len bias) unary [[pointer], [x]] := by
  let c := narrowCompiled len bias
  obtain ⟨size, limit, outside⟩ := narrowLayout len bias
  have short := Nat.le_trans limit (by decide : 24 ≤ 64)
  have hole := List.getElem?_eq_none (Nat.le_trans limit (by decide : 24 ≤ 63))
  have pc0 : start.pc + c.size = c.size := Nat.zero_add _
  have inside : ∀ pc, pc < 18 → InRange start.pc c.size pc :=
    fun _ h => ⟨Nat.zero_le _, by rw [pc0]; exact Nat.lt_of_lt_of_le h size.1⟩
  have escaped : ¬ InRange start.pc c.size 1000 := by
    intro h
    have lt := h.2
    rw [pc0] at lt
    exact Nat.not_lt_of_le (Nat.le_trans size.2 (by decide)) lt
  have hp := two_pow_251_lt_PRIME
  let M := 2^128 - 2
  let v := Felt.ofNat' (x.val - (len - bias))
  let width := Felt.ofInt (len - bias : Nat)
  let Q := (PRIME - len) / M
  let q := Felt.ofInt Q
  let shift := Felt.ofInt (2^128 - ((PRIME - len) % M : Nat) : Int)
  let stop := Felt.ofInt (2^128 - 1)
  have hx := x.isLt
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
  have subtract : v + width = x := by
    have hw : width.val = len - bias := by
      unfold width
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
  let guard := z - stop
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
  have guardEq : guard + stop = z := by
    apply Fin.ext
    unfold guard
    rw [Felt.val_add, Felt.val_sub, Nat.mod_add_mod, Nat.add_right_comm,
      Nat.sub_add_cancel (Nat.le_of_lt stop.isLt), Nat.add_mod_left, Nat.mod_eq_of_lt z.isLt]
  have nz : guard ≠ 0 := by
    intro e
    rw [e, Fin.zero_add] at guardEq
    have hs : stop.val = 2^128 - 1 := by unfold stop; decide
    rw [guardEq] at hs
    omega
  refine construct [x, 0, 0, v, z, y, z * q, y + shift, guard] [y, y + shift, z]
    short outside rfl rfl ?_ ?_
  · intro cell mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> omega
  delta image
  rw [← List.take_append_drop 18 (wordsOf (narrowCompiled len bias).code), front] at hole ⊢
  refine ⟨⟨1000, 74, 64⟩, 10, ?_, escaped⟩
  refine .step (t := ⟨2, 68, 64⟩) (inside _ (by decide)) ?_ ?_
  · refine Step.mk (w := narrowWord 0) (i := narrowInstr 0)
      (o := ⟨0, 0, Felt.ofInt 18, none⟩) (dstA := 67) (op0A := 63) (op1A := 1)
      rfl rfl trivial ?_ ?_ rfl (by rw [hole]; rfl) ?_ rfl rfl trivial rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨4, 69, 64⟩) (inside _ (by decide)) ?_ ?_
  · refine Step.mk (w := narrowWord 2) (i := narrowInstr 1)
      (o := ⟨x, v, width, some (v + width)⟩) (dstA := 65) (op0A := 68) (op1A := 3)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some subtract) rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨6, 70, 64⟩) (inside _ (by decide)) ?_ ?_
  · refine Step.mk (w := narrowWord 4) (i := narrowInstr 2)
      (o := ⟨z * q, z, q, some (z * q)⟩) (dstA := 71) (op0A := 69) (op1A := 5)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨7, 71, 64⟩) (inside _ (by decide)) ?_ ?_
  · refine Step.mk (w := narrowWord 6) (i := narrowInstr 3)
      (o := ⟨v, z * q, y, some (z * q + y)⟩) (dstA := 68) (op0A := 71) (op1A := 70)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some part) rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨8, 72, 64⟩) (inside _ (by decide)) ?_ ?_
  · refine Step.mk (w := narrowWord 7) (i := narrowInstr 4)
      (o := ⟨y, pointer, y, some y⟩) (dstA := 70) (op0A := 64) (op1A := 128)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨10, 73, 64⟩) (inside _ (by decide)) ?_ ?_
  · refine Step.mk (w := narrowWord 8) (i := narrowInstr 5)
      (o := ⟨y + shift, y, shift, some (y + shift)⟩) (dstA := 72) (op0A := 70) (op1A := 9)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨11, 74, 64⟩) (inside _ (by decide)) ?_ ?_
  · refine Step.mk (w := narrowWord 10) (i := narrowInstr 6)
      (o := ⟨y + shift, pointer, y + shift, some (y + shift)⟩) (dstA := 72) (op0A := 64) (op1A := 129)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨12, 74, 64⟩) (inside _ (by decide)) ?_ ?_
  · refine Step.mk (w := narrowWord 11) (i := narrowInstr 7)
      (o := ⟨z, pointer, z, some z⟩) (dstA := 69) (op0A := 64) (op1A := 130)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨14, 74, 64⟩) (inside _ (by decide)) ?_ ?_
  · refine Step.mk (w := narrowWord 12) (i := narrowInstr 8)
      (o := ⟨z, guard, stop, some (guard + stop)⟩) (dstA := 69) (op0A := 73) (op1A := 13)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some guardEq) rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨1000, 74, 64⟩) (inside _ (by decide)) ?_ ?_
  · refine Step.mk (w := narrowWord 14) (i := narrowInstr 9)
      (o := ⟨guard, 0, Felt.ofInt 986, none⟩) (dstA := 73) (op0A := 63) (op1A := 15)
      rfl rfl trivial ?_ ?_ rfl (by rw [hole]; rfl) ?_ rfl rfl trivial
        (by change some (if guard = 0 then 16 else 1000) = some 1000; rw [ite_eq_right nz]) rfl rfl
    all_goals rfl
  exact .done _

/-- An actual execution for every felt at all four smaller unsigned widths.
Both exits use the same code. The success path requires two range cells. -/
theorem narrowFromFelt_constructed (x : Felt) {len : Nat} (hlen : len ≤ 2^64) :
    ∃ c, narrowIntervalImpl 0 len 1000 unary = some c ∧ Constructed c unary [[pointer], [x]] := by
  let c := narrowCompiled len
  refine ⟨c, narrowBuild (by omega), ?_⟩
  have size : c.size = 22 := by rfl
  have hcode : wordsOf c.code = narrowWords len := narrowWords_eq len
  obtain ⟨_, limit, outside⟩ := narrowLayout len 0
  have short := Nat.le_trans limit (by decide : 24 ≤ 64)
  have hp := two_pow_251_lt_PRIME
  by_cases small : x.val < len
  · let k := Felt.ofInt (2^128 - (len : Int))
    have hk : k.val = 2^128 - len := by
      unfold k
      rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]
      omega
    have fits : (x + k).val < 2^128 := by
      rw [Felt.val_add_of_lt (by omega)]
      omega
    refine construct [x, 0, 1, x + k] [x, x + k] short outside rfl rfl ?_ ?_
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> omega
    delta image
    rw [size, hcode]
    refine ⟨⟨22, 69, 64⟩, 4, ?_, (by decide : ¬ InRange 0 22 22)⟩
    refine .step (t := ⟨18, 68, 64⟩) (by decide) ?_ ?_
    · refine Step.mk (w := narrowWord 0) (i := narrowInstr 0)
        (o := ⟨1, 0, Felt.ofInt 18, none⟩) (dstA := 67) (op0A := 63) (op1A := 1)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨19, 68, 64⟩) (by decide) ?_ ?_
    · refine Step.mk (w := narrowWord 18) (i := narrowInstr 11)
        (o := ⟨x, pointer, x, some x⟩) (dstA := 65) (op0A := 64) (op1A := 128)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨21, 69, 64⟩) (by decide) ?_ ?_
    · refine Step.mk (w := narrowWord 19) (i := narrowInstr 12)
        (o := ⟨x + k, x, k, some (x + k)⟩) (dstA := 68) (op0A := 65) (op1A := 20)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
      all_goals rfl
    refine .step (t := ⟨22, 69, 64⟩) (by decide) ?_ ?_
    · refine Step.mk (w := narrowWord 21) (i := narrowInstr 13)
        (o := ⟨x + k, pointer, x + k, some (x + k)⟩) (dstA := 68) (op0A := 64) (op1A := 129)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
      all_goals rfl
    exact .done _
  exact narrowRejected (bias := 0) x (.inl hlen) (by have := x.isLt; omega) (by rw [hcode]; rfl)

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

private def signedWord (pc : Fin 24) : Felt :=
  Felt.ofInt ((wordsOf (narrowCompiled 256 128).code)[pc.val]'pc.isLt)

private def signedInstr (i : Fin 15) : Instruction :=
  ((narrowCompiled 256 128).code[i.val]'i.isLt).repr.1

/-- Executions at every field operand for i8, i16, i32, i64 and i128
narrowing. Use shift = 2^(bits-1) and len = 2^bits. -/
theorem signedFromFelt_constructed (x : Felt) {shift len : Nat}
    (bounds : 0 < shift ∧ shift ≤ len ∧ (len ≤ 2^64 ∨ len = 2^128)) :
    ∃ c, narrowIntervalImpl shift len 1000 unary = some c ∧ Constructed c unary [[pointer], [x]] := by
  let c := narrowCompiled len shift
  refine ⟨c, narrowBuild (by omega), ?_⟩
  have hp := two_pow_251_lt_PRIME
  have hx := x.isLt
  have hb := Nat.ne_of_gt bounds.1
  have hcode : wordsOf c.code = signedWords len shift := signedWords_eq hb
  let a := x + Felt.ofInt shift
  by_cases small : a.val < len
  case neg =>
    refine narrowRejected x bounds.2.2 ?_ ?_
    · unfold a at small
      rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by omega)] at small
      simp only [PRIME_eq] at small hx ⊢
      omega
    · rw [hcode]; rfl
  have size : c.size = if len = 2^128 then 21 else 24 := by
    rw [show c.size = _ from narrowSize len shift, ite_eq_right hb]
  obtain ⟨_, limit, outside⟩ := narrowLayout len shift
  have hole := List.getElem?_eq_none (Nat.le_trans limit (by decide : 24 ≤ 63))
  let k := Felt.ofInt (2^128 - (len - shift : Nat) : Int)
  let b := x + k
  have fits : b.val < 2^128 := by
    unfold a at small
    unfold b k
    rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by omega)] at small ⊢
    simp only [PRIME_eq] at small hx ⊢
    omega
  let extra := if len = 2^128 then [] else [b]
  refine construct ([x, 0, 1, a] ++ extra) (a :: extra)
    (Nat.le_trans limit (by decide)) outside rfl rfl ?_ ?_
  · intro v hv
    unfold extra at hv
    split at hv <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    · subst v; omega
    rcases hv with rfl | rfl <;> omega
  delta image
  rw [hcode] at hole ⊢
  rw [size]
  refine ⟨⟨if len = 2^128 then 21 else 24, if len = 2^128 then 69 else 70, 64⟩,
    (if len = 2^128 then 0 else 2) + 3, ?_, by split <;> decide⟩
  refine .step (t := ⟨18, 68, 64⟩) (by split <;> decide) ?_ ?_
  · refine Step.mk (w := narrowWord 0) (i := narrowInstr 0)
      (o := ⟨1, 0, Felt.ofInt 18, none⟩) (dstA := 67) (op0A := 63) (op1A := 1)
      rfl rfl trivial ?_ ?_ rfl (by rw [hole]; rfl) ?_ rfl rfl trivial rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨20, 69, 64⟩) (by split <;> decide) ?_ ?_
  · refine Step.mk (w := signedWord 18) (i := signedInstr 11)
      (o := ⟨a, x, Felt.ofInt shift, some a⟩) (dstA := 68) (op0A := 65) (op1A := 19)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨21, 69, 64⟩) (by split <;> decide) ?_ ?_
  · refine Step.mk (w := signedWord 20) (i := signedInstr 12)
      (o := ⟨a, pointer, a, some a⟩) (dstA := 68) (op0A := 64) (op1A := 128)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  unfold signedWords extra
  by_cases full : len = 2^128
  · simp only [ite_eq_left full]
    exact .done _
  simp only [ite_eq_right full]
  refine .step (t := ⟨23, 70, 64⟩) (by decide) ?_ ?_
  · refine Step.mk (w := signedWord 21) (i := signedInstr 13)
      (o := ⟨b, x, k, some b⟩) (dstA := 69) (op0A := 65) (op1A := 22)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  refine .step (t := ⟨24, 70, 64⟩) (by decide) ?_ ?_
  · refine Step.mk (w := signedWord 23) (i := signedInstr 14)
      (o := ⟨b, pointer, b, some b⟩) (dstA := 69) (op0A := 64) (op1A := 129)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  exact .done _

end HairyCairoSpec.Refine
