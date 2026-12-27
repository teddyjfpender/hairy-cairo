import HairyCairoSpec.Refine.Construct
import HairyCairoSpec.Refine.Libfuncs.Index
import HairyCairoSpec.Refine.Libfuncs.Sqrt
import HairyCairoSpec.Sierra.Libfuncs.Overflow

/-! # Overflow checks at signed integer widths

All three paths are reconstructed from CASM. The input width bounds the
unreduced integer result. The shifted range checks then discriminate
exactly the valid interval, negative overflow and positive overflow.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

theorem encode_add (x y : Int) :
    Felt.ofInt x + Felt.ofInt y = Felt.ofInt (x + y) := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_ofInt, Felt.val_ofInt, Felt.val_ofInt, Int.add_emod, PRIME_eq]
  omega

theorem encode_sub (x y : Int) :
    Felt.ofInt x - Felt.ofInt y = Felt.ofInt (x - y) := by
  apply Fin.ext
  rw [Felt.val_sub, Felt.val_ofInt, Felt.val_ofInt, Felt.val_ofInt, Int.sub_emod, PRIME_eq]
  omega

theorem sub_as_shift (x : Felt) (y : Int) : x - Felt.ofInt y = x + Felt.ofInt (-y) := by
  conv => lhs; arg 1; rw [← ofInt_asInt x]
  conv => rhs; arg 1; rw [← ofInt_asInt x]
  rw [encode_sub, encode_add, Int.sub_eq_add_neg]

/-- The common first assertion of signed addition and subtraction. -/
def signedAssert (sub : Bool) (a b : CellRef) : Check :=
  if sub then diff (tmp 0) a (.deref b) else plus (tmp 0) a (.deref b)

theorem read_signed {mem : Memory} {s : Registers} {a b : CellRef} {x y : Felt} {sub : Bool}
    (h : (signedAssert sub a b).Holds mem s) (hx : a.read mem s = some x)
    (hy : b.read mem s = some y) :
    (tmp 0).read mem s = some (Felt.ofInt (signedOp sub x y)) := by
  cases sub
  · have v := read_plus (x := tmp 0) (z := .deref b) (inc := true) h hx (Z := y) hy
    rw [show signedOp false x y = asInt x + asInt y from rfl, ← encode_add, ofInt_asInt,
      ofInt_asInt]
    exact v
  · have v := read_diff (x := tmp 0) (z := .deref b) (inc := true) h hx (Z := y) hy
    rw [show signedOp true x y = asInt x - asInt y from rfl, ← encode_sub, ofInt_asInt,
      ofInt_asInt]
    exact v

/-- When h = 2^127, the first range check alone proves the upper bound too. -/
def signedOk (h : Int) (rc : CellRef) (k : Nat) : Checks :=
  [plus (tmp 2) (tmp 0) (.imm h), atPtr (tmp 2) rc k] ++
  if h = 2 ^ 127 then [] else
    [plus (tmp 3) (tmp 0) (.imm (2 ^ 128 - h)), atPtr (tmp 3) rc (k + 1)]

/-- A signed sum or difference, with both overflow targets. Each overflow arm checks one cell,
the in-range arm `signedChecks h`. -/
def signedOverflowImpl (sub : Bool) (h T U : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra, rb] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    let b ← rb.asDeref
    if 0 < h ∧ h ≤ 2 ^ 127 then
      (ThreeWay.mk [signedAssert sub a b] (tmp 1) (tmp 2)
        ⟨signedOk h rc k, [advance rc k (signedChecks h), [.deref (tmp 0)]]⟩
        ⟨[plus (tmp 3) (tmp 0) (.imm (2 ^ 128 + h)), atPtr (tmp 3) rc k],
          [rcNext rc k, [.binOp .add (tmp 0) (.imm (2*h))]]⟩
        ⟨[diff (tmp 3) (tmp 0) (.imm h), atPtr (tmp 3) rc k],
          [rcNext rc k, [.binOp .sub (tmp 0) (.imm (2*h))]]⟩).build T U (some (rc, k))
        (.test (tmp 1) 1 (signedChecks h))
    else none
  | _ => none

theorem signedOverflowImpl_sound {sub : Bool} {h T U : Int} {ins : List RefExpr} {c : Compiled}
    (hc : signedOverflowImpl sub h T U ins = some c) :
    c.Implements (signedOverflow sub h) ins := by
  unfold signedOverflowImpl at hc
  split at hc
  case h_2 => cases hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨⟨rc, k⟩, hr, a, ha, b, hb, hc⟩ := hc
  split at hc
  case isFalse => cases hc
  rename_i limits
  apply ThreeWay.sound hc
  intro mem s vs e checks
  obtain ⟨p, _, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, _, hx, h₂, rfl⟩ := inputCell ha h₁
  obtain ⟨y, _, hy, h₃, rfl⟩ := inputCell hb h₂
  cases h₃
  obtain ⟨_, _, _, he, lx, ux, ly, uy⟩ := e.typed
  simp only [List.cons.injEq, List.reverse_nil, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hv := read_signed checks.1 hx hy
  have bounds : -(2 ^ 128) ≤ signedOp sub x y ∧ signedOp sub x y < 2 ^ 128 := by
    unfold signedOp; split <;> omega
  have repr := asInt_ofInt bounds.1 bounds.2
  have typed : machineInteger (Felt.ofInt (signedOp sub x y)) := by
    unfold machineInteger; rw [repr]; exact bounds.1
  have used : 1 ≤ signedChecks h := by unfold signedChecks; split <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro flag hs
    rw [RcUses.eval_nonzero (cell := tmp 1) flag] at e
    have low := range_shift (d := h) typed (by omega) (by omega)
      (check_bound e hp hs.2.1 (read_plus hs.1 hv rfl))
    have high : signedOp sub x y < h := by
      by_cases big : h = 2 ^ 127
      · omega
      · simp only [signedOk, big, ite_false, List.cons_append, List.nil_append] at hs
        have : signedChecks h = 2 := by simp only [signedChecks, big, ite_false]
        have upper := range_shift (d := 2 ^ 128 - h) typed (by omega) (by omega)
          (check_bound e hp hs.2.2.2.1 (read_plus hs.2.2.1 hv rfl))
        omega
    refine ⟨[[p + Felt.ofInt k + Felt.ofNat' (signedChecks h)], [Felt.ofInt (signedOp sub x y)]],
      ?_, p + Felt.ofInt k, x, y, rfl, Or.inl ⟨rfl, by omega, high, rfl⟩⟩
    simp [evalRefs, eval_advance k _ hp]
    simp [RefExpr.eval, CellExpr.eval, hv]
  · intro flag hs
    rw [RcUses.eval_zero (cell := tmp 1) flag] at e
    have lt := range_shift (d := 2 ^ 128 + h) typed (by omega) (by omega)
      (check_bound e hp hs.2.1 (read_plus hs.1 hv rfl))
    refine ⟨[[p + Felt.ofInt k + 1], [Felt.ofInt (signedOp sub x y + 2*h)]],
      ?_, p + Felt.ofInt k, x, y, rfl, Or.inr (Or.inl ⟨rfl, by omega, rfl⟩)⟩
    simp [evalRefs, rcNext_eval hp]
    simp [RefExpr.eval, CellExpr.eval, hv, DerefOrImm.eval, encode_add]
  · intro flag hs
    rw [RcUses.eval_zero (cell := tmp 1) flag] at e
    have rcBound := check_bound e hp hs.2.1 (read_diff hs.1 hv rfl)
    rw [sub_as_shift] at rcBound
    have ge := range_shift (d := -h) typed (by omega) (by omega) rcBound
    refine ⟨[[p + Felt.ofInt k + 1], [Felt.ofInt (signedOp sub x y - 2*h)]],
      ?_, p + Felt.ofInt k, x, y, rfl, Or.inr (Or.inr ⟨rfl, by omega, rfl⟩)⟩
    simp [evalRefs, rcNext_eval hp]
    simp [RefExpr.eval, CellExpr.eval, hv, DerefOrImm.eval, encode_sub]

/-- For an unsigned destination the first range check uses the original
operand, allocating no temporary for subtraction of zero. -/
def downcastSuccess (rc a : CellRef) (k : Nat) (lo hi : Int) : Checks :=
  if lo = 0 then
    [atPtr a rc k, plus (tmp 1) a (.imm (2 ^ 128 - hi)), atPtr (tmp 1) rc (k + 1)]
  else
    [diff (tmp 1) a (.imm lo), atPtr (tmp 1) rc k,
     plus (tmp 2) a (.imm (2 ^ 128 - hi)), atPtr (tmp 2) rc (k + 1)]

/-- The two out-of-bounds arms both return the range-check pointer.
Upstream uses a reversed subtraction instruction for the lower bound. -/
def downcastBothImpl (lo hi T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    if -(2 ^ 128) < lo ∧ lo < hi ∧ 0 < hi ∧ hi < 2 ^ 128 then
      let built ← (ThreeWay.mk [] (tmp 0) (tmp 1)
        ⟨downcastSuccess rc a k lo hi, [advance rc k 2, [.deref a]]⟩
        ⟨[plus (tmp 2) a (.imm (2 ^ 128 - lo)), atPtr (tmp 2) rc k], [rcNext rc k]⟩
        ⟨[diff (tmp 2) a (.imm hi), atPtr (tmp 2) rc k], [rcNext rc k]⟩).build
        T T (some (rc, k)) (.test (tmp 0) 1 2)
      ThreeWay.merge built
    else none
  | _ => none

theorem downcastBothImpl_sound {lo hi T : Int} {ins : List RefExpr} {c : Compiled}
    (hc : downcastBothImpl lo hi T ins = some c) :
    c.Implements (downcastBoth lo hi) ins := by
  unfold downcastBothImpl at hc
  split at hc
  case h_2 => cases hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨⟨rc, k⟩, hr, a, ha, hc⟩ := hc
  split at hc
  case isFalse => cases hc
  rename_i limits
  obtain ⟨_, built, merge⟩ := Option.bind_eq_some_iff.mp hc
  apply ThreeWay.merge_sound merge
  apply ThreeWay.sound built
  intro mem s vs e _
  obtain ⟨p, _, hp, h₁, rfl⟩ := inputBuffer hr e.inputs
  obtain ⟨x, _, hx, h₂, rfl⟩ := inputCell ha h₁
  cases h₂
  obtain ⟨_, _, he, typed⟩ := e.typed
  simp only [List.cons.injEq, List.reverse_nil, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨?_, ?_, ?_⟩
  · intro flag hs
    rw [RcUses.eval_nonzero (cell := tmp 0) flag] at e
    have bounds : lo ≤ asInt x ∧ asInt x < hi := by
      by_cases zero : lo = 0
      · simp only [downcastSuccess, zero, ite_true] at hs
        have rcBound : (x + Felt.ofInt 0).val < 2 ^ 128 := by
          rw [show Felt.ofInt 0 = 0 by decide, Fin.add_zero]
          exact check_bound e hp hs.1 hx
        have low := range_shift (d := 0) typed (by omega) (by omega) rcBound
        have high := range_shift (d := 2 ^ 128 - hi) typed (by omega) (by omega)
          (check_bound e hp hs.2.2.1 (read_plus hs.2.1 hx rfl))
        omega
      · simp only [downcastSuccess, zero, ite_false] at hs
        have rcBound := check_bound e hp hs.2.1 (read_diff hs.1 hx rfl)
        rw [sub_as_shift] at rcBound
        have low := range_shift (d := -lo) typed (by omega) (by omega) rcBound
        have high := range_shift (d := 2 ^ 128 - hi) typed (by omega) (by omega)
          (check_bound e hp hs.2.2.2.1 (read_plus hs.2.2.1 hx rfl))
        omega
    refine ⟨[[p + Felt.ofInt k + Felt.ofNat' 2], [x]], ?_, p + Felt.ofInt k, x, rfl,
      Or.inl ⟨rfl, by omega, by omega, rfl⟩⟩
    simp [evalRefs, eval_advance k _ hp]
    simp [RefExpr.eval, CellExpr.eval, hx]
  · intro flag hs
    rw [RcUses.eval_zero (cell := tmp 0) flag] at e
    have lt := range_shift (d := 2 ^ 128 - lo) typed (by omega) (by omega)
      (check_bound e hp hs.2.1 (read_plus hs.1 hx rfl))
    exact ⟨[[p + Felt.ofInt k + 1]], by simp [evalRefs, rcNext_eval hp],
      p + Felt.ofInt k, x, rfl, Or.inr ⟨rfl, Or.inl (by omega), rfl⟩⟩
  · intro flag hs
    rw [RcUses.eval_zero (cell := tmp 0) flag] at e
    have rcBound := check_bound e hp hs.2.1 (read_diff hs.1 hx rfl)
    rw [sub_as_shift] at rcBound
    have ge := range_shift (d := -hi) typed (by omega) (by omega) rcBound
    exact ⟨[[p + Felt.ofInt k + 1]], by simp [evalRefs, rcNext_eval hp],
      p + Felt.ofInt k, x, rfl, Or.inr ⟨rfl, Or.inr (by omega), rfl⟩⟩

/-! ## A concrete three-way execution for each signed input pair -/

open LocalWitness

private theorem signedCell {v : Int} (lo : 0 ≤ v) (hi : v < 2^128) :
    (Felt.ofInt v).val < 2^128 := by
  rw [Felt.val_ofInt_of_nonneg lo (Int.lt_trans hi (by decide : (2 : Int)^128 < PRIME))]
  omega

/-- For every signed operand pair the actual compiled operation admits an
execution, with a single range cell on either external arm or at full width
and two on narrow fallthrough. All branch selectors are concrete witnesses. -/
theorem signedOverflow_constructed (sub : Bool) {h : Int} (pos : 0 < h) (fit : h ≤ 2^127)
    {x y : Felt} (hx : -h ≤ asInt x ∧ asInt x < h) (hy : -h ≤ asInt y ∧ asInt y < h) :
    ∃ c, signedOverflowImpl sub h 1000 2000 binary = some c ∧
      Constructed c binary [[pointer], [x], [y]] := by
  obtain ⟨z, result⟩ : ∃ z, signedOp sub x y = z := ⟨_, rfl⟩
  have span : -(2^128) ≤ z ∧ z < 2^128 := by
    rw [← result, signedOp]
    split <;> omega
  let d := Felt.ofInt z
  -- The first assertion puts the exact sum or difference into the first temporary.
  have first (code : List Instr) (cells checks : List Felt) :
      (signedAssert sub ⟨.fp, 1⟩ ⟨.fp, 2⟩).Holds
        (image code (x :: y :: d :: cells) checks) start := by
    simp only [d, ← result]
    cases sub
    · refine ⟨_, rfl, congrArg some (?_ : x + y = Felt.ofInt (asInt x + asInt y))⟩
      rw [← encode_add, ofInt_asInt, ofInt_asInt]
    · refine ⟨x, rfl, congrArg some (?_ : Felt.ofInt (asInt x - asInt y) + y = x)⟩
      conv => lhs; arg 2; rw [← ofInt_asInt y]
      rw [encode_add, Int.sub_add_cancel, ofInt_asInt]
  simp only [signedOverflowImpl, binary, RefExpr.asBuffer, RefExpr.asDeref,
    Option.bind_eq_bind, Option.bind_some, pos, fit, and_self, ite_true, signedOk]
  refine ThreeWay.construct (ThreeWay.valid_code 2 (by cases sub <;> rfl) (by cases sub <;> rfl)
    (by cases sub <;> rfl) rfl (by split <;> rfl)) (by split <;> cases sub <;> rfl) ?_
  by_cases low : z < -h
  · have fits := signedCell (v := z + (2^128 + h)) (by omega) (by omega)
    exact ⟨[x, y, d, 0, 0, _], [_], List.forall_mem_singleton.mpr fits, rfl, ⟨first _ _ _, trivial⟩,
      .inr ⟨rfl, .inl ⟨rfl, ⟨_, rfl, congrArg some (encode_add ..)⟩, checked rfl rfl, trivial⟩⟩⟩
  by_cases high : h ≤ z
  · let w := Felt.ofInt (z - h)
    have fits : w.val < 2^128 := signedCell (by omega) (by omega)
    have eq : w + Felt.ofInt h = d := by
      rw [encode_add, Int.sub_add_cancel]
    exact ⟨[x, y, d, 0, 1, w], [w], List.forall_mem_singleton.mpr fits, rfl, ⟨first _ _ _, trivial⟩,
      .inr ⟨rfl, .inr ⟨1, rfl, by decide,
        ⟨_, rfl, congrArg some eq⟩, checked rfl rfl, trivial⟩⟩⟩
  let a := Felt.ofInt (z + h)
  let b := Felt.ofInt (z + (2^128 - h))
  have lower : a.val < 2^128 := signedCell (by omega) (by omega)
  have upper : b.val < 2^128 := signedCell (by omega) (by omega)
  refine ⟨[x, y, d, 1, a, b], [a, b],
    List.forall_mem_cons.mpr ⟨lower, List.forall_mem_singleton.mpr upper⟩, rfl,
    ⟨first _ _ _, trivial⟩, .inl ⟨1, rfl, by decide, ?_⟩⟩
  split
  · exact ⟨⟨_, rfl, congrArg some (encode_add ..)⟩, checked rfl rfl, trivial⟩
  · exact ⟨⟨_, rfl, congrArg some (encode_add ..)⟩, checked rfl rfl,
      ⟨_, rfl, congrArg some (encode_add ..)⟩, checked rfl rfl, trivial⟩

end HairyCairoSpec.Refine
