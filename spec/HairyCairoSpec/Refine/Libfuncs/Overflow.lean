import HairyCairoSpec.Refine.ThreeWay
import HairyCairoSpec.Refine.Libfuncs.Index
import HairyCairoSpec.Refine.Libfuncs.Sqrt
import HairyCairoSpec.Sierra.Libfuncs.Overflow
import HairyCairoSpec.Refine.LocalWitness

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

-- The shape exposes the two flag offsets and the optional second range
-- check. The equality below checks all of it against the actual builder.
private def signedBody (sub full : Bool) (h : Int) : List Instr :=
  let rc : CellRef := ⟨.fp, 0⟩
  [(signedAssert sub ⟨.fp, 1⟩ ⟨.fp, 2⟩).emit 0,
   ⟨.jnz (.imm 14) (tmp 0), true⟩, ⟨.jnz (.imm 7) (tmp 0), true⟩,
   (plus (tmp 3) (tmp 0) (.imm (2^128 + h))).emit 3, (atPtr (tmp 3) rc 0).emit 4,
   ThreeWay.go 8 1000,
   (diff (tmp 3) (tmp 0) (.imm h)).emit 3, (atPtr (tmp 3) rc 0).emit 4,
   ThreeWay.go 13 2000,
   (plus (tmp 2) (tmp 0) (.imm h)).emit 2, (atPtr (tmp 2) rc 0).emit 3] ++
  if full then [] else
    [(plus (tmp 3) (tmp 0) (.imm (2^128 - h))).emit 3, (atPtr (tmp 3) rc 1).emit 4]

private theorem signedAssemble {a : ThreeWay} {sub full : Bool} {h : Int} {uses : RcUses}
    (shape : a.code 1000 2000 = signedBody sub full h) (j : a.j = 8) (k : a.k = 13) :
    ∃ c, a.build 1000 2000 (some (⟨.fp, 0⟩, 0)) uses = some c ∧
      c.code = signedBody sub full h ∧ c.rcBase = some (⟨.fp, 0⟩, 0) ∧
      ∀ b ∈ c.branches, ¬ InRange start.pc c.size (b.exit.pc start.pc c.size) := by
  have valid : (a.code 1000 2000).all Instr.valid = true := by
    rw [shape]
    cases sub <;> cases full <;> rfl
  have size : codeSize (a.code 1000 2000) = if full then 18 else 21 := by
    rw [shape]
    cases sub <;> cases full <;> rfl
  unfold ThreeWay.build
  rw [ite_eq_left (by rw [valid, size]; cases full <;> decide)]
  refine ⟨_, rfl, shape, rfl, ?_⟩
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  simp only [Compiled.size, size, start]
  rcases hb with rfl | rfl | rfl
  · simp [ThreeWay.success, Exit.pc, InRange]
  · simp only [ThreeWay.below, j]
    cases full <;> decide
  · simp only [ThreeWay.above, k]
    cases full <;> decide

private theorem signedBuild (sub : Bool) {h : Int} (pos : 0 < h) (fit : h ≤ 2^127) :
    ∃ c, signedOverflowImpl sub h 1000 2000 binary = some c ∧
      c.code = signedBody sub (decide (h = 2^127)) h ∧ c.rcBase = some (⟨.fp, 0⟩, 0) ∧
      ∀ b ∈ c.branches, ¬ InRange start.pc c.size (b.exit.pc start.pc c.size) := by
  simp only [signedOverflowImpl, binary, RefExpr.asBuffer, RefExpr.asDeref,
    Option.bind_eq_bind, Option.bind_some, pos, fit, and_self, ite_true]
  cases sub <;> by_cases full : h = 2^127 <;>
    simp only [signedOk, full, ite_true, ite_false, decide_true, decide_false] <;>
    exact signedAssemble rfl rfl rfl

-- Only the first header depends on subtraction. The fetch and operand
-- premises still read the entire actual image at the symbolic width.
private def signedWord (pc : Fin 21) : Felt :=
  Felt.ofInt ((wordsOf (signedBody false false 128))[pc.val]'pc.isLt)

private def signedInstr (i : Fin 13) : Instruction :=
  ((signedBody false false 128)[i.val]'i.isLt).repr.1

private def signedImage (sub full : Bool) (h : Int) (x y d f a b : Felt) (rc : List Felt) :=
  image (signedBody sub full h) [x, y, d, f, a, b] rc

private abbrev signedInside (full : Bool) := InRange 0 (if full then 18 else 21)

private theorem signedStart {sub full : Bool} {h : Int} {x y d f a b : Felt} {rc : List Felt}
    (eq : if sub then d + y = x else x + y = d) {n : Nat} {t : Registers}
    (tail : RunIn (signedImage sub full h x y d f a b rc) (signedInside full) n
      ⟨if f = 0 then 3 else 15, 69, 64⟩ t) :
    RunIn (signedImage sub full h x y d f a b rc) (signedInside full) (n + 2) start t := by
  refine .step (t := ⟨1, 68, 64⟩) (by cases full <;> decide) ?_
    (.step (by cases full <;> decide) ?_ tail)
  · cases sub
    · refine Step.mk (w := signedWord 0) (i := signedInstr 0)
        (o := ⟨d, x, y, some (x + y)⟩) (dstA := 67) (op0A := 65) (op1A := 66)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some eq) rfl rfl rfl
      all_goals rfl
    · refine Step.mk (w := Felt.ofInt (wordsOf (signedBody true false 128))[0])
        (i := (signedBody true false 128)[0].repr.1)
        (o := ⟨x, d, y, some (d + y)⟩) (dstA := 65) (op0A := 67) (op1A := 66)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some eq) rfl rfl rfl
      all_goals rfl
  · cases sub <;> cases full <;>
      refine Step.mk (w := signedWord 1) (i := signedInstr 1)
        (o := ⟨f, 0, Felt.ofNat' 14, none⟩) (dstA := 68) (op0A := 63) (op1A := 2)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
    all_goals rfl

-- Both overflow arms take the second test, write their range-check value
-- to AP+3 and exit through the corresponding external jump.
private theorem signedExit (sub full high : Bool) (h : Int) (x y d w : Felt)
    (eq : if sub then d + y = x else x + y = d)
    (adjust : if high then w + Felt.ofInt h = d else d + Felt.ofInt (2^128 + h) = w) :
    ∃ t n, RunIn (signedImage sub full h x y d 0 (if high then 1 else 0) w [w])
      (signedInside full) n start t ∧ ¬ signedInside full t.pc := by
  let pc := if high then 10 else 5
  let target := if high then 2000 else 1000
  let jump := Felt.ofNat' (if high then 1987 else 992)
  refine ⟨⟨target, 71, 64⟩, 6, signedStart eq ?_, by cases full <;> cases high <;> decide⟩
  refine .step (t := ⟨pc, 70, 64⟩) (by cases full <;> decide) ?_
    (.step (t := ⟨pc+2, 71, 64⟩) (by cases full <;> cases high <;> decide) ?_
      (.step (t := ⟨pc+3, 71, 64⟩) (by cases full <;> cases high <;> decide) ?_
        (.step (by cases full <;> cases high <;> decide) ?_ (.done _))))
  · cases high <;> cases full <;> cases sub <;>
      refine Step.mk (w := signedWord 3) (i := signedInstr 2)
        (o := ⟨_, 0, Felt.ofNat' 7, none⟩) (dstA := 69) (op0A := 63) (op1A := 4)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
    all_goals rfl
  · cases high
    · cases sub <;>
        refine Step.mk (w := signedWord 5) (i := signedInstr 3)
          (o := ⟨w, d, Felt.ofInt (2^128+h), some (d + Felt.ofInt (2^128+h))⟩)
          (dstA := 70) (op0A := 67) (op1A := 6)
          rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some adjust) rfl rfl rfl
      all_goals rfl
    · cases sub <;>
        refine Step.mk (w := signedWord 10) (i := signedInstr 6)
          (o := ⟨d, w, Felt.ofInt h, some (w + Felt.ofInt h)⟩) (dstA := 67) (op0A := 70) (op1A := 11)
          rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some adjust) rfl rfl rfl
      all_goals rfl
  · cases high <;> cases sub <;>
      refine Step.mk (w := signedWord 7) (i := signedInstr 4)
        (o := ⟨w, pointer, w, some w⟩) (dstA := 70) (op0A := 64) (op1A := 128)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl
  · cases high <;> cases full <;> cases sub <;>
      refine Step.mk (w := signedWord 8) (i := signedInstr 5)
        (o := ⟨0, 0, jump, some jump⟩) (dstA := 63) (op0A := 63) (op1A := pc+4)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial ?_ rfl rfl
    all_goals decide

private theorem signedOrdinary (sub full : Bool) (h : Int) (x y d a b : Felt)
    (eq : if sub then d + y = x else x + y = d)
    (lo : d + Felt.ofInt h = a) (hi : d + Felt.ofInt (2^128 - h) = b) :
    ∃ t n, RunIn (signedImage sub full h x y d 1 a b (a :: if full then [] else [b]))
      (signedInside full) n start t ∧ ¬ signedInside full t.pc := by
  have tail : ∃ t n, RunIn (signedImage sub full h x y d 1 a b (a :: if full then [] else [b]))
      (signedInside full) n ⟨18, 70, 64⟩ t ∧ ¬ signedInside full t.pc := by
    cases full
    · refine ⟨⟨21, 71, 64⟩, 2, .step (t := ⟨20, 71, 64⟩) (by decide) ?_
        (.step (by decide) ?_ (.done _)), by decide⟩
      · cases sub <;>
          refine Step.mk (w := signedWord 18) (i := signedInstr 11)
            (o := ⟨b, d, Felt.ofInt (2^128-h), some (d + Felt.ofInt (2^128-h))⟩)
            (dstA := 70) (op0A := 67) (op1A := 19)
            rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some hi) rfl rfl rfl
        all_goals rfl
      · cases sub <;>
          refine Step.mk (w := signedWord 20) (i := signedInstr 12)
            (o := ⟨b, pointer, b, some b⟩) (dstA := 70) (op0A := 64) (op1A := 129)
            rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
        all_goals rfl
    · exact ⟨⟨18, 70, 64⟩, 0, .done _, by decide⟩
  obtain ⟨t, n, rest, out⟩ := tail
  refine ⟨t, n + 4, signedStart eq (.step (t := ⟨17, 70, 64⟩) (by cases full <;> decide) ?_
    (.step (by cases full <;> decide) ?_ rest)), out⟩
  · cases sub <;>
      refine Step.mk (w := signedWord 15) (i := signedInstr 9)
        (o := ⟨a, d, Felt.ofInt h, some (d + Felt.ofInt h)⟩) (dstA := 69) (op0A := 67) (op1A := 16)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some lo) rfl rfl rfl
    all_goals rfl
  · cases sub <;>
      refine Step.mk (w := signedWord 17) (i := signedInstr 10)
        (o := ⟨a, pointer, a, some a⟩) (dstA := 69) (op0A := 64) (op1A := 128)
        rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
    all_goals rfl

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
  obtain ⟨c, built, shape, rc, outside⟩ := signedBuild sub pos fit
  refine ⟨c, built, ?_⟩
  let full := decide (h = 2^127)
  change c.code = signedBody sub full h at shape
  have size : c.size = if full then 18 else 21 := by
    rw [Compiled.size, shape]
    cases sub <;> cases full <;> rfl
  have short : (wordsOf c.code).length ≤ 64 := by
    rw [shape]
    cases sub <;> cases full <;>
      first | exact (by decide : 18 ≤ 64) | exact (by decide : 21 ≤ 64)
  let z := signedOp sub x y
  let d := Felt.ofInt z
  have first : if sub then d + y = x else x + y = d := by
    cases sub
    · change x + y = Felt.ofInt (asInt x + asInt y)
      rw [← encode_add, ofInt_asInt, ofInt_asInt]
    · change Felt.ofInt (asInt x - asInt y) + y = x
      conv => lhs; arg 2; rw [← ofInt_asInt y]
      rw [encode_add, Int.sub_add_cancel, ofInt_asInt]
  have span : -(2^128) ≤ z ∧ z < 2^128 := by
    unfold z signedOp
    split <;> omega
  by_cases low : z < -h
  · let w := Felt.ofInt (z + (2^128 + h))
    have bound : w.val < 2^128 := signedCell (by omega) (by omega)
    refine construct [x, y, d, 0, 0, w] [w] short outside rfl rc (by simpa using bound) ?_
    rw [shape, size]
    exact signedExit sub full false h x y d w first (encode_add _ _)
  by_cases high : h ≤ z
  · let w := Felt.ofInt (z - h)
    have bound : w.val < 2^128 := signedCell (by omega) (by omega)
    refine construct [x, y, d, 0, 1, w] [w] short outside rfl rc (by simpa using bound) ?_
    rw [shape, size]
    apply signedExit sub full true h x y d w first
    change Felt.ofInt (z - h) + Felt.ofInt h = Felt.ofInt z
    rw [encode_add, Int.sub_add_cancel]
  let a := Felt.ofInt (z + h)
  let b := Felt.ofInt (z + (2^128 - h))
  have ha : a.val < 2^128 := signedCell (by omega) (by omega)
  have hb : b.val < 2^128 := signedCell (by omega) (by omega)
  refine construct [x, y, d, 1, a, b] (a :: if full then [] else [b]) short outside rfl rc ?_ ?_
  · cases full <;> simp [ha, hb]
  rw [shape, size]
  exact signedOrdinary sub full h x y d a b first (encode_add _ _) (encode_add _ _)

end HairyCairoSpec.Refine
