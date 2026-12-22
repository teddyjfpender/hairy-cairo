import HairyCairoSpec.Refine.Libfuncs.Divmod
import HairyCairoSpec.Target.DutyFlow

/-! # The local duty of the integer libfuncs with range checks

HONEST ONLY. Each value in `checks` is written to the next cell of the range-check segment. A lemma
must show that it is below `2^128` and that the code reads it through the pointer. The comparison
flag is a cell that no instruction checks. The prover chooses it so that the range check holds.
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

variable {m : Memory} {s : Registers} {c : Compiled} {ins : List RefExpr} {cur k : Nat} {rc : CellRef} {P : Felt}

/-! ## Tools -/

/-- Advice with range checks, for code of at least `n` words. -/
theorem Advice.fits_checks {a : Advice} {n : Nat} (hn : n ≤ codeSize c.code) (hv : a.stack.length ≤ n)
    (hc : a.checks.length ≤ n) (small : ∀ x ∈ a.checks, x.val < 2 ^ 128) (site : c.rcBase ≠ none)
    (heap : a.heap.2 = []) (fresh : a.fresh = none) {ap : Nat} : a.Fits c ap :=
  ⟨Nat.le_trans hv hn, Nat.le_trans hc hn, by rw [heap]; exact Nat.zero_le _, small, fun h => (site h).elim,
    by simp [fresh]⟩

/-- An exit that returns the pointer first. -/
theorem leaves_checks {a : Advice} {vals : List Sierra.Value} {b n pc d : Nat} {br : BranchImpl} {r : RefExpr}
    {rs : List RefExpr} {vs : List Sierra.Value} (hb : c.branches[b]? = some br) (out : br.outs = r :: rs)
    (hpc : pc = br.exit.pc s.pc c.size) (hd : d = br.apChange) (len : a.stack.length ≤ d)
    (count : a.checks.length = n) (head : r.eval m ⟨pc, s.ap + d, s.fp⟩ = some [Felt.ofNat' (cur + n)])
    (rest : evalRefs m ⟨pc, s.ap + d, s.fp⟩ rs = some vs) (fresh : a.fresh = none) :
    Leaves c m s a cur (NoClaim vals) pc d :=
  ⟨b, br, _, hb, hpc, hd, len, by rw [out]; exact refs_cons.mpr ⟨head, rest⟩, fun _ => by rw [count]; rfl,
    by simp [fresh], trivial⟩

/-- The code reads a range check through the pointer. -/
theorem read_check {a : Advice} (w : a.Written m s.ap cur) (hp : rc.read m s = some P) (at_ : P.val + k = cur)
    {j d : Nat} {o : Int} (ho : o = k + j) {x : Felt} (hx : a.checks[j]? = some x) (pc : Nat) :
    ResOperand.eval m ⟨pc, s.ap + d, s.fp⟩ (.doubleDeref (rc.shift d) o) = some x := by
  simp only [ResOperand.eval, CellRef.read_shift (s := s) (t := ⟨pc, s.ap + d, s.fp⟩) rfl rfl, hp, Option.bind_some]
  rw [addr_eq (by omega), Option.bind_some, ← w.checks j x hx]
  congr 1
  omega

/-- The returned pointer. -/
theorem pointer_out (small : cur < 2 ^ 64) (hp : rc.read m s = some P) (at_ : P.val + k = cur) {d n : Nat} {o : Int}
    (ho : o = k + n) (pc : Nat) :
    RefExpr.eval m ⟨pc, s.ap + d, s.fp⟩ [.binOp .add (rc.shift d) (.imm o)] = some [Felt.ofNat' (cur + n)] := by
  have value : P + Felt.ofInt o = Felt.ofNat' (cur + n) := by
    subst ho at_
    rw [show ((k : Nat) : Int) + (n : Nat) = ((k + n : Nat) : Int) by omega, Felt.ofInt_natCast]
    apply Fin.ext
    rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat']
    simp only [Nat.add_mod_mod]
    congr 1
    omega
  simp [RefExpr.eval, CellExpr.eval, DerefOrImm.eval, CellRef.read_shift (s := s) (t := ⟨pc, s.ap + d, s.fp⟩) rfl rfl,
    hp, value]

theorem ref_deref {c : CellRef} {x : Felt} (h : c.read m s = some x) : RefExpr.eval m s [.deref c] = some [x] := by
  simp [RefExpr.eval, CellExpr.eval, h]

/-- Values of field terms with constants, for `omega`. -/
theorem val_const {z : Int} (h0 : 0 ≤ z) (h1 : z < PRIME) : (Felt.ofInt z).val = z.toNat :=
  Felt.val_ofInt_of_nonneg h0 h1

private theorem size_reg {a t : CellRef} {b : CellRef} {op : Operation} {f : Bool} :
    Instr.size ⟨.assertEq a (.binOp op t (.deref b)), f⟩ = 1 := rfl

private theorem size_imm {a t : CellRef} {k : Int} {op : Operation} {f : Bool} :
    Instr.size ⟨.assertEq a (.binOp op t (.imm k)), f⟩ = 2 := rfl

private theorem size_ptr {a t : CellRef} {k : Int} {f : Bool} :
    Instr.size ⟨.assertEq a (.doubleDeref t k), f⟩ = 1 := rfl

/-- A checked cell equals its range check. -/
theorem assert_ptr {u : Registers} {a : CellRef} {r : ResOperand} {x : Felt} (ha : a.read m u = some x)
    (hr : r.eval m u = some x) : ∃ x, a.read m u = some x ∧ r.eval m u = some x := ⟨x, ha, hr⟩

/-! ## Division -/

/-- Quotient, remainder and the distance to the next multiple. -/
def divmodAdvice (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [[_], [a], [b]] =>
    let q := Felt.ofNat' (a.val / b.val)
    let r := Felt.ofNat' (a.val % b.val)
    let d := b - (r + 1)
    { stack := [r + 1, d, b * q, q, r], checks := [r, d, q] }
  | _ => {}

/-- The advice satisfies the equations and the range checks. -/
theorem divmod_facts {x y : Felt} (hx : x.val < 2 ^ 128) (hy : y.val < 2 ^ 128) (pos : 0 < y.val) :
    let q := Felt.ofNat' (x.val / y.val)
    let r := Felt.ofNat' (x.val % y.val)
    let d := y - (r + 1)
    q.val < 2 ^ 128 ∧ r.val < 2 ^ 128 ∧ d.val < 2 ^ 128 ∧ d + (r + 1) = y ∧ y * q + r = x := by
  obtain ⟨q, r, d, hq, hr, bq, br, bd, restore, product⟩ := divmod_advice hx hy pos
  have eq : Felt.ofNat' (x.val / y.val) = q := by
    apply Fin.ext; rw [Felt.val_ofNat', ← hq, Nat.mod_eq_of_lt q.isLt]
  have er : Felt.ofNat' (x.val % y.val) = r := by
    apply Fin.ext; rw [Felt.val_ofNat', ← hr, Nat.mod_eq_of_lt r.isLt]
  have ed : y - (r + 1) = d := by
    rw [← restore]
    apply Fin.ext
    rw [Felt.val_sub, Felt.val_add d]
    have := d.isLt; have := (r + 1).isLt
    simp only [PRIME_eq] at *
    omega
  simp only [eq, er, ed]
  exact ⟨bq, br, bd, restore, product⟩

theorem divmod_serves (h : uintSafeDivmodImpl ins = some c) {pre : List Sierra.Value → Prop}
    (bounds : ∀ vals, pre vals → ∃ p a b : Felt, vals = [[p], [a], [b]] ∧ a.val < 2 ^ 128 ∧ b.val < 2 ^ 128 ∧ 0 < b.val) :
    Serves c pre ins divmodAdvice NoClaim := by
  unfold uintSafeDivmodImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hrc, a, ha, b, hb, h⟩ := h
  split at h <;> cases h
  constructor
  · intro vals ap hpre _ _
    obtain ⟨p, x, y, rfl, hx, hy, pos⟩ := bounds _ hpre
    obtain ⟨bq, br, bd, -, -⟩ := divmod_facts hx hy pos
    have size : (5 : Nat) ≤ codeSize (divmodCode rc k a b) := by
      simp only [divmodCode, codeSize_cons, size_reg, size_imm, size_ptr]; omega
    refine Advice.fits_checks size (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) ?_ (by simp) rfl rfl
    simp only [divmodAdvice, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) <;> assumption
  · intro m s vals cur hev hpre _ _ small ptr w
    obtain ⟨p, x, y, rfl, hx, hy, pos⟩ := bounds _ hpre
    obtain ⟨-, -, -, restore, product⟩ := divmod_facts hx hy pos
    simp only [refs_cons, cell_of ha, cell_of hb] at hev
    obtain ⟨-, ra, rb, -⟩ := hev
    obtain ⟨P, hP, at_⟩ := ptr _ _ rfl
    have c0 := w.stack 0 _ rfl
    have c1 := w.stack 1 _ rfl
    have c2 := w.stack 2 _ rfl
    have c3 := w.stack 3 _ rfl
    have c4 := w.stack 4 _ rfl
    have rd : ∀ pc d (c : CellRef), (c.shift d).read m ⟨pc, s.ap + d, s.fp⟩ = c.read m s :=
      fun pc d c => CellRef.read_shift (s := s) (t := ⟨pc, s.ap + d, s.fp⟩) rfl rfl c
    have chk {j d : Nat} {o : Int} {v : Felt} (ho : o = k + j) (hv : (divmodAdvice _ s.ap).checks[j]? = some v) (pc) :=
      read_check (d := d) w hP at_ ho hv pc
    simp only [divmodCode, Walk, size_reg, size_imm, size_ptr, incApBy, ite_true, Nat.zero_add, ne_eq,
      not_true_eq_false, ite_false, Nat.reduceAdd, Bool.false_eq_true, Nat.add_zero]
    refine ⟨assert_ptr ((read_at m _ _ _ _ (s.ap + 4) (by omega)).trans c4) ?_,
      assert_bin ((read_at m _ _ _ _ (s.ap + 0) (by omega)).trans c0) ((read_at m _ _ _ _ (s.ap + 4) (by omega)).trans c4) (by rfl),
      assert_bin ((rd _ 2 b).trans (rb.trans (congrArg some restore.symm))) ((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1)
        ((read_at m _ _ _ _ (s.ap + 0) (by omega)).trans c0),
      assert_ptr ((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1) (chk (j := 1) (by omega) rfl _),
      assert_ptr ((read_at m _ _ _ _ (s.ap + 3) (by omega)).trans c3) (chk (j := 2) (by omega) rfl _),
      assert_bin ((read_at m _ _ _ _ (s.ap + 2) (by omega)).trans c2) ((rd _ 5 b).trans rb) ((read_at m _ _ _ _ (s.ap + 3) (by omega)).trans c3),
      assert_bin ((rd _ 5 a).trans (ra.trans (congrArg some product.symm))) ((read_at m _ _ _ _ (s.ap + 2) (by omega)).trans c2)
        ((read_at m _ _ _ _ (s.ap + 4) (by omega)).trans c4), ?_⟩
    · have := chk (j := 0) (d := 0) (o := k) (by omega) rfl (s.pc + 0)
      rwa [CellRef.shift_zero] at this
    · exact leaves_checks (b := 0) (n := 3) rfl rfl rfl rfl (Nat.le_refl _) rfl (pointer_out small hP at_ (by omega) _)
        (refs_cons.mpr ⟨ref_deref ((read_at m _ _ _ _ (s.ap + 3) (by omega)).trans c3),
          refs_cons.mpr ⟨ref_deref ((read_at m _ _ _ _ (s.ap + 4) (by omega)).trans c4), rfl⟩⟩) rfl

/-! ## Addition -/

private theorem fix_val {L : Nat} (hL : L ≤ 2 ^ 128) :
    (Felt.ofInt (2 ^ 128 - (L : Int))).val = 2 ^ 128 - L ∧ (Felt.ofInt (L : Int)).val = L := by
  have := PRIME_eq
  exact ⟨by rw [val_const (by omega) (by omega)]; omega, by rw [val_const (by omega) (by omega)]; omega⟩

/-- The sum, and its distance from the limit. -/
def smallAddAdvice (L : Nat) (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [[_], [a], [b]] =>
    let z := a + b
    if a.val + b.val < L then
      let v := z + Felt.ofInt (2 ^ 128 - (L : Int))
      { stack := [1, v, z], checks := [v] }
    else
      let w := z - Felt.ofInt L
      { stack := [0, z, w], checks := [w] }
  | _ => {}

theorem smallAdd_serves {L : Nat} (hL : L ≤ 2 ^ 128) {T : Int} (h : smallOverflowingAddImpl L T ins = some c) :
    Serves c (uintOverflowingAdd L).pre ins (smallAddAdvice L) NoClaim := by
  unfold smallOverflowingAddImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hrc, a, ha, b, hb, h⟩ := h
  split at h <;> cases h
  obtain ⟨fix, lim⟩ := fix_val hL
  constructor
  · rintro _ ap ⟨p, x, y, rfl, hx, hy⟩ _ _
    have size : (3 : Nat) ≤ codeSize (smallAddCode L rc k a b T) := by
      simp only [smallAddCode, codeSize_cons, jnz_size, size_reg, size_imm, size_ptr]; omega
    simp only [smallAddAdvice]
    split <;> refine Advice.fits_checks size (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) ?_ (by simp) rfl rfl <;>
      simp only [List.mem_singleton, forall_eq, Felt.val_add, Felt.val_sub, fix, lim, PRIME_eq] <;> omega
  · rintro m s _ cur hev ⟨p, x, y, rfl, hx, hy⟩ _ _ small ptr w
    simp only [refs_cons, cell_of ha, cell_of hb] at hev
    obtain ⟨-, ra, rb, -⟩ := hev
    obtain ⟨P, hP, at_⟩ := ptr _ _ rfl
    have rd : ∀ pc d (c : CellRef), (c.shift d).read m ⟨pc, s.ap + d, s.fp⟩ = c.read m s :=
      fun pc d c => CellRef.read_shift (s := s) (t := ⟨pc, s.ap + d, s.fp⟩) rfl rfl c
    simp only [smallAddCode, Walk, jnz_size, size_reg, size_imm, size_ptr, incApBy, ite_true, Nat.zero_add, ne_eq,
      not_true_eq_false, ite_false, Nat.reduceAdd, Bool.false_eq_true, Nat.add_zero]
    by_cases lt : x.val + y.val < L
    · simp only [smallAddAdvice, lt, ite_true] at w ⊢
      have c0 := w.stack 0 _ rfl
      have c1 := w.stack 1 _ rfl
      have c2 := w.stack 2 _ rfl
      refine ⟨1, (read_at m _ _ _ _ (s.ap + 0) (by omega)).trans c0, fun h => absurd h (by decide), fun _ => .inr ⟨by omega, ?_⟩⟩
      simp only [show (8 : Int).toNat - 2 = 6 from rfl, jump_size, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, true_and, ite_true, not_true_eq_false, ite_false]
      refine ⟨assert_bin ((read_at m _ _ _ _ (s.ap + 2) (by omega)).trans c2) ((rd _ 1 a).trans ra) ((rd _ 1 b).trans rb),
        assert_bin ((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1) ((read_at m _ _ _ _ (s.ap + 2) (by omega)).trans c2) (by rfl),
        assert_ptr ((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1) (read_check w hP at_ (j := 0) (by omega) rfl _), ?_⟩
      exact leaves_checks (b := 0) (n := 1) rfl rfl rfl rfl (Nat.le_refl _) rfl (pointer_out small hP at_ (by omega) _)
        (refs_cons.mpr ⟨ref_deref ((read_at m _ _ _ _ (s.ap + 2) (by omega)).trans c2), rfl⟩) rfl
    · simp only [smallAddAdvice, lt, ite_false] at w ⊢
      have c0 := w.stack 0 _ rfl
      have c1 := w.stack 1 _ rfl
      have c2 := w.stack 2 _ rfl
      refine ⟨0, (read_at m _ _ _ _ (s.ap + 0) (by omega)).trans c0, fun _ => ?_, fun h => absurd rfl h⟩
      refine ⟨assert_bin ((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1) ((rd _ 1 a).trans ra) ((rd _ 1 b).trans rb),
        assert_bin (((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1).trans (congrArg some (sub_add_back _ _).symm))
          ((read_at m _ _ _ _ (s.ap + 2) (by omega)).trans c2) (by rfl),
        assert_ptr ((read_at m _ _ _ _ (s.ap + 2) (by omega)).trans c2) (read_check w hP at_ (j := 0) (by omega) rfl _), ?_⟩
      refine .inl (leaves_checks (b := 1) (n := 1) rfl rfl ?_ rfl (Nat.le_refl _) rfl (pointer_out small hP at_ (by omega) _)
        (refs_cons.mpr ⟨ref_deref ((read_at m _ _ _ _ (s.ap + 2) (by omega)).trans c2), rfl⟩) rfl)
      simp only [Exit.pc]

/-- The sum, and its distance from `2^128`. -/
def u128AddAdvice (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [[_], [a], [b]] =>
    let z := a + b
    if a.val + b.val < 2 ^ 128 then { stack := [1, z], checks := [z] }
    else
      let w := z - Felt.ofInt (2 ^ 128)
      { stack := [0, z, w], checks := [w] }
  | _ => {}

theorem u128Add_serves {T : Int} (h : u128OverflowingAddImpl T ins = some c) :
    Serves c (uintOverflowingAdd (2 ^ 128)).pre ins u128AddAdvice NoClaim := by
  unfold u128OverflowingAddImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hrc, a, ha, b, hb, h⟩ := h
  split at h <;> cases h
  constructor
  · rintro _ ap ⟨p, x, y, rfl, hx, hy⟩ _ _
    have size : (3 : Nat) ≤ codeSize (u128AddCode rc k a b T) := by
      simp only [u128AddCode, codeSize_cons, jnz_size, size_reg, size_imm, size_ptr]; omega
    simp only [u128AddAdvice]
    split <;> refine Advice.fits_checks size (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) ?_ (by simp) rfl rfl <;>
      simp only [List.mem_singleton, forall_eq, Felt.val_add, Felt.val_sub, val_two128, PRIME_eq] <;> omega
  · rintro m s _ cur hev ⟨p, x, y, rfl, hx, hy⟩ _ _ small ptr w
    simp only [refs_cons, cell_of ha, cell_of hb] at hev
    obtain ⟨-, ra, rb, -⟩ := hev
    obtain ⟨P, hP, at_⟩ := ptr _ _ rfl
    have rd : ∀ pc (c : CellRef), c.read m ⟨pc, s.ap, s.fp⟩ = c.read m s := fun pc c => CellRef.read_congr rfl rfl c
    simp only [u128AddCode, Walk, jnz_size, size_reg, size_imm, size_ptr, incApBy, ite_true, Nat.zero_add, ne_eq,
      not_true_eq_false, ite_false, Nat.reduceAdd, Bool.false_eq_true, Nat.add_zero]
    by_cases lt : x.val + y.val < 2 ^ 128
    · simp only [u128AddAdvice, lt, ite_true] at w ⊢
      have c0 := w.stack 0 _ rfl
      have c1 := w.stack 1 _ rfl
      refine ⟨assert_bin ((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1) ((rd _ a).trans ra) ((rd _ b).trans rb),
        1, (read_at m _ _ _ _ (s.ap + 0) (by omega)).trans c0, fun h => absurd h (by decide), fun _ => .inr ⟨by omega, ?_⟩⟩
      simp only [show (7 : Int).toNat - 2 = 5 from rfl, jump_size, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, true_and, ite_true, not_true_eq_false, ite_false]
      refine ⟨assert_ptr ((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1) (read_check w hP at_ (j := 0) (by omega) rfl _), ?_⟩
      exact leaves_checks (b := 0) (n := 1) rfl rfl rfl rfl (Nat.le_refl _) rfl (pointer_out small hP at_ (by omega) _)
        (refs_cons.mpr ⟨ref_deref ((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1), rfl⟩) rfl
    · simp only [u128AddAdvice, lt, ite_false] at w ⊢
      have c0 := w.stack 0 _ rfl
      have c1 := w.stack 1 _ rfl
      have c2 := w.stack 2 _ rfl
      refine ⟨assert_bin ((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1) ((rd _ a).trans ra) ((rd _ b).trans rb),
        0, (read_at m _ _ _ _ (s.ap + 0) (by omega)).trans c0, fun _ => ?_, fun h => absurd rfl h⟩
      refine ⟨assert_bin (((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1).trans (congrArg some (sub_add_back _ _).symm))
          ((read_at m _ _ _ _ (s.ap + 2) (by omega)).trans c2) (by rfl),
        assert_ptr ((read_at m _ _ _ _ (s.ap + 2) (by omega)).trans c2) (read_check w hP at_ (j := 0) (by omega) rfl _), ?_⟩
      refine .inl (leaves_checks (b := 1) (n := 1) rfl rfl ?_ rfl (Nat.le_refl _) rfl (pointer_out small hP at_ (by omega) _)
        (refs_cons.mpr ⟨ref_deref ((read_at m _ _ _ _ (s.ap + 2) (by omega)).trans c2), rfl⟩) rfl)
      simp only [Exit.pc]

/-! ## Subtraction -/

/-- The difference, or its value above `2^128`. -/
def subAdvice (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [[_], [a], [b]] =>
    let d := a - b
    if b.val ≤ a.val then { stack := [1, d], checks := [d] }
    else
      let w := d + Felt.ofInt (2 ^ 128)
      { stack := [0, d, w], checks := [w] }
  | _ => {}

theorem sub_serves {L : Nat} (hL : L ≤ 2 ^ 128) {T : Int} (h : uintOverflowingSubImpl L T ins = some c) :
    Serves c (uintOverflowingSub L).pre ins subAdvice NoClaim := by
  unfold uintOverflowingSubImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hrc, a, ha, b, hb, h⟩ := h
  split at h <;> cases h
  constructor
  · rintro _ ap ⟨p, x, y, rfl, hx, hy⟩ _ _
    have size : (3 : Nat) ≤ codeSize (subCode rc k a b T) := by
      simp only [subCode, codeSize_cons, jnz_size, size_reg, size_imm, size_ptr]; omega
    simp only [subAdvice]
    split <;> refine Advice.fits_checks size (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) ?_ (by simp) rfl rfl <;>
      simp only [List.mem_singleton, forall_eq, Felt.val_add, Felt.val_sub, val_two128, PRIME_eq] <;> omega
  · rintro m s _ cur hev ⟨p, x, y, rfl, hx, hy⟩ _ _ small ptr w
    simp only [refs_cons, cell_of ha, cell_of hb] at hev
    obtain ⟨-, ra, rb, -⟩ := hev
    obtain ⟨P, hP, at_⟩ := ptr _ _ rfl
    have rd : ∀ pc (c : CellRef), c.read m ⟨pc, s.ap, s.fp⟩ = c.read m s := fun pc c => CellRef.read_congr rfl rfl c
    simp only [subCode, Walk, jnz_size, size_reg, size_imm, size_ptr, incApBy, ite_true, Nat.zero_add, ne_eq,
      not_true_eq_false, ite_false, Nat.reduceAdd, Bool.false_eq_true, Nat.add_zero]
    by_cases le : y.val ≤ x.val
    · simp only [subAdvice, le, ite_true] at w ⊢
      have c0 := w.stack 0 _ rfl
      have c1 := w.stack 1 _ rfl
      refine ⟨assert_bin (((rd _ a).trans ra).trans (congrArg some (sub_add_back _ _).symm))
          ((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1) ((rd _ b).trans rb),
        1, (read_at m _ _ _ _ (s.ap + 0) (by omega)).trans c0, fun h => absurd h (by decide), fun _ => .inr ⟨by omega, ?_⟩⟩
      simp only [show (7 : Int).toNat - 2 = 5 from rfl, jump_size, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, true_and, ite_true, not_true_eq_false, ite_false]
      refine ⟨assert_ptr ((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1) (read_check w hP at_ (j := 0) (by omega) rfl _), ?_⟩
      exact leaves_checks (b := 0) (n := 1) rfl rfl rfl rfl (Nat.le_refl _) rfl (pointer_out small hP at_ (by omega) _)
        (refs_cons.mpr ⟨ref_deref ((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1), rfl⟩) rfl
    · simp only [subAdvice, le, ite_false] at w ⊢
      have c0 := w.stack 0 _ rfl
      have c1 := w.stack 1 _ rfl
      have c2 := w.stack 2 _ rfl
      refine ⟨assert_bin (((rd _ a).trans ra).trans (congrArg some (sub_add_back _ _).symm))
          ((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1) ((rd _ b).trans rb),
        0, (read_at m _ _ _ _ (s.ap + 0) (by omega)).trans c0, fun _ => ?_, fun h => absurd rfl h⟩
      refine ⟨assert_bin ((read_at m _ _ _ _ (s.ap + 2) (by omega)).trans c2)
          ((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1) (by rfl),
        assert_ptr ((read_at m _ _ _ _ (s.ap + 2) (by omega)).trans c2) (read_check w hP at_ (j := 0) (by omega) rfl _), ?_⟩
      have out : ∀ pc, ∃ v, RefExpr.eval m ⟨pc, s.ap + 3, s.fp⟩ (subOverflowOut L) = some v := by
        intro pc
        unfold subOverflowOut
        split
        · exact ⟨_, ref_deref ((read_at m _ _ _ _ (s.ap + 2) (by omega)).trans c2)⟩
        · have := (read_at m pc (s.ap + 3) s.fp (-2) (s.ap + 1) (by omega)).trans c1
          simp [RefExpr.eval, CellExpr.eval, DerefOrImm.eval, this]
      obtain ⟨v, out⟩ := out _
      refine .inl (leaves_checks (b := 1) (n := 1) rfl rfl ?_ rfl (Nat.le_refl _) rfl (pointer_out small hP at_ (by omega) _)
        (refs_cons.mpr ⟨out, rfl⟩) rfl)
      simp only [Exit.pc]

/-! ## Casts -/

/-- The distance from the limit, above or below. -/
def downcastAdvice (L : Nat) (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [[_], [x]] =>
    if x.val < L then
      let v := x + Felt.ofInt (2 ^ 128 - (L : Int))
      { stack := [1, v], checks := [v] }
    else
      let w := x - Felt.ofInt L
      { stack := [0, w], checks := [w] }
  | _ => {}

/-- The argument of every cast of the class is below `2^128`. -/
theorem downcast_serves {L : Nat} (hL : L < 2 ^ 128) {T : Int} (h : downcastImpl L T ins = some c)
    {pre : List Sierra.Value → Prop} (bounds : ∀ vals, pre vals → ∃ p x : Felt, vals = [[p], [x]] ∧ x.val < 2 ^ 128) :
    Serves c pre ins (downcastAdvice L) NoClaim := by
  unfold downcastImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hrc, a, ha, h⟩ := h
  split at h <;> cases h
  obtain ⟨fix, lim⟩ := fix_val (Nat.le_of_lt hL)
  constructor
  · intro vals ap hpre _ _
    obtain ⟨p, x, rfl, hx⟩ := bounds _ hpre
    have size : (2 : Nat) ≤ codeSize (downcastCode rc k a L T) := by rw [downcastCode_size]; decide
    simp only [downcastAdvice]
    split <;> refine Advice.fits_checks size (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) ?_ (by simp) rfl rfl <;>
      simp only [List.mem_singleton, forall_eq, Felt.val_add, Felt.val_sub, fix, lim, PRIME_eq] <;> omega
  · intro m s vals cur hev hpre _ _ small ptr w
    obtain ⟨p, x, rfl, hx⟩ := bounds _ hpre
    simp only [refs_cons, cell_of ha] at hev
    obtain ⟨-, ra, -⟩ := hev
    obtain ⟨P, hP, at_⟩ := ptr _ _ rfl
    have rd : ∀ pc d (c : CellRef), (c.shift d).read m ⟨pc, s.ap + d, s.fp⟩ = c.read m s :=
      fun pc d c => CellRef.read_shift (s := s) (t := ⟨pc, s.ap + d, s.fp⟩) rfl rfl c
    simp only [downcastCode, downcastJnz, downcastFail, downcastJmp, downcastOk, List.cons_append, List.nil_append, Walk,
      jnz_size, size_imm, size_ptr, incApBy, ite_true, Nat.zero_add, ne_eq,
      not_true_eq_false, ite_false, Nat.reduceAdd, Bool.false_eq_true, Nat.add_zero]
    by_cases lt : x.val < L
    · simp only [downcastAdvice, lt, ite_true] at w ⊢
      have c0 := w.stack 0 _ rfl
      have c1 := w.stack 1 _ rfl
      refine ⟨1, (read_at m _ _ _ _ (s.ap + 0) (by omega)).trans c0, fun h => absurd h (by decide), fun _ => .inr ⟨by omega, ?_⟩⟩
      simp only [show (7 : Int).toNat - 2 = 5 from rfl, jump_size, Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceLeDiff, not_false_eq_true, true_and, ite_true, not_true_eq_false, ite_false]
      refine ⟨assert_bin ((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1) ((rd _ 1 a).trans ra) (by rfl),
        assert_ptr ((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1) (read_check w hP at_ (j := 0) (by omega) rfl _), ?_⟩
      exact leaves_checks (b := 0) (n := 1) rfl rfl rfl rfl (Nat.le_refl _) rfl (pointer_out small hP at_ (by omega) _)
        (refs_cons.mpr ⟨ref_deref ((rd _ 2 a).trans ra), rfl⟩) rfl
    · simp only [downcastAdvice, lt, ite_false] at w ⊢
      have c0 := w.stack 0 _ rfl
      have c1 := w.stack 1 _ rfl
      refine ⟨0, (read_at m _ _ _ _ (s.ap + 0) (by omega)).trans c0, fun _ => ?_, fun h => absurd rfl h⟩
      refine ⟨assert_bin (((rd _ 1 a).trans ra).trans (congrArg some (sub_add_back _ _).symm))
          ((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1) (by rfl),
        assert_ptr ((read_at m _ _ _ _ (s.ap + 1) (by omega)).trans c1) (read_check w hP at_ (j := 0) (by omega) rfl _), ?_⟩
      refine .inl (leaves_checks (b := 1) (n := 1) rfl rfl ?_ rfl (Nat.le_refl _) rfl (pointer_out small hP at_ (by omega) _)
        rfl rfl)
      simp only [Exit.pc]

end HairyCairoSpec.Target
