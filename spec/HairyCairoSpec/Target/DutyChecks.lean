import HairyCairoSpec.Refine.Libfuncs.Divmod
import HairyCairoSpec.Refine.Libfuncs.Sqrt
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

/-- The code reads a range check through the pointer. -/
theorem holds_ptr {a : Advice} (w : a.Written m s.ap cur) (hp : rc.read m s = some P) (at_ : P.val + k = cur)
    {j n : Nat} {b : Bool} {x : Felt} {t : CellRef} (ht : t.read m s = some x) (hx : a.checks[j]? = some x)
    (hn : n = k + j := by rfl) : (atPtr t rc n b).Holds m s := by
  refine ⟨x, ht, ?_⟩
  simp only [atPtr, ResOperand.eval, hp, Option.bind_some]
  rw [addr_eq (by omega), Option.bind_some, ← w.checks j x hx]
  congr 1
  omega

/-- The returned pointer. -/
theorem pointer_here (small : cur < 2 ^ 64) (hp : rc.read m s = some P) (at_ : P.val + k = cur) (n : Nat) :
    (advance rc k n).eval m s = some [Felt.ofNat' (cur + n)] := by
  have value : P + Felt.ofInt (k + n) = Felt.ofNat' (cur + n) := by
    subst at_
    apply Fin.ext
    rw [← Int.natCast_add, Felt.ofInt_natCast, Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', Nat.add_mod_mod]
    congr 1
    omega
  simp [advance, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hp, value]

theorem next_here (small : cur < 2 ^ 64) (hp : rc.read m s = some P) (at_ : P.val + k = cur) :
    (rcNext rc k).eval m s = some [Felt.ofNat' (cur + 1)] :=
  pointer_here small hp at_ 1

/-- The outputs of an arm that returns the pointer first and makes no claim. -/
theorem outs_checks {a : Advice} {vals : List Sierra.Value} {b d n : Nat} {r : RefExpr} {rs : List RefExpr}
    {vs : List Sierra.Value} {base : Option (CellRef × Nat)} (len : a.stack.length ≤ d) (count : a.checks.length = n)
    (head : r.eval m s = some [Felt.ofNat' (cur + n)]) (rest : evalRefs m s rs = some vs) (fresh : a.fresh = none) :
    Outs m s base a cur (NoClaim vals) b (r :: rs) d :=
  ⟨len, _, refs_cons.mpr ⟨head, rest⟩, fun _ => by rw [count]; rfl, by simp [fresh], trivial⟩

/-- The exit `b` that returns the pointer behind `n` checks and then `rs`. -/
theorem leaves_checks {a : Advice} {vals : List Sierra.Value} {n d pc : Nat} {br : BranchImpl}
    {rs : List RefExpr} {vs : List Sierra.Value} (b : Nat) (head : (advance rc k n).eval m s = some [Felt.ofNat' (cur + n)])
    (rest : evalRefs m s rs = some vs) (hb : c.branches[b]? = some br := by rfl)
    (count : a.checks.length = n := by rfl) (fresh : a.fresh = none := by rfl) (hd : br.apChange = d := by rfl)
    (len : a.stack.length ≤ br.apChange := by exact Nat.le_of_ble_eq_true rfl)
    (out : br.outs = (advance rc k n :: rs).map (RefExpr.shift br.apChange) := by rfl)
    (hpc : pc = br.exit.pc s.pc c.size := by rfl) : Leaves c m s a cur (NoClaim vals) pc d :=
  hd ▸ (outs_checks len count head rest fresh).leaves rfl hb rfl out hpc

theorem ref_deref {c : CellRef} {x : Felt} (h : c.read m s = some x) : RefExpr.eval m s [.deref c] = some [x] := by
  simp [RefExpr.eval, CellExpr.eval, h]

/-- Values of field terms with constants, for `omega`. -/
theorem val_const {z : Int} (h0 : 0 ≤ z) (h1 : z < PRIME) : (Felt.ofInt z).val = z.toNat :=
  Felt.val_ofInt_of_nonneg h0 h1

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
  unfold_impl uintSafeDivmodImpl at h with ⟨⟨rc, k⟩, hrc, a, ha, b, hb, _, rfl⟩
  constructor
  · intro vals ap hpre _ _
    obtain ⟨p, x, y, rfl, hx, hy, pos⟩ := bounds _ hpre
    obtain ⟨bq, br, bd, -, -⟩ := divmod_facts hx hy pos
    have size : 5 ≤ codeSize (divmodCode rc k a b) :=
      Nat.le_trans (Nat.le_of_ble_eq_true rfl) (length_le_codeSize _)
    refine Advice.fits_checks size (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) ?_ (by simp) rfl rfl
    simp only [divmodAdvice, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) <;> assumption
  · intro m s vals cur hev hpre _ _ small ptr w
    obtain ⟨p, x, y, rfl, hx, hy, pos⟩ := bounds _ hpre
    obtain ⟨-, -, -, restore, product⟩ := divmod_facts hx hy pos
    simp only [refs_cons, cell_of ha, cell_of hb] at hev
    obtain ⟨-, ra, rb, -⟩ := hev
    obtain ⟨P, hP, at_⟩ := ptr _ _ rfl
    have c0 := w.tmp (k := 0) rfl
    have c1 := w.tmp (k := 1) rfl
    have c2 := w.tmp (k := 2) rfl
    have c3 := w.tmp (k := 3) rfl
    have c4 := w.tmp (k := 4) rfl
    refine .first (q := atPtr (tmp 4) rc k true) (holds_ptr w hP at_ (j := 0) c4 rfl) ?_
    exact walk_end (qs := [plus (tmp 0) (tmp 4) (.imm 1), diff (tmp 1) b (.deref (tmp 0)),
        atPtr (tmp 1) rc (k + 1) true, atPtr (tmp 3) rc (k + 2) true, times (tmp 2) b (.deref (tmp 3)) false,
        plus a (tmp 2) (.deref (tmp 4)) false])
      ⟨holds_plus c0 c4 rfl, holds_plus (rb.trans (congrArg some restore.symm)) c1 c0,
        holds_ptr w hP at_ (j := 1) c1 rfl, holds_ptr w hP at_ (j := 2) c3 rfl, holds_times c2 rb c3,
        holds_plus (ra.trans (congrArg some product.symm)) c2 c4, trivial⟩
      (leaves_checks 0 (pointer_here small hP at_ 3) (rs := [[.deref (tmp 3)], [.deref (tmp 4)]])
        (refs_cons.mpr ⟨ref_deref c3, refs_cons.mpr ⟨ref_deref c4, rfl⟩⟩))

/-! ## Addition -/

/-- A difference whose cell must be restored to `x`. -/
private theorem restored {a : CellRef} {x y : Felt} (h : a.read m s = some x) :
    a.read m s = some (x - y + y) := h.trans (congrArg some (sub_add_back x y).symm)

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
  unfold_impl smallOverflowingAddImpl at h with ⟨⟨rc, k⟩, hrc, a, ha, b, hb, _, rfl⟩
  obtain ⟨fix, lim⟩ := fix_val hL
  constructor
  · rintro _ ap ⟨p, x, y, rfl, hx, hy⟩ _ _
    have size : 3 ≤ codeSize (smallAddCode L rc k a b T) :=
      Nat.le_trans (Nat.le_of_ble_eq_true rfl) (length_le_codeSize _)
    simp only [smallAddAdvice]
    split <;> refine Advice.fits_checks size (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) ?_ (by simp) rfl rfl <;>
      simp only [List.mem_singleton, forall_eq, Felt.val_add, Felt.val_sub, fix, lim, PRIME_eq] <;> omega
  · rintro m s _ cur hev ⟨p, x, y, rfl, hx, hy⟩ _ _ small ptr w
    simp only [refs_cons, cell_of ha, cell_of hb] at hev
    obtain ⟨-, ra, rb, -⟩ := hev
    obtain ⟨P, hP, at_⟩ := ptr _ _ rfl
    by_cases lt : x.val + y.val < L
    · simp only [smallAddAdvice, lt, ite_true] at w ⊢
      have c1 := w.tmp (k := 1) rfl
      have c2 := w.tmp (k := 2) rfl
      refine .past 4 (a := tmp 0) (w.tmp rfl) (by decide) ?_
      exact walk_end (qs := [plus (tmp 2) a (.deref b), plus (tmp 1) (tmp 2) (.imm (2 ^ 128 - L)),
          atPtr (tmp 1) rc k])
        ⟨holds_plus c2 ra rb, holds_plus c1 c2 rfl, holds_ptr w hP at_ (j := 0) c1 rfl, trivial⟩
        (leaves_checks 0 (pointer_here small hP at_ 1) (rs := [[.deref (tmp 2)]]) (refs_cons.mpr ⟨ref_deref c2, rfl⟩))
    · simp only [smallAddAdvice, lt, ite_false] at w ⊢
      have c1 := w.tmp (k := 1) rfl
      have c2 := w.tmp (k := 2) rfl
      refine .zero (a := tmp 0) (w.tmp rfl) ?_
      exact walk_emit (qs := [plus (tmp 1) a (.deref b), diff (tmp 2) (tmp 1) (.imm L), atPtr (tmp 2) rc k])
        ⟨holds_plus c1 ra rb, holds_plus (restored c1) c2 rfl, holds_ptr w hP at_ (j := 0) c2 rfl, trivial⟩
        (.inl (leaves_checks 1 (pointer_here small hP at_ 1) (rs := [[.deref (tmp 2)]])
          (refs_cons.mpr ⟨ref_deref c2, rfl⟩)))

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
  unfold_impl u128OverflowingAddImpl at h with ⟨⟨rc, k⟩, hrc, a, ha, b, hb, _, rfl⟩
  constructor
  · rintro _ ap ⟨p, x, y, rfl, hx, hy⟩ _ _
    have size : 3 ≤ codeSize (u128AddCode rc k a b T) :=
      Nat.le_trans (Nat.le_of_ble_eq_true rfl) (length_le_codeSize _)
    simp only [u128AddAdvice]
    split <;> refine Advice.fits_checks size (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) ?_ (by simp) rfl rfl <;>
      simp only [List.mem_singleton, forall_eq, Felt.val_add, Felt.val_sub, val_two128, PRIME_eq] <;> omega
  · rintro m s _ cur hev ⟨p, x, y, rfl, hx, hy⟩ _ _ small ptr w
    simp only [refs_cons, cell_of ha, cell_of hb] at hev
    obtain ⟨-, ra, rb, -⟩ := hev
    obtain ⟨P, hP, at_⟩ := ptr _ _ rfl
    by_cases lt : x.val + y.val < 2 ^ 128
    · simp only [u128AddAdvice, lt, ite_true] at w ⊢
      have c1 := w.tmp (k := 1) rfl
      refine .first (q := plus (tmp 1) a (.deref b)) (holds_plus c1 ra rb) ?_
      refine .past 3 (a := tmp 0) (w.tmp rfl) (by decide) ?_
      exact walk_end (qs := [atPtr (tmp 1) rc k]) ⟨holds_ptr w hP at_ (j := 0) c1 rfl, trivial⟩
        (leaves_checks 0 (pointer_here small hP at_ 1) (rs := [[.deref (tmp 1)]]) (refs_cons.mpr ⟨ref_deref c1, rfl⟩))
    · simp only [u128AddAdvice, lt, ite_false] at w ⊢
      have c1 := w.tmp (k := 1) rfl
      have c2 := w.tmp (k := 2) rfl
      refine .first (q := plus (tmp 1) a (.deref b)) (holds_plus c1 ra rb) ?_
      refine .zero (a := tmp 0) (w.tmp rfl) ?_
      exact walk_emit (qs := [plus (tmp 1) (tmp 2) (.imm (2 ^ 128)), atPtr (tmp 2) rc k])
        ⟨holds_plus (restored c1) c2 rfl, holds_ptr w hP at_ (j := 0) c2 rfl, trivial⟩
        (.inl (leaves_checks 1 (pointer_here small hP at_ 1) (rs := [[.deref (tmp 2)]])
          (refs_cons.mpr ⟨ref_deref c2, rfl⟩)))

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
  unfold_impl uintOverflowingSubImpl at h with ⟨⟨rc, k⟩, hrc, a, ha, b, hb, _, rfl⟩
  constructor
  · rintro _ ap ⟨p, x, y, rfl, hx, hy⟩ _ _
    have size : 3 ≤ codeSize (subCode rc k a b T) :=
      Nat.le_trans (Nat.le_of_ble_eq_true rfl) (length_le_codeSize _)
    simp only [subAdvice]
    split <;> refine Advice.fits_checks size (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) ?_ (by simp) rfl rfl <;>
      simp only [List.mem_singleton, forall_eq, Felt.val_add, Felt.val_sub, val_two128, PRIME_eq] <;> omega
  · rintro m s _ cur hev ⟨p, x, y, rfl, hx, hy⟩ _ _ small ptr w
    simp only [refs_cons, cell_of ha, cell_of hb] at hev
    obtain ⟨-, ra, rb, -⟩ := hev
    obtain ⟨P, hP, at_⟩ := ptr _ _ rfl
    by_cases le : y.val ≤ x.val
    · simp only [subAdvice, le, ite_true] at w ⊢
      have c1 := w.tmp (k := 1) rfl
      refine .first (q := diff (tmp 1) a (.deref b)) (holds_diff c1 ra rb) ?_
      refine .past 3 (a := tmp 0) (w.tmp rfl) (by decide) ?_
      exact walk_end (qs := [atPtr (tmp 1) rc k]) ⟨holds_ptr w hP at_ (j := 0) c1 rfl, trivial⟩
        (leaves_checks 0 (pointer_here small hP at_ 1) (rs := [[.deref (tmp 1)]]) (refs_cons.mpr ⟨ref_deref c1, rfl⟩))
    · simp only [subAdvice, le, ite_false] at w ⊢
      have c1 := w.tmp (k := 1) rfl
      have c2 := w.tmp (k := 2) rfl
      refine .first (q := diff (tmp 1) a (.deref b)) (holds_diff c1 ra rb) ?_
      refine .zero (a := tmp 0) (w.tmp rfl) ?_
      obtain ⟨out, v, shown, eq⟩ : ∃ (out : RefExpr) (v : Sierra.Value), out.eval m s = some v ∧
          subOverflowOut L = out.shift 3 := by
        unfold subOverflowOut
        split
        · exact ⟨[.deref (tmp 2)], _, ref_deref c2, rfl⟩
        · exact ⟨[.binOp .add (tmp 1) (.imm L)], _, by simp [RefExpr.eval, CellExpr.eval, DerefOrImm.eval, c1]; rfl, rfl⟩
      exact walk_emit (qs := [plus (tmp 2) (tmp 1) (.imm (2 ^ 128)), atPtr (tmp 2) rc k])
        ⟨holds_plus c2 c1 rfl, holds_ptr w hP at_ (j := 0) c2 rfl, trivial⟩
        (.inl (leaves_checks 1 (pointer_here small hP at_ 1) (rs := [out]) (refs_cons.mpr ⟨shown, rfl⟩)
          (out := by rw [eq]; rfl)))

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
  unfold_impl downcastImpl at h with ⟨⟨rc, k⟩, hrc, a, ha, _, rfl⟩
  obtain ⟨fix, lim⟩ := fix_val (Nat.le_of_lt hL)
  constructor
  · intro vals ap hpre _ _
    obtain ⟨p, x, rfl, hx⟩ := bounds _ hpre
    have size : 2 ≤ codeSize (downcastCode rc k a L T) :=
      Nat.le_trans (Nat.le_of_ble_eq_true rfl) (length_le_codeSize _)
    simp only [downcastAdvice]
    split <;> refine Advice.fits_checks size (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) ?_ (by simp) rfl rfl <;>
      simp only [List.mem_singleton, forall_eq, Felt.val_add, Felt.val_sub, fix, lim, PRIME_eq] <;> omega
  · intro m s vals cur hev hpre _ _ small ptr w
    obtain ⟨p, x, rfl, hx⟩ := bounds _ hpre
    simp only [refs_cons, cell_of ha] at hev
    obtain ⟨-, ra, -⟩ := hev
    obtain ⟨P, hP, at_⟩ := ptr _ _ rfl
    by_cases lt : x.val < L
    · simp only [downcastAdvice, lt, ite_true] at w ⊢
      have c1 := w.tmp (k := 1) rfl
      refine .past 3 (a := tmp 0) (w.tmp rfl) (by decide) ?_
      exact walk_end (qs := [plus (tmp 1) a (.imm (2 ^ 128 - L)), atPtr (tmp 1) rc k])
        ⟨holds_plus c1 ra rfl, holds_ptr w hP at_ (j := 0) c1 rfl, trivial⟩
        (leaves_checks 0 (pointer_here small hP at_ 1) (rs := [[.deref a]]) (refs_cons.mpr ⟨ref_deref ra, rfl⟩))
    · simp only [downcastAdvice, lt, ite_false] at w ⊢
      have c1 := w.tmp (k := 1) rfl
      refine .zero (a := tmp 0) (w.tmp rfl) ?_
      exact walk_emit (qs := [diff (tmp 1) a (.imm L), atPtr (tmp 1) rc k])
        ⟨holds_plus (restored ra) c1 rfl, holds_ptr w hP at_ (j := 0) c1 rfl, trivial⟩
        (.inl (leaves_checks 1 (pointer_here small hP at_ 1) (rs := []) rfl))

end HairyCairoSpec.Target
