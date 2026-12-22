import HairyCairoSpec.Refine.Libfuncs.Bounded
import HairyCairoSpec.Refine.Libfuncs.Scalar
import HairyCairoSpec.Refine.Libfuncs.Uint
import HairyCairoSpec.Target.Duty

/-! # The local duty of the Boolean, branching and array libfuncs

HONEST ONLY.
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

variable {m : Memory} {s : Registers} {c : Compiled} {ins : List RefExpr}

/-! ## Booleans -/

/-- The intermediate values. -/
def boolAdvice (op : BoolOp) (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match op, vals with
  | .disj, [[a], [b]] => { stack := [a + b, a * b] }
  | .xor, [[a], [b]] => { stack := [a - b] }
  | _, _ => {}

theorem emit_size (qs : Checks) (d : Nat) : qs.length ≤ codeSize (qs.emit d) := by
  induction qs generalizing d with
  | nil => exact Nat.zero_le _
  | cons q qs ih =>
    have := ih (d + incApBy q.inc)
    have := (q.emit d).size_pos
    rw [Checks.emit, codeSize_cons, List.length_cons]
    omega

/-- `linear` succeeds only with a program of the length of its equations. -/
theorem linear_size {qs : Checks} {outs : List RefExpr} {rc : Option (CellRef × Nat)} {uses : Nat}
    (h : linear qs outs rc uses = some c) : qs.length ≤ c.size ∧ c.rcBase = rc := by
  simp only [linear] at h
  split at h <;> cases h
  refine ⟨?_, rfl⟩
  exact emit_size qs 0

theorem bool_serves {op : BoolOp} (h : boolBinaryImpl op ins = some c) :
    Serves c (boolBinary op).pre ins (boolAdvice op) NoClaim := by
  unfold boolBinaryImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, b, hb, h⟩ := h
  cases op <;> refine linear_serves h ?_ ?_
  · rintro _ ap ⟨x, y, rfl⟩ _ _; exact Advice.fits_nil _ ap
  · rintro m s _ cur hev ⟨x, y, rfl⟩ _ _ w
    simp only [refs_cons, cell_of ha, cell_of hb] at hev
    obtain ⟨hx, hy, -⟩ := hev
    refine ⟨Nat.zero_le _, trivial, [[bit x * bit y]], ?_, by simp, by simp [boolAdvice], trivial⟩
    simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hx, hy]
  · rintro _ ap ⟨x, y, rfl⟩ _ _; exact Advice.fits_stack (linear_size h).1 ap
  · rintro m s _ cur hev ⟨x, y, rfl⟩ _ _ w
    simp only [refs_cons, cell_of ha, cell_of hb] at hev
    obtain ⟨hx, hy, -⟩ := hev
    have t0 := w.tmp (k := 0) rfl
    have t1 := w.tmp (k := 1) rfl
    refine ⟨by simp [boolAdvice, Checks.emit, Check.emit, apIncs, plus, times, incApBy],
      ⟨holds_plus t0 hx hy, holds_times t1 hx hy, trivial⟩,
      [[bit x + bit y - bit x * bit y]], ?_, by simp, by simp [boolAdvice], trivial⟩
    simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, t0, t1]
  · rintro _ ap ⟨x, y, rfl⟩ _ _; exact Advice.fits_stack (linear_size h).1 ap
  · rintro m s _ cur hev ⟨x, y, rfl⟩ _ _ w
    simp only [refs_cons, cell_of ha, cell_of hb] at hev
    obtain ⟨hx, hy, -⟩ := hev
    have t0 := w.tmp (k := 0) rfl
    refine ⟨by simp [boolAdvice, Checks.emit, Check.emit, apIncs, Refine.diff, incApBy],
      ⟨holds_diff t0 hx hy, trivial⟩, [[(bit x - bit y) * (bit x - bit y)]], ?_, by simp, by simp [boolAdvice], trivial⟩
    simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, t0]

theorem boolNot_serves (h : boolNotImpl ins = some c) :
    Serves c boolNot.pre ins (fun _ _ => { stack := [1] }) NoClaim := by
  unfold boolNotImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  refine linear_serves h (fun _ ap _ _ _ => Advice.fits_stack (linear_size h).1 ap) ?_
  rintro m s _ cur hev ⟨x, rfl⟩ _ _ w
  simp only [refs_cons, cell_of ha] at hev
  have t0 := w.tmp (k := 0) rfl
  refine ⟨by simp [Checks.emit, Check.emit, apIncs, incApBy], ⟨⟨1, t0, by simp only [ResOperand.eval]; decide⟩, trivial⟩,
    [[1 - bit x]], ?_, by simp, by simp, trivial⟩
  simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, t0, hev.1]

/-! ## Constant operands -/

/-- Division by a constant is a division. -/
theorem feltOpConst_serves {k : Int} (h : feltOpConstImpl .div k ins = some c) :
    Serves c (feltOpConst .div k).pre ins (fun vals ap => divAdvice (vals ++ [[Felt.ofInt k]]) ap) NoClaim := by
  simp only [feltOpConstImpl, ite_eq_left] at h
  have g := feltDiv_serves h
  have last : ∀ {m s vals}, evalRefs m s ins = some vals →
      evalRefs m s (ins ++ [[.imm k]]) = some (vals ++ [[Felt.ofInt k]]) := by
    intro m s vals h
    exact mapM_append' h rfl
  constructor
  · intro vals ap hpre shape small
    exact g.fits _ ap hpre (by simp [shape]) small
  · intro m s vals cur hev hpre
    exact g.walks m s _ cur (last hev) hpre

/-! ## Comparisons -/

/-- The difference. -/
def eqAdvice (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [[a], [b]] => { stack := [a - b] }
  | _ => {}

theorem uintEq_serves {T : Int} (h : uintEqImpl T ins = some c) :
    Serves c uintEq.pre ins eqAdvice NoClaim := by
  unfold uintEqImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, b, hb, h⟩ := h
  split at h <;> cases h
  constructor
  · rintro _ ap ⟨x, y, rfl⟩ _ _
    refine Advice.fits_stack ?_ ap
    have := Instr.size_pos ⟨.assertEq a (.binOp .add ⟨.ap, 0⟩ b), true⟩
    simp only [Compiled.size, eqCode, codeSize_cons]
    show 1 ≤ _
    omega
  · rintro m s _ cur hev ⟨x, y, rfl⟩ _ _ _ _ w
    simp only [refs_cons, cell_of ha, operand_of hb] at hev
    obtain ⟨hx, hy, -⟩ := hev
    have cell : m s.ap = some (x - y) := w.stack 0 _ rfl
    have k2 : (4 : Int).toNat - 2 = 2 := rfl
    simp only [eqCode, Walk, k2]
    refine ⟨assert_bin (p := x - y) (q := y) ?_ ((read_at m _ _ _ _ s.ap (by omega)).trans cell)
      ((DerefOrImm.eval_congr (s := s) rfl rfl b).trans hy), x - y, (read_prev m _ _ _).trans cell, fun _ => ?_,
      fun _ => .inr ⟨by omega, ?_⟩⟩
    · rw [show Operation.add.apply (x - y) y = x from sub_add_back x y]
      exact (CellRef.read_congr (s := s) rfl rfl a).trans hx
    · refine .inl ⟨1, _, [], rfl, ?_, rfl, Nat.le_refl _, rfl, by simp, by simp [eqAdvice], trivial⟩
      simp only [Exit.pc, Nat.zero_add]
      rfl
    · rw [ite_eq_left (by decide)]
      refine ⟨by rw [jump_size]; exact Nat.le_refl _, 0, _, [], rfl, ?_, rfl, Nat.le_refl _, rfl, by simp, by simp [eqAdvice], trivial⟩
      simp only [Exit.pc, Compiled.size, codeSize_cons, jump_size, jnz_size]
      simp only [codeSize, List.map_nil, List.sum_nil]
      omega

/-- The difference from the bound. -/
def trimAdvice (t : Int) (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [[a]] => if t = 0 then {} else { stack := [a - Felt.ofInt t] }
  | _ => {}

theorem trim_serves {t T : Int} (h : trimImpl t T ins = some c) :
    Serves c (boundedTrim t).pre ins (trimAdvice t) NoClaim := by
  unfold trimImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  split at h
  case isFalse => cases h
  split at h <;> cases h
  · rename_i t0
    constructor
    · rintro _ ap ⟨x, rfl⟩ _ _
      simp only [trimAdvice, t0, ite_true]
      exact Advice.fits_nil _ ap
    · rintro m s _ cur hev ⟨x, rfl⟩ _ _ _ _ w
      simp only [refs_cons, cell_of ha] at hev
      have hx : ∀ pc, a.read m ⟨pc, s.ap + 0, s.fp⟩ = some x := fun _ => (CellRef.read_congr rfl rfl a).trans hev.1
      simp only [trimCode, t0, ite_true, trimAdvice, Walk]
      refine ⟨x, hx _, fun _ => ?_, fun _ => .inl ?_⟩
      · exact ⟨0, _, [], rfl, rfl, rfl, Nat.zero_le _, rfl, by simp, by simp, trivial⟩
      · exact ⟨1, _, [[x]], rfl, by simp [Exit.pc], rfl, Nat.zero_le _, evalRefs_single_deref.mpr ⟨x, hx _, rfl⟩,
          by simp, by simp, trivial⟩
  · rename_i t0
    have size : Instr.size ⟨.assertEq a (.binOp .add ⟨.ap, 0⟩ (.imm t)), true⟩ = 2 := rfl
    constructor
    · rintro _ ap ⟨x, rfl⟩ _ _
      simp only [trimAdvice, t0, ite_false]
      refine Advice.fits_stack ?_ ap
      simp only [Compiled.size, trimCode, t0, ite_false, codeSize_cons, size, List.length_singleton]
      omega
    · rintro m s _ cur hev ⟨x, rfl⟩ _ _ _ _ w
      simp only [refs_cons, cell_of ha] at hev
      simp only [trimAdvice, t0, ite_false] at w
      have cell : m s.ap = some (x - Felt.ofInt t) := w.stack 0 _ rfl
      simp only [trimCode, t0, ite_false, trimAdvice, Walk]
      refine ⟨assert_bin (p := x - Felt.ofInt t) (q := Felt.ofInt t) ?_ ((read_at m _ _ _ _ s.ap (by omega)).trans cell) rfl,
        x - Felt.ofInt t, (read_prev m _ _ _).trans cell, fun _ => ?_, fun _ => .inl ?_⟩
      · rw [show Operation.add.apply (x - Felt.ofInt t) (Felt.ofInt t) = x from sub_add_back ..]
        exact (CellRef.read_congr (s := s) rfl rfl a).trans hev.1
      · exact ⟨0, _, [], rfl, rfl, rfl, Nat.le_refl _, rfl, by simp, by simp, trivial⟩
      · exact ⟨1, _, [[x]], rfl, by simp [Exit.pc, size], rfl, Nat.le_refl _, evalRefs_single_deref.mpr ⟨x,
          (CellRef.read_shift (s := s) (t := ⟨_, s.ap + 1, s.fp⟩) rfl rfl a).trans hev.1, rfl⟩,
          by simp, by simp, trivial⟩

/-! ## Enums -/

theorem enumMatch2_serves {n a b : Nat} {T : Int} (h : enumMatch2Impl n a b T ins = some c) :
    Serves c (enumMatch2 n a b).pre ins (fun _ _ => {}) NoClaim := by
  unfold enumMatch2Impl at h
  split at h
  case h_2 => cases h
  rename_i cell inner
  simp only at h
  split at h <;> cases h
  constructor
  · exact fun _ ap _ _ _ => Advice.fits_nil _ ap
  · rintro m s _ cur hev ⟨sel, v, rfl, -, -⟩ _ _ _ _ _
    have hev := (refs_cons.mp hev).1
    simp only [RefExpr.eval, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, List.cons.injEq, CellExpr.eval] at hev
    obtain ⟨y, hx, w, hv, e₁, e₂⟩ := hev
    subst e₁ e₂
    have out : ∀ k pc, evalRefs m ⟨pc, s.ap + 0, s.fp⟩ [inner.drop k] = some [w.drop k] := fun k _ =>
      (evalRefs_congr (s := s) rfl rfl _).trans (evalRefs_cons.mpr ⟨_, [], mapM_drop k hv, rfl, rfl⟩)
    refine ⟨y, (CellRef.read_congr rfl rfl cell).trans hx, fun _ => ?_, fun _ => .inl ?_⟩
    · exact ⟨0, _, _, rfl, rfl, rfl, Nat.zero_le _, out _ _, by simp, by simp, trivial⟩
    · exact ⟨1, _, _, rfl, by simp [Exit.pc], rfl, Nat.zero_le _, out _ _, by simp, by simp, trivial⟩

/-! ## Arrays -/

private theorem pair_eval {x y : CellExpr} {p q : Felt} (hx : x.eval m s = some p) (hy : y.eval m s = some q) :
    evalRefs m s [[x, y]] = some [[p, q]] := by
  simp [evalRefs, RefExpr.eval, hx, hy]

/-- The window of the new array. -/
def newAdvice (_ : List Sierra.Value) (ap : Nat) : Advice :=
  { stack := [Felt.ofNat' (heapAt ap)], fresh := some (Felt.ofNat' (heapAt ap)) }

theorem arrayNew_serves (h : arrayNewImpl ins = some c) :
    Serves c Sierra.arrayNew.pre ins newAdvice NoClaim := by
  unfold arrayNewImpl at h
  split at h <;> cases h
  have size : Instr.size arrayNewInstr = 2 := rfl
  constructor
  · intro _ ap _ _ _
    exact ⟨by simp [newAdvice, Compiled.size, codeSize, size], Nat.zero_le _, Nat.zero_le _, by simp [newAdvice], fun _ => rfl,
      fun p h => by cases h; exact ⟨rfl, Nat.one_pos, rfl⟩⟩
  · intro m s vals cur _ _ _ _ _ _ w
    have cell : m s.ap = some (Felt.ofNat' (heapAt s.ap)) := w.stack 0 _ rfl
    refine ⟨⟨by omega, by omega⟩, 0, _, [[Felt.ofNat' (heapAt s.ap), Felt.ofNat' (heapAt s.ap)]], rfl, rfl, rfl, Nat.le_refl _, ?_,
      by simp, fun p h => by cases h; rfl, trivial⟩
    exact pair_eval ((read_prev m _ s.ap s.fp).trans cell) ((read_prev m _ s.ap s.fp).trans cell)

/-- The element at the end of the array. -/
def appendAdvice (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [[_, e], v] => { heap := (e.val, v) }
  | _ => {}

private theorem append_walk {K : Nat → Nat → Prop} {ce : CellRef} {p : Felt} (hp : ce.read m s = some p) :
    ∀ {cells : List CellRef} {v : List Felt} {elem : RefExpr} {ke o : Nat}, elem.derefCells = some cells →
      elem.eval m s = some v → (∀ k x, v[k]? = some x → m (p.val + (ke + k)) = some x) →
      K (s.pc + (o + cells.length)) 0 → Walk m s K (arrayAppendCode ce ke cells) 0 o 0
  | [], v, elem, ke, o, _, _, _, h => by simpa [arrayAppendCode, Walk] using h
  | c :: cs, v, elem, ke, o, he, hv, hm, h => by
    cases elem with
    | nil => cases he
    | cons e elem =>
      simp only [RefExpr.derefCells, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, List.cons.injEq] at he
      obtain ⟨c', hc, cs', hcs, rfl, rfl⟩ := he
      split at hc <;> cases hc
      simp only [RefExpr.eval, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, CellExpr.eval] at hv
      obtain ⟨x, hx, xs, hxs, rfl⟩ := hv
      have code : arrayAppendCode ce ke (c' :: cs') =
          ⟨.assertEq c' (.doubleDeref ce ke), false⟩ :: arrayAppendCode ce (ke + 1) cs' := by
        simp only [arrayAppendCode, List.mapIdx_cons]
        congr 2
        funext i c
        rw [show ((ke : Nat) : Int) + ((i + 1 : Nat) : Int) = ((ke + 1 : Nat) : Int) + (i : Nat) by omega]
      rw [code]
      refine ⟨⟨x, (CellRef.read_congr rfl rfl c').trans hx, ?_⟩, append_walk hp hcs hxs (fun k y hy => ?_) ?_⟩
      · have := hm 0 x rfl
        simp only [ResOperand.eval, (CellRef.read_congr (s := s) (t := ⟨s.pc + o, s.ap + 0, s.fp⟩) rfl rfl ce).trans hp, Option.bind_some]
        rw [addr_eq (by omega), Option.bind_some, ← this]
        congr 1
      · have := hm (k + 1) y (by simpa using hy)
        rwa [show ke + 1 + k = ke + (k + 1) by omega]
      · rw [List.length_cons] at h
        rwa [show o + Instr.size ⟨.assertEq c' (.doubleDeref ce ke), false⟩ + cs'.length = o + (cs'.length + 1) by
          rw [show Instr.size _ = 1 from rfl]; omega]

theorem arrayAppend_serves (h : arrayAppendImpl ins = some c) :
    Serves c Sierra.arrayAppend.pre ins appendAdvice NoClaim := by
  unfold arrayAppendImpl at h
  split at h
  case h_2 => cases h
  rename_i es ee elem
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨cs, ks⟩, h1, ⟨ce, ke⟩, h2, cells, h3, h⟩ := h
  split at h <;> cases h
  have size := arrayAppendCode_size ce ke cells
  constructor
  · rintro _ ap ⟨a, b, v, rfl⟩ shape _
    have len : v.length = elem.length := by simpa using shape
    have : cells.length = elem.length := mapM_length h3
    exact ⟨Nat.zero_le _, Nat.zero_le _, by simp only [appendAdvice, Compiled.size, size]; omega, by simp [appendAdvice],
      fun _ => rfl, by simp [appendAdvice]⟩
  · rintro m s _ cur hev ⟨a, b, v, rfl⟩ _ _ _ _ w
    simp only [refs_cons] at hev
    obtain ⟨pair, elt, -⟩ := hev
    have split : RefExpr.eval m s [es] = some [a] ∧ RefExpr.eval m s [ee] = some [b] := by
      simp only [RefExpr.eval, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, List.cons.injEq] at pair ⊢
      obtain ⟨x, hx, _, ⟨y, hy, _, rfl, rfl⟩, e₁, e₂⟩ := pair
      simp only [List.cons.injEq, and_true] at e₂
      subst e₁ e₂
      exact ⟨⟨_, hx, _, rfl, rfl, rfl⟩, ⟨_, hy, _, rfl, rfl, rfl⟩⟩
    obtain ⟨p, hp, e⟩ := RefExpr.eval_asBuffer h2 split.2
    obtain ⟨q, hq, e'⟩ := RefExpr.eval_asBuffer h1 split.1
    simp only [List.cons.injEq, and_true] at e e'
    have len : v.length = cells.length := derefCells_eval h3 elt
    refine append_walk hp h3 elt ?_ ?_
    · intro k x hk
      have cell := w.heap k x hk
      have lt := (List.getElem?_eq_some_iff.mp hk).1
      have offset : (ke : Int) + k < 2 ^ 15 := by
        have : (⟨.assertEq cells[k] (.doubleDeref ce (ke + k)), false⟩ : Instr) ∈ arrayAppendCode ce ke cells :=
          List.mem_mapIdx.mpr ⟨k, by omega, rfl⟩
        have := List.all_eq_true.mp ‹_› _ this
        simp only [Instr.valid, Instr.rawOffsets, ResOperand.desc, offsetOk, Bool.and_eq_true, List.all_eq_true,
          decide_eq_true_eq] at this
        have := (this.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2
        omega
      have far : 2 ^ 32 ≤ b.val := by
        rcases w.high with h | h
        · simp only [appendAdvice] at h; simp [h] at hk
        · exact h.1
      have kv : (Felt.ofInt (ke : Int)).val = ke := by
        rw [Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega), Int.toNat_natCast]
      have value := congrArg Fin.val e
      rw [Felt.val_add, kv] at value
      have := p.isLt
      simp only [PRIME_eq] at *
      rw [← cell]
      congr 1
      simp only [appendAdvice]
      omega
    · refine ⟨0, _, [[a, b + Felt.ofInt cells.length]], rfl, by simp [Exit.pc, Compiled.size, size], rfl, Nat.zero_le _, ?_,
        by simp, by simp [appendAdvice], trivial⟩
      have r1 := bufExpr_eval (k := ks) ((CellRef.read_congr (s := s) (t := ⟨s.pc + (0 + cells.length), s.ap + 0, s.fp⟩) rfl rfl cs).trans hq)
      have r2 := bufExpr_eval (k := ke + cells.length) ((CellRef.read_congr (s := s) (t := ⟨s.pc + (0 + cells.length), s.ap + 0, s.fp⟩) rfl rfl ce).trans hp)
      rw [Felt.ofInt_add_nat, ← Felt.ofInt_natCast cells.length, ← Felt.add_assoc', ← e] at r2
      rw [← e'] at r1
      exact pair_eval r1 r2

end HairyCairoSpec.Target
