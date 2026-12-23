import HairyCairoSpec.Refine.Exec
import HairyCairoSpec.Sierra.Libfuncs.Mem

/-! # `rename`, `dup`, `drop`, `store_temp`

Upstream: `cairo-lang-sierra-to-casm-2.22.0/src/invocations/misc.rs` (`build_identity`,
`build_dup`, `build_drop`) and `mem.rs` (`build_store_temp`, `get_store_instructions`).
The first three only change references. `store_temp<T>` writes each cell of its argument to
`[ap]` with `ap++`, shifting the remaining cells by the `ap` change so far; a deferred
subtraction `a - b` is stored as `a = [ap] + b`.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- `rename<T>` (upstream `build_identity`). -/
def renameImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => some ⟨[], [⟨.fallthrough, 0, 0, [r]⟩], 0, none⟩
  | _ => none

/-- `dup<T>`. -/
def dupImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => some ⟨[], [⟨.fallthrough, 0, 0, [r, r]⟩], 0, none⟩
  | _ => none

/-- `drop<T>`. -/
def dropImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [_] => some ⟨[], [⟨.fallthrough, 0, 0, []⟩], 0, none⟩
  | _ => none

theorem renameImpl_sound {ins : List RefExpr} {c : Compiled} (h : renameImpl ins = some c) :
    c.Implements identity ins := by
  unfold renameImpl at h; split at h
  · cases h; apply implements_of_noCode
    intro mem s vals hvals _
    exact ⟨vals, hvals, rfl, by
      obtain ⟨v, vs, _, hvs, rfl⟩ := evalRefs_cons.mp hvals
      cases hvs; exact ⟨v, rfl, rfl⟩⟩
  · cases h

theorem dupImpl_sound {ins : List RefExpr} {c : Compiled} (h : dupImpl ins = some c) :
    c.Implements duplicate ins := by
  unfold dupImpl at h; split at h
  · cases h; apply implements_of_noCode
    intro mem s vals hvals _
    obtain ⟨v, vs, hv, hvs, rfl⟩ := evalRefs_cons.mp hvals
    cases hvs
    refine ⟨[v, v], ?_, rfl, v, rfl, rfl⟩
    simp [evalRefs, List.mapM_cons, hv]
  · cases h

theorem dropImpl_sound {ins : List RefExpr} {c : Compiled} (h : dropImpl ins = some c) :
    c.Implements dropValue ins := by
  unfold dropImpl at h; split at h
  · cases h; apply implements_of_noCode
    intro mem s vals hvals hpre
    exact ⟨[], rfl, rfl, hpre, rfl⟩
  · cases h

/-! ## `store_temp` -/

/-- The instruction storing one (already shifted) cell expression at `[ap]`. -/
def storeCellInstr : CellExpr → Option Instr
  | .deref c => some ⟨.assertEq ⟨.ap, 0⟩ (.deref c), true⟩
  | .doubleDeref c k => some ⟨.assertEq ⟨.ap, 0⟩ (.doubleDeref c k), true⟩
  | .imm v => some ⟨.assertEq ⟨.ap, 0⟩ (.imm v), true⟩
  | .binOp .add a b => some ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add a b), true⟩
  | .binOp .mul a b => some ⟨.assertEq ⟨.ap, 0⟩ (.binOp .mul a b), true⟩
  | .binOp .sub a b => some ⟨.assertEq a (.binOp .add ⟨.ap, 0⟩ b), true⟩
  | .binOp .div a b =>
    if validDivisor b then some ⟨.assertEq a (.binOp .mul ⟨.ap, 0⟩ b), true⟩ else none

/-- Stores the cells in order; `d` cells were stored before. -/
def storeCells : Nat → List CellExpr → Option (List Instr)
  | _, [] => some []
  | d, e :: es => do
    let i ← storeCellInstr (e.shift d)
    let is ← storeCells (d + 1) es
    pure (i :: is)

/-- `[ap - n], ..., [ap - 1]`. -/
def stackRef (n : Nat) : RefExpr :=
  (List.range n).map fun (i : Nat) => .deref ⟨.ap, (i : Int) - (n : Int)⟩

/-- `store_temp<T>`. -/
def storeTempImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => do
    let code ← storeCells 0 r
    if code.all Instr.valid then
      some ⟨code, [⟨.fallthrough, r.length, r.length, [stackRef r.length]⟩], 0, none⟩
    else none
  | _ => none

theorem Felt.add_sub_cancel (y b : Felt) : (y + b) - b = y := by
  apply Fin.ext
  rw [Felt.val_sub, Felt.val_add]
  have := y.isLt; have := b.isLt
  simp only [PRIME_eq] at *
  omega

/-- One stored cell: `[ap]` gets the value, and the registers move as `ap++` says. -/
theorem storeCellInstr_sem {e : CellExpr} {i : Instr} {mem : Memory} {s t : Registers}
    (h : storeCellInstr e = some i) (hs : i.Sem mem s t)
    {v : Felt} (hv : e.eval mem s = some v) :
    (∃ y, mem s.ap = some y ∧ e.eval mem s = some y) ∧
      t.pc = s.pc + i.size ∧ t.ap = s.ap + 1 ∧ t.fp = s.fp := by
  cases e with
  | deref c =>
    cases h; obtain ⟨⟨x, hx, hr⟩, hpc, hap, hfp⟩ := hs
    rw [CellRef.read_ap0] at hx
    exact ⟨⟨x, hx, hr⟩, hpc, hap, hfp⟩
  | doubleDeref c k =>
    cases h; obtain ⟨⟨x, hx, hr⟩, hpc, hap, hfp⟩ := hs
    rw [CellRef.read_ap0] at hx
    exact ⟨⟨x, hx, hr⟩, hpc, hap, hfp⟩
  | imm v =>
    cases h; obtain ⟨⟨x, hx, hr⟩, hpc, hap, hfp⟩ := hs
    rw [CellRef.read_ap0] at hx
    exact ⟨⟨x, hx, hr⟩, hpc, hap, hfp⟩
  | binOp op a b =>
    cases op with
    | add =>
      cases h; obtain ⟨⟨x, hx, hr⟩, hpc, hap, hfp⟩ := hs
      rw [CellRef.read_ap0] at hx
      refine ⟨⟨x, hx, ?_⟩, hpc, hap, hfp⟩
      simpa [ResOperand.eval, CellExpr.eval, Operation.apply] using hr
    | mul =>
      cases h; obtain ⟨⟨x, hx, hr⟩, hpc, hap, hfp⟩ := hs
      rw [CellRef.read_ap0] at hx
      refine ⟨⟨x, hx, ?_⟩, hpc, hap, hfp⟩
      simpa [ResOperand.eval, CellExpr.eval, Operation.apply] using hr
    | sub =>
      cases h; obtain ⟨⟨x, hx, hr⟩, hpc, hap, hfp⟩ := hs
      simp only [ResOperand.eval, CellRef.read_ap0, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at hr
      obtain ⟨y, hy, bv, hb, hxy⟩ := hr
      refine ⟨⟨y, hy, ?_⟩, hpc, hap, hfp⟩
      simp only [CellExpr.eval, hx, hb, Option.bind_some, Option.map_some, Option.some.injEq]
      rw [← hxy]; exact Felt.add_sub_cancel y bv
    | div =>
      simp only [storeCellInstr] at h
      split at h
      · cases h; obtain ⟨⟨x, hx, hr⟩, hpc, hap, hfp⟩ := hs
        simp only [ResOperand.eval, Operation.apply, CellRef.read_ap0, Option.bind_eq_some_iff,
          Option.map_eq_some_iff] at hr
        obtain ⟨y, hy, bv, hb, hxy⟩ := hr
        rw [← hxy] at hx
        obtain rfl := CellExpr.div_eq_of_mul hx hb hv
        exact ⟨⟨y, hy, hv⟩, hpc, hap, hfp⟩
      · cases h

theorem storeCells_length {d : Nat} {es : List CellExpr} {code : List Instr}
    (h : storeCells d es = some code) : code.length = es.length := by
  induction es generalizing d code with
  | nil => cases h; rfl
  | cons e es ih =>
    simp only [storeCells, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨i, _, is, his, rfl⟩ := h
    simp [ih his]

/-- The run of a sequence of stores. `s₀` is the state the expressions are relative to; `d`
cells have been stored since. -/
theorem storeCells_run {mem : Memory} {base total : Nat} {s₀ : Registers} :
    ∀ {d : Nat} {es : List CellExpr} {code : List Instr} {s u : Registers} {n : Nat}
      {vs : List Felt},
    storeCells d es = some code → code.all Instr.valid = true →
    base ≤ s.pc → s.pc + codeSize code = base + total →
    s.ap = s₀.ap + d → s.fp = s₀.fp → Loaded mem s.pc (wordsOf code) →
    es.mapM (CellExpr.eval mem s₀) = some vs →
    RunIn mem (InRange base total) n s u → ¬ InRange base total u.pc →
    u.pc = s.pc + codeSize code ∧ u.ap = s.ap + es.length ∧ u.fp = s.fp ∧ n = es.length ∧
      ∀ i (h : i < vs.length), mem (s.ap + i) = some vs[i] := by
  intro d es
  induction es generalizing d with
  | nil =>
    intro code s u n vs hc _ hb he _ _ _ hvs hrun hout
    cases hc; cases hvs
    have : ¬ InRange base total s.pc := by simp [InRange, codeSize] at he ⊢; omega
    obtain ⟨rfl, rfl⟩ := hrun.stop this
    simp [codeSize]
  | cons e es ih =>
    intro code s u n vs hc hv hb he hap hfp hl hvs hrun hout
    simp only [storeCells, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hc
    obtain ⟨i, hi, is, his, rfl⟩ := hc
    simp only [List.all_cons, Bool.and_eq_true] at hv
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hvs
    obtain ⟨v, hev, vs', hvs', rfl⟩ := hvs
    have hsz := i.size_pos
    rw [codeSize_cons] at he
    have hin : InRange base total s.pc := ⟨hb, by omega⟩
    obtain ⟨hl₁, hl₂⟩ := loaded_cons.mp hl
    obtain ⟨t, m, rfl, hsem, hrest⟩ := hrun.stepAt hin hout hv.1 hl₁
    obtain ⟨⟨y, hy, hey⟩, hpc, hap', hfp'⟩ := storeCellInstr_sem hi hsem
      (v := v) (by rw [CellExpr.eval_shift (s := s₀) hap hfp]; exact hev)
    rw [CellExpr.eval_shift (s := s₀) (by omega) (by omega)] at hey
    rw [hev, Option.some.injEq] at hey
    subst hey
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih his hv.2 (by omega) (by omega) (by omega) (by omega)
      (hpc ▸ hl₂) hvs' hrest hout
    refine ⟨by rw [h1, hpc, codeSize_cons]; omega, by simp [h2, hap']; omega,
      by rw [h3, hfp'], by simp [h4], ?_⟩
    intro j hj
    cases j with
    | zero => simpa using hy
    | succ j =>
      have := h5 j (by simpa using hj)
      rw [hap'] at this
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {vs : List β}, l.mapM f = some vs → vs.length = l.length
  | [], vs, h => by cases h; rfl
  | a :: l, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, ws, hws, rfl⟩ := h
    simp [mapM_length hws]

theorem mapM_range' {β : Type} {f : Nat → Option β} :
    ∀ {vs : List β} {s : Nat}, (∀ i (hi : i < vs.length), f (s + i) = some vs[i]) →
      (List.range' s vs.length).mapM f = some vs
  | [], _, _ => rfl
  | v :: vs, s, h => by
    rw [List.length_cons, List.range'_succ, List.mapM_cons]
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have ih := mapM_range' (vs := vs) (s := s + 1) (fun i hi => by
      have := h (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
    simp [h0, ih]

/-- The stack reference `[ap - n], ..., [ap - 1]` reads the `n` cells below `ap`. -/
theorem stackRef_eval {mem : Memory} {u : Registers} {a : Nat} {vs : List Felt}
    (hap : u.ap = a + vs.length)
    (h : ∀ i (hi : i < vs.length), mem (a + i) = some vs[i]) :
    (stackRef vs.length).eval mem u = some vs := by
  unfold stackRef RefExpr.eval
  rw [List.mapM_map, List.range_eq_range']
  apply mapM_range'
  intro i hi
  simp only [Function.comp, CellExpr.eval, CellRef.read, CellRef.addr, Registers.base,
    Nat.zero_add]
  rw [addr_eq (by omega)]
  have : ((u.ap : Int) + ((i : Int) - (vs.length : Int))).toNat = a + i := by omega
  simp [this, h i hi]

theorem storeTempImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : storeTempImpl ins = some c) : c.Implements identity ins := by
  unfold storeTempImpl at h
  split at h
  · rename_i r
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨code, hcode, h⟩ := h
    split at h
    · rename_i hvalid
      cases h
      intro mem s u n vals hs hrun hout
      obtain ⟨v, vs', hv, hvs', rfl⟩ := evalRefs_cons.mp hs.inputs
      cases hvs'
      have hlen : v.length = r.length := mapM_length hv
      obtain ⟨hpc, hap, hfp, hn, hmem⟩ := storeCells_run (s₀ := s) (base := s.pc)
        (total := codeSize code) hcode hvalid (Nat.le_refl _) rfl (by simp) rfl hs.loaded hv
        hrun hout
      refine ⟨0, [v], _, rfl, by simp [Exit.pc, Compiled.size, hpc], by simp [hap], hfp,
        by simp [hn], ?_, rfl, v, rfl, rfl⟩
      have := stackRef_eval (mem := mem) (u := u) (a := s.ap) (vs := v) (by rw [hap, hlen])
        hmem
      rw [hlen] at this
      simp [evalRefs, this]
    · cases h
  · cases h

end HairyCairoSpec.Refine
