import HairyCairoSpec.Refine.Env
import HairyCairoSpec.Sierra.Libfuncs.Locals
import HairyCairoSpec.Sierra.Libfuncs.Gas

/-! # Reference-only libfuncs, structs, locals and `redeposit_gas`

Upstream: `cairo-lang-sierra-to-casm-2.19.6/src/invocations/`:
* `misc.rs` `build_identity` (every `ToFelt252`, `upcast`, `unwrap_non_zero`, …) and
  `build_update_ap_tracking` (`revoke/disable/enable_ap_tracking`): no code, outputs = inputs;
* `structure.rs`: `struct_construct` concatenates the members' cells, `struct_deconstruct` and
  `struct_snapshot_deconstruct` split them by the members' sizes (no code);
* `mem.rs`: `alloc_local<T>` returns `[fp + slot] .. [fp + slot + n - 1]` (no code), `store_local`
  writes each cell to the local with `get_store_instructions` (no `ap++`: the destination is
  `fp`-based), `finalize_locals` is `ap += n`;
* `gas.rs` `build_calculate_unspent_gas` without a cost-table fetch: `redeposit_gas` returns the
  reference `[gas] + k` (`[gas]` itself when `k = 0`, `CellExpression::add_with_const`).

The slot of a local and the amounts of `finalize_locals` and `redeposit_gas` come from upstream's
frame state and gas metadata, which the checker does not recompute; every value is proved sound
and byte or reference equality with the program pins it.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-! ## No code: passthrough and structs -/

/-- `build_identity`: outputs are the inputs. -/
def passthroughImpl (ins : List RefExpr) : Option Compiled :=
  some ⟨[], [⟨.fallthrough, 0, 0, ins⟩], 0, none⟩

theorem passthroughImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : passthroughImpl ins = some c) : c.Implements passthrough ins := by
  cases h; apply implements_of_noCode
  intro mem s vals hvals _
  exact ⟨vals, hvals, rfl, rfl⟩

/-- `struct_construct`: one reference holding every member's cells. -/
def structConstructImpl (ins : List RefExpr) : Option Compiled :=
  some ⟨[], [⟨.fallthrough, 0, 0, [ins.flatten]⟩], 0, none⟩

theorem structConstructImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : structConstructImpl ins = some c) : c.Implements structConstruct ins := by
  cases h; apply implements_of_noCode
  intro mem s vals hvals _
  refine ⟨[vals.flatten], ?_, rfl, rfl⟩
  simp [evalRefs, eval_flatten hvals]

/-- Splitting the reference splits its value. -/
theorem eval_splitBy {mem : Memory} {s : Registers} :
    ∀ {sizes : List Nat} {r : RefExpr} {v : Value}, r.eval mem s = some v →
      evalRefs mem s (splitBy sizes r) = some (splitBy sizes v)
  | [], _, _, _ => rfl
  | n :: ns, r, v, h => by
    have hsplit : ∀ {l : List CellExpr} {w : List Felt}, l.mapM (CellExpr.eval mem s) = some w →
        ∀ k, (l.take k).mapM (CellExpr.eval mem s) = some (w.take k) ∧
          (l.drop k).mapM (CellExpr.eval mem s) = some (w.drop k) := by
      intro l
      induction l with
      | nil => intro w hw k; cases hw; simp
      | cons e l ih =>
        intro w hw k
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at hw
        obtain ⟨x, hx, w', hw', rfl⟩ := hw
        cases k with
        | zero => simp [hx, hw']
        | succ k =>
          obtain ⟨h1, h2⟩ := ih hw' k
          simp [List.mapM_cons, hx, h1, h2]
    obtain ⟨h1, h2⟩ := hsplit h n
    simp only [splitBy]
    exact evalRefs_cons.mpr ⟨_, _, h1, eval_splitBy h2, rfl⟩

/-- `struct_deconstruct` with member sizes `sizes`; the reference must have their total size. -/
def structDeconstructImpl (sizes : List Nat) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => if r.length = sizes.sum then some ⟨[], [⟨.fallthrough, 0, 0, splitBy sizes r⟩], 0, none⟩
    else none
  | _ => none

theorem structDeconstructImpl_sound {sizes : List Nat} {ins : List RefExpr} {c : Compiled}
    (h : structDeconstructImpl sizes ins = some c) : c.Implements (structDeconstruct sizes) ins := by
  unfold structDeconstructImpl at h
  split at h
  · rename_i r
    split at h
    · cases h; apply implements_of_noCode
      intro mem s vals hvals _
      obtain ⟨v, vs, hv, hvs, rfl⟩ := evalRefs_cons.mp hvals
      cases hvs
      exact ⟨splitBy sizes v, eval_splitBy hv, rfl, v, rfl, rfl⟩
    · cases h
  · cases h

/-! ## Locals -/

/-- `[fp + slot] .. [fp + slot + n - 1]`. -/
def localCells (slot n : Nat) : RefExpr :=
  (List.range n).map fun (i : Nat) => .deref ⟨.fp, (slot : Int) + (i : Int)⟩

/-- `alloc_local<T>` for a type of `n` cells at frame slot `slot`. -/
def allocLocalImpl (slot n : Nat) (ins : List RefExpr) : Option Compiled :=
  if ins = [] then some ⟨[], [⟨.fallthrough, 0, 0, [localCells slot n]⟩], 0, none⟩ else none

theorem localCells_eval {mem : Memory} {s : Registers} (htotal : ∀ a, (mem a).isSome)
    (slot n : Nat) : ∃ v, (localCells slot n).eval mem s = some v ∧ v.length = n := by
  have : ∀ (l : List Nat), ∃ v, (l.map fun (i : Nat) =>
      CellExpr.deref ⟨.fp, (slot : Int) + (i : Int)⟩).mapM (CellExpr.eval mem s) = some v ∧
      v.length = l.length := by
    intro l
    induction l with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons i l ih =>
      obtain ⟨v, hv, hl⟩ := ih
      have hs := htotal (s.fp + (slot + i))
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
      refine ⟨x :: v, ?_, by simp [hl]⟩
      have hr : CellExpr.eval mem s (.deref ⟨.fp, (slot : Int) + (i : Int)⟩) = some x := by
        simp only [CellExpr.eval, CellRef.read, CellRef.addr, Registers.base]
        rw [addr_eq (by omega)]
        have e : ((s.fp : Int) + ((slot : Int) + (i : Int))).toNat = s.fp + (slot + i) := by omega
        rw [e]; simpa using hx
      rw [List.map_cons, List.mapM_cons, hr, hv]; rfl
  obtain ⟨v, hv, hl⟩ := this (List.range n)
  exact ⟨v, hv, by simpa using hl⟩

theorem allocLocalImpl_sound {slot n : Nat} {ins : List RefExpr} {c : Compiled}
    (h : allocLocalImpl slot n ins = some c) : c.Implements (allocLocal n) ins := by
  unfold allocLocalImpl at h
  split at h
  · rename_i hins; subst hins; cases h
    intro mem s t k vals hs hrun _
    have hout : ¬ InRange s.pc (Compiled.size ⟨[], [⟨.fallthrough, 0, 0, [localCells slot n]⟩], 0, none⟩)
        s.pc := by simp [InRange, Compiled.size, codeSize_nil]
    obtain ⟨v, hv, hl⟩ := localCells_eval hs.total (s := s) slot n
    have hvals : vals = [] := by have := hs.inputs; cases this; rfl
    subst hvals
    obtain ⟨rfl, rfl⟩ := hrun.stop hout
    exact ⟨0, [v], _, rfl, by simp [Exit.pc, Compiled.size, codeSize_nil], by simp, rfl, rfl,
      by simp [evalRefs, hv], rfl, rfl, v, rfl, hl⟩
  · cases h

/-- The instruction storing one cell expression into the local cell `d` (no `ap++`). -/
def storeLocalCellInstr (d : CellRef) : CellExpr → Option Instr
  | .deref c => some ⟨.assertEq d (.deref c), false⟩
  | .doubleDeref c k => some ⟨.assertEq d (.doubleDeref c k), false⟩
  | .imm v => some ⟨.assertEq d (.imm v), false⟩
  | .binOp .add a b => some ⟨.assertEq d (.binOp .add a b), false⟩
  | .binOp .mul a b => some ⟨.assertEq d (.binOp .mul a b), false⟩
  | .binOp .sub a b => some ⟨.assertEq a (.binOp .add d b), false⟩
  | .binOp .div a b =>
    if validDivisor b then some ⟨.assertEq a (.binOp .mul d b), false⟩ else none

/-- Stores each cell expression into the matching local cell. -/
def storeLocalCells : List CellRef → List CellExpr → Option (List Instr)
  | [], [] => some []
  | d :: ds, e :: es => do
    let i ← storeLocalCellInstr d e
    let is ← storeLocalCells ds es
    pure (i :: is)
  | _, _ => none

/-- The local cells of a reference: each must be `[fp + o]`. -/
def RefExpr.asFpCells (r : RefExpr) : Option (List CellRef) :=
  r.mapM fun
    | .deref c => if c.register = .fp then some c else none
    | _ => none

theorem storeLocalCellInstr_sem {d : CellRef} {e : CellExpr} {i : Instr} {mem : Memory}
    {s t : Registers} (h : storeLocalCellInstr d e = some i) (hs : i.Sem mem s t)
    {v : Felt} (hv : e.eval mem s = some v) :
    (∃ y, d.read mem s = some y ∧ e.eval mem s = some y) ∧
      t.pc = s.pc + i.size ∧ t.ap = s.ap ∧ t.fp = s.fp := by
  cases e with
  | deref c =>
    cases h; obtain ⟨⟨x, hx, hr⟩, hpc, hap, hfp⟩ := hs
    exact ⟨⟨x, hx, hr⟩, hpc, by simpa [incApBy] using hap, hfp⟩
  | doubleDeref c k =>
    cases h; obtain ⟨⟨x, hx, hr⟩, hpc, hap, hfp⟩ := hs
    exact ⟨⟨x, hx, hr⟩, hpc, by simpa [incApBy] using hap, hfp⟩
  | imm v =>
    cases h; obtain ⟨⟨x, hx, hr⟩, hpc, hap, hfp⟩ := hs
    exact ⟨⟨x, hx, hr⟩, hpc, by simpa [incApBy] using hap, hfp⟩
  | binOp op a b =>
    cases op with
    | add =>
      cases h; obtain ⟨⟨x, hx, hr⟩, hpc, hap, hfp⟩ := hs
      refine ⟨⟨x, hx, ?_⟩, hpc, by simpa [incApBy] using hap, hfp⟩
      simpa [ResOperand.eval, CellExpr.eval, Operation.apply] using hr
    | mul =>
      cases h; obtain ⟨⟨x, hx, hr⟩, hpc, hap, hfp⟩ := hs
      refine ⟨⟨x, hx, ?_⟩, hpc, by simpa [incApBy] using hap, hfp⟩
      simpa [ResOperand.eval, CellExpr.eval, Operation.apply] using hr
    | sub =>
      cases h; obtain ⟨⟨x, hx, hr⟩, hpc, hap, hfp⟩ := hs
      simp only [ResOperand.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
      obtain ⟨y, hy, bv, hb, hxy⟩ := hr
      refine ⟨⟨y, hy, ?_⟩, hpc, by simpa [incApBy] using hap, hfp⟩
      simp only [CellExpr.eval, hx, hb, Option.bind_some, Option.map_some, Option.some.injEq]
      rw [← hxy]; exact Felt.add_sub_cancel y bv
    | div =>
      simp only [storeLocalCellInstr] at h
      split at h
      · cases h; obtain ⟨⟨x, hx, hr⟩, hpc, hap, hfp⟩ := hs
        simp only [ResOperand.eval, Operation.apply, Option.bind_eq_some_iff,
          Option.map_eq_some_iff] at hr
        obtain ⟨y, hy, bv, hb, hxy⟩ := hr
        rw [← hxy] at hx
        obtain rfl := CellExpr.div_eq_of_mul hx hb hv
        exact ⟨⟨y, hy, hv⟩, hpc, by simpa [incApBy] using hap, hfp⟩
      · cases h

/-- The run of a sequence of local stores: `ap` and `fp` stay, and each local cell ends up
holding its expression's value. -/
theorem storeLocalCells_run {mem : Memory} {base total : Nat} {s₀ : Registers} :
    ∀ {ds : List CellRef} {es : List CellExpr} {code : List Instr} {s u : Registers} {n : Nat}
      {vs : List Felt},
    storeLocalCells ds es = some code → code.all Instr.valid = true →
    base ≤ s.pc → s.pc + codeSize code = base + total →
    s.ap = s₀.ap → s.fp = s₀.fp → Loaded mem s.pc (wordsOf code) →
    es.mapM (CellExpr.eval mem s₀) = some vs →
    RunIn mem (InRange base total) n s u → ¬ InRange base total u.pc →
    u.pc = s.pc + codeSize code ∧ u.ap = s.ap ∧ u.fp = s.fp ∧ n = es.length ∧
      ds.mapM (CellRef.read mem s₀) = some vs := by
  intro ds
  induction ds with
  | nil =>
    intro es code s u n vs hc _ hb he _ _ _ hvs hrun hout
    cases es with
    | nil =>
      cases hc; cases hvs
      have : ¬ InRange base total s.pc := by simp [InRange, codeSize] at he ⊢; omega
      obtain ⟨rfl, rfl⟩ := hrun.stop this
      simp [codeSize]
    | cons => cases hc
  | cons d ds ih =>
    intro es code s u n vs hc hv hb he hap hfp hl hvs hrun hout
    cases es with
    | nil => cases hc
    | cons e es =>
    simp only [storeLocalCells, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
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
    obtain ⟨⟨y, hy, hey⟩, hpc, hap', hfp'⟩ := storeLocalCellInstr_sem hi hsem
      (v := v) (by rw [CellExpr.eval_congr hap hfp]; exact hev)
    rw [CellExpr.eval_congr hap hfp, hev, Option.some.injEq] at hey
    subst hey
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih his hv.2 (by omega) (by omega) (by omega) (by omega)
      (hpc ▸ hl₂) hvs' hrest hout
    refine ⟨by rw [h1, hpc, codeSize_cons]; omega, by rw [h2, hap'], by rw [h3, hfp'],
      by simp [h4], ?_⟩
    rw [CellRef.read_congr hap hfp] at hy
    simp [List.mapM_cons, hy, h5]

/-- `store_local<T>`: the destination is the local's reference (`[fp + o]` cells), the source
any reference of the same size. -/
def storeLocalImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [rd, rs] => do
    let ds ← rd.asFpCells
    let code ← storeLocalCells ds rs
    if code.all Instr.valid && rd == ds.map CellExpr.deref then
      some ⟨code, [⟨.fallthrough, 0, rs.length, [rd]⟩], 0, none⟩
    else none
  | _ => none

theorem storeLocalImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : storeLocalImpl ins = some c) : c.Implements storeLocal ins := by
  unfold storeLocalImpl at h
  split at h
  · rename_i rd rs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ds, -, code, hcode, h⟩ := h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨hvalid, hrd⟩ := hcond
      cases h
      intro mem s u n vals hs hrun hout
      obtain ⟨vd, vs₁, hvd, hvs₁, rfl⟩ := evalRefs_cons.mp hs.inputs
      obtain ⟨v, vs₂, hv, hvs₂, rfl⟩ := evalRefs_cons.mp hvs₁
      cases hvs₂
      obtain ⟨hpc, hap, hfp, hn, hmem⟩ := storeLocalCells_run (s₀ := s) (base := s.pc)
        (total := codeSize code) hcode hvalid (Nat.le_refl _) rfl rfl rfl hs.loaded hv hrun hout
      refine ⟨0, [v], _, rfl, by simp [Exit.pc, Compiled.size, hpc], by simp [hap], hfp,
        by simp [hn], ?_, rfl, vd, v, rfl, rfl⟩
      have : RefExpr.eval mem u rd = some v := by
        rw [hrd]
        simp only [RefExpr.eval, List.mapM_map]
        have e : (CellExpr.eval mem u ∘ CellExpr.deref) = CellRef.read mem s := by
          funext d; simp [CellExpr.eval, CellRef.read_congr hap hfp]
        rw [e]; exact hmem
      simp [evalRefs, this]
    · cases h
  · cases h

/-- `finalize_locals`: `ap += k`, `k` the number of local cells. -/
def finalizeLocalsImpl (k : Nat) (ins : List RefExpr) : Option Compiled :=
  if ins = [] ∧ k < 2 ^ 32 then
    some ⟨[⟨.addAp (.imm k), false⟩], [⟨.fallthrough, k, 1, []⟩], 0, none⟩
  else none

theorem finalizeLocalsImpl_sound {k : Nat} {ins : List RefExpr} {c : Compiled}
    (h : finalizeLocalsImpl k ins = some c) : c.Implements nothing ins := by
  unfold finalizeLocalsImpl at h
  split at h
  · rename_i hk
    obtain ⟨hins, hk⟩ := hk
    subst hins
    cases h
    intro mem s u n vals hs hrun hout
    have hsz : Instr.size ⟨.addAp (.imm k), false⟩ = 2 := rfl
    have hin : InRange s.pc (Compiled.size ⟨[⟨.addAp (.imm k), false⟩],
        [⟨.fallthrough, k, 1, []⟩], 0, none⟩) s.pc := by
      simp [InRange, Compiled.size, codeSize, hsz]
    have hl := (loaded_cons.mp hs.loaded).1
    have hv : Instr.valid ⟨.addAp (.imm k), false⟩ = true := by
      simp [Instr.valid, Instr.rawOffsets, ResOperand.desc, offsetOk]
    obtain ⟨t, m, rfl, hsem, hrest⟩ := hrun.stepAt hin hout hv hl
    obtain ⟨v, hv, hpc, hap, hfp⟩ := hsem
    simp only [ResOperand.eval, Option.some.injEq] at hv; subst hv
    rw [apAdd_small (by have := hs.apBound; omega) (by omega) (by omega)] at hap
    have hex : ¬ InRange s.pc 2 t.pc := by simp [InRange, hpc, hsz]
    obtain ⟨rfl, rfl⟩ := hrest.stop (by simpa [Compiled.size, codeSize, hsz] using hex)
    cases hs.typed
    refine ⟨0, [], _, rfl, ?_, by simp [hap], hfp, rfl, rfl, rfl, rfl, rfl⟩
    simp [Exit.pc, Compiled.size, codeSize, hpc, hsz]
  · cases h

/-! ## `redeposit_gas` -/

/-- `[gas] + k` (`[gas]` when `k = 0`, as `CellExpression::add_with_const`). -/
def addWithConst (c : CellRef) (k : Nat) : CellExpr :=
  if k = 0 then .deref c else .binOp .add c (.imm k)

/-- `redeposit_gas` refunding `k`, without a cost-table fetch: reference change only. -/
def redepositGasImpl (k : Nat) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => r.asDeref.map fun c => ⟨[], [⟨.fallthrough, 0, 0, [[addWithConst c k]]⟩], 0, none⟩
  | _ => none

theorem redepositGasImpl_sound {k : Nat} {ins : List RefExpr} {c : Compiled}
    (h : redepositGasImpl k ins = some c) : c.Implements (redepositGas k) ins := by
  unfold redepositGasImpl at h
  split at h
  · rename_i r
    obtain ⟨cell, hcell, rfl⟩ := Option.map_eq_some_iff.mp h
    apply implements_of_noCode
    intro mem s vals hvals _
    obtain ⟨v, vs, hv, hvs, rfl⟩ := evalRefs_cons.mp hvals
    cases hvs
    rw [RefExpr.eval_asDeref hcell] at hv
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hv
    refine ⟨[[g + Felt.ofNat' k]], ?_, rfl, g, rfl, rfl⟩
    unfold addWithConst
    split
    · rename_i hk; subst hk
      have : g + Felt.ofNat' 0 = g := by
        apply Fin.ext; rw [Felt.val_add, Felt.val_ofNat']; simp [Nat.mod_eq_of_lt g.isLt]
      simp [evalRefs, RefExpr.eval, CellExpr.eval, hg, this]
    · simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hg, Felt.ofInt_natCast]
  · cases h

end HairyCairoSpec.Refine
