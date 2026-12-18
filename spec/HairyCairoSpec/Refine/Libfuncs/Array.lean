import HairyCairoSpec.Refine.Block
import HairyCairoSpec.Sierra.Libfuncs.Array

/-! # `array_new`

Upstream: `cairo-lang-sierra-to-casm-2.19.6/src/invocations/array.rs`, `build_array_new`:

```
%{ memory[ap + 0] = segments.add() %}
ap += 1
```

with the output reference `[ap - 1], [ap - 1]`. The hint writes the new segment's start into the
cell the code reserves; the proof treats it as an arbitrary value (every memory is quantified),
and the relation allows any pointer, so nothing about the hint is trusted.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- `ap += 1`. -/
def arrayNewInstr : Instr := ⟨.addAp (.imm 1), false⟩

/-- `array_new<T>`: no inputs; the empty array at the reserved cell. -/
def arrayNewImpl (ins : List RefExpr) : Option Compiled :=
  if ins = [] then
    some ⟨[arrayNewInstr], [⟨.fallthrough, 1, 1, [[.deref ⟨.ap, -1⟩, .deref ⟨.ap, -1⟩]]⟩], 0, none⟩
  else none

theorem arrayNewImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : arrayNewImpl ins = some c) : c.Implements arrayNew ins := by
  unfold arrayNewImpl at h
  split at h
  · rename_i hins; subst hins; cases h
    intro mem s u n vals hs hrun hout
    have hsz : Instr.size arrayNewInstr = 2 := rfl
    have hin : InRange s.pc (Compiled.size ⟨[arrayNewInstr],
        [⟨.fallthrough, 1, 1, [[.deref ⟨.ap, -1⟩, .deref ⟨.ap, -1⟩]]⟩], 0, none⟩) s.pc := by
      simp [InRange, Compiled.size, codeSize, hsz]
    have hl := (loaded_cons.mp hs.loaded).1
    have hv : Instr.valid arrayNewInstr = true := by
      simp [arrayNewInstr, Instr.valid, Instr.rawOffsets, ResOperand.desc, offsetOk]
    obtain ⟨t, m, rfl, hsem, hrest⟩ := hrun.stepAt hin hout hv hl
    obtain ⟨v, hv, hpc, hap, hfp⟩ := hsem
    simp only [ResOperand.eval, Option.some.injEq] at hv; subst hv
    rw [apAdd_small (by have := hs.apBound; omega) (by omega) (by omega)] at hap
    have hex : ¬ InRange s.pc 2 t.pc := by simp [InRange, hpc, hsz]
    obtain ⟨rfl, rfl⟩ := hrest.stop (by simpa [Compiled.size, codeSize, hsz] using hex)
    have hvals : vals = [] := by have := hs.inputs; cases this; rfl
    subst hvals
    -- The reserved cell holds some value (memory is total).
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hs.total s.ap)
    have hread : CellRef.read mem u ⟨.ap, -1⟩ = some x := by
      simp only [CellRef.read, CellRef.addr, Registers.base]
      rw [addr_eq (by omega)]
      have e : ((u.ap : Int) + -1).toNat = s.ap := by simp at hap; omega
      rw [e]; simpa using hx
    refine ⟨0, [[x, x]], _, rfl, ?_, by simp [hap], hfp, rfl, ?_, ⟨rfl, rfl, x, rfl⟩⟩
    · simp [Exit.pc, Compiled.size, codeSize, hpc, hsz]
    · simp [evalRefs, RefExpr.eval, CellExpr.eval, hread]
  · cases h

end HairyCairoSpec.Refine

/-! # `array_append`

Upstream: `cairo-lang-sierra-to-casm-2.19.6/src/invocations/array.rs`, `build_array_append`:
with the array `[start, end]` given as buffers (`[c]` or `[c] + k`) and the element's cells
`[e_0] .. [e_{n-1}]`,

```
[e_i] = [[c_end] + k_end + i]        for i < n
```

and the output `[start, [c_end] + (k_end + n)]`. No `ap` change, no hint.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- A buffer `(c, k)` as a cell expression: `[c]` for `k = 0`, else `[c] + k`. -/
def bufExpr (c : CellRef) (k : Nat) : CellExpr :=
  if k = 0 then .deref c else .binOp .add c (.imm k)

theorem bufExpr_eval {mem : Memory} {s : Registers} {c : CellRef} {k : Nat} {p : Felt}
    (hp : c.read mem s = some p) : (bufExpr c k).eval mem s = some (p + Felt.ofInt k) := by
  unfold bufExpr
  split
  · rename_i hk; subst hk
    have : Felt.ofInt 0 = 0 := by decide
    simp [CellExpr.eval, hp, this]
  · simp [CellExpr.eval, DerefOrImm.eval, hp]

/-- The cells of a reference that is all `[c]`. -/
def RefExpr.derefCells (r : RefExpr) : Option (List CellRef) :=
  r.mapM fun e => match e with
    | .deref c => some c
    | _ => none

/-- The stores of `array_append`. -/
def arrayAppendCode (ce : CellRef) (ke : Nat) (cells : List CellRef) : List Instr :=
  cells.mapIdx fun i c => ⟨.assertEq c (.doubleDeref ce (ke + i)), false⟩

/-- `array_append<T>`, specialised. -/
def arrayAppendImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [[es, ee], elem] => do
    let (cs, ks) ← RefExpr.asBuffer [es]
    let (ce, ke) ← RefExpr.asBuffer [ee]
    let cells ← elem.derefCells
    let code := arrayAppendCode ce ke cells
    if code.all Instr.valid then
      some ⟨code, [⟨.fallthrough, 0, cells.length,
        [[bufExpr cs ks, bufExpr ce (ke + cells.length)]]⟩], 0, none⟩
    else none
  | _ => none

theorem derefCells_eval {mem : Memory} {s : Registers} :
    ∀ {r : RefExpr} {cells : List CellRef} {v : Value},
    r.derefCells = some cells → r.eval mem s = some v → v.length = cells.length
  | [], cells, v, hc, hv => by
    simp [RefExpr.derefCells] at hc; subst hc
    simp [RefExpr.eval] at hv; subst hv; rfl
  | e :: r, cells, v, hc, hv => by
    simp only [RefExpr.derefCells, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hc
    obtain ⟨c, -, cs, hcs, rfl⟩ := hc
    simp only [RefExpr.eval, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hv
    obtain ⟨x, -, xs, hxs, rfl⟩ := hv
    simp only [List.length_cons, Nat.add_right_cancel_iff]
    exact derefCells_eval (r := r) hcs hxs

theorem arrayAppendCode_length (ce : CellRef) (ke : Nat) (cells : List CellRef) :
    (arrayAppendCode ce ke cells).length = cells.length := by
  simp [arrayAppendCode]

theorem arrayAppendCode_asserts (ce : CellRef) (ke : Nat) (cells : List CellRef) :
    (arrayAppendCode ce ke cells).all Instr.isAssert = true := by
  simp [arrayAppendCode, Instr.isAssert, List.all_eq_true, List.mem_mapIdx]
  rintro _ i _ rfl; rfl

theorem arrayAppendCode_size (ce : CellRef) (ke : Nat) (cells : List CellRef) :
    codeSize (arrayAppendCode ce ke cells) = cells.length := by
  have h : ∀ i ∈ arrayAppendCode ce ke cells, i.size = 1 := by
    intro i hi
    simp only [arrayAppendCode, List.mem_mapIdx] at hi
    obtain ⟨j, _, rfl⟩ := hi; rfl
  rw [← arrayAppendCode_length ce ke cells]
  generalize arrayAppendCode ce ke cells = code at h
  induction code with
  | nil => rfl
  | cons i is ih =>
    rw [codeSize_cons, h i (by simp), ih (fun j hj => h j (by simp [hj]))]
    simp [Nat.add_comm]

theorem arrayAppendCode_apIncs (ce : CellRef) (ke : Nat) (cells : List CellRef) :
    apIncs (arrayAppendCode ce ke cells) = 0 := by
  apply apIncs_eq_zero
  intro i hi
  simp only [arrayAppendCode, List.mem_mapIdx] at hi
  obtain ⟨j, _, rfl⟩ := hi; rfl

theorem Felt.ofInt_add_nat (k n : Nat) :
    Felt.ofInt ((k + n : Nat) : Int) = Felt.ofInt (k : Int) + Felt.ofNat' n := by
  apply Fin.ext
  rw [Felt.ofInt_natCast, Felt.ofInt_natCast, Felt.val_add, Felt.val_ofNat', Felt.val_ofNat',
    Felt.val_ofNat', Nat.add_mod]

theorem arrayAppendImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : arrayAppendImpl ins = some c) : c.Implements arrayAppend ins := by
  unfold arrayAppendImpl at h
  split at h
  case h_2 => cases h
  rename_i es ee elem
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨cs, ks⟩, hs', ⟨ce, ke⟩, he', cells, hcells, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i hvalid
  cases h
  intro mem s u n vals hs hrun hout
  -- The inputs.
  obtain ⟨varr, vs₁, hvarr, hvs₁, rfl⟩ := evalRefs_cons.mp hs.inputs
  obtain ⟨vel, vs₂, hvel, hvs₂, rfl⟩ := evalRefs_cons.mp hvs₁
  cases hvs₂
  simp only [RefExpr.eval, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hvarr
  obtain ⟨x, hx, _, ⟨y, hy, _, rfl, rfl⟩, rfl⟩ := hvarr
  have hx' : RefExpr.eval mem s [es] = some [x] := by simp [RefExpr.eval, hx]
  have hy' : RefExpr.eval mem s [ee] = some [y] := by simp [RefExpr.eval, hy]
  obtain ⟨ps, hps, hxv⟩ := RefExpr.eval_asBuffer hs' hx'
  obtain ⟨pe, hpe, hyv⟩ := RefExpr.eval_asBuffer he' hy'
  simp only [List.cons.injEq, and_true] at hxv hyv
  subst hxv hyv
  have hlen := derefCells_eval hcells hvel
  -- The run.
  have hsz := arrayAppendCode_size ce ke cells
  have hin : ∀ j, j < codeSize (arrayAppendCode ce ke cells) →
      InRange s.pc (Compiled.size ⟨arrayAppendCode ce ke cells, [⟨.fallthrough, 0, cells.length,
        [[bufExpr cs ks, bufExpr ce (ke + cells.length)]]⟩], 0, none⟩) (s.pc + j) := by
    intro j hj; simp only [Compiled.size, InRange]; omega
  obtain ⟨-, m, rfl, hrest⟩ := hrun.asserts (arrayAppendCode_asserts ce ke cells) hvalid
    hs.loaded hin hout
  have hex : ¬ InRange s.pc (Compiled.size ⟨arrayAppendCode ce ke cells, [⟨.fallthrough, 0,
      cells.length, [[bufExpr cs ks, bufExpr ce (ke + cells.length)]]⟩], 0, none⟩)
      (s.afterAsserts (arrayAppendCode ce ke cells)).pc := by
    simp only [Compiled.size, InRange, Registers.afterAsserts_pc]; omega
  obtain ⟨rfl, rfl⟩ := hrest.stop hex
  have hap : (s.afterAsserts (arrayAppendCode ce ke cells)).ap = s.ap := by
    rw [Registers.afterAsserts_ap, arrayAppendCode_apIncs]; rfl
  have hfp := Registers.afterAsserts_fp s (arrayAppendCode ce ke cells)
  refine ⟨0, [[ps + Felt.ofInt ks, pe + Felt.ofInt (ke + cells.length : Nat)]], _, rfl, ?_, ?_,
    hfp, by rw [arrayAppendCode_length]; rfl, ?_, rfl, _, _, vel, rfl, ?_⟩
  · simp [Exit.pc, Compiled.size, Registers.afterAsserts_pc]
  · simp [hap]
  · simp [evalRefs, RefExpr.eval, bufExpr_eval (CellRef.read_congr hap hfp cs ▸ hps),
      bufExpr_eval (CellRef.read_congr hap hfp ce ▸ hpe)]
  · rw [hlen, Felt.ofInt_add_nat, Felt.add_assoc']

end HairyCairoSpec.Refine
