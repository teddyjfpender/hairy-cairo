import HairyCairoSpec.Refine.Libfuncs.Sqrt
import HairyCairoSpec.Refine.Extended
import HairyCairoSpec.Refine.PackedValue

/-! # M31 and QM31 instruction refinement

Direct arithmetic uses one packed assertion. The conversion operations
are ordinary Stone instructions. Packing uses three multiply-add pairs.
Unpacking additionally checks the range of each limb and the sum.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Subtraction and division assert the inverse equation. -/
def qmInstr (x : CellRef) (y : DerefOrImm) : Qm.Op → Instr
  | .add => ⟨.qm31 (tmp 0) .add x y, true⟩
  | .sub => ⟨.qm31 x .add (tmp 0) y, true⟩
  | .mul => ⟨.qm31 (tmp 0) .mul x y, true⟩
  | .div => ⟨.qm31 x .mul (tmp 0) y, true⟩

theorem qmInstr_sound {mem : Memory} {s t : Registers} {x : CellRef} {y : DerefOrImm}
    {a b : Packed.Q} {op : Qm.Op}
    (ha : x.read mem s = some a.pack) (hb : y.eval mem s = some b.pack)
    (nz : op = .div → b ≠ Packed.base 0) (h : (qmInstr x y op).Sem mem s t) :
    t.pc = s.pc + (qmInstr x y op).size ∧ t.ap = s.ap + 1 ∧ t.fp = s.fp ∧
      (tmp 0).read mem s = some (op.value a b).pack := by
  cases op <;> obtain ⟨⟨v, w, z, hv, hw, hz, eq⟩, hp, ht, hf⟩ := h <;>
    cases hb.symm.trans hw <;> refine ⟨hp, ht, hf, ?_⟩
  · cases ha.symm.trans hv
    exact hz.trans (congrArg some (Packed.add_eq eq))
  · cases ha.symm.trans hz
    exact hv.trans (congrArg some (Packed.sub_eq eq))
  · cases ha.symm.trans hv
    exact hz.trans (congrArg some (Packed.mul_eq eq))
  · cases ha.symm.trans hz
    exact hv.trans (congrArg some (Packed.div_eq (nz rfl) eq))

/-- Either the second operand is a cell or the second word of the instruction. -/
def qmBinaryImpl (op : Qm.Op) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [[.deref x], r] => do
    let y ← r.asDerefOrImm
    singleOutput (qmInstr x y op)
  | _ => none

theorem qmBinaryImpl_sound (scalar : Bool) {op : Qm.Op} {ins : List RefExpr} {c : Compiled}
    (h : qmBinaryImpl op ins = some c) : c.Implements (Qm.binary scalar op) ins := by
  unfold qmBinaryImpl at h
  split at h
  case h_2 => cases h
  rename_i x r
  obtain ⟨y, hmem, h⟩ := Option.bind_eq_some_iff.mp h
  apply singleOutput_sound (sem := fun _ => Qm.binary scalar op) h
  intro mem s t vs entry step
  obtain ⟨a, b, rfl, A, B, nz⟩ := entry.typed
  obtain ⟨_, _, ha, tail, eq⟩ := inputCell (c := x) rfl entry.inputs
  cases eq
  obtain ⟨_, _, hv, _, eq⟩ := evalRefs_cons.mp tail
  cases eq
  rw [RefExpr.eval_asDerefOrImm hmem] at hv
  obtain ⟨_, hb, eq⟩ := Option.map_eq_some_iff.mp hv
  cases eq
  obtain ⟨pc, ap, fp, out⟩ := qmInstr_sound ha hb nz step
  exact ⟨pc, ap, fp, _, out, rfl, a, b, rfl, rfl, Packed.domain_closed A B nz⟩

/-- Recombine four 36-bit parts. All temporary offsets are entry-relative. -/
def qmPackImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [[.deref a], [.deref b], [.deref c], [.deref d]] =>
    linear [
      times (tmp 0) d (.imm (2 ^ 36)), plus (tmp 1) (tmp 0) (.deref c),
      times (tmp 2) (tmp 1) (.imm (2 ^ 36)), plus (tmp 3) (tmp 2) (.deref b),
      times (tmp 4) (tmp 3) (.imm (2 ^ 36)), plus (tmp 5) (tmp 4) (.deref a)]
      [[.deref (tmp 5)]]
  | _ => none

theorem qmPackImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : qmPackImpl ins = some c) : c.Implements Qm.pack ins := by
  unfold qmPackImpl at h
  split at h
  case h_2 => cases h
  rename_i ca cb cc cd
  apply linear_sound (sem := fun _ => Qm.pack) h
  intro mem s vs entry checks
  obtain ⟨_, _, ha, t₁, rfl⟩ := inputCell (c := ca) rfl entry.inputs
  obtain ⟨_, _, hb, t₂, rfl⟩ := inputCell (c := cb) rfl t₁
  obtain ⟨_, _, hc, t₃, rfl⟩ := inputCell (c := cc) rfl t₂
  obtain ⟨_, _, hd, done, rfl⟩ := inputCell (c := cd) rfl t₃
  cases done
  obtain ⟨q, eq⟩ := entry.typed
  cases eq
  obtain ⟨m, c, n, b, p, a, -⟩ := checks
  have high := read_plus c (read_times m hd rfl) hc
  have mid := read_plus b (read_times n high rfl) hb
  have out := read_plus a (read_times p mid rfl) ha
  refine ⟨[[q.pack]], ?_, rfl, q, rfl, rfl⟩
  rw [← Packed.assemble_pack q]
  simp [Packed.assemble, evalRefs, RefExpr.eval, CellExpr.eval, out]

/-- Reconstruct the original cell and verify the four limbs and
their biased sum in the range-check segment. -/
def qmUnpackImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, [.deref x]] => do
    let (rc, k) ← r.asBuffer
    linear [
      times (tmp 6) (tmp 5) (.imm (2 ^ 36)), plus (tmp 3) (tmp 6) (.deref (tmp 4)),
      times (tmp 7) (tmp 3) (.imm (2 ^ 36)), plus (tmp 1) (tmp 7) (.deref (tmp 2)),
      times (tmp 8) (tmp 1) (.imm (2 ^ 36)), plus x (tmp 8) (.deref (tmp 0)),
      atPtr (tmp 0) rc k true, atPtr (tmp 2) rc (k+1) true,
      atPtr (tmp 4) rc (k+2) true, atPtr (tmp 5) rc (k+3),
      plus (tmp 9) (tmp 0) (.deref (tmp 2)), plus (tmp 10) (tmp 4) (.deref (tmp 5)),
      plus (tmp 11) (tmp 9) (.deref (tmp 10)), plus (tmp 12) (tmp 11) (.imm (2 ^ 128 - 2 ^ 36)),
      atPtr (tmp 12) rc (k+4)]
      [advance rc k 5, [.deref (tmp 0)], [.deref (tmp 2)], [.deref (tmp 4)], [.deref (tmp 5)]]
      (some (rc, k)) 5
  | _ => none

theorem qmUnpackImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : qmUnpackImpl ins = some c) : c.Implements Qm.unpack ins := by
  unfold qmUnpackImpl at h
  split at h
  case h_2 => cases h
  rename_i r x
  obtain ⟨⟨rc, k⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  apply linear_sound (sem := fun _ => Qm.unpack) h
  intro mem s vs entry checks
  obtain ⟨p, _, hp, tail, rfl⟩ := inputBuffer hr entry.inputs
  obtain ⟨v, _, hv, done, rfl⟩ := inputCell (c := x) rfl tail
  cases done
  obtain ⟨_, q, eq⟩ := entry.typed
  cases eq
  obtain ⟨a, ha⟩ := read_tmp s 0 entry.total
  obtain ⟨b, hb⟩ := read_tmp s 2 entry.total
  obtain ⟨c, hc⟩ := read_tmp s 4 entry.total
  obtain ⟨d, hd⟩ := read_tmp s 5 entry.total
  obtain ⟨m, l, n, j, u, i, ra, rb, rc', rd, low, high, sum, shift, bound, -⟩ := checks
  have hi := read_plus l (read_times m hd rfl) hc
  have mid := read_plus j (read_times n hi rfl) hb
  have out := read_plus i (read_times u mid rfl) ha
  have total := read_plus sum (read_plus low ha hb) (read_plus high hc hd)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Packed.recover (check_bound entry hp ra ha)
    (check_bound entry hp rb hb) (check_bound entry hp rc' hc) (check_bound entry hp rd hd)
    (Option.some.inj (out.symm.trans hv)) (check_bound entry hp bound (read_plus shift total rfl))
  refine ⟨[p + Felt.ofInt k + Felt.ofNat' 5] :: Qm.parts q, ?_,
    rfl, p + Felt.ofInt k, q, rfl, rfl⟩
  simp [evalRefs, eval_advance _ _ hp, Qm.parts]
  simp [RefExpr.eval, CellExpr.eval, ha, hb, hc, hd]

theorem qmUnpack_det : Qm.unpack.Deterministic := by
  rintro _ _ _ _ _ _ ⟨rfl, _, a, rfl, rfl⟩ ⟨rfl, _, b, eq, rfl⟩
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨rfl, same⟩ := eq
  cases Packed.pack_inj same
  exact ⟨rfl, rfl⟩

theorem qmUnpack_constrained {ins : List RefExpr} {c : Compiled}
    (h : qmUnpackImpl ins = some c) : c.HintsConstrained Qm.unpack ins :=
  hintsConstrained qmUnpack_det (qmUnpackImpl_sound h)

end HairyCairoSpec.Refine
