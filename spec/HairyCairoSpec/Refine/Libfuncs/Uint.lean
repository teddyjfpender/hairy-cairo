import HairyCairoSpec.Refine.Equations
import HairyCairoSpec.Refine.LocalWitness
import HairyCairoSpec.Sierra.Libfuncs.Uint

/-! # Unsigned integer arithmetic and comparison

Upstream: `cairo-lang-sierra-to-casm-2.22.0/src/invocations/int/unsigned128.rs`
(`build_u128_overflowing_add`), `int/unsigned.rs` (`build_small_uint_overflowing_add`),
`int/mod.rs` (`SmallDiffHelper`, `build_small_diff`) and `misc.rs` (`build_cell_eq`).
Each template reproduces upstream's `CasmBuilder` output instruction for instruction; the
offsets of `ap`-based arguments are shifted by the `ap` change at each instruction.
`T` is the offset from the statement start to the target statement start.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-! ## `u128_overflowing_add` -/

/-- Upstream `build_u128_overflowing_add`:
```
[ap + 1] = a + b, ap++
%{ memory[ap - 1] = memory[ap + 0] < 2**128 %}
jmp rel 7 if [ap - 1] != 0, ap++          // NoOverflow
[ap - 1] = [ap + 0] + 2**128, ap++        // wrapping = a + b - 2**128
[ap - 1] = [[rc] + k]                     // range-check wrapping
jmp rel (T - 6)                           // Target
[ap - 1] = [[rc] + k]                     // NoOverflow: range-check a + b
``` -/
def u128AddCode (rc : CellRef) (k : Nat) (a b : CellRef) (T : Int) : List Instr :=
  [⟨.assertEq ⟨.ap, 1⟩ (.binOp .add a (.deref b)), true⟩,
   ⟨.jnz (.imm 7) ⟨.ap, -1⟩, true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.binOp .add ⟨.ap, 0⟩ (.imm (2 ^ 128))), true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 3) k), false⟩,
   ⟨.jump (.imm (T - 6)) true, false⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 2) k), false⟩]

/-- `u128_overflowing_add`, specialised. -/
def u128OverflowingAddImpl (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [rrc, ra, rb] => do
    let (rc, k) ← rrc.asBuffer
    let a ← ra.asDeref
    let b ← rb.asDeref
    let code := u128AddCode rc k a b T
    if code.all Instr.valid then
      some ⟨code,
        [⟨.fallthrough, 2, 3, [[.binOp .add (rc.shift 2) (.imm (k + 1))], [.deref ⟨.ap, -1⟩]]⟩,
         ⟨.jump 6 (T - 6), 3, 5, [[.binOp .add (rc.shift 3) (.imm (k + 1))], [.deref ⟨.ap, -1⟩]]⟩],
        1, some (rc, k)⟩
    else none
  | _ => none

theorem val_two128 : (Felt.ofInt (2 ^ 128)).val = 2 ^ 128 := by decide

theorem u128OverflowingAddImpl_sound {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : u128OverflowingAddImpl T ins = some c) :
    c.Implements (uintOverflowingAdd (2 ^ 128)) ins := by
  unfold_impl u128OverflowingAddImpl at h with ⟨⟨rc, k⟩, hrc, a, ha, b, hb, valid, rfl⟩
  refine Follow.implements (sem := fun _ => _) valid fun mem s vs e => ?_
  obtain ⟨p, x, y, hp, hx, hy, rfl⟩ := inputs_rc hrc ha hb e.inputs
  obtain ⟨_, _, _, pre, hxlt, hylt⟩ := e.typed
  cases pre
  have prime := two_pow_251_lt_PRIME
  have sum : (x + y).val = x.val + y.val := Felt.val_add_of_lt (by omega)
  refine .first (plus (tmp 1) a (.deref b)) fun add => ?_
  have hz := read_plus add hx hy
  refine .skip 3 (a := tmp 0) (fun _ => ?_) (fun _ _ _ => ?_)
  · refine .block [plus (tmp 1) (tmp 2) (.imm (2 ^ 128)), atPtr (tmp 2) rc k] fun ⟨wrap, check, _⟩ => ?_
    obtain ⟨w, hw⟩ := read_tmp s 2 e.total
    have small := check_bound (n := 1) e hp check hw
    have eq := Option.some.inj (hz.symm.trans (read_plus wrap hw rfl))
    have carry : (w + Felt.ofInt (2 ^ 128)).val = w.val + 2 ^ 128 := by
      rw [Felt.val_add_of_lt (by rw [val_two128]; omega), val_two128]
    rw [← eq, sum] at carry
    exact .leave (Compiled.leaves 1 (outs := [rcNext rc k, [.deref (tmp 2)]]) rfl rfl
      ⟨_, outs_rc hp (cell_eval hw), _, x, y, w, rfl, rfl, Or.inr ⟨rfl, by omega, by omega⟩⟩)
  · refine .block [atPtr (tmp 1) rc k] fun ⟨check, _⟩ => .fall ?_
    have small := check_bound (n := 1) e hp check hz
    exact Compiled.leaves 0 (outs := [rcNext rc k, [.deref (tmp 1)]]) rfl rfl
      ⟨_, outs_rc hp (cell_eval hz), _, x, y, x + y, rfl, rfl, Or.inl ⟨rfl, by omega, sum⟩⟩

/-- Arithmetic of the no-overflow branch of a subtraction. -/
theorem sub_noOverflow {x y d : Felt} (h : d + y = x) (hy : y.val < 2 ^ 128)
    (hd : d.val < 2 ^ 128) : y.val ≤ x.val ∧ d.val = x.val - y.val := by
  have := congrArg Fin.val h
  rw [Felt.val_add] at this
  have := two_pow_251_lt_PRIME
  rw [Nat.mod_eq_of_lt (by omega)] at *
  omega

/-- Arithmetic of the overflow branch of a subtraction. -/
theorem sub_overflow {x y d : Felt} (h : d + y = x) (hx : x.val < 2 ^ 128) (hy : y.val < 2 ^ 128)
    (hw : (d + Felt.ofInt (2 ^ 128)).val < 2 ^ 128) {L : Nat} (hL : y.val ≤ L) (hL' : L ≤ 2 ^ 128) :
    x.val < y.val ∧ (d + Felt.ofInt L).val = x.val + L - y.val := by
  have h1 := congrArg Fin.val h
  rw [Felt.val_add] at h1 hw
  rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega)]
  rw [Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega)] at hw
  have := d.isLt
  simp only [Int.toNat_natCast, PRIME_eq] at *
  omega

/-! ## `uN_overflowing_sub` -/

/-- Upstream `build_small_diff` / `build_u128_overflowing_sub` (`int/mod.rs`, `unsigned128.rs`):
```
a = [ap + 1] + b, ap++                    // d = a - b
%{ memory[ap - 1] = memory[ap + 0] < L %}
jmp rel 7 if [ap - 1] != 0, ap++          // NoOverflow
[ap + 0] = [ap - 1] + 2**128, ap++        // w = d + 2**128
[ap - 1] = [[rc] + k]                     // range-check w
jmp rel (T - 6)                           // Overflow
[ap - 1] = [[rc] + k]                     // NoOverflow: range-check d
```
The overflow output is `w` itself for `u128` and `d + L` (the reference `[ap - 2] + L`) for
smaller widths. -/
def subCode (rc : CellRef) (k : Nat) (a b : CellRef) (T : Int) : List Instr :=
  [⟨.assertEq a (.binOp .add ⟨.ap, 1⟩ (.deref b)), true⟩,
   ⟨.jnz (.imm 7) ⟨.ap, -1⟩, true⟩,
   ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.ap, -1⟩ (.imm (2 ^ 128))), true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 3) k), false⟩,
   ⟨.jump (.imm (T - 6)) true, false⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 2) k), false⟩]

/-- The reference upstream gives the wrapped difference on overflow. -/
def subOverflowOut (L : Nat) : RefExpr :=
  if L = 2 ^ 128 then [.deref ⟨.ap, -1⟩] else [.binOp .add ⟨.ap, -2⟩ (.imm L)]

/-- `uN_overflowing_sub` with `limit = L`, specialised. -/
def uintOverflowingSubImpl (L : Nat) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [rrc, ra, rb] => do
    let (rc, k) ← rrc.asBuffer
    let a ← ra.asDeref
    let b ← rb.asDeref
    let code := subCode rc k a b T
    if code.all Instr.valid then
      some ⟨code,
        [⟨.fallthrough, 2, 3, [[.binOp .add (rc.shift 2) (.imm (k + 1))], [.deref ⟨.ap, -1⟩]]⟩,
         ⟨.jump 6 (T - 6), 3, 5, [[.binOp .add (rc.shift 3) (.imm (k + 1))], subOverflowOut L]⟩],
        1, some (rc, k)⟩
    else none
  | _ => none

theorem uintOverflowingSubImpl_sound {L : Nat} (hL : 0 < L) (hL' : L ≤ 2 ^ 128) {T : Int}
    {ins : List RefExpr} {c : Compiled} (h : uintOverflowingSubImpl L T ins = some c) :
    c.Implements (uintOverflowingSub L) ins := by
  unfold_impl uintOverflowingSubImpl at h with ⟨⟨rc, k⟩, hrc, a, ha, b, hb, valid, rfl⟩
  refine Follow.implements (sem := fun _ => _) valid fun mem s vs e => ?_
  obtain ⟨p, x, y, hp, hx, hy, rfl⟩ := inputs_rc hrc ha hb e.inputs
  obtain ⟨_, _, _, same, hxlt, hylt⟩ := e.typed
  cases same
  refine .first (diff (tmp 1) a (.deref b)) fun sub => ?_
  have hd := read_diff sub hx hy
  have eq : x - y + y = x := by grind
  refine .skip 3 (a := tmp 0) (fun _ => ?_) (fun _ _ _ => ?_)
  · refine .block [plus (tmp 2) (tmp 1) (.imm (2 ^ 128)), atPtr (tmp 2) rc k] fun ⟨wrap, check, _⟩ => ?_
    have hw := read_plus wrap hd rfl
    obtain ⟨lt, out⟩ := sub_overflow eq (by omega) (by omega) (check_bound (n := 1) e hp check hw)
      (L := L) (by omega) hL'
    refine .leave (Compiled.leaves 1 (steps := 5) (outs := [rcNext rc k,
        if L = 2 ^ 128 then [.deref (tmp 2)] else [.binOp .add (tmp 1) (.imm L)]]) ?_ rfl
      ⟨_, outs_rc hp (v := [x - y + Felt.ofInt L]) ?_, _, x, y, _, rfl, rfl, Or.inr ⟨rfl, lt, out⟩⟩)
    · unfold subOverflowOut; split <;> rfl
    · split
      · rename_i full; subst full; simp [RefExpr.eval, CellExpr.eval, hw]
      · simp [RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hd]
  · refine .block [atPtr (tmp 1) rc k] fun ⟨check, _⟩ => .fall ?_
    have ⟨le, out⟩ := sub_noOverflow eq (by omega) (check_bound (n := 1) e hp check hd)
    exact Compiled.leaves 0 (outs := [rcNext rc k, [.deref (tmp 1)]]) rfl rfl
      ⟨_, outs_rc hp (cell_eval hd), _, x, y, _, rfl, rfl, Or.inl ⟨rfl, le, out⟩⟩

/-! ## `u32_overflowing_add`, `u64_overflowing_add` -/

/-- Arithmetic of the no-overflow branch of a small addition. -/
theorem smallAdd_noOverflow {x y z v : Felt} {L : Nat} (hL : L ≤ 2 ^ 128) (hz : x + y = z)
    (hx : x.val < 2 ^ 128) (hy : y.val < 2 ^ 128) (hv : z + Felt.ofInt (2 ^ 128 - L) = v)
    (hvlt : v.val < 2 ^ 128) : x.val + y.val < L ∧ z.val = x.val + y.val := by
  have h1 := congrArg Fin.val hz
  have h2 := congrArg Fin.val hv
  rw [Felt.val_add] at h1 h2
  rw [Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega)] at h2
  simp only [PRIME_eq] at *
  omega

/-- Arithmetic of the overflow branch of a small addition. -/
theorem smallAdd_overflow {x y z w : Felt} {L : Nat} (hL : L ≤ 2 ^ 128) (hz : x + y = z)
    (hx : x.val < L) (hy : y.val < L) (hw : w + Felt.ofInt L = z)
    (hwlt : w.val < 2 ^ 128) : L ≤ x.val + y.val ∧ w.val = x.val + y.val - L := by
  have h1 := congrArg Fin.val hz
  have h2 := congrArg Fin.val hw
  rw [Felt.val_add] at h1 h2
  rw [Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega)] at h2
  have := w.isLt
  simp only [Int.toNat_natCast, PRIME_eq] at *
  omega

/-- Upstream `build_small_uint_overflowing_add` (`int/unsigned.rs`), limit `L < 2^128`:
```
%{ memory[ap + 0] = a + b < L %}
jmp rel 8 if [ap + 0] != 0, ap++          // NoOverflow
[ap + 0] = a + b, ap++                    // z
[ap - 1] = [ap + 0] + L, ap++             // w = z - L
[ap - 1] = [[rc] + k]                     // range-check w
jmp rel (T - 6)                           // Overflow
[ap + 1] = a + b, ap++                    // z
[ap - 1] = [ap + 0] + (2**128 - L), ap++  // v = z + 2**128 - L
[ap - 2] = [[rc] + k]                     // range-check v, so z < L
``` -/
def smallAddCode (L : Nat) (rc : CellRef) (k : Nat) (a b : CellRef) (T : Int) : List Instr :=
  [⟨.jnz (.imm 8) ⟨.ap, 0⟩, true⟩,
   ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add (a.shift 1) (.deref (b.shift 1))), true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.binOp .add ⟨.ap, 0⟩ (.imm L)), true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 3) k), false⟩,
   ⟨.jump (.imm (T - 6)) true, false⟩,
   ⟨.assertEq ⟨.ap, 1⟩ (.binOp .add (a.shift 1) (.deref (b.shift 1))), true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.binOp .add ⟨.ap, 0⟩ (.imm (2 ^ 128 - L))), true⟩,
   ⟨.assertEq ⟨.ap, -2⟩ (.doubleDeref (rc.shift 3) k), false⟩]

/-- `uN_overflowing_add` for `L < 2^128`, specialised. -/
def smallOverflowingAddImpl (L : Nat) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [rrc, ra, rb] => do
    let (rc, k) ← rrc.asBuffer
    let a ← ra.asDeref
    let b ← rb.asDeref
    let code := smallAddCode L rc k a b T
    if code.all Instr.valid then
      some ⟨code,
        [⟨.fallthrough, 3, 4, [[.binOp .add (rc.shift 3) (.imm (k + 1))], [.deref ⟨.ap, -1⟩]]⟩,
         ⟨.jump 6 (T - 6), 3, 5, [[.binOp .add (rc.shift 3) (.imm (k + 1))], [.deref ⟨.ap, -1⟩]]⟩],
        1, some (rc, k)⟩
    else none
  | _ => none

theorem smallOverflowingAddImpl_sound {L : Nat} (hL : L ≤ 2 ^ 128) {T : Int}
    {ins : List RefExpr} {c : Compiled} (h : smallOverflowingAddImpl L T ins = some c) :
    c.Implements (uintOverflowingAdd L) ins := by
  unfold_impl smallOverflowingAddImpl at h with ⟨⟨rc, k⟩, hrc, a, ha, b, hb, valid, rfl⟩
  refine Follow.implements (sem := fun _ => _) valid fun mem s vs e => ?_
  obtain ⟨p, x, y, hp, hx, hy, rfl⟩ := inputs_rc hrc ha hb e.inputs
  obtain ⟨_, _, _, same, hxlt, hylt⟩ := e.typed
  cases same
  refine .skip 4 (a := tmp 0) (fun _ => ?_) (fun _ _ _ => ?_)
  · refine .block [plus (tmp 1) a (.deref b), diff (tmp 2) (tmp 1) (.imm L), atPtr (tmp 2) rc k]
      fun ⟨sum, wrap, check, _⟩ => ?_
    have hw := read_diff wrap (read_plus sum hx hy) rfl
    have ⟨le, out⟩ := smallAdd_overflow hL rfl hxlt hylt (by grind) (check_bound (n := 1) e hp check hw)
    exact .leave (Compiled.leaves 1 (outs := [rcNext rc k, [.deref (tmp 2)]]) rfl rfl
      ⟨_, outs_rc hp (cell_eval hw), _, x, y, _, rfl, rfl, Or.inr ⟨rfl, le, out⟩⟩)
  · refine .block [plus (tmp 2) a (.deref b), plus (tmp 1) (tmp 2) (.imm (2 ^ 128 - L)),
      atPtr (tmp 1) rc k] fun ⟨sum, shift, check, _⟩ => .fall ?_
    have hz := read_plus sum hx hy
    have ⟨lt, out⟩ := smallAdd_noOverflow hL rfl (by omega) (by omega) rfl
      (check_bound (n := 1) e hp check (read_plus shift hz rfl))
    exact Compiled.leaves 0 (outs := [rcNext rc k, [.deref (tmp 2)]]) rfl rfl
      ⟨_, outs_rc hp (cell_eval hz), _, x, y, _, rfl, rfl, Or.inl ⟨rfl, lt, out⟩⟩

/-! ## `uN_eq` -/

/-- `d + y = x` has `d = 0` exactly when `x = y`. -/
theorem diff_zero_iff {d y x : Felt} (h : d + y = x) : d = 0 ↔ x = y := by
  have h1 := congrArg Fin.val h
  rw [Felt.val_add] at h1
  have := d.isLt; have := y.isLt
  have h0 : (0 : Felt).val = 0 := rfl
  constructor
  · intro hd; apply Fin.ext; subst hd; rw [h0] at h1; simp only [PRIME_eq] at *; omega
  · intro hxy; apply Fin.ext; subst hxy; rw [h0]; simp only [PRIME_eq] at *; omega

/-- Upstream `build_cell_eq` (`misc.rs`), used for `u8/u16/u32/u64/u128_eq`:
```
a = [ap + 0] + b, ap++
jmp rel 4 if [ap - 1] != 0               // NotEqual: fall through past the jump
jmp rel (T - j)                          // Equal
``` -/
def eqCode (a : CellRef) (b : DerefOrImm) (T : Int) : List Instr :=
  let i₀ : Instr := ⟨.assertEq a (.binOp .add ⟨.ap, 0⟩ b), true⟩
  [i₀, ⟨.jnz (.imm 4) ⟨.ap, -1⟩, false⟩, ⟨.jump (.imm (T - (i₀.size + 2))) true, false⟩]

/-- The comparison leaves through the fallthrough exactly when the operands differ. -/
theorem eqCode_follow {mem : Memory} {s : Registers} {a : CellRef} {b : DerefOrImm} {T : Int} {x y : Felt}
    {post : Exit → Nat → Nat → Prop} (hx : a.read mem s = some x) (hy : b.eval mem s = some y)
    (differ : x ≠ y → post .fallthrough 1 2)
    (same : x = y → post (.jump (Instr.size ⟨.assertEq a (.binOp .add ⟨.ap, 0⟩ b), true⟩ + 2)
      (T - ((Instr.size ⟨.assertEq a (.binOp .add ⟨.ap, 0⟩ b), true⟩ + 2 : Nat) : Int))) 1 3) :
    Follow mem s post 0 0 0 (eqCode a b T) := by
  refine .first (diff (tmp 0) a b) fun sub => ?_
  have hd := read_diff sub hx hy
  have size := Instr.size_le ⟨.assertEq a (.binOp .add (tmp 0) b), true⟩
  refine .fork (a := tmp 0) [_] rfl rfl ?_ (fun zero => ?_) (fun d read nz => ?_)
  · change 0 + _ + 2 + 2 < _; dsimp only [diff]; omega
  · rw [Nat.zero_add]
    exact .leave (same (by have := hd.symm.trans zero; grind))
  · exact .fall (differ (by have := hd.symm.trans read; grind))

/-- `uN_eq`, specialised; the first operand must be a cell. -/
def uintEqImpl (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [ra, rb] => do
    let a ← ra.asDeref
    let b ← rb.asDerefOrImm
    let j := Instr.size ⟨.assertEq a (.binOp .add ⟨.ap, 0⟩ b), true⟩ + 2
    let code := eqCode a b T
    if code.all Instr.valid then
      some ⟨code, [⟨.fallthrough, 1, 2, []⟩, ⟨.jump j (T - j), 1, 3, []⟩], 0, none⟩
    else none
  | _ => none

theorem uintEqImpl_sound {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : uintEqImpl T ins = some c) : c.Implements uintEq ins := by
  unfold_impl uintEqImpl at h with ⟨a, ha, b, hb, valid, rfl⟩
  refine Follow.implements (sem := fun _ => _) valid fun mem s vs e => ?_
  obtain ⟨x, _, hx, rest, rfl⟩ := inputCell ha e.inputs
  obtain ⟨y, _, hy, done, rfl⟩ := inputOperand hb rest
  cases done
  exact eqCode_follow hx hy
    (fun ne => Compiled.leaves 0 (outs := []) rfl rfl ⟨_, rfl, x, y, rfl, rfl, Or.inl ⟨rfl, ne⟩⟩)
    (fun eq => Compiled.leaves 1 (outs := []) rfl rfl ⟨_, rfl, x, y, rfl, rfl, Or.inr ⟨rfl, eq⟩⟩)

open LocalWitness

/-! ## Standalone executions of range-checked unsigned operations

Subtraction and full-width addition share a control-flow shape. Their first
assertion and the direction of the overflow adjustment differ. The flag in
the first temporary slot witnesses the branch. The range check constrains
the raw value on fallthrough and the adjusted value on the jump path.
-/

private def carryCode (add : Bool) :=
  (if add then u128AddCode else subCode) ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩ ⟨.fp, 2⟩ 1000

private def carryImage (add : Bool) (x y flag raw adjusted check : Felt) :=
  image (carryCode add) [x, y, flag, raw, adjusted] [check]

private theorem carryFirst (add : Bool) (x y flag d w r : Felt)
    (eq : if add then d = x + y else d + y = x) :
    Step (carryImage add x y flag d w r) start ⟨1, 68, 64⟩ := by
  cases add
  · refine Step.mk (w := Felt.ofInt (wordsOf (carryCode false))[0]) (i := (carryCode false)[0].repr.1)
      (o := ⟨x, d, y, some (d + y)⟩) (dstA := 65) (op0A := 68) (op1A := 66)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some eq) rfl rfl rfl
    all_goals rfl
  · refine Step.mk (w := Felt.ofInt (wordsOf (carryCode true))[0]) (i := (carryCode true)[0].repr.1)
      (o := ⟨d, x, y, some (x + y)⟩) (dstA := 68) (op0A := 65) (op1A := 66)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some (Eq.symm eq)) rfl rfl rfl
    all_goals rfl

private theorem carryChoice (add : Bool) (x y flag d w r : Felt) :
    Step (carryImage add x y flag d w r) ⟨1, 68, 64⟩ ⟨if flag = 0 then 3 else 8, 69, 64⟩ := by
  cases add <;>
    refine Step.mk (w := Felt.ofInt (wordsOf (carryCode true))[1]) (i := (carryCode true)[1].repr.1)
      (o := ⟨flag, 0, Felt.ofNat' 7, none⟩) (dstA := 67) (op0A := 63) (op1A := 2)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
  all_goals rfl

private theorem carryOrdinary (add : Bool) (x y d : Felt) :
    Step (carryImage add x y 1 d 0 d) ⟨8, 69, 64⟩ ⟨9, 69, 64⟩ := by
  cases add <;>
    refine Step.mk (w := Felt.ofInt (wordsOf (carryCode true))[8]) (i := (carryCode true)[5].repr.1)
      (o := ⟨d, pointer, d, some d⟩) (dstA := 68) (op0A := 64) (op1A := 128)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  all_goals rfl

private theorem carryAdjust (add : Bool) (x y d w : Felt)
    (eq : if add then w + Felt.ofInt (2^128) = d else d + Felt.ofInt (2^128) = w) :
    Step (carryImage add x y 0 d w w) ⟨3, 69, 64⟩ ⟨5, 70, 64⟩ := by
  cases add
  · refine Step.mk (w := Felt.ofInt (wordsOf (carryCode false))[3]) (i := (carryCode false)[2].repr.1)
      (o := ⟨w, d, Felt.ofInt (2^128), some (d + Felt.ofInt (2^128))⟩)
      (dstA := 69) (op0A := 68) (op1A := 4)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some eq) rfl rfl rfl
    all_goals rfl
  · refine Step.mk (w := Felt.ofInt (wordsOf (carryCode true))[3]) (i := (carryCode true)[2].repr.1)
      (o := ⟨d, w, Felt.ofInt (2^128), some (w + Felt.ofInt (2^128))⟩)
      (dstA := 68) (op0A := 69) (op1A := 4)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some eq) rfl rfl rfl
    all_goals rfl

private theorem carryCheck (add : Bool) (x y d w : Felt) :
    Step (carryImage add x y 0 d w w) ⟨5, 70, 64⟩ ⟨6, 70, 64⟩ := by
  cases add <;>
    refine Step.mk (w := Felt.ofInt (wordsOf (carryCode true))[5]) (i := (carryCode true)[3].repr.1)
      (o := ⟨w, pointer, w, some w⟩) (dstA := 69) (op0A := 64) (op1A := 128)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  all_goals rfl

private theorem carryJump (add : Bool) (x y d w : Felt) :
    Step (carryImage add x y 0 d w w) ⟨6, 70, 64⟩ ⟨1000, 70, 64⟩ := by
  cases add <;>
    refine Step.mk (w := Felt.ofInt (wordsOf (carryCode true))[6]) (i := (carryCode true)[4].repr.1)
      (o := ⟨0, 0, Felt.ofNat' 994, some (Felt.ofNat' 994)⟩) (dstA := 63) (op0A := 63) (op1A := 7)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
  all_goals rfl

private theorem carryConstruct (add : Bool) (brs : List BranchImpl)
    (outside : ∀ br ∈ brs, ¬ InRange 0 9 (br.exit.pc 0 9))
    (x y d : Felt) (eq : if add then d = x + y else d + y = x)
    (range : d.val < 2^128 ∨ ∃ w : Felt, w.val < 2^128 ∧
      (if add then w + Felt.ofInt (2^128) = d else d + Felt.ofInt (2^128) = w)) :
    Constructed ⟨carryCode add, brs, 1, some (⟨.fp, 0⟩, 0)⟩ binary [[pointer], [x], [y]] := by
  have size : codeSize (carryCode add) = 9 := by cases add <;> rfl
  have short : (wordsOf (carryCode add)).length ≤ 64 := by cases add <;> decide
  rcases range with ordinary | ⟨w, bound, adjust⟩
  · refine construct [x, y, 1, d, 0] [d] short ?_ rfl rfl (by simpa using ordinary) ?_
    · simpa only [Compiled.size, size, start] using outside
    simp only [Compiled.size, size]
    exact ⟨⟨9, 69, 64⟩, 3, .step (by decide) (carryFirst add x y 1 d 0 d eq)
      (.step (by decide) (carryChoice add x y 1 d 0 d)
        (.step (by decide) (carryOrdinary add x y d) (.done _))), by decide⟩
  · refine construct [x, y, 0, d, w] [w] short ?_ rfl rfl (by simpa using bound) ?_
    · simpa only [Compiled.size, size, start] using outside
    simp only [Compiled.size, size]
    exact ⟨⟨1000, 70, 64⟩, 5, .step (by decide) (carryFirst add x y 0 d w w eq)
      (.step (by decide) (carryChoice add x y 0 d w w) (.step (by decide) (carryAdjust add x y d w adjust)
        (.step (by decide) (carryCheck add x y d w)
          (.step (by decide) (carryJump add x y d w) (.done _))))), by decide⟩

/-- A subtraction trace needs a range check on either the raw difference
or the difference biased by 2^128. No unsigned interpretation is assumed. -/
theorem sub_checked_constructed (L : Nat) {x y : Felt}
    (range : (x - y).val < 2^128 ∨ (x - y + Felt.ofInt (2^128)).val < 2^128) :
    ∃ c, uintOverflowingSubImpl L 1000 binary = some c ∧
      Constructed c binary [[pointer], [x], [y]] := by
  refine ⟨_, rfl, carryConstruct false _ ?_ x y (x - y) ?_ ?_⟩
  · intro br hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> dsimp only <;> decide
  · change x - y + y = x
    apply Fin.ext
    rw [Felt.val_add, Felt.val_sub, Nat.mod_add_mod, Nat.add_right_comm,
      Nat.sub_add_cancel (Nat.le_of_lt y.isLt), Nat.add_mod_left, Nat.mod_eq_of_lt x.isLt]
  · rcases range with ok | wrapped
    · exact .inl ok
    · exact .inr ⟨_, wrapped, rfl⟩

/-- All widths use the same subtraction code. A borrow uses a 2^128 bias in
the checked cell. The output reference itself accounts for the word width. -/
theorem sub_constructed (L : Nat) {x y : Felt} (hx : x.val < 2^128) (hy : y.val < 2^128) :
    ∃ c, uintOverflowingSubImpl L 1000 binary = some c ∧
      Constructed c binary [[pointer], [x], [y]] := by
  apply sub_checked_constructed
  by_cases h : y.val ≤ x.val
  · left
    rw [Felt.val_sub, show PRIME - y.val + x.val = PRIME + (x.val - y.val) from by
      have := y.isLt; omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
    omega
  · right
    rw [Felt.val_add, Felt.val_sub, val_two128, Nat.mod_add_mod,
      show PRIME - y.val + x.val + 2^128 = PRIME + (2^128 + x.val - y.val) from by
        have := y.isLt; omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_trans (by omega) (by decide : 2^128 < PRIME))]
    omega

private theorem sumRange {L : Nat} (hL : L ≤ 2^128) {x y : Felt} (hx : x.val < L) (hy : y.val < L) :
    (x + y).val < L ∨ ∃ w : Felt, w.val < 2^128 ∧ w + Felt.ofInt L = x + y := by
  have large : 2^128 + 2^128 < PRIME := by decide
  by_cases h : (x + y).val < L
  · exact .inl h
  have total := Felt.val_add_of_lt (a := x) (b := y) (by omega)
  have small : x.val + y.val - L < L := by omega
  have low : (Felt.ofNat' (x.val + y.val - L)).val = x.val + y.val - L := by
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine .inr ⟨Felt.ofNat' (x.val + y.val - L), by omega, ?_⟩
  apply Fin.ext
  rw [Felt.val_add, low, Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast,
    Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega), total]

/-- The full-width addition witness uses the actual carry or ordinary path. -/
theorem add128_constructed {x y : Felt} (hx : x.val < 2^128) (hy : y.val < 2^128) :
    ∃ c, u128OverflowingAddImpl 1000 binary = some c ∧
      Constructed c binary [[pointer], [x], [y]] :=
  ⟨_, rfl, carryConstruct true _ (by decide) x y (x + y) rfl (sumRange (Nat.le_refl _) hx hy)⟩

private def smallBody (L : Nat) :=
  smallAddCode L ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩ ⟨.fp, 2⟩ 1000

-- Instruction headers are independent of the modulus. Use the width-8
-- headers as a common spelling. Each fetch must still agree with the actual
-- code, and the immediate operands at PCs 4 and 10 must agree with L.
private def smallWord (i : Fin 12) : Felt :=
  Felt.ofInt ((wordsOf (smallBody 256))[i.val]'i.isLt)

private def smallInstr (i : Fin 8) : Instruction :=
  ((smallBody 256)[i.val]'i.isLt).repr.1

private def smallImage (L : Nat) (x y flag a b check : Felt) :=
  image (smallBody L) [x, y, flag, a, b] [check]

private def bias (L : Nat) := Felt.ofInt (2^128 - (L : Int))

private theorem smallChoice (L : Nat) (x y flag a b check : Felt) :
    Step (smallImage L x y flag a b check) start ⟨if flag = 0 then 2 else 8, 68, 64⟩ := by
  refine Step.mk (w := smallWord 0) (i := smallInstr 0)
    (o := ⟨flag, 0, Felt.ofNat' 8, none⟩) (dstA := 67) (op0A := 63) (op1A := 1)
    rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
  all_goals rfl

private theorem smallCarry (L : Nat) (x y w : Felt) :
    Step (smallImage L x y 0 (x + y) w w) ⟨2, 68, 64⟩ ⟨3, 69, 64⟩ := by
  refine Step.mk (w := smallWord 2) (i := smallInstr 1)
    (o := ⟨x + y, x, y, some (x + y)⟩) (dstA := 68) (op0A := 65) (op1A := 66)
    rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  all_goals rfl

private theorem smallWrap (L : Nat) (x y w : Felt) (eq : w + Felt.ofInt L = x + y) :
    Step (smallImage L x y 0 (x + y) w w) ⟨3, 69, 64⟩ ⟨5, 70, 64⟩ := by
  refine Step.mk (w := smallWord 3) (i := smallInstr 2)
    (o := ⟨x + y, w, Felt.ofInt L, some (w + Felt.ofInt L)⟩)
    (dstA := 68) (op0A := 69) (op1A := 4)
    rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some eq) rfl rfl rfl
  all_goals rfl

private theorem smallCheck (L : Nat) (x y w : Felt) :
    Step (smallImage L x y 0 (x + y) w w) ⟨5, 70, 64⟩ ⟨6, 70, 64⟩ := by
  refine Step.mk (w := smallWord 5) (i := smallInstr 3)
    (o := ⟨w, pointer, w, some w⟩) (dstA := 69) (op0A := 64) (op1A := 128)
    rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  all_goals rfl

private theorem smallJump (L : Nat) (x y w : Felt) :
    Step (smallImage L x y 0 (x + y) w w) ⟨6, 70, 64⟩ ⟨1000, 70, 64⟩ := by
  refine Step.mk (w := smallWord 6) (i := smallInstr 4)
    (o := ⟨0, 0, Felt.ofNat' 994, some (Felt.ofNat' 994)⟩) (dstA := 63) (op0A := 63) (op1A := 7)
    rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
  all_goals rfl

private def smallOrdinary (L : Nat) (x y : Felt) :=
  smallImage L x y 1 (x + y + bias L) (x + y) (x + y + bias L)

private theorem smallSum (L : Nat) (x y : Felt) :
    Step (smallOrdinary L x y) ⟨8, 68, 64⟩ ⟨9, 69, 64⟩ := by
  refine Step.mk (w := smallWord 8) (i := smallInstr 5)
    (o := ⟨x + y, x, y, some (x + y)⟩) (dstA := 69) (op0A := 65) (op1A := 66)
    rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  all_goals rfl

private theorem smallBias (L : Nat) (x y : Felt) :
    Step (smallOrdinary L x y) ⟨9, 69, 64⟩ ⟨11, 70, 64⟩ := by
  let v := x + y + bias L
  refine Step.mk (w := smallWord 9) (i := smallInstr 6)
    (o := ⟨v, x + y, bias L, some v⟩) (dstA := 68) (op0A := 69) (op1A := 10)
    rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  all_goals rfl

private theorem smallChecked (L : Nat) (x y : Felt) :
    Step (smallOrdinary L x y) ⟨11, 70, 64⟩ ⟨12, 70, 64⟩ := by
  let v := x + y + bias L
  refine Step.mk (w := smallWord 11) (i := smallInstr 7)
    (o := ⟨v, pointer, v, some v⟩) (dstA := 68) (op0A := 64) (op1A := 128)
    rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  all_goals rfl

private theorem biasRange {L : Nat} (hL : L ≤ 2^128) {z : Felt} (h : z.val < L) :
    (z + bias L).val < 2^128 := by
  have : 2^128 < PRIME := by decide
  unfold bias
  rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- With smaller widths the ordinary path checks the biased sum. The
overflow path checks the sum after subtracting the word modulus. -/
theorem addSmall_constructed {L : Nat} (hL : L ≤ 2^128) {x y : Felt}
    (hx : x.val < L) (hy : y.val < L) :
    ∃ c, smallOverflowingAddImpl L 1000 binary = some c ∧
      Constructed c binary [[pointer], [x], [y]] := by
  have short : (wordsOf (smallBody L)).length ≤ 64 := by change 12 ≤ 64; decide
  refine ⟨_, rfl, ?_⟩
  rcases sumRange hL hx hy with ordinary | ⟨w, bound, eq⟩
  · let v := x + y + bias L
    refine construct [x, y, 1, v, x + y] [v] short ?_ rfl rfl
      (by simpa [v] using biasRange hL ordinary) ?_
    · change ∀ br ∈ (_ : List BranchImpl), ¬ InRange 0 12 (br.exit.pc 0 12)
      intro br hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> dsimp only <;> decide
    change ∃ t n, RunIn (smallOrdinary L x y) (InRange 0 12) n start t ∧ ¬ InRange 0 12 t.pc
    exact ⟨⟨12, 70, 64⟩, 4, .step (by decide) (smallChoice L x y 1 v (x + y) v)
      (.step (by decide) (smallSum L x y) (.step (by decide) (smallBias L x y)
        (.step (by decide) (smallChecked L x y) (.done _)))), by decide⟩
  · refine construct [x, y, 0, x + y, w] [w] short ?_ rfl rfl (by simpa using bound) ?_
    · change ∀ br ∈ (_ : List BranchImpl), ¬ InRange 0 12 (br.exit.pc 0 12)
      intro br hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> dsimp only <;> decide
    change ∃ t n, RunIn (smallImage L x y 0 (x + y) w w) (InRange 0 12) n start t ∧
      ¬ InRange 0 12 t.pc
    exact ⟨⟨1000, 70, 64⟩, 5, .step (by decide) (smallChoice L x y 0 (x + y) w w)
      (.step (by decide) (smallCarry L x y w) (.step (by decide) (smallWrap L x y w eq)
        (.step (by decide) (smallCheck L x y w) (.step (by decide) (smallJump L x y w) (.done _))))),
      by decide⟩

end HairyCairoSpec.Refine
