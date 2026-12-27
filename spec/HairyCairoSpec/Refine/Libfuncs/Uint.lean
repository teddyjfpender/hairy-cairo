import HairyCairoSpec.Refine.CanRun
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

The flag in the first temporary slot witnesses the branch. The range check constrains
the raw value on fallthrough and the adjusted value on the jump path.
-/

/-- Addition and subtraction put the raw result `d` into a cell and check either `d` or, on the
jump path, the result `w` adjusted by 2^128. -/
private theorem carryConstruct (add : Bool) (L : Nat) {x y d w : Felt}
    (first : cond add (x + y = d) (d + y = x))
    (range : d.val < 2^128 ∨
      w.val < 2^128 ∧ cond add (w + Felt.ofInt (2^128) = d) (d + Felt.ofInt (2^128) = w)) :
    ∃ c, cond add (u128OverflowingAddImpl 1000 binary) (uintOverflowingSubImpl L 1000 binary) = some c ∧
      Constructed c binary [[pointer], [x], [y]] := by
  rcases range with raw | ⟨adjusted, wrap⟩
  · cases add
    all_goals refine ⟨_, rfl, CanRun.construct [x, y, 1, d, 0] [d] rfl
      (List.forall_mem_singleton.mpr raw) ?_⟩
    · exact .first (diff (tmp 1) ⟨.fp, 1⟩ (.deref ⟨.fp, 2⟩)) ⟨_, rfl, congrArg some first⟩ <|
        .skip 3 (a := tmp 0) (x := 1) rfl (by decide) <|
        .last [atPtr (tmp 1) ⟨.fp, 0⟩ 0] ⟨checked rfl rfl, trivial⟩
    · exact .first (plus (tmp 1) ⟨.fp, 1⟩ (.deref ⟨.fp, 2⟩)) ⟨_, rfl, congrArg some first⟩ <|
        .skip 3 (a := tmp 0) (x := 1) rfl (by decide) <|
        .last [atPtr (tmp 1) ⟨.fp, 0⟩ 0] ⟨checked rfl rfl, trivial⟩
  · cases add
    all_goals refine ⟨_, rfl, CanRun.construct [x, y, 0, d, w] [w] rfl
      (List.forall_mem_singleton.mpr adjusted) ?_⟩
    · exact .first (diff (tmp 1) ⟨.fp, 1⟩ (.deref ⟨.fp, 2⟩)) ⟨_, rfl, congrArg some first⟩ <|
        .zero (a := tmp 0) rfl <| .block [plus (tmp 2) (tmp 1) (.imm (2 ^ 128)), atPtr (tmp 2) ⟨.fp, 0⟩ 0]
          ⟨⟨_, rfl, congrArg some wrap⟩, checked rfl rfl, trivial⟩ <| .leave 1000
    · exact .first (plus (tmp 1) ⟨.fp, 1⟩ (.deref ⟨.fp, 2⟩)) ⟨_, rfl, congrArg some first⟩ <|
        .zero (a := tmp 0) rfl <| .block [diff (tmp 2) (tmp 1) (.imm (2 ^ 128)), atPtr (tmp 2) ⟨.fp, 0⟩ 0]
          ⟨⟨_, rfl, congrArg some wrap⟩, checked rfl rfl, trivial⟩ <| .leave 1000

/-- A subtraction trace needs a range check on either the raw difference
or the difference biased by 2^128. No unsigned interpretation is assumed. -/
theorem sub_checked_constructed (L : Nat) {x y : Felt}
    (range : (x - y).val < 2^128 ∨ (x - y + Felt.ofInt (2^128)).val < 2^128) :
    ∃ c, uintOverflowingSubImpl L 1000 binary = some c ∧
      Constructed c binary [[pointer], [x], [y]] :=
  carryConstruct false L (by grind : x - y + y = x) (range.imp_right (⟨·, rfl⟩))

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
      Constructed c binary [[pointer], [x], [y]] := by
  rcases sumRange (Nat.le_refl _) hx hy with ordinary | ⟨w, adjusted⟩
  · exact carryConstruct true 0 (w := 0) rfl (.inl ordinary)
  · exact carryConstruct true 0 rfl (.inr adjusted)

private def bias (L : Nat) := Felt.ofInt (2^128 - (L : Int))

private theorem biasRange {L : Nat} (hL : L ≤ 2^128) {z : Felt} (h : z.val < L) :
    (z + bias L).val < 2^128 := by
  unfold bias
  have : 2^128 < PRIME := by decide
  rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- With smaller widths the ordinary path checks the biased sum. The
overflow path checks the sum after subtracting the word modulus. -/
theorem addSmall_constructed {L : Nat} (hL : L ≤ 2^128) {x y : Felt}
    (hx : x.val < L) (hy : y.val < L) :
    ∃ c, smallOverflowingAddImpl L 1000 binary = some c ∧
      Constructed c binary [[pointer], [x], [y]] := by
  refine ⟨_, rfl, ?_⟩
  rcases sumRange hL hx hy with ordinary | ⟨w, bound, eq⟩
  · have fits := biasRange hL ordinary
    generalize h : x + y + bias L = v at fits
    exact CanRun.construct [x, y, 1, v, x + y] [v] rfl (List.forall_mem_singleton.mpr fits) <|
      .skip 4 (a := tmp 0) (x := 1) rfl (by decide) <|
        .last [plus (tmp 2) ⟨.fp, 1⟩ (.deref ⟨.fp, 2⟩), plus (tmp 1) (tmp 2) (.imm (2 ^ 128 - L)),
          atPtr (tmp 1) ⟨.fp, 0⟩ 0] ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, congrArg some h⟩, checked rfl rfl, trivial⟩
  · exact CanRun.construct [x, y, 0, x + y, w] [w] rfl (List.forall_mem_singleton.mpr bound) <|
      .zero (a := tmp 0) rfl <|
        .block [plus (tmp 1) ⟨.fp, 1⟩ (.deref ⟨.fp, 2⟩), diff (tmp 2) (tmp 1) (.imm L),
          atPtr (tmp 2) ⟨.fp, 0⟩ 0] ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, congrArg some eq⟩, checked rfl rfl, trivial⟩ <|
        .leave 1000

end HairyCairoSpec.Refine
