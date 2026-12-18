import HairyCairoSpec.Refine.Libfuncs.Interval
import HairyCairoSpec.Sierra.Libfuncs.Storage

/-! # Reduction to a Starknet storage base address

The high path subtracts the bound and proves the result is below
PRIME - bound. The low path proves the unchanged value is below the
bound with a guarded linear split. A zero guard would execute a
contradictory assertion. No property of the split hints is assumed.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

namespace Storage

/-- One subtraction suffices because PRIME is below twice the modulus. -/
theorem reduce {x : Felt}
    (h : (x - Felt.ofInt storageBound).val < PRIME - storageBound) :
    x - Felt.ofInt storageBound = Felt.ofNat' (x.val % storageBound) := by
  have ge := complement (v := x) (shift := 0) (len := storageBound) (Nat.zero_le _)
    (by decide) h
  rw [show Felt.ofInt (0 : Nat) = 0 by decide, Fin.add_zero] at ge
  have lim := x.isLt
  have upper : PRIME < storageBound + storageBound := by decide
  have small : storageBound < PRIME := by decide
  apply Fin.ext
  rw [Felt.val_sub, Felt.ofInt_natCast, Felt.val_ofNat', Nat.mod_eq_of_lt small,
    Felt.val_ofNat', Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt (show x.val - storageBound < storageBound by omega),
    show PRIME - storageBound + x.val = PRIME + (x.val - storageBound) by omega,
    Nat.add_mod_left]


theorem unchanged {x : Felt} (h : x.val < storageBound) :
    x = Felt.ofNat' (x.val % storageBound) := by
  apply Fin.ext
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt x.isLt]

/-- Subtract the bound and perform a split using M = 2^128 - 1. -/
def high (rc : CellRef) (k : Nat) (a : CellRef) : Checks :=
  diff (tmp 6) a (.imm storageBound) :: splitOne rc k (tmp 6) (PRIME - storageBound) true

/-- Copy the value and use the split with M = 2^128 - 2. -/
def low (rc : CellRef) (k : Nat) (a : CellRef) : Checks :=
  ⟨tmp 6, .deref a, true⟩ :: splitTwo rc k (tmp 6) storageBound 0

/-- TestLessThan places the flag in cell five. -/
def test : Instr := ⟨.jnz (.imm 14) (tmp 5), true⟩

/-- The high path skips the entire low path. -/
def skip : Instr := ⟨.jump (.imm 17) true, false⟩

/-- The low path's final jump must skip the panic. -/
def guardSplit : Instr := ⟨.jnz (.imm 4) ((tmp 4).shift 7), false⟩

/-- Compare both the opcodes and every immediate against this layout. -/
def code (rc : CellRef) (k : Nat) (a : CellRef) : List Instr :=
  test :: ((high rc k a).emit 1 ++ (skip :: ((low rc k a).emit 1 ++ [guardSplit, unsafePanicInstr])))

/-- Both paths produce the same reference pair. -/
def outs (rc : CellRef) (k : Nat) : List RefExpr := [advance rc k 3, [.deref (tmp 6)]]

theorem result {rc : CellRef} {k : Nat} {mem : Memory} {s : Registers} {p x : Felt}
    (ptr : rc.read mem s = some p)
    (val : (tmp 6).read mem s = some (Felt.ofNat' (x.val % storageBound))) :
    Result mem s storageBase 0 [[p + Felt.ofInt k], [x]] (outs rc k) := by
  refine ⟨_, ?_, rfl, p + Felt.ofInt k, x, rfl, rfl⟩
  simp [outs, evalRefs, eval_advance _ _ ptr]
  simp [RefExpr.eval, CellExpr.eval, val]

end Storage

open Storage

/-- The flag selects either nine or ten instructions. -/
def storageBaseImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r, ra] => do
    let (rc, k) ← r.asBuffer
    let a ← ra.asDeref
    let left := (Storage.high rc k a).emit 1
    let right := (Storage.low rc k a).emit 1
    guard ((Storage.code rc k a).all Instr.valid && codeSize left == 10 && codeSize right == 11 &&
      apIncs left == 6 && apIncs right == 6 && left.length == 7 && right.length == 8)
    pure ⟨Storage.code rc k a,
      [⟨.fallthrough, 7, .test (tmp 5) 9 10, (Storage.outs rc k).map (RefExpr.shift 7)⟩],
      3, some (rc, k)⟩
  | _ => none

set_option maxHeartbeats 600000 in
theorem storageBaseImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : storageBaseImpl ins = some c) : c.Implements storageBase ins := by
  unfold storageBaseImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hr, a, ha, _, valid, built⟩ := h
  unfold guard at valid
  split at valid
  case isFalse => cases valid
  rename_i ok
  cases built
  intro mem s t n vs hs run exit
  obtain ⟨p, vs, hp, hv, rfl⟩ := inputBuffer hr hs.inputs
  obtain ⟨x, vs, hx, endVs, rfl⟩ := inputCell ha hv
  cases endVs
  have load := hs.loaded
  have real := hs.pcBound
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨ok, sizeH⟩, sizeL⟩, apH⟩, apL⟩, lenH⟩, lenL⟩ := ok
  simp only [Storage.code, List.all_cons, List.all_append, Bool.and_eq_true] at ok
  obtain ⟨vt, vh, vs, vl, vg, _⟩ := ok
  simp only [Storage.code, loaded_cons, loaded_appendCode] at load
  obtain ⟨lt, lh, ls, ll, lg, lp, _⟩ := load
  have st : test.size = 2 := rfl
  have sj : skip.size = 2 := rfl
  have sg : guardSplit.size = 2 := rfl
  have size : codeSize (Storage.code rc k a) = 29 := by
    simp only [Storage.code, codeSize_cons, size_append, st, sj, sg, sizeH, sizeL]
    rfl
  rw [st] at lh ls ll lg lp
  rw [sizeH] at ls ll lg lp
  rw [sj] at ll lg lp
  rw [sizeL] at lg lp
  rw [sg] at lp
  simp only [Compiled.size, size, InRange] at run exit
  obtain ⟨u, _, rfl, ⟨flag, vf, hz, hn, ua, uf⟩, rest⟩ := run.stepAt (ins := test)
    ⟨by omega, by omega⟩ exit vt lt
  have ap : u.ap = s.ap + 1 := ua
  by_cases z : flag = 0
  · have pc := hz z
    rw [st] at pc
    rw [← pc] at lh ls
    obtain ⟨h, _, rfl, after⟩ := RunIn.asserts ((high rc k a).isAssert 1) vh lh
      (fun _ _ => ⟨by omega, by omega⟩) rest exit
    have highEnd := u.afterAsserts_pc ((high rc k a).emit 1)
    rw [sizeH] at highEnd
    obtain ⟨v, _, rfl, ⟨off, ho, pos, va, vf'⟩, tail⟩ := after.stepAt (ins := skip)
      ⟨by omega, by omega⟩ exit vs (by rw [highEnd]; exact ls)
    cases ho
    simp only [jumpTarget, ite_true] at pos
    rw [relJump_small (by omega) (by decide) (by decide)] at pos
    have pc' : v.pc = s.pc + 29 := by omega
    obtain ⟨rfl, rfl⟩ := tail.stop (fun h => by have := h.2; omega)
    have a' : t.ap = s.ap + 7 := by
      rw [va, Registers.afterAsserts_ap, ap, apH]
      rfl
    have f' := vf'.trans ((u.afterAsserts_fp ((high rc k a).emit 1)).trans uf)
    have checks := Checks.of_run ap uf h
    have val := read_diff checks.1 hx rfl
    have small := splitOne_bound hs.entry hp val checks.2
    rw [Storage.reduce small] at val
    obtain ⟨_, refs, rel⟩ := Storage.result (k := k) (x := x) hp val
    refine ⟨0, _, _, rfl, ?_, a', f', ?_, (evalRefs_shift a' f' _).trans refs, rel⟩
    · simp only [Exit.pc, Compiled.size, size, pc']
    · simp only [StepCount.eval, vf, z, ↓reduceIte, lenH]
  · obtain ⟨_, ho, pc⟩ := hn z
    cases ho
    rw [relJump_small (by omega) (by decide) (by decide)] at pc
    have pc' : u.pc = s.pc + 2 + 10 + 2 := by omega
    rw [← pc'] at ll lg lp
    obtain ⟨h, _, rfl, after⟩ := RunIn.asserts ((low rc k a).isAssert 1) vl ll
      (fun _ _ => ⟨by omega, by omega⟩) rest exit
    have lowEnd := u.afterAsserts_pc ((low rc k a).emit 1)
    rw [sizeL] at lowEnd
    have a' : (u.afterAsserts ((low rc k a).emit 1)).ap = s.ap + 7 := by
      rw [Registers.afterAsserts_ap, ap, apL]
    have f' := (u.afterAsserts_fp ((low rc k a).emit 1)).trans uf
    obtain ⟨v, _, rfl, ⟨w, hw, zero, nz, va, vf'⟩, tail⟩ := after.stepAt (ins := guardSplit)
      ⟨by omega, by omega⟩ exit vg (by rw [lowEnd]; exact lg)
    rw [CellRef.read_shift a' f'] at hw
    have nonzero : w ≠ 0 := by
      intro eq
      have pos := zero eq
      rw [sg] at pos
      exact panic_absurd ⟨by omega, by omega⟩ (by rw [pos, lowEnd]; exact lp) tail exit
    obtain ⟨_, ho, pos⟩ := nz nonzero
    cases ho
    rw [relJump_small (by omega) (by decide) (by decide)] at pos
    have pc'' : v.pc = s.pc + 29 := by omega
    obtain ⟨rfl, rfl⟩ := tail.stop (fun h => by have := h.2; omega)
    have ap' : t.ap = s.ap + 7 := by rw [va, a']; rfl
    have fp' := vf'.trans f'
    have checks := Checks.of_run ap uf h
    have val : (tmp 6).read mem s = some x := by
      simpa [Check.Holds, ResOperand.eval, hx] using checks.1
    have small := splitTwo_bound hs.entry hp val checks.2 (by rw [hw]; simpa using nonzero)
    rw [Storage.unchanged small] at val
    obtain ⟨_, refs, rel⟩ := Storage.result (k := k) (x := x) hp val
    refine ⟨0, _, _, rfl, ?_, ap', fp', ?_, (evalRefs_shift ap' fp' _).trans refs, rel⟩
    · simp only [Exit.pc, Compiled.size, size, pc'']
    · simp only [StepCount.eval, vf, Option.some.injEq, z, ↓reduceIte, lenL]

end HairyCairoSpec.Refine
