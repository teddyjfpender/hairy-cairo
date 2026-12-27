import HairyCairoSpec.Refine.Libfuncs.Circuit

/-! # Rejecting the two invalid circuit moduli

The high three limbs can each short-circuit to success. The low limb
first excludes zero and then tests the difference from one. The two
external jumps have distinct displacements to the same target.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Read four consecutive dereferenced input references. -/
theorem inputFour {mem : Memory} {s : Registers} {a b c d : CellRef}
    {rs : List RefExpr} {vs : List Value}
    (h : evalRefs mem s ([.deref a,.deref b,.deref c,.deref d] :: rs) = some vs) :
    ∃ x y z w xs, a.read mem s = some x ∧ b.read mem s = some y ∧
      c.read mem s = some z ∧ d.read mem s = some w ∧
      evalRefs mem s rs = some xs ∧ vs = [x,y,z,w] :: xs := by
  obtain ⟨v, xs, hv, hxs, rfl⟩ := evalRefs_cons.mp h
  simp only [RefExpr.eval, List.mapM_cons, List.mapM_nil, CellExpr.eval,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
  obtain ⟨x,hx,_,⟨y,hy,_,⟨z,hz,_,⟨w,hw,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hv
  exact ⟨x,y,z,w,xs,hx,hy,hz,hw,hxs,rfl⟩

namespace CircuitModulus

/-- A forward conditional jump at a known allocation depth. -/
def test (r : CellRef) (ap delta : Nat) (inc : Bool := false) : Instr :=
  ⟨.jnz (.imm delta) (r.shift ap), inc⟩

/-- External branch from either rejecting arm. -/
def reject (T : Int) (at_ : Nat) : Instr := ⟨.jump (.imm (T-at_)) true, false⟩

/-- All six possible execution paths allocate one cell. -/
def block (a b c d : CellRef) (T : Int) : Compiled :=
  let ins : List RefExpr := [[.deref a,.deref b,.deref c,.deref d]]
  ⟨[test d 0 16 true, test c 1 14, test b 1 12, test a 1 4, reject T 8,
    (diff (tmp 0) a (.imm 1) false).emit 1, test (tmp 0) 1 4, reject T 14],
   [⟨.fallthrough, 1, .fork d (.fork c (.test b 4 1) 0) 0, ins.map (RefExpr.shift 1)⟩,
    ⟨.jump 8 (T-8), 1, .test a 5 7, []⟩], 0, none⟩

variable {mem : Memory} {s t u : Registers} {n : Nat}

/-- One of the fixed forward tests, with exact registers at the next pc. -/
theorem proceed {r : CellRef} {ap delta : Nat} {inc : Bool} {x : Felt}
    (valid : (test r ap delta inc).valid = true)
    (load : Loaded mem u.pc (test r ap delta inc).words)
    (pos : InRange s.pc 16 u.pc) (bound : s.pc < 2^64) (small : delta ≤ 16)
    (ua : u.ap = s.ap + ap) (uf : u.fp = s.fp) (hx : r.read mem s = some x)
    (run : RunIn mem (InRange s.pc 16) n u t) (exit : ¬ InRange s.pc 16 t.pc) :
    ∃ v m, n = m+1 ∧ v.ap = s.ap + (ap + incApBy inc) ∧ v.fp = s.fp ∧
      RunIn mem (InRange s.pc 16) m v t ∧
      ((x = 0 ∧ v.pc = u.pc+2) ∨ (x ≠ 0 ∧ v.pc = u.pc+delta)) := by
  obtain ⟨v,m,rfl,⟨y,hy,zero,nz,va,vf⟩,rest⟩ := run.stepAt pos exit valid load
  rw [CellRef.read_shift ua uf] at hy
  cases hy.symm.trans hx
  refine ⟨v,m,rfl,by rw [va, ua, Nat.add_assoc]; rfl,vf.trans uf,rest,?_⟩
  by_cases h : x = 0
  · exact Or.inl ⟨h, zero h⟩
  obtain ⟨_, imm, pc⟩ := nz h
  cases imm
  unfold InRange at pos
  rw [relJump_small (by omega) (by omega) (by omega)] at pc
  exact Or.inr ⟨h, by simpa using pc⟩

theorem positive {x : Felt} (h : x ≠ 0) : 0 < x.val :=
  Nat.pos_of_ne_zero fun e => h (Fin.ext e)

end CircuitModulus

open CircuitModulus

/-- A branch for all values greater than one and a branch for zero or one. -/
def circuitModulusImpl (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [[.deref a,.deref b,.deref c,.deref d]] =>
    let code := block a b c d T
    if code.code.all Instr.valid then some code else none
  | _ => none

theorem circuitModulusImpl_sound {ins : List RefExpr} {T : Int} {comp : Compiled}
    (h : circuitModulusImpl T ins = some comp) : comp.Implements Circuit.modulus ins := by
  unfold circuitModulusImpl at h
  split at h
  case h_2 => cases h
  rename_i a b c d
  dsimp only at h
  split at h <;> cases h
  rename_i valid
  refine Follow.implements (sem := fun _ => Circuit.modulus) valid fun mem s vs e => ?_
  obtain ⟨x, y, z, w, _, hx, hy, hz, hw, done, rfl⟩ := inputFour e.inputs
  cases done
  have accept {n : Nat}
      (len : (.fork d (.fork c (.test b 4 1) 0) 0 : StepCount).eval mem s = n)
      (gt : 1 < Circuit.word [x, y, z, w]) :
      (block a b c d T).Leaves Circuit.modulus mem s [[x, y, z, w]] .fallthrough 1 n :=
    Compiled.leaves 0 rfl len ⟨_, e.inputs, _, rfl, rfl, Or.inl ⟨rfl, gt, rfl⟩⟩
  have refuse {n j : Nat} {k : Int} (len : (StepCount.test a 5 7).eval mem s = n)
      (le : Circuit.word [x, y, z, w] ≤ 1) (target : (8 : Nat) + (T - 8) = j + k) :
      (block a b c d T).Leaves Circuit.modulus mem s [[x, y, z, w]] (.jump j k) 1 n :=
    (Compiled.leaves (sem := Circuit.modulus) 1 (outs := []) rfl len
      ⟨[], rfl, _, rfl, rfl, Or.inr ⟨rfl, le, rfl⟩⟩).from target
  refine .skip 7 (a := d) (fun top => ?_) fun v read nz => .fall ?_
  case refine_2 =>
    cases hw.symm.trans read
    exact accept (by simp [StepCount.eval, hw, nz])
      (by have := positive nz; simp only [Circuit.word]; omega)
  cases hw.symm.trans top
  refine .skip 6 (a := c) (fun third => ?_) fun v read nz => .fall ?_
  case refine_2 =>
    cases hz.symm.trans read
    exact accept (by simp [StepCount.eval, hw, hz, nz])
      (by have := positive nz; simp only [Circuit.word]; omega)
  cases hz.symm.trans third
  refine .skip 5 (a := b) (fun second => ?_) fun v read nz => .fall ?_
  case refine_2 =>
    cases hy.symm.trans read
    exact accept (by simp [StepCount.eval, hw, hz, hy, nz])
      (by have := positive nz; simp only [Circuit.word]; omega)
  cases hy.symm.trans second
  refine .skip 1 (a := a) (fun low => .leave ?_) fun v read nz =>
    .block [diff (tmp 0) a (.imm 1) false] fun ⟨sub, _⟩ =>
    .skip 1 (a := tmp 0) (fun one => .leave ?_) fun _ apart ne => .fall ?_
  · cases hx.symm.trans low
    exact refuse (by simp [StepCount.eval, hx]) (by decide) rfl
  all_goals
    cases hx.symm.trans read
    have hd := read_diff sub hx rfl
  · have eq : x = Felt.ofInt 1 := by have := hd.symm.trans one; grind
    exact refuse (n := 7) (j := 14) (by simp [StepCount.eval, hx, nz]) (by rw [eq]; decide) (by omega)
  · have big : x.val ≠ 1 := fun he => ne (by
      have eq : x = Felt.ofInt 1 := Fin.ext (he.trans (by decide))
      have := hd.symm.trans apart; grind)
    have := positive nz
    exact accept (n := 6) (by simp [StepCount.eval, hw, hz, hy]) (by simp only [Circuit.word]; omega)

end HairyCairoSpec.Refine
