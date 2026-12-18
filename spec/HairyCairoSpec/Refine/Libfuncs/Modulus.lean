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

theorem finish_reject {T : Int} {j : Nat} (valid : (reject T j).valid = true)
    (load : Loaded mem u.pc (reject T j).words)
    (pos : u.pc = s.pc + j) (small : j < 16) (ua : u.ap = s.ap + 1) (uf : u.fp = s.fp)
    (out : ¬ InRange s.pc 16 (Exit.pc s.pc 16 (.jump 8 (T-8))))
    (run : RunIn mem (InRange s.pc 16) n u t) (exit : ¬ InRange s.pc 16 t.pc) :
    n = 1 ∧ t.pc = Exit.pc s.pc 16 (.jump 8 (T-8)) ∧ t.ap = s.ap + 1 ∧ t.fp = s.fp := by
  obtain ⟨v,m,rfl,⟨_,imm,pc,va,vf⟩,rest⟩ :=
    run.stepAt (by unfold InRange; omega) exit valid load
  cases imm
  have endpc : v.pc = Exit.pc s.pc 16 (.jump 8 (T-8)) := by
    rw [pc, pos]
    simp only [jumpTarget, ite_true, Exit.pc, Felt.val_ofInt, PRIME_eq]
    omega
  obtain ⟨rfl,rfl⟩ := rest.stop (endpc ▸ out)
  exact ⟨rfl, endpc, va.trans ua, vf.trans uf⟩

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

set_option maxHeartbeats 1000000 in
theorem circuitModulusImpl_sound {ins : List RefExpr} {T : Int} {comp : Compiled}
    (h : circuitModulusImpl T ins = some comp) : comp.Implements Circuit.modulus ins := by
  unfold circuitModulusImpl at h
  split at h
  case h_2 => cases h
  rename_i a b c d
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i valid
  cases h
  intro mem s t n vs e run exit
  change RunIn mem (InRange s.pc 16) n s t at run
  change ¬ InRange s.pc 16 t.pc at exit
  obtain ⟨x,y,z,w,_,hx,hy,hz,hw,done,rfl⟩ := inputFour e.inputs
  cases done
  have out := e.exitsOutside ⟨.jump 8 (T-8), 1, .test a 5 7, []⟩ (by simp [block])
  change ¬ InRange s.pc 16 (Exit.pc s.pc 16 (.jump 8 (T-8))) at out
  have load := e.loaded
  simp only [block, List.all_cons, List.all_nil, Bool.and_eq_true, and_true] at valid
  obtain ⟨v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇⟩ := valid
  have st (r : CellRef) (k n : Nat) (inc : Bool) : (test r k n inc).size = 2 := rfl
  have sr (j : Nat) : (reject T j).size = 2 := rfl
  have sd : ((diff (tmp 0) a (.imm 1) false).emit 1).size = 2 := rfl
  simp only [block, loaded_cons, st, sr, sd] at load
  obtain ⟨l₀,l₁,l₂,l₃,l₄,l₅,l₆,l₇,-⟩ := load
  have ok (pc : t.pc = s.pc + 16) (ap : t.ap = s.ap+1) (fp : t.fp = s.fp)
      (len : n = (.fork d (.fork c (.test b 4 1) 0) 0 : StepCount).eval mem s)
      (gt : 1 < Circuit.word [x,y,z,w]) :
      ∃ i ws, (block a b c d T).Outcome Circuit.modulus mem s t n [[x,y,z,w]] i ws :=
    ⟨0, _, _, rfl, pc, ap, fp, len, (evalRefs_shift ap fp _).trans e.inputs,
      _, rfl, rfl, Or.inl ⟨rfl,gt,rfl⟩⟩
  obtain ⟨s₁,_,rfl,a₁,f₁,r₁,⟨wz,p₁⟩ | ⟨wn,p₁⟩⟩ :=
    proceed v₀ l₀ (by simp [InRange]) e.pcBound (by decide) rfl rfl hw run exit
  case inr =>
    obtain ⟨rfl,rfl⟩ := r₁.stop (by unfold InRange; omega)
    exact ok p₁ a₁ f₁ (by simp [StepCount.eval, hw, wn])
      (by have := positive wn; simp only [Circuit.word]; omega)
  rw [← p₁] at l₁ l₂ l₃ l₄ l₅ l₆ l₇
  obtain ⟨s₂,_,rfl,a₂,f₂,r₂,⟨zz,p₂⟩ | ⟨zn,p₂⟩⟩ :=
    proceed v₁ l₁ (by unfold InRange; omega) e.pcBound (by decide) a₁ f₁ hz r₁ exit
  case inr =>
    obtain ⟨rfl,rfl⟩ := r₂.stop (by unfold InRange; omega)
    exact ok (by omega) a₂ f₂ (by simp [StepCount.eval, hw, wz, hz, zn])
      (by have := positive zn; simp only [Circuit.word]; omega)
  rw [← p₂] at l₂ l₃ l₄ l₅ l₆ l₇
  obtain ⟨s₃,_,rfl,a₃,f₃,r₃,⟨yz,p₃⟩ | ⟨yn,p₃⟩⟩ :=
    proceed v₂ l₂ (by unfold InRange; omega) e.pcBound (by decide) a₂ f₂ hy r₂ exit
  case inr =>
    obtain ⟨rfl,rfl⟩ := r₃.stop (by unfold InRange; omega)
    exact ok (by omega) a₃ f₃ (by simp [StepCount.eval, hw, wz, hz, zz, hy, yn])
      (by have := positive yn; simp only [Circuit.word]; omega)
  rw [← p₃] at l₃ l₄ l₅ l₆ l₇
  obtain ⟨s₄,_,rfl,a₄,f₄,r₄,⟨xz,p₄⟩ | ⟨xn,p₄⟩⟩ :=
    proceed v₃ l₃ (by unfold InRange; omega) e.pcBound (by decide) a₃ f₃ hx r₃ exit
  · rw [← p₄] at l₄
    obtain ⟨rfl,pc,ap,fp⟩ := finish_reject v₄ l₄ (by omega) (by decide) a₄ f₄ out r₄ exit
    exact ⟨1, [], _, rfl, pc, ap, fp, by simp [StepCount.eval, hx, xz],
      rfl, _, rfl, rfl, Or.inr ⟨rfl, by rw [xz,yz,zz,wz]; decide, rfl⟩⟩
  have active : s₄.pc = s₃.pc + 2 + 2 := by omega
  rw [← active] at l₅ l₆ l₇
  obtain ⟨s₅,_,rfl,eq,r₅⟩ := r₄.stepAt (by unfold InRange; omega) exit v₅ l₅
  obtain ⟨⟨_,lhs,rhs⟩,p₅,a₅,f₅⟩ := eq
  change s₅.pc = s₄.pc+2 at p₅
  change s₄.ap = s.ap+1 at a₄
  have check : (diff (tmp 0) a (.imm 1) false).Holds mem s := by
    rw [CellRef.read_shift a₄ f₄] at lhs
    rw [eval_adjust a₄ f₄] at rhs
    exact ⟨_,lhs,rhs⟩
  have hd := read_diff check hx rfl
  have ap : s₅.ap = s.ap+1 := a₅.trans a₄
  have fp := f₅.trans f₄
  rw [← p₅] at l₆ l₇
  obtain ⟨s₆,_,rfl,a₆,f₆,r₆,⟨zero,p₆⟩ | ⟨nz,p₆⟩⟩ :=
    proceed v₆ l₆ (by unfold InRange; omega) e.pcBound (by decide) ap fp hd r₅ exit
  · rw [← p₆] at l₇
    obtain ⟨rfl,pc,ap,fp⟩ := finish_reject v₇ l₇ (by omega) (by decide) a₆ f₆ out r₆ exit
    have one : x = Felt.ofInt 1 := by grind
    exact ⟨1, [], _, rfl, pc, ap, fp, by simp [StepCount.eval, hx, xn],
      rfl, _, rfl, rfl, Or.inr ⟨rfl, by rw [one,yz,zz,wz]; decide, rfl⟩⟩
  · obtain ⟨rfl,rfl⟩ := r₆.stop (by unfold InRange; omega)
    have ne : x.val ≠ 1 := fun he => nz (by
      have h : x = Felt.ofInt 1 := Fin.ext (he.trans (by decide))
      rw [h, Fin.sub_self])
    have gt := positive xn
    exact ok (by omega) a₆ f₆ (by simp [StepCount.eval, hw, wz, hz, zz, hy, yz])
      (by simp only [Circuit.word]; omega)

end HairyCairoSpec.Refine
