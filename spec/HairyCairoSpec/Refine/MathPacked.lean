import HairyCairoSpec.Refine.Libfuncs.Packed
import HairyCairoSpec.Refine.MathUnsigned

/-! # Constructive packed arithmetic for the scalar and four-lane domains -/

namespace HairyCairoSpec.Refine.MathPacked

open Sierra Casm Packed LocalWitness MathUnsigned

/-- Use reduced coefficients for both inputs, with a nonzero divisor. -/
def Admits (scalar : Bool) (op : Qm.Op) (a b : Q) : Prop :=
  Qm.Domain scalar a ∧ Qm.Domain scalar b ∧ (op = .div → b ≠ base 0)

theorem populated (scalar : Bool) (op : Qm.Op) : ∃ a b, Admits scalar op a b :=
  ⟨base 0,base 1,fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,fun _ e =>
    (by decide : (1 : M) ≠ 0) (congrArg (fun q => q.x.a) e)⟩

/-- Independently specify the subtraction and division by reconstruction. -/
def Equation (a b z : Q) : Qm.Op → Prop
  | .add => z = a.add b
  | .sub => z.add b = a
  | .mul => z = a.mul b
  | .div => z.mul b = a

private theorem subtract (a b : Q) : (a.sub b).add b = a := by
  rcases a with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp only [Q.add,Q.sub,C.add,C.sub,Q.mk.injEq,C.mk.injEq]
  grind

variable {scalar : Bool} {op : Qm.Op} {a b : Q}

theorem unique (ok : Admits scalar op a b) (z : Q) :
    Equation a b z op ↔ z = op.value a b := by
  cases op with
  | add | mul => exact Iff.rfl
  | div => exact Q.div_iff (ok.2.2 rfl)
  | sub => exact ⟨fun h => Q.sub_of_add h,fun e => e.symm ▸ subtract a b⟩

theorem result (ok : Admits scalar op a b) :
    Exact (Qm.binary scalar op) [[a.pack],[b.pack]] ⟨0,[[(op.value a b).pack]]⟩ := by
  refine ⟨⟨a,b,rfl,ok⟩,Nat.zero_lt_one,
    ⟨rfl,a,b,rfl,rfl,domain_closed ok.1 ok.2.1 ok.2.2⟩,?_⟩
  rintro _ _ _ _ _ _ ⟨rfl,x,y,rfl,rfl,_⟩ ⟨rfl,z,w,eq,rfl,_⟩
  simp only [List.cons.injEq,and_true] at eq
  cases pack_inj eq.1
  cases pack_inj eq.2
  exact ⟨rfl,rfl⟩

/-- The checker needs no auxiliary witness for an inverse assertion. -/
theorem conditional (ok : Admits scalar op a b) {c : Compiled} {mem : Memory}
    {s t : Registers} {steps : Nat} {rs : List RefExpr}
    (built : qmBinaryImpl op rs = some c)
    (setting : c.Setting (Qm.binary scalar op) rs mem s [[a.pack],[b.pack]])
    (run : RunIn mem (InRange s.pc c.size) steps s t) (exit : ¬ InRange s.pc c.size t.pc) :
    c.Outcome (Qm.binary scalar op) mem s t steps [[a.pack],[b.pack]] 0 [[(op.value a b).pack]] := by
  obtain ⟨br,ys,out⟩ := qmBinaryImpl_sound scalar built mem s t steps _ setting run exit
  have rel : (Qm.binary scalar op).rel br [[a.pack],[b.pack]] ys := by
    obtain ⟨_,_,_,_,_,_,_,proof⟩ := out
    exact proof
  obtain ⟨rfl,rfl⟩ := ((result ok).iff _ _).mp rel
  exact out

private def ins (op : Qm.Op) := qmInstr ⟨.fp,0⟩ (.deref ⟨.fp,1⟩) op
private def fragment (op : Qm.Op) : Compiled :=
  ⟨[ins op],[⟨.fallthrough,1,1,[[.deref ⟨.ap,-1⟩]]⟩],0,none⟩
private def frame (op : Qm.Op) (a b z : Q) : Memory := fun i =>
  some (if i < 10 then Felt.ofInt ((wordsOf [ins op])[i]?.getD 0)
    else [a.pack,b.pack,z.pack][i-10]?.getD 0)
private def done : Registers := ⟨1,13,10⟩

private theorem step {z : Q} (h : Equation a b z op) :
    Step (frame op a b z) plain done := by
  cases op <;> simp only [Equation] at h
  · refine Step.mk (w := Felt.ofInt (wordsOf [ins .add])[0]) (i := (ins .add).repr.1)
      (o := ⟨z.pack,a.pack,b.pack,some z.pack⟩) (dstA := 12) (op0A := 10) (op1A := 11)
      rfl rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact ⟨⟨rfl,.inr rfl⟩,rfl,by decide,a,b,rfl,rfl,congrArg Q.pack h⟩
  · refine Step.mk (w := Felt.ofInt (wordsOf [ins .sub])[0]) (i := (ins .sub).repr.1)
      (o := ⟨a.pack,z.pack,b.pack,some a.pack⟩) (dstA := 10) (op0A := 12) (op1A := 11)
      rfl rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact ⟨⟨rfl,.inr rfl⟩,rfl,by decide,z,b,rfl,rfl,congrArg Q.pack h.symm⟩
  · refine Step.mk (w := Felt.ofInt (wordsOf [ins .mul])[0]) (i := (ins .mul).repr.1)
      (o := ⟨z.pack,a.pack,b.pack,some z.pack⟩) (dstA := 12) (op0A := 10) (op1A := 11)
      rfl rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact ⟨⟨rfl,.inr rfl⟩,rfl,by decide,a,b,rfl,rfl,congrArg Q.pack h⟩
  · refine Step.mk (w := Felt.ofInt (wordsOf [ins .div])[0]) (i := (ins .div).repr.1)
      (o := ⟨a.pack,z.pack,b.pack,some a.pack⟩) (dstA := 10) (op0A := 12) (op1A := 11)
      rfl rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact ⟨⟨rfl,.inr rfl⟩,rfl,by decide,z,b,rfl,rfl,congrArg Q.pack h.symm⟩

/-- A one-instruction terminating VM image for every pair of admissible operands. -/
def Realized (scalar : Bool) (op : Qm.Op) (a b : Q) : Prop :=
  let xs := [[a.pack],[b.pack]]
  let sem := Qm.binary scalar op
  ∃ c mem, qmBinaryImpl op unary = some c ∧ c.Setting sem unary mem plain xs ∧
    RunIn mem (InRange plain.pc c.size) 1 plain done ∧ ¬ InRange plain.pc c.size done.pc ∧
    c.Outcome sem mem plain done 1 xs 0 [[(op.value a b).pack]]

theorem realized (ok : Admits scalar op a b) : Realized scalar op a b := by
  let mem := frame op a b (op.value a b)
  let c := fragment op
  have built : qmBinaryImpl op unary = some c := by cases op <;> rfl
  have setting : c.Setting (Qm.binary scalar op) unary mem plain [[a.pack],[b.pack]] := by
    refine ⟨?_,by decide,by decide,?_,rfl,(result ok).typed,by simp [RcHyp,c,fragment],fun _ => rfl⟩
    · intro i hi
      have len : (wordsOf c.code).length ≤ 10 := by unfold c; cases op <;> decide
      change i < (wordsOf [ins op]).length at hi
      simp [mem,frame,plain,Nat.lt_of_lt_of_le hi len,List.getElem?_eq_getElem hi,c,fragment]
    · unfold c; cases op <;> decide
  have run : RunIn mem (InRange plain.pc c.size) 1 plain done :=
    .step (by unfold c; cases op <;> decide) (step ((unique ok _).mpr rfl)) (.done _)
  have exit : ¬ InRange plain.pc c.size done.pc := by unfold c; cases op <;> decide
  exact ⟨c,mem,built,setting,run,exit,conditional ok built setting run exit⟩

end HairyCairoSpec.Refine.MathPacked
