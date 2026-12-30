import HairyCairoSpec.Trust.OsBatchVisit
import HairyCairoSpec.Refine.Libfuncs.Evaluate

/-! # From an executed EvalCircuit fragment to its gate equations

Match the actual instruction words and entry references against the
compiled libfunc. The endpoint must identify a unique declared exit. This
makes a taken branch evidence about the local circuit, independently of
whether the enclosing contract later returned or reverted.
-/

namespace HairyCairoSpec.Trust.OsBatchVisit

open HairyCairoSpec.Sierra HairyCairoSpec.Sierra.Circuit OsBatch
open HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- The fragment, input references and actual branch destination agree.
All declared exits must leave the code interval, even untaken ones. -/
def site (H : Heap) (c : Compiled) (ins : List RefExpr) (q : Query)
    (s t : Registers) (branch : Nat) : Bool :=
  let code := wordsOf c.code
  decide (s.pc < 2^64 ∧ s.ap < 2^64 ∧ c.rcBase = none ∧
    evalRefs H s ins = some q.args ∧ ¬InRange s.pc c.size t.pc) &&
  (List.range code.length).all (fun j =>
    decide (H (s.pc+j) = some (Felt.ofInt (code.getD j 0)))) &&
  (List.range c.branches.length).all fun j =>
    match c.branches[j]? with
    | some br =>
      let dest := br.exit.pc s.pc c.size
      decide (¬InRange s.pc c.size dest ∧ (dest = t.pc → branch = j))
    | none => false

variable {image H : Heap} {c : Compiled} {ins : List RefExpr} {q : Query} {l : Layout}
  {s t : Registers} {branch n : Nat} {target : Int} {a b : Span}

/-- Recover the evaluation outcome at the real PC, AP and FP using the
existing implementation proof. No equation or hint result is assumed. -/
theorem executed (total : ∀ i, (H i).isSome)
    (compiled : circuitEvalImpl l target ins = some c)
    (matchSite : site H c ins q s t branch)
    (run : RunIn H (InRange s.pc c.size) n s t) :
    ∃ outs, c.Outcome (evaluate l H) H s t n q.args branch outs := by
  simp only [site,Bool.and_eq_true,decide_eq_true_eq] at matchSite
  obtain ⟨⟨⟨pc,ap,rc,input,away⟩,code⟩,exits⟩ := matchSite
  have loaded : Loaded H s.pc (wordsOf c.code) := by
    intro j hj
    have word := of_decide_eq_true (List.all_eq_true.mp code j (List.mem_range.mpr hj))
    simpa only [List.getD,List.getElem?_eq_getElem hj,Option.getD_some] using word
  have exitAt (j : Nat) (br : BranchImpl) (at_ : c.branches[j]? = some br) :
      ¬InRange s.pc c.size (br.exit.pc s.pc c.size) ∧
      (br.exit.pc s.pc c.size = t.pc → branch = j) := by
    have lt := List.getElem?_eq_some_iff.mp at_
    have result := List.all_eq_true.mp exits j (List.mem_range.mpr lt.choose)
    simpa only [at_,decide_eq_true_eq] using result
  have outside (br : BranchImpl) (mem : br ∈ c.branches) :
      ¬InRange s.pc c.size (br.exit.pc s.pc c.size) := by
    obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    exact (exitAt j _ (List.getElem?_eq_getElem lt)).1
  have ready : c.Setting (evaluate l H) ins H s q.args :=
    ⟨loaded,pc,ap,outside,input,⟨rfl,rfl⟩,
      (fun _ _ h => by rw [rc] at h; cases h),total⟩
  obtain ⟨j,outs,result⟩ := circuitEvalImpl_sound compiled H s t n q.args ready run away
  obtain ⟨br,pos,dest,_⟩ := id result
  have same := (exitAt j br pos).2 dest.symm
  exact ⟨outs,same.symm ▸ result⟩

/-- The actual compiled success branch produces the declared result in the
exit frame. Both modular segments discharge the gate equations. -/
theorem executed_success (agree : Completion image H) (total : ∀ i, (H i).isSome)
    (compiled : circuitEvalImpl l target ins = some c)
    (matchSite : site H c ins q s t 0)
    (run : RunIn H (InRange s.pc c.size) n s t)
    (ok : records image a b l q q.nm)
    (add : check .add image a.base a.stop) (mul : check .mul image b.base b.stop) :
    c.Outcome (evaluate l H) H s t n q.args 0 (q.outputs l) ∧
    H.Cells (q.base l).val [1,0,0,0] ∧
    (∀ x ∈ l.adds, Equation (· + ·) H (q.base l) q.m x.row) ∧
    (∀ x ∈ l.muls, Equation (· * ·) H (q.base l) q.m x.row) := by
  obtain ⟨outs,exit⟩ := executed total compiled matchSite run
  obtain ⟨_,_,_,_,_,_,_,rel⟩ := id exit
  have w := witness agree ok
  obtain ⟨same,cells⟩ := OsBatch.evaluated agree w.descriptor w.bound w.size rel w.small w.modulus
    (fun pos => Span.checked add (w.add pos) pos)
    (fun _ => Span.checked mul w.mul w.positive)
  exact ⟨same ▸ exit,cells⟩

end HairyCairoSpec.Trust.OsBatchVisit
