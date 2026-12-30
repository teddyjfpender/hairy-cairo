import HairyCairoSpec.Trust.OsBatchExecution
import HairyCairoSpec.Trust.OsBatchFailure

/-! # Binding a failed evaluator exit to its recorded nullifier

The implementation and the verifier may describe a header with different
base addresses and displacements. The field memory law ensures that its
seventh cell fixes one count. This binds the token in the actual exit
frame to the same missing gate as the arithmetic proof.
-/

namespace HairyCairoSpec.Trust.OsBatchVisit

open HairyCairoSpec.Sierra HairyCairoSpec.Sierra.Circuit OsBatch
open HairyCairoSpec.Casm HairyCairoSpec.Refine

variable {image H : Heap} {q : Query} {l : Layout} {actual : Felt}

private theorem count_at (field : FieldMemory H) (data : q.records l H actual)
    (width : q.m.length = 4) :
    H ((q.mul.val+6)%PRIME) = some actual := by
  obtain ⟨p,k,_,ptr,cells⟩ := data.2.2
  have tail := (Heap.cells_append.mp cells).2
  simp only [width,Heap.Cells] at tail
  rw [ptr,Felt.ofInt_natCast,Felt.val_add,Felt.val_ofNat',Nat.add_mod_mod,Nat.mod_add_mod,
    ← field (p.val+k+6)]
  exact tail.2.2.1

/-- At the failure exit the recorded multiplication count is exactly
the index in the token returned by the compiled fragment. No later
verifier evidence is needed for this identification. -/
theorem executed_token {c : Compiled} {ins : List RefExpr} {s t : Registers} {n : Nat}
    {target : Int} {a b : Span} (agree : Completion image H) (total : ∀ i, (H i).isSome)
    (compiled : circuitEvalImpl l target ins = some c)
    (matchSite : site H c ins q s t 1)
    (run : RunIn H (InRange s.pc c.size) n s t)
    (ok : records image a b l q actual) :
    actual ≠ q.nm ∧ c.Outcome (evaluate l H) H s t n q.args 1 (q.failure l actual) := by
  obtain ⟨outs,result⟩ := executed total compiled matchSite run
  obtain ⟨_,_,_,_,_,_,_,rel⟩ := id result
  obtain ⟨q',eq,width,⟨bad,_⟩ | ⟨_,used,short,data,output⟩⟩ := rel
  · cases bad
  cases Query.args_inj eq
  have w := witness agree ok
  have same := Option.some.inj
    ((count_at agree.field data width).symm.trans (count_at agree.field w.data w.width))
  subst used
  exact ⟨short,output ▸ result⟩

/-- Additional observed verifier cells and the complete multiplication
segment turn that particular returned token into a non-invertibility
statement for the corresponding gate of the supplied descriptor. -/
theorem executed_failure {c : Compiled} {ins : List RefExpr} {s t : Registers}
    {n : Nat} {target : Int} {a b : Span} {v : Rejection}
    (agree : Completion image H) (total : ∀ i, (H i).isSome)
    (compiled : circuitEvalImpl l target ins = some c)
    (matchSite : site H c ins q s t 1)
    (run : RunIn H (InRange s.pc c.size) n s t)
    (ok : records image a b l q actual)
    (bad : reject image b l q actual v)
    (mul : check .mul image b.base b.stop) :
    c.Outcome (evaluate l H) H s t n q.args 1 (q.failure l actual) ∧
    ∃ (lt : actual.val < l.muls.length) (ys : Sierra.Value),
      l.muls[actual.val].row.out = 0 ∧ LimbValue H (q.base l) l.muls[actual.val].row.right ys ∧
      ¬∃ z, (word ys * z) % word q.m = 1 := by
  exact ⟨(executed_token agree total compiled matchSite run ok).2,
    (OsBatchVisit.failure agree ok bad mul).2⟩

end HairyCairoSpec.Trust.OsBatchVisit
