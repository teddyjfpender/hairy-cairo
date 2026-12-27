import MeteredPaymentKernelTraverse

/-! Check an index certificate for the long list of successful exit facts.
Replacing the goal is only valid after both terminal tests have succeeded. -/
open MeteredPayment MeteredPayment.Original
namespace MeteredPaymentKernel

/-- A fact list lookup certificate can only cite positions present in the
row history. This avoids searching every fact for every obligation. -/
def takeFacts (fs : List Fact) (indices : List Nat) := indices.filterMap (fun i => fs[i]?)

theorem inclusion {fs row : List Fact} {indices : List Nat} (p : takeFacts fs indices = row) :
    Flow.covers fs row := by
  rw [← p]
  apply List.all_eq_true.mpr
  intro x mem
  obtain ⟨i,_,found⟩ := List.mem_filterMap.mp mem
  exact decide_eq_true (List.mem_of_getElem? found)

def emptyGoal (s : State) : Flow.Goal := ⟨s.ap,[],[],[]⟩

theorem terminal {s : State} {t : Flow.Goal}
    (head : s.ap = t.top)
    (common : Flow.covers s.fs t.common)
    (either : Flow.covers s.fs t.left = true ∨ Flow.covers s.fs t.right = true)
    (shorter : traverse (emptyGoal s) 1 s = some []) :
    traverse t 1 s = some [] := by
  have doneOK : done s t := by
    simp only [done,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
    exact .inr ⟨⟨head,common⟩,either⟩
  have empty : done s (emptyGoal s) := by simp [done,emptyGoal,Flow.covers]
  have same : retKids s t = retKids s (emptyGoal s) := by simp [retKids,doneOK,empty]
  have next : step t s = step (emptyGoal s) s := by
    unfold step
    split <;> try rfl
    split <;> try rfl
    simp only [tick,same]
  rw [traverse,next]
  exact shorter

#print axioms inclusion
#print axioms terminal
end MeteredPaymentKernel
