import MeteredCounterPathRules

/-! Reduce the public checks to the two observable tuples on the actual
execution stack. Calldata, output payload and costs are installed directly
from the public data. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Route
set_option maxRecDepth 8192

variable {t : Route} {q : Request} {e : Entry} {r : Receipt}

private theorem append {f : MemoryView} {a b : Array Trace.Binding} :
    Matches f (a ++ b) ↔ Matches f a ∧ Matches f b := by
  simp [matches_iff,or_imp,forall_and]

private theorem blockZero {v : Array Value} {s : Int}
    (mem : t.memory q r s = v) : Matches (t.view q r) (block s 0 v) := by
  rw [matches_iff]
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Array.mem_mapIdx.mp hx
  simp [view,Segments.view,mem,hi]

theorem input (target : q.cls = contract) (port : e.ports = [.rc])
    (stack : Matches (t.view q r) (block 1 0
      #[ptr 2 0,word q.gas,ptr 3 0,ptr 4 0,ptr 4 q.args.size,ptr 1 0,ptr 5 0])) :
    Matches (t.view q r) (inputs q e) := by
  unfold inputs
  rw [port]
  simp only [append]
  refine ⟨⟨⟨⟨?_,blockZero rfl⟩,?_⟩,?_⟩,blockZero rfl⟩
  · exact stack
  · rfl
  · rw [target,fast_eq]
    rfl

theorem output {n : Nat} (port : e.ports = [.rc]) (used : r.used = [n])
    (last : (t.fixture q e r).fixture.final = exitReg t.stack.size)
    (rc : t.stack[t.stack.size-5-1]? = some (ptr 2 n))
    (stack : Matches (t.view q r) (block 1 (t.stack.size-5)
      #[word r.remaining,ptr 3 r.stop,word r.outcome.panic.toNat,ptr 32 0,ptr 32 r.outcome.words.length])) :
    Matches (t.view q r) (outputs e r (t.fixture q e r)) := by
  unfold outputs
  simp only [append,stops port used,last]
  refine ⟨⟨?_,stack⟩,blockZero rfl⟩
  rw [port]
  change [t.stack[t.stack.size-5-1]?] = [some (ptr 2 n)]
  rw [rc]

#print axioms input
#print axioms output
end MeteredCounter.Route
