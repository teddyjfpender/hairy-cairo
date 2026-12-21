import HairyCairoSpec.Refine.MathArray

/-! # Ownership across a contiguous allocation and append sequence

The caller supplies the old heap and competing reservations. Each append
uses the previous descriptor, in the same VM assignment and at the previous
exit registers. The inductive proof constructs the evolving logical heap.
-/

namespace HairyCairoSpec.Refine.MathArray.Trace

open HairyCairoSpec.Casm HairyCairoSpec.Math.Array

/-- An actual sequence of lowerings, with natural destination checks.
Only the first endpoint is supplied externally. -/
inductive Pushes (m : Memory) (a : Felt) :
    Registers → Felt → List Felt → Registers → Felt → Prop where
  /-- Neither registers nor endpoint change without a step. -/
  | done (s : Registers) (e : Felt) : Pushes m a s e [] s e
  /-- The returned endpoint is the next input. -/
  | push {s u t : Registers} {e x last : Felt} {xs : List Felt} {rs : List RefExpr} {c : Compiled} :
    Executed (.append a e x) rs c m s u → unwrapped rs m s →
    Pushes m a u (e+1) xs t last → Pushes m a s e (x :: xs) t last

/-- The checker chooses the scan budget, previous assignments and other
live segments. Capacity must cover the full trace, including the last write. -/
def permit (budget : Nat) (prior : Memory) (taken : Nat → Bool)
    (a : Felt) (capacity : Nat) (xs : List Felt) : Bool :=
  xs.length ≤ capacity && owned budget prior taken a.val capacity []

/-- Every changed cell is inside the active interval, including for a
partially filled reservation. This says nothing about unrelated VM cells. -/
structure Settled (prior m : Memory) (other : Nat → Prop) (a last : Felt)
    (capacity : Nat) (xs : List Felt) (now : Memory) : Prop where
  /-- Physical endpoint of the sequence. -/
  endpoint : a.val + xs.length = last.val
  /-- The reservation remains live with exactly the accumulated prefix. -/
  owns : Owned now other a.val capacity xs
  /-- Old assignments persist. -/
  preserved : Extends prior now
  /-- The final logical heap is realized by the shared execution. -/
  realized : Extends now m
  /-- Even previously unassigned cells outside the active prefix are unchanged. -/
  frame : ∀ j, j < a.val ∨ last.val ≤ j → now j = prior j

variable {m prior now : Memory} {a e last : Felt} {s t : Registers}
  {xs ys : List Felt} {cap budget : Nat} {other : Nat → Prop} {taken : Nat → Bool}

theorem Settled.contents (h : Settled prior m other a last cap xs now) :
    ∀ i (hi : i < xs.length), m (a.val+i) = some xs[i] := by
  intro i hi
  exact h.realized _ _ ((h.owns.layout _ (Nat.lt_of_lt_of_le hi h.owns.fits)).trans
    (List.getElem?_eq_getElem hi))

/-- No shorter descriptor can be used again, even if its payload agrees. -/
theorem Settled.no_reuse (h : Settled prior m other a last cap xs now)
    (shorter : ys.length < xs.length) : ¬Owned now other a.val cap ys := by
  intro stale
  have room := Nat.lt_of_lt_of_le shorter h.owns.fits
  have slot := h.owns.layout _ room
  rw [stale.free room, List.getElem?_eq_getElem shorter] at slot
  contradiction

private theorem prepend {u : Registers} {n : Nat} (first : Run m 1 s u)
    (rest : Run m n u t) : Run m (n+1) s t := by
  cases first with
  | step step tail =>
    cases tail
    exact .step step rest

/-- One induction suffices for all lengths and existing prefixes. No
ownership or preservation hypotheses for intermediate heaps are required. -/
theorem Pushes.settle (trace : Pushes m a s e ys t last)
    (startAt : a.val + xs.length = e.val) (initial : Owned prior other a.val cap xs)
    (before : Extends prior m) (fits : xs.length + ys.length ≤ cap) :
    Run m ys.length s t ∧ ∃ finalHeap,
      Settled prior m other a last cap (xs ++ ys) finalHeap := by
  induction trace generalizing prior xs with
  | done =>
    rw [List.append_nil]
    exact ⟨.refl _,prior,startAt,initial,fun _ _ h => h,before,fun _ _ => rfl⟩
  | @push s u t e x last tail rs c executed physical _ ih =>
    simp only [List.length_cons] at fits
    have room : xs.length < cap := by omega
    have post := executed.exact.owned ⟨startAt,initial,room⟩ before physical
    obtain ⟨run,heap,result⟩ := ih post.endpoint.symm post.owns post.realized
      (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
    have sub := (initial.append room x).1
    rw [startAt] at sub
    refine ⟨prepend executed.trace.toRun run,heap,?_⟩
    rw [show xs ++ x :: tail = (xs ++ [x]) ++ tail by simp]
    refine ⟨result.endpoint,result.owns,sub.trans result.preserved,result.realized,?_⟩
    intro j outside
    have stop := result.endpoint
    simp only [List.length_append,List.length_cons,List.length_nil] at stop
    rw [result.frame j outside,write,ite_eq_right (by omega)]

/-- Compose the allocator and the entire payload. The concrete hint,
instruction count and arrays all refer to a single immutable assignment. -/
theorem establish {rs : List RefExpr} {c : Compiled} {u : Registers}
    (allowed : permit budget prior taken a cap xs)
    (before : Extends prior m) (alloc : Executed (.allocate a) rs c m s u)
    (trace : Pushes m a u a xs t last) :
    m s.ap = some a ∧ Run m (xs.length+1) s t ∧ ∃ finalHeap,
      Settled prior m (fun j => taken j) a last cap xs finalHeap := by
  simp only [permit,Bool.and_eq_true,decide_eq_true_eq,owned_iff] at allowed
  obtain ⟨run,heap,result⟩ := trace.settle (xs := []) rfl allowed.2.2 before
    (by simpa using allowed.1)
  exact ⟨alloc.exact.access,prepend alloc.trace.toRun run,heap,by simpa using result⟩

/-- A constructive instance with real encoded allocation and append
instructions. Even a single write consumes the empty descriptor. -/
theorem one (allowed : permit budget prior taken a cap [e])
    (placed : Placed prior (fun j => taken j) a) :
    ∃ mem heap, Run mem 2 (start false) (finish false) ∧
      Settled prior mem (fun j => taken j) a (a+1) cap [e] heap ∧
      ¬Owned heap (fun j => taken j) a.val cap [] := by
  have free := allowed
  simp only [permit,Bool.and_eq_true,decide_eq_true_eq,owned_iff] at free
  obtain ⟨alloc,push,post⟩ := one_owned placed free.2.2 e
  have physical : unwrapped (refs true) (image false a a e (write prior a.val e))
      (middle false) := by
    change decide (a.val + 0 < PRIME) = true
    exact decide_eq_true a.isLt
  obtain ⟨_,run,heap,result⟩ := establish allowed post.preserved alloc
    (.push push physical (.done _ _))
  exact ⟨_,heap,run,result,result.no_reuse (by simp)⟩

end HairyCairoSpec.Refine.MathArray.Trace
