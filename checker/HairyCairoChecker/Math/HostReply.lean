import HairyCairoChecker.Math.HeapRelation

/-! # The reply of a test host

`cheatcode<S>` hands a span to the test host and reserves two stack cells for
the reply. The rule states that the result is the content of two adjacent
cells of the run's memory. `entry` adds that they are the cells at the stack
pointer on entry and names the request.

Which stack cells those are is not a function of the operands, so the
evaluator receives the address. It is a natural number and not a field
element, because the relation does not bound it. What the host writes there
is outside this rule; the checker reports `external_cheatcode`.
-/

namespace HairyCairoChecker.Math.HostReply

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/host-reply/v1"

/-- The reply cells at a stack address, for any selector. -/
def answer (selector : Int) (H : Heap) (slot : Nat) : (xs : List Value) →
    Option (Executable.Witness (Cheatcode.meaning selector H) xs)
  | [[a, b]] =>
    match first : H slot, last : H (slot + 1) with
    | some x, some y => some ⟨0, [[x, y]], ⟨⟨a, b⟩, rfl⟩,
        ⟨rfl, ⟨selector, ⟨a, b⟩, slot⟩, rfl, rfl, ⟨x, y⟩, ⟨first, last⟩, rfl⟩⟩
    | _, _ => none
  | _ => none

private theorem total {selector : Int} {H : Heap} {xs ys : List Value} {b : Nat}
    (rel : (Cheatcode.meaning selector H).rel b xs ys) : ∃ slot, (answer selector H slot xs).isSome := by
  obtain ⟨_, req, _, rfl, reply, ⟨first, last⟩, _⟩ := rel
  refine ⟨req.slot, ?_⟩
  unfold answer Cheatcode.Span.values
  dsimp only
  split
  · rfl
  · next no => exact absurd last (no _ _ first)

/-- The family record. The layout is the selector. -/
def relation : HeapRelation where
  key := "hostReply"
  version := version
  L := Int
  deq := inferInstance
  inventory := ["cheatcode"]
  names := fun _ => ["cheatcode"]
  arity := fun _ => 1
  select := fun _ i => match i with
    | .cheatcode s => some s
    | _ => none
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := .cheatcode
  sem := Cheatcode.meaning
  sem_eq := fun _ _ => rfl
  helper := fun _ => rfl
  account := fun _ => rfl
  sample := fun s _ => ⟨fun _ => some 0, [[0, 0]], 0, [[0, 0]], ⟨⟨0, 0⟩, rfl⟩, rfl,
    ⟨s, ⟨0, 0⟩, 0⟩, rfl, rfl, ⟨0, 0⟩, ⟨rfl, rfl⟩, rfl⟩
  Choice := Nat
  answer := answer
  total := fun _ _ _ _ _ _ _ rel => total rel
  Law := fun _ H xs b ys => b = 0 ∧ ∃ a e x y slot, xs = [[a, e]] ∧ ys = [[x, y]] ∧
    H slot = some x ∧ H (slot + 1) = some y
  law := by
    rintro _ _ _ _ _ _ ⟨zero, req, _, rfl, reply, ⟨first, last⟩, rfl⟩
    exact ⟨zero, _, _, _, _, req.slot, rfl, rfl, first, last⟩

/-- The layout family. -/
def family : Layout.Family := HeapRelation.family relation

/-- The builder reserves the two cells at the entry stack pointer, and the
host's request holds this selector and the span of the operands. -/
theorem entry {selector : Int} {ins : List RefExpr} {hint : CheatcodeHint} {mem : Memory}
    {s : Registers} {xs ys : List Value} (built : cheatcodeHint selector ins = some hint)
    (inputs : evalRefs mem s ins = some xs) (outputs : evalRefs mem s cheatcodeOutputs = some ys) :
    ∃ req, hint.eval mem s = some req ∧ req.slot = s.ap ∧ Cheatcode.Record mem selector xs ys req :=
  cheatcode_record built inputs outputs

/-- The host answers the span `[200, 204]` with the span `[300, 301]`. -/
theorem witness : HeapRelation.Realized relation (5 : Int) [[200, 204]] := by
  derive_heap_frame (.cheatcode 5) on [Direct.slots 0]
    cells [(50, 200), (51, 204), (60, 300), (61, 301)]
    to ⟨3, 62, 50⟩ steps 1 typed ⟨⟨200, 204⟩, rfl⟩

end HairyCairoChecker.Math.HostReply
