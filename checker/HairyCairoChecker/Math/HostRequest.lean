import HairyCairoChecker.Math.HeapRelation

/-! # Requests to the host

`print` and `trace` hand their arguments to the host and return nothing. The
only effect in the machine is the next instruction. What the host does with
the request is outside this rule.
-/

namespace HairyCairoChecker.Math.HostRequest

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/host-request/v1"

/-- Generic name of each request. -/
def names : Diagnostic.Op → List String
  | .print => ["print"]
  | .trace _ => ["trace"]

/-- Number of generic arguments. -/
def arity : Diagnostic.Op → Nat
  | .print => 0
  | .trace _ => 1

/-- The request behind a registry selection. -/
def select (_ : String) : Impl → Option Diagnostic.Op
  | .diagnostic op => some op
  | _ => none

/-- The request of the operands, without any result. -/
def answer (op : Diagnostic.Op) (_ : Heap) (_ : Felt) (xs : List Value) :
    Option (Executable.Witness (Diagnostic.meaning op) xs) :=
  match h : Diagnostic.request op xs with
  | some r => some ⟨0, [], ⟨r, h⟩, ⟨rfl, rfl, r, h⟩⟩
  | none => none

private theorem total (op : Diagnostic.Op) (H : Heap) (xs : List Value)
    (pre : (Diagnostic.meaning op).pre xs) : (answer op H 0 xs).isSome := by
  obtain ⟨r, h⟩ := pre
  unfold answer
  split
  · rfl
  · next none => rw [h] at none; cases none

/-- The family record. -/
def relation : HeapRelation where
  key := "hostRequest"
  version := version
  L := Diagnostic.Op
  deq := inferInstance
  inventory := ["print", "trace"]
  names := names
  arity := arity
  select := select
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := .diagnostic
  sem := fun op _ => Diagnostic.meaning op
  sem_eq := fun _ _ => rfl
  helper := fun _ => rfl
  account := fun _ => rfl
  sample := fun op _ => by
    cases op with
    | trace n => exact ⟨fun _ => none, [], 0, _, ⟨.trace n, rfl⟩, rfl, rfl, .trace n, rfl⟩
    | print => exact ⟨fun _ => none, [[0, 0]], 0, _, ⟨.print 0 0, rfl⟩, rfl, rfl, .print 0 0, rfl⟩
  answer := answer
  total := fun op _ H xs _ _ pre _ => ⟨0, total op H xs pre⟩
  Law := fun op _ xs b ys => b = 0 ∧ ys = [] ∧ ∃ r, Diagnostic.request op xs = some r
  law := fun _ _ _ _ _ _ rel => rel

/-- The layout family. -/
def family : Layout.Family := HeapRelation.family relation

/-- A print request of an array. -/
theorem witness_print : HeapRelation.Realized relation Diagnostic.Op.print [[200, 204]] := by
  derive_heap_frame (.diagnostic .print) on [Direct.slots 0] cells [(50, 200), (51, 204)]
    to ⟨3, 60, 50⟩ steps 1 typed ⟨.print 200 204, rfl⟩

/-- A trace request with an immediate flag. -/
theorem witness_trace : HeapRelation.Realized relation (Diagnostic.Op.trace 5) [] := by
  derive_heap_frame (.diagnostic (.trace 5)) on [] cells []
    to ⟨3, 60, 50⟩ steps 1 typed ⟨.trace 5, rfl⟩

end HairyCairoChecker.Math.HostRequest
