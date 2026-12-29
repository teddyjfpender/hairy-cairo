import HairyCairoSpec.Host.CallABI

/-! # Replaying one frame

Replay the storage and ordered publications of a single frame. Each read
is checked against the provisional state before a later write can hide it.
The result records committed effects separately from the syscall transcript.
-/

namespace HairyCairoSpec.Host.CallJournal

/-- Events contain all keys and all data in order. -/
abbrev Event := List Nat × List Nat

/-- One account. The first binding wins. -/
abbrev Storage := List (Nat × Nat)

/-- A single call can read, write and publish. Each request carries its initial gas. -/
inductive Op where
  /-- The immediate caller, storage owner and selector as read from the VM. -/
  | info (gas caller address selector : Nat)
  /-- A disjoint child frame, including the complete response seen by its caller. -/
  | invoke (gas address selector : Nat) (args : List Nat) (left tag : Nat) (response : List Nat)
  /-- A failed library dispatch under the empty testing registry. -/
  | libraryMiss (gas hash selector : Nat) (args : List Nat)
  /-- Failed call with no child, only under the explicit empty deployment map. -/
  | contractMiss (gas address selector : Nat) (args : List Nat)
  /-- Event with insufficient gas. Retain both spans without publishing. -/
  | eventFailure (gas : Nat) (keys data : List Nat)
  /-- Insufficient gas for a read (none) or a write (the attempted value). -/
  | storageFailure (gas key : Nat) (attempt : Option Nat)
  /-- The claimed reply must match storage at this point. -/
  | read (gas key value : Nat)
  /-- Tentative write. -/
  | write (gas key value : Nat)
  /-- Tentative event. -/
  | emit (gas : Nat) (keys data : List Nat)
  deriving DecidableEq

/-- State projected to this frame's address and publication list. -/
structure World where
  /-- Storage already visible to this frame. -/
  cells : Storage
  /-- Earlier publications, followed by committed events. -/
  events : List Event
  deriving DecidableEq

/-- Sparse storage has default zero. -/
def get (w : World) (key : Nat) : Nat := (w.cells.lookup key).getD 0

/-- Execute the attempted operations, rejecting an inconsistent read. -/
def replay (w : World) : List Op → Option World
  | [] => some w
  | .info .. :: rest => replay w rest
  -- A child has a distinct owner. Its provisional writes are settled separately.
  | .invoke .. :: rest => replay w rest
  | .libraryMiss .. :: rest => replay w rest
  | .storageFailure .. :: rest => replay w rest
  | .contractMiss .. :: rest => replay w rest
  | .eventFailure .. :: rest => replay w rest
  | .read _ k v :: rest => if get w k = v then replay w rest else none
  | .write _ k v :: rest => replay {w with cells := (k,v) :: w.cells} rest
  | .emit _ ks ds :: rest => replay {w with events := w.events ++ [(ks,ds)]} rest

/-- An inconsistent witness is rejected even on a panicking path. -/
def close (w : World) (ops : List Op) (o : CallABI.Outcome) : Option World := do
  let pending ← replay w ops
  return if o.panic then w else pending

/-- Neither writes nor publications leak on panic. -/
theorem rollback {w w' : World} {ops : List Op} {o : CallABI.Outcome}
    (accepted : close w ops o = some w') (failed : o.panic = true) : w' = w := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp accepted
  simpa [failed] using (Option.some.inj h).symm

/-- The exact transaction of an increment, parameterized by the observed
read, write and event gas counters. Every component of the effect is fixed. -/
def increment (key selector before delta r w e : Nat) : List Op :=
  [.read r key before,.write w key (before + delta),.emit e [selector] [delta]]

/-- Acceptance of the specified successful increment yields the exact prior value,
new value, event and frame condition. No assumption on unrelated storage. -/
theorem readback {s t : World} {k selector n d r w e : Nat}
    (ok : close s (increment k selector n d r w e) ⟨false,[]⟩ = some t) :
    get s k = n ∧ get t k = n + d ∧ t.events = s.events ++ [([selector],[d])] ∧
    ∀ j, j ≠ k → get t j = get s j := by
  by_cases h : get s k = n
  · simp [close,increment,replay,h] at ok
    subst t
    refine ⟨h,?_,rfl,?_⟩
    · simp [get]
    · intro j ne
      have diff : (j == k) = false := by simpa using ne
      simp [get,List.lookup,diff]
  · simp [close,increment,replay,h] at ok

/-- A fabricated first read cannot be redeemed by a later write or rollback. -/
theorem reject_read {s : World} {k v : Nat} (r : Nat) (ops : List Op) (o : CallABI.Outcome)
    (bad : get s k ≠ v) : close s (.read r k v :: ops) o = none := by
  simp [close,replay,bad]

/-- The caller sees the child result during execution. Publication to the next
transaction requires success of the enclosing frame as well. -/
def settle (prior provisional : World) (parent : CallABI.Outcome) : World :=
  if parent.panic then prior else provisional

/-- A successful child with tentative changes cannot survive a later parent
failure. A caught child failure cannot leak effects into a successful parent. -/
theorem nested_rollback {prior child : World} {ops : List Op} {o parent : CallABI.Outcome}
    (ok : close prior ops o = some child) (failed : o.panic = true ∨ parent.panic = true) :
    settle prior child parent = prior := by
  rcases failed with inner | outer
  · simp [settle,rollback ok inner]
  · simp [settle,outer]

/-- A successful pair commits all the child's ordered publications and writes. -/
theorem nested_commit {prior child : World} {ops : List Op} {o parent : CallABI.Outcome}
    (ok : close prior ops o = some child) (inner : o.panic = false) (outer : parent.panic = false) :
    replay prior ops = some (settle prior child parent) := by
  obtain ⟨_,h,e⟩ := Option.bind_eq_some_iff.mp ok
  simp [inner] at e
  simpa [settle,outer,e] using h

end HairyCairoSpec.Host.CallJournal
