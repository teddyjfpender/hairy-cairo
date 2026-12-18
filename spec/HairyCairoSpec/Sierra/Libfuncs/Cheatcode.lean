import HairyCairoSpec.Sierra.Libfunc

/-! # Test-runner requests and replies

A cheatcode is a call to an external handler. Two adjacent cells hold
the endpoints of its response span. The VM instruction that reserves
these cells does not validate the span or run the handler. Interpreting
the reply requires a handler contract for this particular request and
this particular pair of stack cells.
-/

namespace HairyCairoSpec.Sierra.Cheatcode

/-- A host argument or reply is encoded by the two endpoints of a span. -/
structure Span where
  /-- First address, inclusive. -/
  first : Felt
  /-- Last address, exclusive. -/
  stop : Felt
  deriving Repr, DecidableEq

/-- The single Sierra span argument. -/
def Span.values (s : Span) : List Value := [[s.first, s.stop]]

/-- A canonical span with exactly the indicated payload. -/
def Span.Contains (s : Span) (H : Heap) (xs : Value) : Prop :=
  s.first.val ≤ s.stop.val ∧ s.stop.val < 2^64 ∧
  H.read s.first (s.stop.val - s.first.val) = some xs

/-- The exact operands of the host request after reading the two input cells.
The handler writes its answer to the designated stack position. -/
structure Request where
  /-- The specialized selector, including its sign. -/
  selector : Int
  /-- The input span. -/
  input : Span
  /-- Stack address of the response endpoints. -/
  slot : Nat
  deriving Repr, DecidableEq

/-- The write-once heap fixes both endpoint cells at this invocation. -/
def Reply (H : Heap) (slot : Nat) (output : Span) : Prop :=
  H slot = some output.first ∧ H (slot+1) = some output.stop

/-- External host behavior over the *contents* of the two spans. -/
abbrev Handler := Int → Value → Value → Prop

/-- A successful host invocation on exactly this request and response slot. -/
def Contract (host : Handler) (H : Heap) (req : Request) : Prop :=
  ∃ input answer output, req.input.Contains H input ∧ Reply H req.slot answer ∧
    answer.Contains H output ∧ host req.selector input output

/-- A local record. The response endpoints are exposed without any
claim that they delimit a canonical span or satisfy a host policy. -/
def Record (H : Heap) (selector : Int) (vs ws : List Value) (req : Request) : Prop :=
  req.selector = selector ∧ vs = req.input.values ∧
    ∃ answer, Reply H req.slot answer ∧ ws = answer.values

/-- Sierra calls are realized by the corresponding record in the heap.
The proof of the implementation additionally identifies the actual slot. -/
def meaning (selector : Int) : HeapSem := fun H =>
  { branches := 1
    pre := fun vs => ∃ s : Span, vs = s.values
    rel := fun b vs ws => b = 0 ∧ ∃ req, Record H selector vs ws req }

variable {H : Heap} {selector : Int} {vs ws : List Value} {req : Request}

theorem Reply.unique {slot : Nat} {a b : Span} (ha : Reply H slot a)
    (hb : Reply H slot b) : a = b := by
  have x := Option.some.inj (ha.1.symm.trans hb.1)
  have y := Option.some.inj (ha.2.symm.trans hb.2)
  cases a
  cases b
  simp_all

/-- The returned values expose the exact host result on the exact input,
including empty spans. A different reply at the same slot is impossible. -/
theorem Record.handled {host : Handler} (r : Record H selector vs ws req)
    (valid : Contract host H req) :
    ∃ (start answer : Span) (input output : Value),
      vs = start.values ∧ ws = answer.values ∧ start.Contains H input ∧
      answer.Contains H output ∧ host selector input output := by
  obtain ⟨rfl, rfl, a, ha, rfl⟩ := r
  obtain ⟨src, b, dst, input, hb, output, valid⟩ := valid
  cases ha.unique hb
  exact ⟨_, _, _, _, rfl, rfl, input, output, valid⟩

end HairyCairoSpec.Sierra.Cheatcode
