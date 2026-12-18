import HairyCairoSpec.Sierra.Libfunc

/-! # Diagnostic requests

A request carries the immediate trace flag or the two pointers from
the supplied array. Host output and tracing policy are external to the
VM. Neither operation returns values to the program.
-/

namespace HairyCairoSpec.Sierra.Diagnostic

/-- The operation in a specialized Sierra declaration. -/
inductive Op where
  /-- Record the immediate flag. -/
  | trace (flag : Int)
  /-- Print the span delimited by the supplied array. -/
  | print
  deriving Repr, DecidableEq

/-- The exact observable arguments at the host boundary. -/
inductive Request where
  /-- Record the immediate flag. -/
  | trace (flag : Int)
  /-- Print the span delimited by the supplied array. -/
  | print (start stop : Felt)
  deriving Repr, DecidableEq

/-- Interpret the request before the host handles it. -/
def request : Op → List Value → Option Request
  | .trace n, [] => some (.trace n)
  | .print, [[start, stop]] => some (.print start stop)
  | _, _ => none

/-- The only VM effect is to advance the instruction pointer. -/
def meaning (op : Op) : LibfuncSem where
  branches := 1
  pre vs := ∃ r, request op vs = some r
  rel br vs ws := br = 0 ∧ ws = [] ∧ ∃ r, request op vs = some r

theorem meaning_det (op : Op) : (meaning op).Deterministic := by
  rintro vs b b' ws ws' - ⟨rfl, rfl, -⟩ ⟨rfl, rfl, -⟩
  exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra.Diagnostic
