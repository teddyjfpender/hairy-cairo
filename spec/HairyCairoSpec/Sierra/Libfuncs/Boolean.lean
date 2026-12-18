import HairyCairoSpec.Sierra.Libfunc

/-! # Booleans, point coordinates and unreachable code

Cairo's Boolean and unit variants use one-cell tags. The point at infinity
has both coordinates zero. For point comparison the additional typing fact
is precisely that a finite point has nonzero y. The model does not assume
that every arbitrary pair of cells is a well-formed point.
-/

namespace HairyCairoSpec.Sierra

/-- Boolean tag as a field element. -/
def bit (b : Bool) : Felt := if b then 1 else 0

/-- The binary Boolean libfuncs. -/
inductive BoolOp where
  /-- Conjunction. -/
  | conj
  /-- Inclusive disjunction. -/
  | disj
  /-- Exclusive disjunction. -/
  | xor
  deriving Repr, DecidableEq

/-- The truth function of an operation. -/
def BoolOp.fn : BoolOp → Bool → Bool → Bool
  | .conj => (· && ·)
  | .disj => (· || ·)
  | .xor => (· ^^ ·)

/-- The two Boolean inputs determine the output tag. -/
def boolBinary (op : BoolOp) : LibfuncSem where
  branches := 1
  pre vs := ∃ x y, vs = [[bit x], [bit y]]
  rel br vs ws := br = 0 ∧ ∃ x y, vs = [[bit x], [bit y]] ∧ ws = [[bit (op.fn x y)]]

/-- Boolean negation. -/
def boolNot : LibfuncSem where
  branches := 1
  pre vs := ∃ x, vs = [[bit x]]
  rel br vs ws := br = 0 ∧ ∃ x, vs = [[bit x]] ∧ ws = [[bit (!x)]]

/-- Point negation preserves x and takes the additive inverse of y. -/
def ecNeg : LibfuncSem where
  branches := 1
  pre vs := ∃ x y, vs = [[x, y]]
  rel br vs ws := br = 0 ∧ ∃ x y, vs = [[x, y]] ∧ ws = [[x, 0 - y]]

/-- Test the point at infinity. A typed point with y = 0 must be (0, 0). -/
def ecIsZero : LibfuncSem where
  branches := 2
  pre vs := ∃ x y, vs = [[x, y]] ∧ (y = 0 → x = 0)
  rel br vs ws := (br = 0 ∧ vs = [[0, 0]] ∧ ws = []) ∨
    (br = 1 ∧ vs ≠ [[0, 0]] ∧ ws = vs)

/-- There are no successful outcomes of unsafe_panic. -/
def unsafePanic : LibfuncSem where
  branches := 0
  pre vs := vs = []
  rel _ _ _ := False

end HairyCairoSpec.Sierra
