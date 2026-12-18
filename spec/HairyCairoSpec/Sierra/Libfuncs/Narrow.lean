import HairyCairoSpec.Sierra.Libfuncs.Arith
import HairyCairoSpec.Sierra.Libfuncs.Enum

/-! # Eliminating a singleton tag and narrowing a nonnegative range

Pinned Sierra signatures in cairo-lang-sierra-2.19.6/src/extensions/modules
are enm.rs lines 299 and 338 and casts.rs line 94. The enum relation assumes
a typed selector. The integer relation uses half-open endpoints.
-/

namespace HairyCairoSpec.Sierra

/-- The sole variant has selector zero and the entire declared payload.
Snapshot matching has exactly the same representation. -/
def enumMatchOne (n : Nat) : LibfuncSem where
  branches := 1
  pre vs := ∃ xs, vs = [0 :: xs] ∧ xs.length = n
  rel b vs ws := b = 0 ∧ ∃ xs, vs = [0 :: xs] ∧ xs.length = n ∧ ws = [xs]

theorem enumMatchOne_det (n : Nat) : (enumMatchOne n).Deterministic := by
  rintro vs i j ys zs _ ⟨rfl, xs, rfl, _, rfl⟩ ⟨rfl, _, eq, _, rfl⟩
  cases eq
  exact ⟨rfl, rfl⟩

/-- Matching immediately after an initialization recovers the sole payload. -/
theorem enumMatchOne_init {n : Nat} {xs : Value} {mid ws : List Value} {i j : Nat}
    (first : (enumInit 0 0).rel i [xs] mid)
    (second : (enumMatchOne n).rel j mid ws) : ws = [xs] := by
  obtain ⟨_, _, eq, rfl⟩ := first
  cases eq
  obtain ⟨_, _, eq, _, rfl⟩ := second
  cases eq
  rfl

/-- Both ranges start at lower. The incoming proof establishes the common
lower endpoint. The single checked inequality decides the upper endpoint. -/
def positiveCast (lower source target : Nat) : LibfuncSem where
  branches := 2
  pre vs := ∃ rc x, vs = [[rc], [x]] ∧ lower ≤ x.val ∧ x.val < source
  rel b vs ws := ∃ rc x, vs = [[rc], [x]] ∧ lower ≤ x.val ∧
    ((b = 0 ∧ x.val < target ∧ ws = [[rc + 1], [x]]) ∨
     (b = 1 ∧ target ≤ x.val ∧ ws = [[rc + 1]]))

theorem positiveCast_det (lower source target : Nat) :
    (positiveCast lower source target).Deterministic := by
  rintro vs i j ys zs ⟨rc, x, rfl, _, hi⟩ ⟨a, b, eq, _, p⟩ ⟨c, d, same, _, q⟩
  exact downcast_det source target _ _ _ _ _ ⟨rc,x,rfl,hi⟩ ⟨a,b,eq,p⟩ ⟨c,d,same,q⟩

end HairyCairoSpec.Sierra
