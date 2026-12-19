import HairyCairoSpec.Opt.DivisionCost
import HairyCairoSpec.Refine.Libfuncs.Mem

/-! # Sharing the materialization of a divisor

The Sierra value semantics of a temporary store are identity. A typed
duplication can follow the first store, so that the two values retain
one location. Independent stores in the gap must have different inputs.
All subsequent eliminated stores must preserve their binding. The
structural replayer checks the source locations and all explicit edges.

The cost result is local to one straight-line chain that starts with
an unmaterialized divisor. Charging a single cell per store, any plan
with at least one materialization and either of the two certified
division fragments at each use has a precise lower bound.
-/

namespace HairyCairoSpec.Opt.DivisorSharing

open HairyCairoSpec.Sierra HairyCairoSpec.Refine

/-- The first immutable alias is returned unchanged while the second
goes through an identity store. -/
def copyThenStore (x : HairyCairoSpec.Sierra.Value) (out : List HairyCairoSpec.Sierra.Value) : Prop :=
  ∃ a b c, duplicate.rel 0 [x] [a, b] ∧ identity.rel 0 [b] [c] ∧ out = [a, c]

/-- Store the input once, then issue the very same duplication. -/
def storeThenCopy (x : HairyCairoSpec.Sierra.Value) (out : List HairyCairoSpec.Sierra.Value) : Prop :=
  ∃ y, identity.rel 0 [x] [y] ∧ duplicate.rel 0 [y] out

/-- Reordering preserves every result tuple for every typed value,
including values with a multi-cell representation. -/
theorem transpose (x : HairyCairoSpec.Sierra.Value) (out : List HairyCairoSpec.Sierra.Value) :
    copyThenStore x out ↔ storeThenCopy x out := by
  simp [copyThenStore, storeThenCopy, duplicate, identity, eq_comm]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, eq⟩
    exact eq
  · intro eq
    exact ⟨x, x, ⟨rfl, rfl⟩, eq⟩

/-- Any number of later typed stores on an alias can be eliminated.
This relation abstracts the AP movement, which is recomputed on the
candidate. -/
inductive Stores : Nat → HairyCairoSpec.Sierra.Value → HairyCairoSpec.Sierra.Value → Prop
  /-- No materialization is needed. -/
  | nil (x) : Stores 0 x x
  /-- The first store preserves the input. -/
  | cons {n x y z} : identity.rel 0 [x] [y] → Stores n y z → Stores (n+1) x z

theorem eliminate (n : Nat) (x y : HairyCairoSpec.Sierra.Value) : Stores n x y ↔ x = y := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons h _ ih =>
      obtain ⟨_, _, eq, eq'⟩ := h
      rw [List.cons.injEq] at eq eq'
      exact eq.1.trans (eq'.1.symm.trans ih)
  · rintro rfl
    induction n with
    | zero => exact .nil x
    | succ _ ih => exact .cons ⟨rfl, x, rfl, rfl⟩ ih

/-- Derive the one-instruction charge from the compiled store fragment. -/
theorem materialize {r : RefExpr} {c : Compiled} (one : r.length = 1)
    (compiled : storeTempImpl [r] = some c) :
    c.Implements identity [r] ∧
    c.branches.map (fun b => (b.steps, b.apChange)) = [(.fixed 1, 1)] := by
  refine ⟨storeTempImpl_sound compiled, ?_⟩
  simp only [storeTempImpl, Option.bind_eq_bind, Option.bind_eq_some_iff] at compiled
  obtain ⟨code, _, h⟩ := compiled
  split at h
  · cases h
    rw [← one]
    rfl
  · cases h

/-- Duplication emits no instructions and both aliases point to the same cells. -/
theorem alias (r : RefExpr) :
    ∃ c, dupImpl [r] = some c ∧ c.Implements duplicate [r] ∧
      c.code = [] ∧ c.branches.map (·.outs) = [[r, r]] := by
  refine ⟨_, rfl, dupImpl_sound rfl, rfl, rfl⟩

/-- Exact optimum for one materialization region, including mixtures
of seven- and six-step successful singleton division fragments. -/
theorem minimum (stores oldCalls newCalls : Nat) (start : 0 < stores) :
    1 + 6 * (oldCalls + newCalls) ≤ stores + 7 * oldCalls + 6 * newCalls ∧
    (1 + 6 * (oldCalls + newCalls) = stores + 7 * oldCalls + 6 * newCalls ↔
      stores = 1 ∧ oldCalls = 0) := by
  have := DivisionCost.optimal oldCalls newCalls
  omega

end HairyCairoSpec.Opt.DivisorSharing
