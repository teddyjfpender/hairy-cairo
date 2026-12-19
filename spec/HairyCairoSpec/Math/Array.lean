/-! # Allocation and append of single field cells

There are two different contracts. The value relation is total for raw field
inputs. A linear heap requires an additional reservation, a current endpoint,
and enough contiguous, unused space. Ownership concerns the logical partial
heap. It never follows merely from observing two equal pointers.
-/

namespace HairyCairoSpec.Math.Array

/-- The family of the two single-field array operations. -/
def version := "hc-math/array/v1"

/-- Arithmetic of the pointer words. Physical addresses are natural numbers. -/
def modulus : Nat := 2^251 + 17 * 2^192 + 1

/-- Mathematical operation, keeping the nondeterministic allocation choice. -/
inductive Op where
  /-- Return an empty descriptor at a chosen pointer. -/
  | allocate
  /-- Advance the endpoint by one field cell. -/
  | append
  deriving DecidableEq

/-- Machine-independent result. -/
structure Effect (α : Type) where
  /-- Both operations have a single branch. -/
  branch : Nat
  /-- Exactly one replacement descriptor. -/
  outputs : List (List α)
  /-- Number of instruction words. -/
  words : Nat
  /-- Cells reserved on the caller's stack. -/
  advance : Nat
  /-- Number of executed instructions. -/
  steps : Nat
  deriving DecidableEq

/-- Exact arity, scalar domain and pointer arithmetic. The additional
parameter is observed only when allocating a new descriptor. -/
def run (choice : Nat) : Op → List (List Nat) → Option (Effect Nat)
  | .allocate, [] =>
    if choice < modulus then some ⟨0, [[choice,choice]], 2, 1, 1⟩ else none
  | .append, [[a,e],[x]] =>
    if a < modulus ∧ e < modulus ∧ x < modulus then
      some ⟨0, [[a,(e+1) % modulus]], 1, 0, 1⟩
    else none
  | _, _ => none

theorem allocate_iff (p : Nat) (args : List (List Nat)) (out : Effect Nat) :
    run p .allocate args = some out ↔
      args = [] ∧ p < modulus ∧ out = ⟨0, [[p,p]], 2, 1, 1⟩ := by
  cases args <;> simp [run, eq_comm]

theorem append_iff (p : Nat) (args : List (List Nat)) (out : Effect Nat) :
    run p .append args = some out ↔
      ∃ a e x, args = [[a,e],[x]] ∧ a < modulus ∧ e < modulus ∧ x < modulus ∧
        out = ⟨0, [[a,(e+1) % modulus]], 1, 0, 1⟩ := by
  constructor
  · intro h
    unfold run at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    next ok =>
      cases h
      exact ⟨_,_,_,rfl,ok.1,ok.2.1,ok.2.2,rfl⟩
  · rintro ⟨a,e,x,rfl,ha,he,hx,rfl⟩
    simp [run,ha,he,hx]

variable {α : Type}

/-- A logical heap records only allocated cells, excluding future writes. -/
abbrev Heap (α : Type) := Nat → Option α

/-- Existing assignments must be preserved without exception. -/
def Extends (prior now : Heap α) : Prop :=
  ∀ j x, prior j = some x → now j = some x

theorem Extends.trans {h₀ h₁ h₂ : Heap α} (h : Extends h₀ h₁) (g : Extends h₁ h₂) :
    Extends h₀ h₂ := fun j x at₀ => g j x (h j x at₀)

/-- The ownership record includes a reserved interval disjoint from every
other live reservation, even its as-yet-unwritten cells. Active cells hold
the exact sequence, and every unused cell is still logically unassigned. -/
structure Owned (prior : Heap α) (other : Nat → Prop) (start capacity : Nat)
    (values : List α) : Prop where
  /-- Nonempty reservation. -/
  positive : 0 < capacity
  /-- Active length fits the reservation. -/
  fits : values.length ≤ capacity
  /-- All pointers, including one-past-the-end, fit without field wrap. -/
  bound : start + capacity < modulus
  /-- No sibling reservation covers any cell of this one. -/
  separate : ∀ j, j < capacity → ¬other (start+j)
  /-- The active prefix and the unused suffix. -/
  layout : ∀ j, j < capacity → prior (start+j) = values[j]?

/-- Reserving an empty array requires genuinely free cells. -/
theorem fresh_iff (prior : Heap α) (other : Nat → Prop) (start capacity : Nat) :
    Owned prior other start capacity [] ↔
      0 < capacity ∧ start + capacity < modulus ∧
        ∀ j, j < capacity → ¬other (start+j) ∧ prior (start+j) = none := by
  constructor
  · intro h
    exact ⟨h.positive, h.bound, fun j hj =>
      ⟨h.separate j hj, by simpa using h.layout j hj⟩⟩
  · rintro ⟨pos,bound,free⟩
    exact ⟨pos, Nat.zero_le _, bound, fun j hj => (free j hj).1,
      fun j hj => by simpa using (free j hj).2⟩

/-- Extend a partial assignment by one cell. -/
def write (prior : Heap α) (endAt : Nat) (x : α) : Heap α := fun j =>
  if j = endAt then some x else prior j

variable {prior : Heap α} {other : Nat → Prop} {a cap : Nat} {xs : List α}

theorem Owned.free (h : Owned prior other a cap xs) (room : xs.length < cap) :
    prior (a + xs.length) = none := by
  rw [h.layout _ room, List.getElem?_eq_none (Nat.le_refl _)]

/-- A valid append preserves every earlier assignment. A stale copy of
the old descriptor can no longer satisfy the ownership predicate. -/
theorem Owned.append (h : Owned prior other a cap xs) (room : xs.length < cap) (x : α) :
    let now := write prior (a + xs.length) x
    Extends prior now ∧ Owned now other a cap (xs ++ [x]) ∧ ¬Owned now other a cap xs := by
  refine ⟨?_, ⟨h.positive, by simp; omega, h.bound, h.separate, ?_⟩, ?_⟩
  · intro j v old
    have away : j ≠ a + xs.length := by
      intro eq
      rw [eq, h.free room] at old
      contradiction
    simp [write, away, old]
  · intro j hj
    by_cases eq : j = xs.length
    · simp [eq, write]
    rw [write, ite_eq_right (by omega), h.layout _ hj]
    by_cases before : j < xs.length
    · exact (List.getElem?_append_left before).symm
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  · intro stale
    have free := stale.free room
    simp [write] at free

/-- On immutable memory, the stronger obligation after the move is equivalent
to preservation of the previous assignments and the single new constraint. -/
theorem extends_write (free : prior a = none) (now : Heap α) (x : α) :
    Extends (write prior a x) now ↔ Extends prior now ∧ now a = some x := by
  constructor
  · intro h
    refine ⟨fun j v old => h j v ?_, h a x (by simp [write])⟩
    have away : j ≠ a := fun eq => by subst j; rw [free] at old; contradiction
    simp [write, away, old]
  · rintro ⟨h,hx⟩ j v cell
    by_cases eq : j = a
    · subst j
      simp [write] at cell
      exact cell ▸ hx
    · exact h j v (by simpa [write, eq] using cell)

/-- Executable finite reservation check. The verifier, not the artifact,
sets the maximum scan length. It also supplies the competing reservations. -/
def owned [DecidableEq α] (budget : Nat) (old : Heap α) (taken : Nat → Bool)
    (start capacity : Nat) (entries : List α) : Bool :=
  capacity ≤ budget && 0 < capacity && entries.length ≤ capacity &&
    start + capacity < modulus && (List.range capacity).all fun j =>
      !taken (start+j) && decide (old (start+j) = entries[j]?)

theorem owned_iff [DecidableEq α] (budget : Nat) (taken : Nat → Bool) :
    owned budget prior taken a cap xs ↔
      cap ≤ budget ∧ Owned prior (fun j => taken j) a cap xs := by
  simp only [owned, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨⟨small,pos⟩,fits⟩,bound⟩,cells⟩
    exact ⟨small,pos,fits,bound,fun j hj => by simpa using (cells j hj).1,fun j hj => (cells j hj).2⟩
  · rintro ⟨small,h⟩
    exact ⟨⟨⟨⟨small,h.positive⟩,h.fits⟩,h.bound⟩,fun j hj => ⟨by simpa using h.separate j hj,h.layout j hj⟩⟩

end HairyCairoSpec.Math.Array
