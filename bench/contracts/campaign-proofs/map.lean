import Std
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

namespace ReadReuse
variable {S K V E R : Type} [DecidableEq K]

-- Logical execution inside one frame. Keys include domain and contract.
-- A barrier can implement any state transition and produce an observable
-- result. A failed read aborts the frame and cannot populate the cache.
inductive Code (S K V E R : Type) where
| done : R → Code S K V E R
| revert : R → Code S K V E R
| read : Bool → K → (V → Code S K V E R) → Code S K V E R
| barrier : (S → S × E) → (E → Code S K V E R) → Code S K V E R

abbrev Cache (K V : Type) := K → Option V
def empty : Cache K V := fun _ => none
def save (c : Cache K V) (k : K) (v : V) : Cache K V :=
  fun j => if j = k then some v else c j

def execute (load : S → K → Except R V) (reuse : Bool) (initial : S)
    (p : Code S K V E R) (s : S) (c : Cache K V) (events : List E) :
    Except R R × S × List E :=
  match p with
  | .done r => (.ok r, s, events.reverse)
  | .revert r => (.error r, initial, [])
  | .barrier step next =>
    let x := step s
    execute load reuse initial (next x.2) x.1 empty (x.2 :: events)
  | .read allow k next =>
    let result := if reuse && allow then
      match c k with
      | some v => Except.ok v
      | none => load s k
    else load s k
    match result with
    | .error e => (.error e, initial, [])
    | .ok v => execute load reuse initial (next v) s (save c k v) events

def valid (load : S → K → Except R V) (s : S) (c : Cache K V) :=
  ∀ k v, c k = some v → load s k = .ok v

theorem simulation (load : S → K → Except R V) (initial : S)
    (p : Code S K V E R) (s : S) (c : Cache K V) (events : List E)
    (h : valid load s c) :
    execute load true initial p s c events =
    execute load false initial p s c events := by
  induction p generalizing s c events with
  | done r => rfl
  | revert r => rfl
  | barrier step next ih =>
    simp only [execute]
    exact ih _ _ _ _ (by simp [valid, empty])
  | read allow k next ih =>
    have eq : (match c k with
               | some v => Except.ok v
               | none => load s k) = load s k := by
      cases hk : c k with
      | none => rfl
      | some v => exact (h k v hk).symm
    simp only [execute, eq, ite_self]
    cases hl : load s k with
    | error e => rfl
    | ok v =>
      apply ih v
      intro j w hw
      by_cases hj : j = k
      · subst j
        simp [save] at hw
        exact hw ▸ hl
      · exact h j w (by simpa [save,hj] using hw)

theorem allPrograms (load : S → K → Except R V) (initial : S)
    (p : Code S K V E R) :
    execute load true initial p initial empty [] =
    execute load false initial p initial empty [] :=
  simulation load initial p initial empty [] (by simp [valid, empty])
end ReadReuse

-- A read ID names the entire (address, domain, key, value, charge)
-- tuple. A barrier names an indivisible observable effect, including a failed read.
inductive Action where
| fetchRead (id : Nat)
| barrier (id : Nat)
deriving DecidableEq
open Action

def keep : List Action → List Nat
| [] => []
| fetchRead _ :: tail => keep tail
| barrier i :: tail => i :: keep tail

def compact (seen : List Nat) : List Action → List Action
| [] => []
| fetchRead i :: tail =>
    if i ∈ seen then compact seen tail
    else fetchRead i :: compact (i :: seen) tail
| barrier i :: tail => barrier i :: compact [] tail

theorem keep_compact (seen : List Nat) (xs : List Action) :
    keep (compact seen xs) = keep xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | fetchRead i => simp only [compact]; split <;> simp [keep, ih]
    | barrier i => simp [compact, keep, ih]

-- For any initial state and interpreter of non-read effects, the same ordered
-- transitions imply the same committed state, or the same rollback.
theorem stateEq {S : Type} (step : S → Nat → S) (initial : S)
    (commit : Bool) (xs ys : List Action)
    (h : compact [] xs = compact [] ys) :
    (if commit then (keep xs).foldl step initial else initial) =
    (if commit then (keep ys).foldl step initial else initial) := by
  have e : keep xs = keep ys := by
    rw [← keep_compact [] xs, ← keep_compact [] ys, h]
  rw [e]

-- Each bit corresponds to one original action. Only an already seen successful
-- read may be dropped. Every barrier resets the window, even on a failed read.
def filterReads (across commit : Bool) (seen : List Nat) :
    List Action → List Bool → Option (List Action)
| [], [] => some []
| fetchRead i :: xs, drop :: ds =>
    if drop then
      if commit && decide (i ∈ seen) then filterReads across commit seen xs ds else none
    else (filterReads across commit (if across then i :: seen else [i]) xs ds).map (fetchRead i :: ·)
| barrier i :: xs, false :: ds =>
    (filterReads across commit [] xs ds).map (barrier i :: ·)
| _, _ => none

theorem directional (across commit : Bool) (seen : List Nat) (xs ys : List Action)
    (ds : List Bool) (h : filterReads across commit seen xs ds = some ys) :
    ys.Sublist xs ∧ keep xs = keep ys ∧ (commit = false → xs = ys) := by
  induction xs generalizing seen ys ds with
  | nil =>
    cases ds <;> simp [filterReads] at h
    subst ys
    simp
  | cons x xs ih =>
    cases ds with
    | nil => cases x <;> simp [filterReads] at h
    | cons drop ds =>
      cases x with
      | barrier i =>
        cases drop <;> simp [filterReads] at h
        obtain ⟨tail, ht, rfl⟩ := h
        obtain ⟨sub, same, panic⟩ := ih _ _ _ ht
        exact ⟨sub.cons_cons _, by simp [keep, same], fun e => by rw [panic e]⟩
      | fetchRead i =>
        cases drop with
        | false =>
          simp [filterReads] at h
          obtain ⟨tail, ht, rfl⟩ := h
          obtain ⟨sub, same, panic⟩ := ih _ _ _ ht
          exact ⟨sub.cons_cons _, by simp [keep, same], fun e => by rw [panic e]⟩
        | true =>
          cases commit with
          | false => simp [filterReads] at h
          | true =>
            by_cases hi : i ∈ seen
            · simp [filterReads, hi] at h
              obtain ⟨sub, same, _⟩ := ih _ _ _ h
              exact ⟨sub.cons _, by simp [keep, same], by simp⟩
            · simp [filterReads, hi] at h

theorem filteredState {S : Type} (step : S → Nat → S) (initial : S)
    (across commit : Bool) (xs ys : List Action) (ds : List Bool)
    (h : filterReads across commit [] xs ds = some ys) :
    (if commit then (keep xs).foldl step initial else initial) =
    (if commit then (keep ys).foldl step initial else initial) := by
  rw [(directional across commit [] xs ys ds h).2.1]
theorem replay0 : filterReads true true [] [fetchRead 0,fetchRead 1,barrier 2,fetchRead 3,fetchRead 4,fetchRead 5,fetchRead 6,fetchRead 3,fetchRead 7,fetchRead 8,fetchRead 9,fetchRead 10,fetchRead 11,fetchRead 12,barrier 13,barrier 14,barrier 15,fetchRead 16,fetchRead 17,barrier 18,barrier 19,fetchRead 20,barrier 21,fetchRead 22,fetchRead 23,barrier 24,barrier 25,fetchRead 26,barrier 27,fetchRead 28,barrier 29,fetchRead 30,barrier 31,fetchRead 32,barrier 33,fetchRead 34,barrier 35,fetchRead 36,barrier 37,barrier 38] [false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] = some [fetchRead 0,fetchRead 1,barrier 2,fetchRead 3,fetchRead 4,fetchRead 5,fetchRead 6,fetchRead 7,fetchRead 8,fetchRead 9,fetchRead 10,fetchRead 11,fetchRead 12,barrier 13,barrier 14,barrier 15,fetchRead 16,fetchRead 17,barrier 18,barrier 19,fetchRead 20,barrier 21,fetchRead 22,fetchRead 23,barrier 24,barrier 25,fetchRead 26,barrier 27,fetchRead 28,barrier 29,fetchRead 30,barrier 31,fetchRead 32,barrier 33,fetchRead 34,barrier 35,fetchRead 36,barrier 37,barrier 38] := by decide +kernel
theorem replay1 : filterReads true true [] [fetchRead 0,fetchRead 1,barrier 2,fetchRead 3,fetchRead 4,fetchRead 5,fetchRead 6,fetchRead 3,fetchRead 7,fetchRead 8,fetchRead 9,fetchRead 10,barrier 11,barrier 12,barrier 13,fetchRead 14,fetchRead 15,barrier 16,barrier 17,fetchRead 18,barrier 19,fetchRead 20,fetchRead 21,barrier 22,barrier 23,fetchRead 24,barrier 25,fetchRead 26,barrier 27,barrier 28] [false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] = some [fetchRead 0,fetchRead 1,barrier 2,fetchRead 3,fetchRead 4,fetchRead 5,fetchRead 6,fetchRead 7,fetchRead 8,fetchRead 9,fetchRead 10,barrier 11,barrier 12,barrier 13,fetchRead 14,fetchRead 15,barrier 16,barrier 17,fetchRead 18,barrier 19,fetchRead 20,fetchRead 21,barrier 22,barrier 23,fetchRead 24,barrier 25,fetchRead 26,barrier 27,barrier 28] := by decide +kernel
theorem replay2 : filterReads true true [] [fetchRead 0,fetchRead 1,barrier 2,fetchRead 3,fetchRead 4,fetchRead 5,fetchRead 6,fetchRead 3,fetchRead 7,fetchRead 8,fetchRead 9,fetchRead 10,barrier 11,barrier 12,barrier 13,fetchRead 14,fetchRead 15,barrier 16,barrier 17,fetchRead 18,fetchRead 19,barrier 20,barrier 21,fetchRead 22,barrier 23,fetchRead 24,barrier 25,fetchRead 26,barrier 27,barrier 28] [false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] = some [fetchRead 0,fetchRead 1,barrier 2,fetchRead 3,fetchRead 4,fetchRead 5,fetchRead 6,fetchRead 7,fetchRead 8,fetchRead 9,fetchRead 10,barrier 11,barrier 12,barrier 13,fetchRead 14,fetchRead 15,barrier 16,barrier 17,fetchRead 18,fetchRead 19,barrier 20,barrier 21,fetchRead 22,barrier 23,fetchRead 24,barrier 25,fetchRead 26,barrier 27,barrier 28] := by decide +kernel
