import HairyCairoChecker.Math.Sited

/-! # Locals, narrowing casts and address conversions as layout rules

The layout rules that `Sited` admits at a checked statement. Each is
generic: a local of any number of cells from any reference, every cast
between short ranges that the registry lowers with one check at each
nontrivial endpoint, and the conversions of both address kinds.

* A stored local reads back as every cell of the source value.
* A cast keeps the value exactly when it lies in the target range. The three
  shapes test an upper endpoint, the sign, or both.
* An address is below `2^251`; its projection keeps the cell.
-/

namespace HairyCairoChecker.Math

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1
open Direct (slot slots codeOf)

namespace LocalCells

/-- Rules version. -/
def version := "hc-math/local-cells/v1"

/-- The rule for a value of any width. -/
def relation : Direct.Relation where
  key := "localCells"
  version := version
  L := Unit
  deq := inferInstance
  inventory := ["store_local"]
  names := fun _ => ["store_local"]
  arity := fun _ => 1
  select := fun _ i => match i with | .storeLocal => some () | _ => none
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := fun _ => .storeLocal
  sem := fun _ => storeLocal
  sem_eq := fun _ _ => rfl
  helper := fun _ => rfl
  account := fun _ => rfl
  det := fun _ _ => by
    rintro xs b b' ys ys' - ⟨rfl, u, a, rfl, rfl⟩ ⟨rfl, u', a', e, rfl⟩
    simp only [List.cons.injEq, and_true] at e
    exact ⟨rfl, by rw [e.2]⟩
  sample := fun _ _ => ⟨[[0], [0]], 0, [[0]], ⟨[0], [0], rfl, rfl⟩, rfl, [0], [0], rfl, rfl⟩
  total := fun _ _ R fresh xs _ _ pre _ => by
    obtain ⟨u, a, rfl, len⟩ := (show storeLocal.pre xs from pre)
    change Option.isSome (if h : u.length = a.length then some _ else none) = true
    rw [dite_eq_left_of_eq_true (eq_true len)]
    rfl

/-- The rule. -/
def rule : Direct.Rule := relation.rule

/-- A two-cell value stored from the stack to frame slots zero and one. -/
theorem witness : Direct.Realized rule () [[7, 9], [7, 9]] := by
  derive_frame .storeLocal on [slots 0, [.deref ⟨.ap, -2⟩, .deref ⟨.ap, -1⟩]]
    cells [(50, 7), (51, 9), (58, 7), (59, 9)]
    to ⟨3, 60, 50⟩ steps 2 legal trivial typed ⟨[7, 9], [7, 9], rfl, rfl⟩

end LocalCells

namespace ShortCast

/-- Rules version. -/
def version := "hc-math/short-cast/v1"

/-- Which endpoints the registry tests. -/
inductive Shape where
  /-- From `[0, F)` to `[0, T)`. -/
  | upper (F T : Nat)
  /-- A signed value below `hi` to its nonnegative part. -/
  | sign (hi : Int)
  /-- A signed value to `[lo, hi)`. -/
  | both (lo hi : Int)
  deriving DecidableEq, Repr

/-- Registry implementation. -/
def impl : Shape → Impl
  | .upper F T => .downcast F T
  | .sign hi => .downcastNonnegative hi
  | .both lo hi => .downcastBoth lo hi

/-- Sierra relation. -/
def sem : Shape → LibfuncSem
  | .upper F T => downcast F T
  | .sign hi => downcastNonnegative hi
  | .both lo hi => downcastBoth lo hi

/-- The layout behind a registry selection. -/
def select (_ : String) : Impl → Option Shape
  | .downcast F T => some (.upper F T)
  | .downcastNonnegative hi => some (.sign hi)
  | .downcastBoth lo hi => some (.both lo hi)
  | _ => none

/-- Nonempty source and target, within one range check. -/
def Legal : Shape → Prop
  | .upper F T => 0 < F ∧ 0 < T ∧ F ≤ 2 ^ 128 ∧ T < 2 ^ 128
  | .sign hi => 0 < hi ∧ hi ≤ 2 ^ 128
  | .both lo hi => -(2 ^ 128) ≤ lo ∧ lo < hi ∧ hi ≤ 2 ^ 128

instance (l : Shape) : Decidable (Legal l) := by
  cases l <;> unfold Legal <;> infer_instance

private theorem sample (l : Shape) (legal : Legal l) :
    ∃ xs b ys, (sem l).pre xs ∧ (sem l).rel b xs ys := by
  cases l with
  | upper F T =>
    exact ⟨[[0], [0]], 0, _, ⟨0, 0, rfl, legal.1⟩, 0, 0, rfl, .inl ⟨rfl, legal.2.1, rfl⟩⟩
  | sign hi =>
    have zero : asInt (0 : Felt) = 0 := by decide
    exact ⟨[[0], [0]], 0, _, ⟨0, 0, rfl, by unfold machineInteger; rw [zero]; decide, by rw [zero]; exact legal.1⟩,
      0, 0, rfl, .inl ⟨rfl, by rw [zero]; decide, by rw [zero]; exact legal.1, rfl⟩⟩
  | both lo hi =>
    have zero : asInt (0 : Felt) = 0 := by decide
    by_cases h : lo ≤ asInt (0 : Felt) ∧ asInt (0 : Felt) < hi
    · exact ⟨[[0], [0]], 0, _, ⟨0, 0, rfl, by unfold machineInteger; rw [zero]; decide⟩, 0, 0, rfl,
        .inl ⟨rfl, h.1, h.2, rfl⟩⟩
    · exact ⟨[[0], [0]], 1, _, ⟨0, 0, rfl, by unfold machineInteger; rw [zero]; decide⟩, 0, 0, rfl,
        .inr ⟨rfl, by omega, rfl⟩⟩

private theorem total (l : Shape) (R : RunContext) (fresh : Felt) (xs : List Value)
    (pre : (sem l).pre xs) : (Executable.step R fresh (impl l) xs).isSome := by
  cases l with
  | upper F T =>
    obtain ⟨p, x, rfl, bound⟩ := pre
    change Option.isSome (if h : x.val < F then if ok : x.val < T then some _ else some _ else none) = true
    rw [dite_eq_left_of_eq_true (eq_true bound)]
    split <;> rfl
  | sign hi =>
    obtain ⟨p, x, rfl, low, high⟩ := pre
    change Option.isSome (if h : -(2 ^ 128) ≤ asInt x ∧ asInt x < hi then
      if neg : asInt x < 0 then some _ else some _ else none) = true
    rw [dite_eq_left_of_eq_true (eq_true ⟨low, high⟩)]
    split <;> rfl
  | both lo hi =>
    obtain ⟨p, x, rfl, low⟩ := pre
    change Option.isSome (if h : -(2 ^ 128) ≤ asInt x then
      if low : asInt x < lo then some _ else if ok : asInt x < hi then some _ else some _
      else none) = true
    have bound : -(2 ^ 128) ≤ asInt x := low
    rw [dite_eq_left_of_eq_true (eq_true bound)]
    split
    · rfl
    · split <;> rfl

/-- The rule for every short cast. -/
def relation : Direct.Relation where
  key := "shortCast"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["downcast"]
  names := fun _ => ["downcast"]
  arity := fun _ => 2
  select := select
  Legal := Legal
  legal := fun _ => inferInstance
  impl := impl
  sem := sem
  sem_eq := fun l _ => by cases l <;> rfl
  helper := fun l => by cases l <;> rfl
  account := fun l => by cases l <;> rfl
  det := fun l _ => by
    cases l with
    | upper F T => exact downcast_det F T
    | sign hi => exact downcastNonnegative_det hi
    | both lo hi => exact downcastBoth_det lo hi
  sample := sample
  total := fun l _ R fresh xs _ _ pre _ => total l R fresh xs pre

/-- The rule. -/
def rule : Direct.Rule := relation.rule

/-- The value 5 fits in 32 bits. -/
theorem witness_upper : Direct.Realized rule (.upper (2 ^ 64) (2 ^ 32)) [[200], [5]] := by
  derive_frame (.downcast (2 ^ 64) (2 ^ 32)) on [slot 0, slot 1]
    cells [(50, 200), (51, 5), (60, 1), (61, Felt.ofNat' 340282366920938463463374607427473244165),
      (200, Felt.ofNat' 340282366920938463463374607427473244165)]
    to ⟨11, 62, 50⟩ steps 3 legal (by unfold rule Direct.Relation.rule relation Legal; decide) typed ⟨200, 5, rfl, by decide⟩

/-- The value 5 is not negative. -/
theorem witness_sign : Direct.Realized rule (.sign (2 ^ 64)) [[200], [5]] := by
  derive_frame (.downcastNonnegative (2 ^ 64)) on [slot 0, slot 1]
    cells [(50, 200), (51, 5), (60, 1), (200, 5)]
    to ⟨9, 61, 50⟩ steps 2 legal (by unfold rule Direct.Relation.rule relation Legal; decide) typed ⟨200, 5, rfl, by unfold machineInteger; decide, by decide⟩

/-- The value 200 is above a signed byte. -/
theorem witness_both : Direct.Realized rule (.both (-128) 128) [[300], [200]] := by
  derive_frame (.downcastBoth (-128) 128) on [slot 0, slot 1]
    cells [(50, 300), (51, 200), (60, 0), (61, 1), (62, 72), (300, 72)]
    to ⟨1001, 63, 50⟩ steps 5 legal (by unfold rule Direct.Relation.rule relation Legal; decide) typed ⟨300, 200, rfl, by unfold machineInteger; decide⟩

end ShortCast

namespace AddressSite

/-- Rules version. -/
def version := "hc-math/address-site/v1"

/-- Projection to a field element, or the checked conversion. -/
inductive Shape where
  /-- The same cell at type `felt252`. -/
  | project
  /-- Test whether a field element is below `2^251`. -/
  | convert
  deriving DecidableEq, Repr

/-- Generic names of each shape. -/
def names : Shape → List String
  | .project => ["contract_address_to_felt252", "class_hash_to_felt252"]
  | .convert => ["contract_address_try_from_felt252", "class_hash_try_from_felt252"]

/-- Registry implementation. -/
def impl : Shape → Impl
  | .project => .passthrough
  | .convert => .wideInterval (2 ^ 251)

/-- Sierra relation. -/
def sem : Shape → LibfuncSem
  | .project => passthrough
  | .convert => intoInterval 0 (2 ^ 251) 3 3

/-- The layout behind a registry selection. Admission compares the bound again. -/
def select (_ : String) : Impl → Option Shape
  | .passthrough => some .project
  | .wideInterval _ => some .convert
  | _ => none

/-- The rule for both address kinds. -/
def relation : Direct.Relation where
  key := "addressSite"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["contract_address_to_felt252", "class_hash_to_felt252",
    "contract_address_try_from_felt252", "class_hash_try_from_felt252"]
  names := names
  arity := fun _ => 0
  select := select
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := impl
  sem := sem
  sem_eq := fun l _ => by cases l <;> rfl
  helper := fun l => by cases l <;> rfl
  account := fun l => by cases l <;> rfl
  det := fun l _ => by
    cases l with
    | project => exact passthrough_det
    | convert => exact intoInterval_det _ _ _ _
  sample := fun l _ => by
    cases l with
    | project => exact ⟨[[0]], 0, _, trivial, rfl, rfl⟩
    | convert => exact ⟨[[0], [0]], 0, _, ⟨0, 0, rfl⟩, 0, 0, rfl, .inl ⟨rfl, rfl, by decide⟩⟩
  total := fun l _ R fresh xs _ _ pre _ => by
    cases l with
    | project => rfl
    | convert =>
      obtain ⟨p, x, rfl⟩ := pre
      change Option.isSome (if h : (x + Felt.ofInt (0 : Nat)).val < 2 ^ 251 then some _ else some _) = true
      split <;> rfl

/-- The rule. -/
def rule : Direct.Rule := relation.rule

/-- A projection has no code. -/
theorem witness_project : Direct.Realized rule .project [[7]] := by
  derive_frame .passthrough on [slot 0] cells [(50, 7)]
    to ⟨1, 60, 50⟩ steps 0 legal trivial typed trivial

/-- The value 7 is an address. -/
theorem witness_convert : Direct.Realized rule .convert [[200], [7]] := by
  derive_frame (.wideInterval (2 ^ 251)) on [slot 0, slot 1]
    cells [(50, 200), (51, 7), (61, 7), (63, Felt.ofNat' 329648542954659136480144150949525454855), (64, 1),
      (201, 7), (202, Felt.ofNat' 329648542954659136480144150949525454855)]
    to ⟨23, 65, 50⟩ steps 7 legal trivial typed ⟨200, 7, rfl⟩

end AddressSite

/-- Every rule that `Sited` admits, by generic name. No other libfunc has one. -/
def Sited.rules : List (String × Direct.Rule) :=
  [("store_local", LocalCells.rule), ("downcast", ShortCast.rule),
    ("contract_address_to_felt252", AddressSite.rule), ("class_hash_to_felt252", AddressSite.rule),
    ("contract_address_try_from_felt252", AddressSite.rule),
    ("class_hash_try_from_felt252", AddressSite.rule)]

/-- Every version such a row can report. -/
def Sited.versions : List String := [LocalCells.version, ShortCast.version, AddressSite.version]

theorem Sited.version_mem : ∀ e ∈ Sited.rules, e.2.version ∈ Sited.versions := by
  intro e mem
  simp only [Sited.rules, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end HairyCairoChecker.Math
