/-! # Ordered products of nominal values

Every field, including an empty one, has a type and an exact width. A
product is accepted exactly when it can be assembled from the ordered
field packets. Parsing is total only on complete products and consumes
all the supplied cells. This rule covers snapshots that are their own
type, which requires copy permission.
-/

namespace HairyCairoSpec.Math.Struct

/-- Version of the lossless product representation. -/
def version := "hc-math/struct/v1"

/-- Operation on a nominal product. -/
inductive Op where
  /-- Assemble the fields into a single product. -/
  | pack
  /-- Recover all the fields. -/
  | unpack
  /-- Recover the unchanged, copyable field snapshots. -/
  | snapshot
  deriving DecidableEq, Repr

/-- The type, its ordered field types and cell counts, and copy permission. -/
structure Layout where
  /-- Nominal type of the whole value. -/
  id : Nat
  /-- Each entry has a type ID and its width. -/
  fields : List (Nat × Nat)
  /-- Snapshot normalization requires this permission for every field. -/
  copy : Bool
  deriving DecidableEq, Repr

/-- A tagged operand or result. -/
abbrev Packet (α : Type) := Nat × List α

/-- Observable effect of a reference-only operation. -/
structure Effect (α : Type) where
  /-- The branch index. -/
  branch : Nat
  /-- Every returned operand in declaration order. -/
  outputs : List (Packet α)
  /-- Written cells. -/
  writes : List α
  /-- Increase in the allocation pointer. -/
  advance : Nat
  /-- Executed instructions. -/
  steps : Nat
  deriving DecidableEq, Repr

variable {α : Type}

/-- A value contributes its type ID and its exact number of cells. -/
def stamp (x : Packet α) : Nat × Nat := (x.1, x.2.length)

/-- A complete product consumes all its cells, in field order. -/
def cut : List (Nat × Nat) → List α → Option (List (Packet α))
  | [], [] => some []
  | [], _ :: _ => none
  | (id,w) :: fs, xs => do
    let (head, tail) := xs.splitAt w
    if head.length = w then return (id, head) :: (← cut fs tail)
    else none

/-- Cutting succeeds precisely on the concatenation of the declared fields.
In particular, no padding, missing cell or extra cell is tolerated. -/
theorem cut_iff (fs : List (Nat × Nat)) (xs : List α) (ms : List (Packet α)) :
    cut fs xs = some ms ↔ ms.map stamp = fs ∧ ms.flatMap Prod.snd = xs := by
  induction fs generalizing ms xs with
  | nil => cases xs <;> cases ms <;> simp [cut]
  | cons a fs ih =>
    obtain ⟨id,w⟩ := a
    constructor
    · intro ok
      simp only [cut, List.splitAt_eq] at ok
      split at ok <;> try contradiction
      next len =>
        obtain ⟨tail, h, rest⟩ := Option.bind_eq_some_iff.mp ok
        cases rest
        obtain ⟨shapes, cells⟩ := (ih ..).mp h
        simp only [List.map_cons, stamp, len, shapes, List.flatMap_cons, cells, List.take_append_drop,
          and_self]
    · cases ms with
      | nil => simp
      | cons m ms =>
        obtain ⟨j,ys⟩ := m
        simp only [List.map_cons, List.cons.injEq, stamp, Prod.mk.injEq, List.flatMap_cons]
        rintro ⟨⟨⟨rfl,rfl⟩,shape⟩,rfl⟩
        have ok := (ih ..).mpr ⟨shape, rfl⟩
        simp [cut, List.splitAt_eq, ok]

/-- Only a duplicatable product can stand for its own snapshot. -/
def Legal (op : Op) (s : Layout) : Prop :=
  op = .snapshot → s.copy = true

instance (op : Op) (s : Layout) : Decidable (Legal op s) := by unfold Legal; infer_instance

/-- The sole input or output carrying the complete product. -/
def product (s : Layout) (ms : List (Packet α)) : List (Packet α) :=
  [(s.id, ms.flatMap Prod.snd)]

/-- Arguments determined by the product's unique field decomposition. -/
def input (op : Op) (s : Layout) (ms : List (Packet α)) : List (Packet α) :=
  if op = .pack then ms else product s ms

/-- Reference-only operations leave all machine registers and memory unchanged. -/
def answer (op : Op) (s : Layout) (ms : List (Packet α)) : Effect α :=
  ⟨0, if op = .pack then product s ms else ms, [], 0, 0⟩

/-- The executable product rule. Both type IDs and widths are checked. -/
def run (op : Op) (s : Layout) (args : List (Packet α)) : Option (Effect α) :=
  if Legal op s then
    if op = .pack then
      if args.map stamp = s.fields then some ⟨0, [(s.id, args.flatMap Prod.snd)], [], 0, 0⟩
      else none
    else
      match args with
      | [(id,xs)] => if id = s.id then
          (cut s.fields xs).map (fun ms => ⟨0, ms, [], 0, 0⟩)
        else none
      | _ => none
  else none

/-- The unique ordered decomposition characterizes every successful execution. -/
theorem run_iff (op : Op) (s : Layout) (args : List (Packet α)) (e : Effect α) :
    run op s args = some e ↔ Legal op s ∧ ∃ ms, ms.map stamp = s.fields ∧
      args = input op s ms ∧ e = answer op s ms := by
  unfold run
  constructor
  · intro ok
    split at ok <;> try contradiction
    refine ⟨by assumption, ?_⟩
    split at ok
    · next pack =>
      split at ok <;> try contradiction
      cases ok
      exact ⟨args, by assumption, by simp [input, pack], by simp [answer, product, pack]⟩
    · next unpack =>
      split at ok <;> try contradiction
      next id xs =>
        split at ok <;> try contradiction
        obtain ⟨ms, good, rfl⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨shape, rfl⟩ := (cut_iff ..).mp good
        exact ⟨ms, shape, by simp [input, unpack, product, ‹id = s.id›], by simp [answer, unpack]⟩
  · rintro ⟨legal, ms, shape, rfl, rfl⟩
    have good := (cut_iff s.fields (ms.flatMap Prod.snd) ms).mpr ⟨shape,rfl⟩
    rw [ite_eq_left legal]
    by_cases pack : op = .pack <;> simp [input, answer, product, pack, shape, good]

/-- An admitted construction can be inverted exactly, including all empty members. -/
theorem roundtrip {s : Layout} {args : List (Packet α)} {e : Effect α}
    (ok : run .pack s args = some e) :
    run .unpack s e.outputs = some ⟨0, args, [], 0, 0⟩ := by
  obtain ⟨_, ms, shape, rfl, rfl⟩ := (run_iff ..).mp ok
  exact (run_iff ..).mpr ⟨by simp [Legal], _, shape, rfl, rfl⟩

end HairyCairoSpec.Math.Struct
