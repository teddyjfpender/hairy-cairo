/-! # Two unboxed variants, at the whole-value boundary

The ordinary second arm is empty. On construction it occupies a zero-filled
slot as wide as the first arm. A match ignores that inactive slot. The
separate result layout permits only the first constructor, with room for
a two-cell alternative. The model does not assume that alternative exists.
-/

namespace HairyCairoSpec.Math.Enumeration

/-- Version of the enum rules. -/
def version := "hc-math/enum/v1"

/-- The exact representation at the operation boundary. -/
structure Layout where
  /-- Nominal enum id. -/
  id : Nat
  /-- Nominal type of the first variant. -/
  first : Nat
  /-- Nominal type of the second variant. -/
  second : Nat
  /-- Number of cells in the first variant. -/
  width : Nat
  deriving DecidableEq, Repr

/-- A first-arm injection may also have a result-only ABI. Only ordinary
two-way enums permit second-arm injection or either matching instruction. -/
inductive Op where
  /-- Inject a first variant with zero or more leading padding cells. -/
  | first (resultOnly : Bool)
  /-- Inject the empty second variant. -/
  | second
  /-- Discriminate a two-arm unboxed enum. -/
  | inspect (v2 : Bool)
  deriving DecidableEq, Repr

/-- Inputs and outputs are whole values tagged by their concrete type ids. -/
abbrev Packet (α : Type) := Nat × List α

/-- The observable branch, result and cost of one invocation. -/
structure Effect (α : Type) where
  /-- Zero for fallthrough, one for the second match branch. -/
  branch : Nat
  /-- The result is a single packet, even for an empty payload. -/
  output : Packet α
  /-- Constructors take no machine steps. Matching takes one. -/
  steps : Nat
  deriving DecidableEq, Repr

variable {α : Type}

/-- A presentation by logical tag and body. For matching, retain even
inactive cells so that no possible physical input disappears. -/
def Legal (op : Op) (l : Layout) (tag : Bool) (body : List α) : Prop :=
  match op with
  | .first _ => tag = false ∧ body.length = l.width
  | .second => tag = true ∧ body = []
  | .inspect _ => body.length = l.width

instance [DecidableEq α] (op : Op) (l : Layout) (tag : Bool) (body : List α) :
    Decidable (Legal op l tag body) := by
  cases op <;> unfold Legal <;> infer_instance

variable [OfNat α 0] [OfNat α 1]

/-- A concrete argument including the selector for matching. -/
def input (op : Op) (l : Layout) (tag : Bool) (body : List α) : Packet α :=
  match op with
  | .first _ => (l.first,body)
  | .second => (l.second,body)
  | .inspect _ => (l.id,(if tag then 1 else 0) :: body)

/-- The selector is the first cell. Payload is right aligned. -/
def result (op : Op) (l : Layout) (tag : Bool) (body : List α) : Effect α :=
  match op with
  | .first special =>
    let pad := if special then 2 - l.width else 0
    ⟨0,(l.id,0 :: (List.replicate pad 0 ++ body)),0⟩
  | .second => ⟨0,(l.id,1 :: List.replicate l.width 0),0⟩
  | .inspect _ =>
    if tag then ⟨1,(l.second,[]),1⟩ else ⟨0,(l.first,body),1⟩

/-- The output id is the enum for both constructors. A match returns
the exact nominal id selected by the physical tag, even for equal widths. -/
theorem result_id (op : Op) (l : Layout) (tag : Bool) (body : List α) :
    (result op l tag body).output.1 = match op with
      | .inspect _ => if tag then l.second else l.first
      | _ => l.id := by
  cases op <;> cases tag <;> rfl

variable [DecidableEq α]

/-- Reject wrong nominal ids, invalid selectors, and short or extra data. -/
def run (op : Op) (l : Layout) : List (Packet α) → Option (Effect α)
  | [(n,raw)] =>
    let (tag,body) := match op with
      | .first _ => (false,raw)
      | .second => (true,raw)
      | .inspect _ => (decide (raw.head? = some 1),raw.tail)
    if Legal op l tag body ∧ (n,raw) = input op l tag body then
      some (result op l tag body)
    else none
  | _ => none

theorem run_iff (diff : (0 : α) ≠ 1) {op : Op} {l : Layout} {xs : List (Packet α)}
    {e : Effect α} :
    run op l xs = some e ↔ ∃ tag body, Legal op l tag body ∧
      xs = [input op l tag body] ∧ e = result op l tag body := by
  constructor
  · intro h
    unfold run at h
    split at h
    · dsimp only at h
      split at h <;> split at h <;> try contradiction
      all_goals
        rename_i ok
        exact ⟨_, _, ok.1, congrArg (fun x => [x]) ok.2, (Option.some.inj h).symm⟩
    · contradiction
  · rintro ⟨tag,body,h,rfl,rfl⟩
    cases op <;> cases tag <;> simp_all [run,input,Legal]

end HairyCairoSpec.Math.Enumeration
