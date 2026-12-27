import HairyCairoChecker.Starknet.Check
import HairyCairoChecker.Gas.Solve
import Lean.Data.Json

/-! # The answer about every entry point of a class

`survey` checks the code of a class once and then its entry points: first all together, and one by one if that is
refused. An accepted entry point comes with `Covers`, the class theorem for every frame that enters there, in the class
with all its entry points. `hc-check finished-calls` prints the answers. -/

namespace HairyCairoChecker.V1.Starknet

open HairyCairoSpec HairyCairoSpec.Starknet
open HairyCairoChecker.V1.Target (Artifact)
open Lean (Json)

variable {p : Sierra} {a : Class Gas.Costs} {b : Class Artifact}

/-- The frame starts at the entry point with this selector, in the constructor table or in the other one. -/
def Enters {cap : Nat} (make : Bool) (s : Felt) (i : Frame cap) : Prop :=
  i.selector = s ∧ (i.kind = .constructor ↔ make = true)

/-- **What an accepted entry point means**: the class theorem for all frames that enter there. -/
def Covers (p : Sierra) (a : Class Gas.Costs) (b : Class Artifact) (make : Bool) (s : Felt) : Prop :=
  ∀ (cap : Nat) (i : Frame cap), Enters make s i → Sound p a b i

/-- The answer about one entry point. A reason is a refusal. -/
structure Answer (p : Sierra) (a : Class Gas.Costs) (b : Class Artifact) where
  /-- It is the constructor. -/
  make : Bool
  /-- Its row in both classes. -/
  point : Point
  /-- Why it is refused. -/
  reason : Option String
  /-- Without a reason, the theorem holds. -/
  covers : reason = none → Covers p a b make point.1

/-- The answers about a class. -/
structure Survey (p : Sierra) (a : Class Gas.Costs) (b : Class Artifact) where
  /-- One for each entry point. -/
  answers : List (Answer p a b)
  /-- Whether the check accepted all entry points in one certificate. -/
  whole : Bool
  /-- Then the theorem holds for every frame, also for those that the operating system turns away. -/
  every : whole = true → ∀ (cap : Nat) (i : Frame cap), Sound p a b i

private theorem find_row {C : Type} {c : Class C} {cap : Nat} {i : Frame cap} {make : Bool} {s : Felt} (h : Enters make s i) :
    c.find i = (if make then c.constructor else c.external).lookup s := by
  obtain ⟨rfl, kind⟩ := h
  unfold Class.find Class.rows
  cases make <;> cases e : i.kind <;> simp_all

/-- Check one entry point alone. Its row must be the one that the tables of the real class give. -/
private def alone {table : Gas.Costs} {A : Artifact} (whole : Whole p table A) (kinds : Used p A.md) (make : Bool)
    (x : Point) (a : Class Gas.Costs) (b : Class Artifact) (code : a.code = table ∧ b.code = A) : Answer p a b :=
  let calls := if make then [] else [x]
  let makes := if make then [x] else []
  match certifyEntries whole calls makes kinds with
  | .error why => ⟨make, x, some why, nofun⟩
  | .ok ⟨h⟩ =>
    if own : (if make then a.constructor else a.external).lookup x.1 = some x.2.1 ∧
        (if make then b.constructor else b.external).lookup x.1 = some x.2.2 then
      ⟨make, x, none, fun _ cap i enters => h.within
        ⟨code.1, by rw [find_row enters, find_row enters, own.1]; cases make <;> simp [calls, makes, inSierra]⟩
        ⟨code.2, by rw [find_row enters, find_row enters, own.2]; cases make <;> simp [calls, makes, inCasm]⟩⟩
    else ⟨make, x, some "HOST-CLASS: another entry point with the same selector comes first", nofun⟩

/-- Check every entry point of checked code. -/
def survey {table : Gas.Costs} {A : Artifact} (whole : Whole p table A) (external constructor : List Point) :
    Survey p ⟨table, inSierra external, inSierra constructor⟩ ⟨A, inCasm external, inCasm constructor⟩ :=
  let kinds := used p A.md
  let rows := external.map (false, ·) ++ constructor.map (true, ·)
  match certifyEntries whole external constructor kinds with
  | .ok ⟨h⟩ =>
    let every := fun (cap : Nat) (i : Frame cap) => h.within ⟨rfl, rfl⟩ (i := i) ⟨rfl, rfl⟩
    ⟨rows.map fun (make, x) => ⟨make, x, none, fun _ cap i _ => every cap i⟩, true, fun _ => every⟩
  | .error _ => ⟨rows.map fun (make, x) => alone whole kinds make x _ _ ⟨rfl, rfl⟩, false, nofun⟩

/-! ## Names of the premises -/

/-- Facts about accepted runs that the platform states for this entry point. The other premises hold for every entry
point: how a call starts (`class_start`), field addresses, the word after the code and the replies. -/
def premises (p : Sierra) (md : Meta) (k : Nat) : List String :=
  ["class_start", "class_addresses", "class_replies", "starknet_os.program_tail"] ++
  match p.funcs[k]? with
  | none => []
  | some f =>
    (if (rcAbi p f).isSome then ["air.range_check"] else []) ++
    (Trust.Kind.all.filter fun K => (slot p K (f.params.map Prod.snd)).isSome).map Trust.Kind.contractId ++
    (if charged p md then ["class_prices"] else [])

/-- One answer for the receipt: the premises of the theorem, or the reason against it. -/
def Answer.json (md : Meta) (x : Answer p a b) : Json := Json.mkObj [
  ("kind", .str (if x.make then "constructor" else "external")), ("selector", .str (toString x.point.1.val)),
  ("function", .num x.point.2.1), ("offset", .num x.point.2.2),
  x.reason.elim ("premises", Lean.toJson (premises p md x.point.2.1)) (("reason", .str ·))]

/-! ## Reading the tables -/

/-- A row of a table: selector, function and offset. -/
def point (j : Json) : Except String Point := do
  let #[s, k, e] ← j.getArr? | throw "OBL-CLASS-TABLE: expected selector, function and offset"
  let some n := (← s.getStr?).toNat? | throw "OBL-CLASS-TABLE: a selector is a decimal number"
  unless n < PRIME do throw "OBL-CLASS-TABLE: a selector outside the field"
  return (Felt.ofNat' n, ← k.getNat?, ← e.getNat?)

/-- The entry points of both classes: a selector, the index of its Sierra function and its offset in the code. -/
def tables (j : Json) : Except String (List Point × List Point) := do
  certFields j "entry points" ["external", "constructor"]
  let rows := fun (k : String) => do (← (← j.getObjVal? k).getArr?).toList.mapM point
  return (← rows "external", ← rows "constructor")

/-- **Check a class.** Gives the number of accepted entry points, and the answers in the order of the tables. An error is
about the class as a whole. -/
def answer (p : Sierra) (c : Casm) (cert : Cert) (table : Gas.Costs) (external constructor : List Point) :
    Except String (Nat × Bool × Json) := do
  let ⟨A, whole, _⟩ ← certifyCode p c cert table
  let s := survey whole external constructor
  return ((s.answers.filter (·.reason.isNone)).length, s.whole, .arr (s.answers.map (·.json A.md)).toArray)

end HairyCairoChecker.V1.Starknet
