import HairyCairoChecker.Contract.Claim
import HairyCairoChecker.SierraCasm.Keccak

/-!
# The answer about a contract and its source

`link` compares one entry point of the source with its function in the Sierra class, and puts the class theorem
behind it if `Starknet.survey` accepted the entry point. The result carries both theorems. `hc-check
contract-source` prints the answers. See docs/spec/24-source-to-sierra.md, section 24.8.
-/

namespace HairyCairoChecker.V1.Contract

open HairyCairoSpec HairyCairoSpec.Contract
open HairyCairoSpec.Contract.Elab (Entry)
open HairyCairoSpec.EndToEnd (Trace Request)
open HairyCairoSpec.Starknet (Frame)
open HairyCairoChecker.V1.Starknet (Performs Class Survey Answer Point)
open HairyCairoChecker.V1.Target (Artifact gasOf)
open Lean (Json)

variable {p : V1.Sierra} {c : Class Gas.Costs} {b : Class Artifact} {P : Cairo.Program}

/-- **An entry point that agrees with its source.** -/
structure Link (p : V1.Sierra) (c : Class Gas.Costs) (b : Class Artifact) (P : Cairo.Program) (e : Entry) where
  /-- The gas that the wrapper withdraws first. -/
  price : Nat
  /-- Steps of the comparison. -/
  steps : Nat
  /-- The Sierra function of this selector shows what the source shows. -/
  sierra : ∃ a f md, e.act = .ok a ∧ Row p c e.make e.selector f ∧ gasOf p c.code = .ok md ∧
    ∀ (F : Trust.AirFns) (cap : Nat) (i : Frame cap) (t : Trace Request EndToEnd.Reply) (o : EndToEnd.Outcome),
      Performs F p md f i t o → HairyCairoSpec.Contract.Runs (pedersen F) P a price i t o.ending
  /-- Why nothing is said about the compiled code. -/
  gap : Option String
  /-- Otherwise finished calls of the compiled class show what the source shows. -/
  casm : gap = none → ∃ a, e.act = .ok a ∧ Follows p b P a price e.make e.selector

/-- A refusal of the reader as text. -/
private def describe : Cairo.Refusal → String
  | .unsupported what => s!"{what} is outside the fragment"
  | .invalid what => s!"not valid Cairo: {what}"
  | .mismatch what => s!"a check of the reader failed: {what}"

/-- The most steps of a comparison. -/
private def fuel : Nat := 20000

/-- Compare one entry point of the source. The answer is an error if its Sierra code is not accepted. -/
def link (s : Survey p c b) (P : Cairo.Program) (e : Entry) : Except String (Link p c b P e) :=
  match hact : e.act with
  | .error r => .error s!"source: {describe r}"
  | .ok a =>
    match hk : (if e.make then c.constructor else c.external).lookup e.selector with
    | none => .error "class: no entry point with this selector"
    | some k =>
      match hf : p.funcs[k]?, hg : gasOf p c.code with
      | none, _ => .error "class: no such function"
      | _, .error _ => .error "class: no gas amounts"
      | some f, .ok md =>
        if ok : named p md = true then
          match hc : compare p md P f a fuel with
          | .error why => .error s!"sierra: {why}"
          | .ok (price, steps) =>
            have row : Row p c e.make e.selector f := ⟨k, hk, hf⟩
            have sierra := ⟨a, f, md, hact, row, hg, fun _ _ _ _ _ h => compare_sound ok hc h⟩
            match s.answers.find? fun x => x.make == e.make && x.point.1 == e.selector with
            | none => .ok ⟨price, steps, sierra, some "class: no answer about this entry point", nofun⟩
            | some x =>
              if same : x.make = e.make ∧ x.point.1 = e.selector then
                .ok ⟨price, steps, sierra, x.reason, fun none_ =>
                  ⟨a, hact, follows (same.1 ▸ same.2 ▸ x.covers none_) row hg ok hc⟩⟩
              else .ok ⟨price, steps, sierra, some "class: no answer about this entry point", nofun⟩
        else .error "class: an array append without its type"

/-- One row of the receipt. An accepted entry point has the premises of the class theorem. -/
private def row (premises : List String) (e : Entry) (r : Except String (Link p c b P e)) : Json := Json.mkObj <|
  [("name", .str e.name), ("kind", .str (if e.make then "constructor" else "external")),
   ("selector", .str (toString e.selector.val))] ++
  match r with
  | .error why => [("result", .str "refused"), ("reason", .str why)]
  | .ok l => [("result", .str (if l.gap.isNone then "accepted" else "sierra-only")), ("price", .num l.price),
      ("steps", .num l.steps), l.gap.elim ("premises", Lean.toJson premises) (("reason", .str ·))]

/-- What `answer` says about a class. -/
structure Verdict where
  /-- The number of entry points that are accepted down to CASM. -/
  accepted : Nat
  /-- These are all entry points of the class and of the source, L1 handlers too, and no component is unread. -/
  whole : Bool
  /-- A row for each entry point of the source. -/
  rows : Json
  /-- Entry points of the class that are not shown to be in the source: their kind and selector. -/
  extra : List (String × String)
  /-- Components that the reader does not know, with the reasons. -/
  unread : List (String × String)

/-- The three tables of entry points of a class: the external ones, the constructor and the L1 handlers. All three have to be given. -/
def tables (j : Json) : Except String (List Point × List Point × List Point) := do
  certFields j "entry points" ["external", "constructor", "l1_handler"]
  let rows := fun (k : String) => do (← (← j.getObjVal? k).getArr?).toList.mapM Starknet.point
  return (← rows "external", ← rows "constructor", ← rows "l1_handler")

/-- What the answer says about itself, for whoever reads only the answer. -/
def limits : List (String × String) := [
  ("status", "experimental"),
  ("reader", "The meaning of the source comes from our own reader of Cairo. Its agreement with the official compiler is tested and not \
proved. Before the release, two reviews found eleven sources that it had accepted with the class of another contract. The answer is no defence \
against someone who writes the source in order to mislead."),
  ("edition", "The reader is not told the edition and does not check that the source compiles. The answer is about editions in which it does.")]

/-- **Check a contract against its source.** The first file has the contract, and each file comes with the path of its
module. -/
def answer (which : Option String) (files : List (List String × ByteArray)) (p : V1.Sierra) (casm : V1.Casm) (cert : V1.Cert) (table : Gas.Costs)
    (external constructor handlers : List Point) : Except String Verdict := do
  let k ← (readContract Keccak.starknet which files).mapError fun r => s!"source: {describe r}"
  let ⟨A, whole, _⟩ ← V1.Starknet.certifyCode p casm cert table
  let s := V1.Starknet.survey whole external constructor
  let rows := k.entries.map fun e =>
    let r := link s k.program e
    let point := (if e.make then constructor else external).lookup e.selector
    (row (point.elim [] fun x => V1.Starknet.premises p A.md x.1) e r, match r with | .ok l => l.gap.isNone | .error _ => false)
  let done := (rows.filter (·.2)).length
  -- Entry points of the class that the source does not have.
  let extra := (((external.map (false, ·.1)) ++ constructor.map (true, ·.1)).filter fun (make, s) =>
    !k.entries.any fun e => e.make == make && e.selector == s).map fun (make, s) =>
      (if make then "constructor" else "external", toString s.val)
  -- The reader knows no L1 handler, so each one of the class counts as missing.
  let extra := extra ++ handlers.map fun x => ("l1_handler", toString x.1.val)
  return ⟨done, done == rows.length && extra.isEmpty && k.unread.isEmpty, .arr (rows.map (·.1)).toArray, extra,
    k.unread.map fun (x, r) => (x, describe r)⟩

end HairyCairoChecker.V1.Contract
