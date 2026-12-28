import HairyCairoChecker.Contract.Claim
import HairyCairoSpec.Contract.Rewrite
import HairyCairoChecker.SierraCasm.Keccak

/-!
# The answer about a contract and its source

`link` compares one entry point of the source with its function in the Sierra class, and puts the class theorem
behind it if `Starknet.survey` accepted the entry point. The result carries both theorems. `hc-check
contract-source` prints the answers. `Verdict.crossed` asks for the same answer about a second class, the one that the official compiler
makes from these files. See docs/spec/24-source-to-sierra.md, section 24.8.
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

/-- **Why the cross-check does not need our reader to be right.** Both classes show the same `a`, whatever Cairo means by the source. So
if the second class does what the source means, finished calls of the first one do that too, apart from the gas. -/
theorem Link.crossed {p' : V1.Sierra} {c' : Class Gas.Costs} {b' : Class Artifact} {e : Entry} (l : Link p c b P e) (l' : Link p' c' b' P e)
    (ok : l.gap = none) (ok' : l'.gap = none) :
    ∃ a, Follows p b P a l.price e.make e.selector ∧ Follows p' b' P a l'.price e.make e.selector := by
  obtain ⟨a, h, first⟩ := l.casm ok
  obtain ⟨a', h', second⟩ := l'.casm ok'
  cases h.symm.trans h'
  exact ⟨a, first, second⟩

/-- One row of the receipt. -/
structure Shown where
  /-- The name of the entry point. -/
  name : String
  /-- It is the constructor. -/
  make : Bool
  /-- The selector. -/
  selector : Felt
  /-- Why it is not accepted down to CASM. -/
  reason : Option String
  /-- What is shown, if at least the Sierra code is accepted. An accepted entry point has the premises of the class theorem. -/
  facts : Option (List (String × Json))

/-- The row of an entry point. -/
private def rowOf (premises : List String) (e : Entry) : Except String (Link p c b P e) → Shown
  | .error why => ⟨e.name, e.make, e.selector, some why, none⟩
  | .ok l => ⟨e.name, e.make, e.selector, l.gap, some <| [("price", .num l.price), ("steps", .num l.steps)] ++
      if l.gap.isNone then [("premises", Lean.toJson premises)] else []⟩

/-- The row as JSON. -/
def Shown.json (r : Shown) : Json := Json.mkObj <|
  [("name", .str r.name), ("kind", .str (if r.make then "constructor" else "external")), ("selector", .str (toString r.selector.val)),
   ("result", .str (if r.reason.isNone then "accepted" else if r.facts.isSome then "sierra-only" else "refused"))] ++
  r.facts.getD [] ++ r.reason.toList.map (("reason", .str ·))

/-- What `answer` says about a class. -/
structure Verdict where
  /-- These are all entry points of the class and of the source, L1 handlers too, and no component is unread. -/
  whole : Bool
  /-- A row for each entry point of the source. -/
  rows : List Shown
  /-- Entry points of the class that are not shown to be in the source: their kind and selector. -/
  extra : List (String × String)
  /-- Components that the reader does not know, with the reasons. -/
  unread : List (String × String)

/-- The number of entry points that are accepted down to CASM. -/
def Verdict.accepted (v : Verdict) : Nat := (v.rows.filter (·.reason.isNone)).length

/-- **The cross-check.** `w` is the answer about the same files and the class that the official compiler makes from them. An entry
point that is not accepted there is refused, and so is every one if there is no answer. Nothing becomes accepted. -/
def Verdict.crossed (v : Verdict) (w : Except String Verdict) : Verdict :=
  let there (r : Shown) : Option String := match w with
    | .error why => some why
    | .ok w => match w.rows.find? fun x => x.make == r.make && x.selector == r.selector with
      | none => some "no such entry point"
      | some x => x.reason
  { v with
    whole := v.whole && match w with | .ok w => w.whole | .error _ => false
    rows := v.rows.map fun r => if r.reason.isSome then r else match there r with
      | none => r
      | some why => { r with reason := some s!"cross-check with the class of the official compiler: {why}", facts := none } }

/-- What the cross-check accepts was accepted before. -/
theorem Verdict.crossed_only_refuses (v : Verdict) (w : Except String Verdict) {r : Shown} (h : r ∈ (v.crossed w).rows)
    (ok : r.reason = none) : r ∈ v.rows := by
  simp only [crossed, List.mem_map] at h
  obtain ⟨x, m, e⟩ := h
  split at e
  · exact e ▸ m
  · split at e
    · exact e ▸ m
    · subst e; cases ok

/-- **The comparison with the original program.** If it fails, no entry point is accepted. -/
def Verdict.compared {α : Type} (v : Verdict) : Except String α → Verdict
  | .ok _ => v
  | .error why =>
    { v with
      whole := false
      rows := v.rows.map fun r =>
        if r.reason.isSome then r else { r with reason := some s!"comparison with the original program: {why}", facts := none } }

/-- What the comparison accepts was accepted before. -/
theorem Verdict.compared_only_refuses {α : Type} (v : Verdict) (w : Except String α) {r : Shown} (h : r ∈ (v.compared w).rows)
    (ok : r.reason = none) : r ∈ v.rows := by
  cases w with
  | ok => exact h
  | error =>
    simp only [compared, List.mem_map] at h
    obtain ⟨x, m, e⟩ := h
    split at e
    · exact e ▸ m
    · subst e; cases ok

/-- The names that somebody requires and that have no accepted entry point, or also one that is not accepted. -/
def Verdict.missing (v : Verdict) (names : List String) : List String := names.filter fun name =>
  let rows := v.rows.filter (·.name == name)
  rows.isEmpty || rows.any (·.reason.isSome)

/-- The three tables of entry points of a class: the external ones, the constructor and the L1 handlers. All three have to be given. -/
def tables (j : Json) : Except String (List Point × List Point × List Point) := do
  certFields j "entry points" ["external", "constructor", "l1_handler"]
  let rows := fun (k : String) => do (← (← j.getObjVal? k).getArr?).toList.mapM Starknet.point
  return (← rows "external", ← rows "constructor", ← rows "l1_handler")

/-- What the answer says about itself, for whoever reads only the answer. -/
def limits : List (String × String) := [
  ("status", "experimental"),
  ("reader", "The meaning of the source comes from our own reader of Cairo. Its agreement with the official compiler is tested and not \
proved. Before the release, four reviews found thirteen sources that it had accepted with the class of another contract, and we \
found two more. The answer is no defence against someone who writes the source in order to mislead."),
  ("cross_check", "The cross-check adds one thing: an entry point is refused if the class that the official compiler makes from the same files does \
not do what our reader understood. Whoever makes that class has to be trusted. The fourth review found a way round our tool that makes it."),
  ("edition", "The reader is not told the edition and does not check that the source compiles. The answer is about editions in which it does.")]

/-- One more limit. -/
def entriesLimit : String × String := ("entries", "The table of entry points is the file of whoever asks. It is not compared with a \
class file. entries_sha256 only names it.")

/-- What the answer says about the cross-check. -/
def crossText (ran : Bool) : String :=
  if ran then "Every accepted entry point is also accepted for a second class. Who asked says that the official compiler of this version made it \
from exactly these files, with the edition and the settings of the build. hc-check does not check that. If it is so, a source that our reader \
misunderstands is refused, unless the class of the official compiler also does what our reader understood."
  else "The cross-check with the official compiler did not run. That the source means what the answer is about rests on our reader alone."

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
    rowOf (point.elim [] fun x => V1.Starknet.premises p A.md x.1) e r
  -- Entry points of the class that the source does not have.
  let extra := (((external.map (false, ·.1)) ++ constructor.map (true, ·.1)).filter fun (make, s) =>
    !k.entries.any fun e => e.make == make && e.selector == s).map fun (make, s) =>
      (if make then "constructor" else "external", toString s.val)
  -- The reader knows no L1 handler, so each one of the class counts as missing.
  let extra := extra ++ handlers.map fun x => ("l1_handler", toString x.1.val)
  return ⟨rows.all (·.reason.isNone) && extra.isEmpty && k.unread.isEmpty, rows, extra,
    k.unread.map fun (x, r) => (x, describe r)⟩

/-- **Check a contract against its source.** The first file has the contract, and each file comes with the path of its
module. `readSource` reads more than `readContract` in `answer`: some declarations are written in another way first
(`Contract/Rewrite.lean` in the specification). `hc-check` uses this one. -/
def answerSource (which : Option String) (files : List (List String × ByteArray)) (p : V1.Sierra) (casm : V1.Casm) (cert : V1.Cert) (table : Gas.Costs)
    (external constructor handlers : List Point) : Except String Verdict := do
  let k ← (readSource Keccak.starknet which files).mapError fun r => s!"source: {describe r}"
  let ⟨A, whole, _⟩ ← V1.Starknet.certifyCode p casm cert table
  let s := V1.Starknet.survey whole external constructor
  let rows := k.entries.map fun e =>
    let r := link s k.program e
    let point := (if e.make then constructor else external).lookup e.selector
    rowOf (point.elim [] fun x => V1.Starknet.premises p A.md x.1) e r
  -- Entry points of the class that the source does not have.
  let extra := (((external.map (false, ·.1)) ++ constructor.map (true, ·.1)).filter fun (make, s) =>
    !k.entries.any fun e => e.make == make && e.selector == s).map fun (make, s) =>
      (if make then "constructor" else "external", toString s.val)
  -- The reader knows no L1 handler, so each one of the class counts as missing.
  let extra := extra ++ handlers.map fun x => ("l1_handler", toString x.1.val)
  return ⟨rows.all (·.reason.isNone) && extra.isEmpty && k.unread.isEmpty, rows, extra,
    k.unread.map fun (x, r) => (x, describe r)⟩

/-- The verdict with the summary in each accepted row whose source has one. The files are those of `answerSource`. -/
def Verdict.summarized (v : Verdict) (which : Option String) (files : List (List String × ByteArray)) (known : Act → Option Lean.Name) :
    Verdict :=
  match readSource Keccak.starknet which files with
  | .error _ => v
  | .ok k => { v with rows := v.rows.map fun r =>
      let entry := k.entries.find? fun e => e.name == r.name && e.make == r.make && e.selector == r.selector
      match r.reason, entry.bind (·.act.toOption.bind known) with
      | none, some n => { r with facts := r.facts.map (· ++ [("summary", .str n.toString)]) }
      | _, _ => r }

end HairyCairoChecker.V1.Contract
