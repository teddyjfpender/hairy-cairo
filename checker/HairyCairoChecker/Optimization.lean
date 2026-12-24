import HairyCairoChecker.Improve.Verdict
import HairyCairoChecker.Opt.Fold.Check
import HairyCairoChecker.Opt.O1
import HairyCairoChecker.Opt.Power
import HairyCairoChecker.Opt.Product.Check
import HairyCairoChecker.Opt.SierraBranches
import HairyCairoChecker.Opt.SierraHash
import HairyCairoChecker.Opt.SierraInline
import HairyCairoChecker.Opt.SierraNarrow
import HairyCairoChecker.Opt.SierraShare
import HairyCairoChecker.Opt.SierraTail
import HairyCairoChecker.Opt.SierraTraces
import HairyCairoChecker.Opt.Superopt
import HairyCairoChecker.Opt.Unroll

/-! # One certificate for a sequence of rewrites

`hc optimize` writes `hc-cert/optimization/v1`: the program at the start, the rewrites in order and
the program at the end, each file named with its SHA-256. `check` requires that each step starts
with the output of the step before it and runs the checker for the rule of that step.

Rules for contracts rewrite Sierra. Off-chain rules rewrite CASM or change Sierra and compare the two
lowerings. The two tables are separate, and a certificate uses one of them.

For contracts, `check` can also compare the last program with the first one for gas. The caller
supplies the prices. The certificate cannot. `check_improves` says that an accepted comparison is an
accepted run of `Improve.improves`, so `Improve.improves_sound` applies to it. A rule without a
checker of its own is accepted only together with that comparison.

What a step means is stated by its own checker. The lowering from Sierra to CASM, on both sides, is
not part of this certificate. -/

namespace HairyCairoChecker.Optimization

open Lean (Json)

/-- The files next to a certificate. -/
abbrev Files := String → Option ByteArray

/-- A file as bytes and as JSON. -/
structure File where
  /-- The name. -/
  name : String
  /-- The contents. -/
  bytes : ByteArray
  /-- The parsed contents. -/
  json : Json

/-- Read a file that a certificate names with its digest. -/
def load (files : Files) (j : Json) : Except String File := do
  let name ← j.getObjValAs? String "file"
  let some bytes := files name | throw s!"OBL-OPT: missing file {name}"
  unless (← j.getObjValAs? String "sha256") == Sha256.hexDigest bytes do
    throw s!"OBL-OPT: {name} has another digest"
  let some text := String.fromUTF8? bytes | throw s!"OBL-OPT: {name} is not UTF-8"
  return ⟨name, bytes, ← Json.parse text⟩

/-- A step that can be checked: the Sierra of the old code, both programs and the witness. -/
structure Inputs where
  /-- The Sierra program that the old code was compiled from. For contracts, the old program. -/
  sierra : File
  /-- The old program. -/
  old : File
  /-- The new program. -/
  new : File
  /-- The witness. -/
  witness : File

/-- The checkers of the rules for contracts. -/
def contract (x : Inputs) : String → Option (Except String String)
  | "sierra-narrow" => some (Opt.SierraNarrow.check x.old.json x.new.json x.witness.json)
  | "sierra-hash" => some (Opt.SierraHash.check x.old.json x.new.json x.witness.json)
  | "sierra-share" => some (Opt.SierraShare.check x.old.json x.new.json x.witness.json)
  | "sierra-tail" => some (Opt.SierraTail.check x.old.json x.new.json x.witness.json)
  | "sierra-inline" => some (Opt.SierraInline.check x.old.json x.new.json x.witness.json)
  | "sierra-branches" => some (Opt.SierraBranches.check x.old.json x.new.json x.witness.json)
  | "sierra-traces" => some (Opt.SierraTraces.check x.old.json x.new.json x.witness.json)
  | _ => none

/-- The checkers of the off-chain rules. -/
def offchain (target : String) (x : Inputs) : String → Option (Except String String)
  | "o1-loop" => some (Opt.checkO1 x.old.json x.new.json)
  | "casm-o2" => some (Opt.checkO2 x.old.json x.new.json x.witness.json)
  | "casm-fold" => some (Opt.Fold.check x.sierra.json x.old.json x.new.json x.witness.json)
  | "casm-product" => some (Opt.Product.check x.sierra.json x.old.json x.new.json x.witness.json)
  | "casm-unroll" => some (Opt.Unroll.check x.sierra.json x.old.json x.new.json x.witness.json)
  | "casm-superopt" => some (Opt.Superopt.check x.sierra.json x.old.json x.new.json x.witness.json)
  | "casm-power" => some <|
      -- A witness with digests also binds the version of Cairo.
      if (x.witness.json.getObjValAs? String "format").toOption == some "hc-cert/algebra/v1" then
        Opt.Power.checkBound target x.sierra.bytes x.old.bytes x.new.bytes x.witness.json
      else Opt.Power.check x.sierra.json x.old.json x.new.json x.witness.json
  | _ => none

/-- A theorem about the core of a checker. Each of them starts from a trusted reading of the code,
so none covers a whole step. A checker without an entry compares shapes and has no semantic
theorem. -/
def core : String → Option Lean.Name
  | "o1-loop" | "casm-o2" => some ``Opt.checkLoop_sound
  | "casm-power" => some ``HairyCairoSpec.Opt.Power.power_sound
  | _ => none

/-- What stands behind a step, for a report. `theorem` would name a theorem about the whole step. No
checker of a single step has one. -/
def basis (j : Json) : Json :=
  let text (key : String) := (j.getObjValAs? String key).toOption.getD ""
  .mkObj [("rule", text "rule"), ("checker", text "checker"), ("theorem", .null),
    ("core", match core (text "checker") with | some n => toString n | none => .null)]

/-- The state between two steps: the current Sierra and the current program. -/
structure Current where
  /-- The Sierra program. -/
  sierra : File
  /-- The program. -/
  program : File

/-- Check one step and return the new state. `compared` says that the last program will be compared
with the first one. -/
def step (files : Files) (isContract compared : Bool) (target : String) (now : Current) (j : Json) :
    Except String Current := do
  let old ← load files (← j.getObjVal? "old")
  unless old.name == now.program.name do
    throw s!"OBL-OPT: a step starts at {old.name}, expected {now.program.name}"
  let new ← load files (← j.getObjVal? "new")
  let witness ← load files (← j.getObjVal? "witness")
  let checker ← j.getObjValAs? String "checker"
  let x : Inputs := ⟨now.sierra, old, new, witness⟩
  if checker == "comparison" then
    unless isContract && compared do
      throw s!"OBL-OPT: {witness.name} has no checker of its own and needs the comparison of gas"
  else
    let some verdict := if isContract then contract x checker else offchain target x checker
      | throw s!"OBL-OPT: no checker {checker} for these rules"
    match verdict with
    | .ok _ => pure ()
    | .error reason => throw s!"{witness.name}: {reason}"
  -- Only a loop step writes new Sierra, and then the later steps have to read that.
  let sierra ← match j.getObjVal? "sierra", checker == "o1-loop" with
    | .ok s, true => load files s
    | .error _, false => pure (if isContract then new else now.sierra)
    | _, _ => throw s!"OBL-OPT: {witness.name} and its Sierra do not fit {checker}"
  return ⟨sierra, new⟩

/-- An accepted certificate. -/
structure Verdict where
  /-- The number of steps. -/
  steps : Nat
  /-- The comparison of gas, if there was one. -/
  improved : Option Improve.Summary

/-- The verdict for a machine: a row for each step and the comparison of gas. -/
def Verdict.toJson (v : Verdict) (cert : Json) : Json :=
  let steps := match cert.getObjVal? "steps" with | .ok (.arr steps) => steps | _ => #[]
  .mkObj [("steps", .arr (steps.map basis)),
    ("comparison", match v.improved with | some r => r.toJson | none => .null)]

/-- Run the steps. The result has the first and the last program. -/
def chain (files : Files) (compared : Bool) (cert : Json) : Except String (File × File × Nat) := do
  let fields := ["format", "group", "target", "source", "steps", "result"]
  let .ok object := cert.getObj? | throw "OBL-OPT: expected an object"
  unless object.toList.all (fun kv => fields.contains kv.1) && object.size == fields.length do
    throw "OBL-OPT: unexpected fields"
  unless (← cert.getObjValAs? String "format") == "hc-cert/optimization/v1" do
    throw "OBL-OPT: wrong format"
  let group ← cert.getObjValAs? String "group"
  unless ["contract", "offchain", "metered"].contains group do throw "OBL-OPT: unknown group"
  let target ← cert.getObjValAs? String "target"
  let source ← cert.getObjVal? "source"
  let first ← load files (← source.getObjVal? "program")
  let sierra ← load files (← source.getObjVal? "sierra")
  let steps ← (← cert.getObjVal? "steps").getArr?
  let last ← steps.foldlM (init := (⟨sierra, first⟩ : Current))
    (step files (group == "contract") compared target)
  let result ← load files (← cert.getObjVal? "result")
  unless result.name == last.program.name do throw "OBL-OPT: the result is not the last program"
  let metered (p : File) := (p.json.getObjValAs? Bool "gas").toOption == some true
  unless group == "contract" || [first, result].all (metered · == (group == "metered")) do
    throw s!"OBL-OPT: the group {group} does not fit the gas flag of the code"
  return (first, result, steps.size)

/-- The two programs with the prices that the verifier supplies. -/
def pair (first last : File) (costs costs' : Json) : Except String Improve.Pair := do
  Improve.Pair.read (← V1.Sierra.parse first.json) (← V1.Sierra.parse last.json)
    (← Gas.Costs.parse costs .cairo222) (← Gas.Costs.parse costs' .cairo222)
    (Sha256.hexDigest first.bytes) (Sha256.hexDigest last.bytes)

/-- Check a certificate, and compare gas if there are prices. -/
def check (files : Files) (cert : Json) (costs : Option (Json × Json)) : Except String Verdict := do
  let (first, last, steps) ← chain files costs.isSome cert
  match costs with
  | none => return ⟨steps, none⟩
  | some (k, k') =>
    let summary ← Improve.improves (← pair first last k k')
    return ⟨steps, some summary⟩

/-- With prices, an accepted certificate contains an accepted comparison of its last program with its
first one. `Improve.improves_sound` says what that comparison means. -/
theorem check_improves {files : Files} {cert k k' : Json} {v : Verdict}
    (h : check files cert (some (k, k')) = .ok v) :
    ∃ first last n x s, chain files true cert = .ok (first, last, n) ∧ pair first last k k' = .ok x ∧
      Improve.improves x = .ok s ∧ v = ⟨n, some s⟩ := by
  unfold check at h
  cases hc : chain files true cert with
  | error e => simp [hc, Bind.bind, Except.bind] at h
  | ok r =>
    obtain ⟨first, last, n⟩ := r
    simp only [Option.isSome_some, hc, Bind.bind, Except.bind] at h
    cases hp : pair first last k k' with
    | error e => simp [hp] at h
    | ok x =>
      simp only [hp] at h
      cases hs : Improve.improves x with
      | error e => simp [hs] at h
      | ok s =>
        simp only [hs, pure, Except.pure, Except.ok.injEq] at h
        exact ⟨first, last, n, x, s, rfl, hp, hs, h.symm⟩

end HairyCairoChecker.Optimization
