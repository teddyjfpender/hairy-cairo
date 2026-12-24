import HairyCairoChecker.SourceSierra.WholeMetered

/-!
# What the steps from Cairo source to CASM miss for one program

The checks stop at the first thing that they cannot follow. This report goes on: it asks the table of each
step about every statement of the Sierra program, whether or not an earlier step accepts the file. It proves
nothing and gives no claim. `tools/source_frontier.py` reads it. See docs/spec/source-frontier.md.

A statement without a gap here can still be refused, because a rule also looks at the facts and at the
values that reach it. So the lists are a lower bound, and the verdicts of the real checks stand next to them.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.Target HairyCairoChecker.V1.Target
open Lean (Json)

/-- The step from the source has no rule for this statement (`exits`, `State.invoke`). -/
def ruleMissing (p : V1.Sierra) (md : Meta) (i : Nat) : Bool :=
  match sourceAt p md i with
  | none => (directCallAt p md i).isNone
  | some (op, _, _) =>
    if op = .mulWitness then !pairedAt p md i
    else op = .inverse || (deferredAt p md i).isSome || !(op = .arrayAppend || (ruleFor op).isSome)

/-- The typing gate of the step to CASM has no rule for this declaration. The forms of a panic result have
rules of their own there, which this table does not know. -/
def typingMissing (p : V1.Sierra) (md : Meta) (i lf : Nat) : Bool :=
  match sourceAt p md i, p.libfuncs.lookup lf with
  | some (op, _, _), some d =>
    if op = .inverse then (Automatic.inverseStep p d).isNone
    else if (deferredAt p md i).isSome then !pairedAt p md i
    else (Automatic.ruleFor p d op).isNone && (Automatic.stepFor p d op).isNone
  | _, _ => (directCallAt p md i).isNone

/-- The reference prover has no advice for this statement (`planned`). Only a claim that says that runs
exist needs it. -/
def adviceMissing (p : V1.Sierra) (md : Meta) (i : Nat) : Bool :=
  match sourceAt p md i with
  | some (op, _, _) => !silent op && (duty op).isNone
  | none => (directCallAt p md i).isNone

/-- The declaration that a statement invokes. -/
def invoked (p : V1.Sierra) (i : Nat) : Option Nat :=
  match p.stmts[i]? with
  | some (.invoke lf _ _) => some lf
  | _ => none

/-- Ids as a JSON list, each once. -/
def idList (ids : List Nat) : Json := Lean.toJson ids.eraseDups

/-- The declarations of the statements that a step misses. -/
def missing (p : V1.Sierra) (test : Nat → Nat → Bool) : Json :=
  idList ((List.range p.stmts.size).filterMap fun i =>
    (invoked p i).bind fun lf => if test i lf then some lf else none)

/-- An answer of a check, as text. -/
def verdict {α : Type} (yes : α → String) : Except String α → Json
  | .ok a => Json.mkObj [("accepted", .str (yes a))]
  | .error e => Json.mkObj [("refused", .str e)]

/-- The refusal of the reader, or `null`. -/
def readerGap (src : ByteArray) : Json :=
  match Cairo.readFile src with
  | .ok _ => .null
  | .error e => .str s!"{repr e}"

/-- What the tables of the later steps miss. A program without gas can have no costs, because a call cycle
has no price then. No amount is needed for it. -/
def gaps (p : V1.Sierra) (costs : Option Gas.Costs) : Except String Json := do
  let md ← match costs with
    | some table => (gasOf p table).mapError fun e => s!"{e}"
    | none => pure {}
  let other := fun t => !isRc p t && !isGas p t
  let types := p.funcs.flatMap fun f =>
    ((f.params.map Prod.snd).filter fun t =>
      (Automatic.domain p t).isNone && (Automatic.orderedRange p t).isNone && other t) ++
    f.rets.filter fun t => if panics p t then (valueSize p .family f t).isNone
      else (Automatic.resultDomain p t).isNone && other t
  return Json.mkObj [
    ("rule", missing p fun i _ => ruleMissing p md i),
    ("typing", missing p fun i lf => typingMissing p md i lf),
    ("advice", missing p fun i _ => adviceMissing p md i),
    ("signature", idList types)]

/-- The answers of the real gates from Sierra to CASM. `typed` is the gate that both claims use, `runs` adds
the runs of the reference prover, and `metered` is the gate for a program with a gas counter. -/
def gates (p : V1.Sierra) (costs : Gas.Costs) (casm : V1.Casm) (cert : Cert) (digest : String) : Json :=
  let covered := enroll p casm cert costs
  let runs : Except String String := do
    let ⟨(_, A), _, c⟩ ← covered
    let _ ← c.passes
    return if appendsPlaced p A.md A.report.envs then "words" else "no words"
  let metered : Except String String := do
    let md ← (gasOf p costs).mapError fun e => s!"{e}"
    let rates ← Charged.price p md costs digest
    let ⟨(_, r), _⟩ ← enrollMetered p casm cert md rates
    return if appendsPlaced p md r.envs then "words" else "no words"
  Json.mkObj [
    ("typed", verdict (fun x => match x.1.1 with
      | .deterministic => "exact"
      | .family => "panic results") covered),
    ("runs", verdict id runs),
    ("metered", verdict id metered)]

end HairyCairoChecker.V1.SourceSierra
