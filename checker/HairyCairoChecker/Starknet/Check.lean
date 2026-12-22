import HairyCairoChecker.Starknet.Sound
import HairyCairoChecker.Starknet.Typing

/-! # The check of one contract class

`certify` takes a Sierra program, its CASM, a certificate, a cost table and the entry points of both
classes. It accepts or gives the first reason against the class, and acceptance carries the proof
that `Certified.sound` needs. Nobody has to write a proof for a contract.

`follow` guesses where the System pointer is. Like the certificate and the type table it is not
trusted: `threadOk` checks the guess. -/

namespace HairyCairoChecker.V1.Starknet

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow
open HairyCairoChecker.V1.Target (Artifact gasOf widths tableOf growthOk insideOk Priced)
open HairyCairoChecker.V1.Flow
open HairyCairoSpec.Target (maxGrowth)

/-! ## Where the System pointer is -/

/-- Is this type the System pointer? -/
def isSystem (p : Sierra) (t : Nat) : Bool := (p.types.lookup t).any (·.generic == "System")

/-- The place at the entry of a function. -/
private def enters (p : Sierra) (f : SFunc) : Place :=
  match f.params.find? fun x => isSystem p x.2 with
  | some (x, _) => ⟨some x, (f.rets.findIdx? (isSystem p)).getD 0⟩
  | none => ⟨none, 0⟩

private def nexts (p : Sierra) (md : Meta) (i : Nat) (here : Place) : List (Nat × Place) :=
  match p.stmts[i]? with
  | some (.invoke _ args brs) =>
    match directCallAt p md i with
    | some (g, _, xs) =>
      let inner := enters p g
      let after := if here.var.any args.contains then xs[inner.out]? else here.var
      [(g.entry, inner), (i + 1, { here with var := after })]
    | none =>
      let moved := here.var.bind fun x =>
        if args.contains x then (port p md i).or (keep p md i (args.idxOf x)) else none
      (branchTargets i brs).map fun (t, xs) =>
        (t, { here with var := match moved with | some k => xs[k]? | none => here.var })
  | _ => []

private def walk (p : Sierra) (md : Meta) :
    Nat → List (Nat × Place) → Array (Option Place) → Array (Option Place)
  | 0, _, rows | _, [], rows => rows
  | fuel + 1, (i, here) :: todo, rows =>
    if ((rows[i]?).join).isSome then walk p md fuel todo rows
    else walk p md fuel (nexts p md i here ++ todo) (rows.setIfInBounds i (some here))

/-- A guess for the place of the System pointer at every reachable statement. -/
def follow (p : Sierra) (md : Meta) (doors : List SFunc) : Array (Option Place) :=
  let edges := p.stmts.foldl (init := 0) fun n s =>
    n + match s with | .invoke _ _ brs => brs.length + 2 | _ => 1
  walk p md (edges + doors.length) (doors.map fun f => (f.entry, enters p f))
    (Array.replicate p.stmts.size none)

/-- The first statement that breaks a plan, for the report. -/
private def broken (p : Sierra) (md : Meta) (plan : Array (Option Place)) : Option Nat :=
  (List.range plan.size).find? fun i =>
    match (plan[i]?).join, recordedStrict p md i with
    | some here, some st => !stmtOk (fun i => (plan[i]?).join) (port p md) (keep p md) i here st
    | _, _ => false

/-! ## The decision -/

/-- An entry point of both classes: selector, index of the Sierra function, offset in the code. -/
abbrev Point := Felt × Nat × Nat

/-- The rows of the Sierra class. -/
def inSierra (ps : List Point) : List (Felt × Nat) := ps.map fun x => (x.1, x.2.1)

/-- The rows of the compiled class. -/
def inCasm (ps : List Point) : List (Felt × Nat) := ps.map fun x => (x.1, x.2.2)

variable {p : Sierra} {A : Artifact} {plan : Array (Option Place)} {tab : Safe.Table}

private def refuse {α : Type} (why : String) : Except String α := .error s!"HOST-CLASS: {why}"

private def doorAt (p : Sierra) (A : Artifact) (plan : Array (Option Place)) (tab : Safe.Table)
    (ok : Safe.Consistent (strictMeaning p A.md) tab) (k e : Nat) :
    Except String (PLift (Door p A.md A plan k e)) :=
  match hk : p.funcs[k]? with
  | none => refuse s!"function {k} does not exist"
  | some f =>
    let n := f.params.length - 3
    if there : home p A e = some f then
      match hs : p.sizesOf (f.params.map Prod.snd), hb : bound (f.params.map Prod.fst) (n + 1) with
      | .ok sizes, some x =>
        if shape : sizes = List.replicate n 1 ++ [1, 1, 2] ∧ widths p f = List.replicate n 1 ++ [1, 1, 3] then
          if place : (plan[f.entry]?).join = some ⟨some x, n + 1⟩ then
            if typed : doorTyped tab f n = true then
              .ok ⟨⟨f, n, x, hk, there, by rw [hs, shape.1], shape.2, hb, place, typed_door ok typed⟩⟩
            else refuse s!"entry point {k} is not typed for every input"
          else refuse s!"entry point {k} does not take System after the gas counter"
        else refuse s!"entry point {k} does not have the signature of an entry point"
      | _, _ => refuse s!"entry point {k} does not have the signature of an entry point"
    else refuse s!"offset {e} is not the start of function {k}"

private def doors (p : Sierra) (A : Artifact) (plan : Array (Option Place)) (tab : Safe.Table)
    (ok : Safe.Consistent (strictMeaning p A.md) tab) : (ps : List Point) →
    Except String (PLift (Rows (Door p A.md A plan) (inSierra ps) (inCasm ps)))
  | [] => .ok ⟨.nil⟩
  | (_, k, e) :: ps => do
    let ⟨one⟩ ← doorAt p A plan tab ok k e
    let ⟨rest⟩ ← doors p A plan tab ok ps
    return ⟨.cons one rest⟩

/-- The first part of the control-flow class that fails, for the report. -/
private def outside (p : Sierra) (A : Artifact) : String :=
  let t := tableOf p A
  let ws := A.casm.bytecode.toList
  if !flowOk ws t (retAt p A.cert) (entriesOf A.cert) then "control flow"
  else if !growthOk t maxGrowth then "dynamic ap"
  else if !nearTail ws t then "a call beyond the word after the code"
  else if !insideOk t (pcOfCert A.cert p.stmts.size) then "a constant segment"
  else "the range-check pointer"

/-- The two classes that a check is about. -/
structure Pair where
  /-- The Sierra class. -/
  source : Class Gas.Costs
  /-- The compiled class. -/
  target : Class Artifact

/-- **Check one contract class.** The gas amounts are computed here from the cost table, so nobody can
propose them. -/
def certify (p : Sierra) (c : Casm) (cert : Cert) (table : Gas.Costs) (external constructor : List Point) :
    Except String {x : Pair // Certified p x.source x.target ∧ x.target.code.casm = c ∧
      x.source = ⟨table, inSierra external, inSierra constructor⟩ ∧
      x.target = ⟨x.target.code, inCasm external, inCasm constructor⟩} := do
  let ⟨md, priced⟩ ← Automatic.attach (gasOf p table)
  let ⟨r, complete⟩ ← Automatic.attach (checkComplete p c cert md)
  let A : Artifact := ⟨c, cert, md, r⟩
  let used := (external ++ constructor).filterMap fun x => p.funcs[x.2.1]?
  if inside : enclosed p A = true then
    if known : modelled p md = true then
      if small : p.stmts.size < 2 ^ 64 then
        let ⟨tab, ok⟩ ← typeProgram p md used
        let plan := follow p md used
        if thread : threadOk p md plan = true then
          let ⟨calls⟩ ← doors p A plan tab ok external
          let ⟨make⟩ ← doors p A plan tab ok constructor
          have whole := checkComplete_ok complete
          return ⟨⟨⟨table, _, _⟩, ⟨A, _, _⟩⟩,
            ⟨⟨whole.1, whole.2, inside⟩, priced, known, small, plan, thread, calls, make⟩, rfl, rfl, rfl⟩
        else refuse s!"the System pointer is lost at statement {(broken p md plan).getD 0}"
      else refuse "too many statements"
    else refuse "a system call that the host model does not have"
  else refuse (outside p A)

end HairyCairoChecker.V1.Starknet
