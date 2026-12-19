import HairyCairoChecker.Gas.Solve

/-! Check each proposed Quint path against the solver and the actual Sierra
branch table. Each certified path carries the kernel-checked reserve and
balance bounds. Caller funding and observations are checked separately. -/

open Lean (FromJson Json)
open HairyCairoSpec.Gas HairyCairoChecker.Gas HairyCairoChecker.V1

private abbrev Check := Except String

private def ensure (test : Bool) (reason : String) : Check Unit :=
  if test then pure () else throw reason

private structure Step where
  pc : Nat
  caller : Int
  wallet : Int
  spent : Int
  exhausted : Bool
  fee : Int
  transfer : Int
  observed : Int
  deriving FromJson

private structure Amount where
  statement : Nat
  amount : Nat
  deriving FromJson

private structure Input where
  sierra : Json
  digest : String
  costs : Json
  amounts : List Amount
  entry : Nat
  paths : List (List Step)
  deriving FromJson

private structure Route (g : Array GStmt) (entry : Nat) where
  last : Nat
  edges : List Edge
  follows : Path g entry edges last

private def follow (g : Array GStmt) (pc : Nat) (steps : List Step) :
    Check (Route g pc) := do
  if valid : pc < g.size then
    match steps with
    | [] => return ⟨pc, [], .stop valid⟩
    | s :: rest =>
      match row : g[pc]? with
      | some (some bs) =>
        match found : bs.find? (fun b => b.1 == s.pc) with
        | some b =>
          let tail ← follow g b.1 rest
          return ⟨tail.last, (pc,b) :: tail.edges,
            .next valid row (List.mem_of_find?_eq_some found) tail.follows⟩
        | none => throw "edge outside Sierra"
      | _ => throw "edge after return"
  else throw "invalid statement"

private structure Certified (g : Array GStmt) (s : Solution) (entry : Nat) where
  route : Route g entry
  bound : (route.edges.map (net s.reserve s.amount)).sum + s.reserve route.last ≤ s.reserve entry ∧
    0 ≤ s.reserve route.last
  balance : 0 ≤ s.reserve entry + (route.edges.map (transfer s.amount)).sum -
    (route.edges.map fun e => fee s.reserve e.2.2).sum

private def certify {g : Array GStmt} {entries : List (Nat × Nat)} {s : Solution}
    (solved : solve g entries = .ok s) (entry : Nat) (steps : List Step) :
    Check (Certified g s entry) := do
  let path ← follow g entry steps
  return ⟨path, solve_path solved path.follows,
          funded.balance (solve_funded solved) path.follows (s.reserve entry) (Int.le_refl _)⟩

private def reportsAvailable (p : Sierra) (pc : Nat) : Bool :=
  match p.stmts[pc]? with
  | some (.invoke id _ _) => (p.libfuncs.lookup id).any (·.generic == "get_available_gas")
  | _ => false

private def transition (p : Sierra) (s : Solution) (a b : Step) (e : Edge) : Check Unit := do
  let (i,t,c) := e
  ensure (a.pc == i && b.pc == t) "statement discontinuity"
  let mut failed := false
  let mut result : Int := -1
  match c with
  | .withdraw success _ =>
    ensure (success == decide (s.amount i ≤ a.caller)) "wrong withdrawal branch"
    failed := !success
  | .unspent _ => result := a.caller + s.amount i
  | _ => if reportsAvailable p i then result := a.caller
  ensure (b.observed == result) "gas observation"
  ensure (b.exhausted == (a.exhausted || failed)) "exhaustion flag"
  ensure (b.fee == fee s.reserve c) "branch charge"
  ensure (b.transfer == transfer s.amount e) "transfer amount"
  ensure (b.caller == a.caller - b.transfer && 0 ≤ b.caller && b.caller < 2^128) "caller counter"
  ensure (b.wallet == a.wallet - net s.reserve s.amount e && s.reserve t ≤ b.wallet)
    "prepaid reserve"
  ensure (b.spent == a.spent + b.fee && b.spent + b.caller + b.wallet == a.spent + a.caller + a.wallet)
    "total budget"

private def reject {α : Type} (reason : String) (trial : Check α) : Check Unit :=
  match trial with
  | .error actual => ensure (actual == reason) s!"expected {reason}, got {actual}"
  | .ok _ => throw s!"surviving mutation at {reason}"

private def controls (p : Sierra) (s : Solution) (a b : Step) (e : Edge) : Check Nat := do
  let test := fun reason pre post => reject reason (transition p s pre post e)
  match e.2.2 with
  | .withdraw paid _ =>
    let forged := s.amount a.pc - (if paid then 1 else 0)
    test "wrong withdrawal branch" {a with caller := forged} b
    test "exhaustion flag" a {b with exhausted := !b.exhausted}
    test "caller counter" a {b with caller := b.caller + 1}
    return 3
  | .redeposit _ =>
    test "transfer amount" a {b with transfer := b.transfer - 1}
    test "prepaid reserve" a {b with wallet := b.wallet + 1}
    return 2
  | .unspent _ =>
    test "gas observation" a {b with observed := a.caller}
    return 1
  | .call .. =>
    test "branch charge" a {b with fee := b.fee - 1}
    return 1
  | _ => return 0

private def replay (input : Input) : Check (Nat × Nat) := do
  let p ← Sierra.parse input.sierra
  let costs ← Costs.parse input.costs .cairo219
  let rows := input.amounts.map fun r => (r.statement,r.amount)
  let _ ← checkMeta p costs input.digest rows
  let graph ← build p costs
  ensure (p.funcs.any (·.entry == input.entry)) "not a function entry"
  ensure (!input.paths.isEmpty && !rows.isEmpty) "empty gas evidence"
  match solved : solve graph costs.entries with
  | .error e => throw e
  | .ok s =>
    let mut mutations := 0
    for (i,amount) in rows do
      let forged := fun j => if j == i then (amount : Int) + 1 else s.amount j
      ensure (!(funded graph s.reserve forged)) "surviving forged solver amount"
      mutations := mutations + 1
    let mut checked := 0
    for history in input.paths do
      let initial :: steps := history | throw "empty history"
      ensure (initial.pc == input.entry && initial.wallet == s.reserve input.entry &&
              initial.caller ≥ 0 && initial.caller < 2^128 && initial.spent == 0 &&
              !initial.exhausted && initial.observed == -1 && initial.fee == 0 &&
              initial.transfer == 0) "bad initial state"
      let path ← certify solved input.entry steps
      ensure (graph[path.route.last]? == some none) "path stopped before return"
      let head :: tail := steps | throw "empty route"
      reject "edge outside Sierra" (follow graph input.entry ({head with pc := graph.size} :: tail))
      mutations := mutations + 1
      ensure (steps.length == path.route.edges.length) "edge count"
      let mut current := initial
      for next in steps, edge in path.route.edges do
        transition p s current next edge
        mutations := mutations + (← controls p s current next edge)
        checked := checked + 1
        current := next
    return (checked, mutations)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected normalized gas paths")
  let data ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let programs : List Input ← IO.ofExcept (Lean.fromJson? data)
  let mut edges := 0
  let mut refusals := 0
  for input in programs do
    let (count, mutants) ← IO.ofExcept (replay input)
    edges := edges + count
    refusals := refusals + mutants
  let paths := (programs.map fun x => x.paths.length).sum
  IO.println s!"Lean checked {paths} gas paths and {edges} edges. Rejected {refusals} mutations."
