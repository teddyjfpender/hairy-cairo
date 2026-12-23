import Std.Data.HashMap
import HairyCairoSpec.Gas.Cost
import HairyCairoSpec.Gas.Path
import HairyCairoChecker.SierraCasm.Sierra

/-! # The checked gas solver

Recomputes withdrawal, redeposit and unspent gas amounts from Sierra and the local
cost table (`hc-meta/gas-costs/v1`, `hc-oracle gas-costs`). With `--costs` the checker
uses this solver. If also given `--meta` the two must agree exactly.

The algorithm transcribes upstream's linear solver, `compute_costs` with the postcost context
(`cairo-lang-sierra-gas-2.22.0/src/compute_costs.rs`; `MetadataComputationConfig::default()`
uses it): wallet values in reverse topological order, target values from the excess pushed along
branches, wallet values again, then the variable values. The iterative reverse topological order
of `cairo_lang_sierra::algorithm::topological_order` is transcribed as written (its order decides
the excess when the branch graph has cycles).

What the checker derives itself, from the Sierra: every statement's branches and their targets,
each branch's kind (`function_call` → the callee's entry, `branch_align`, `withdraw_gas`,
`withdraw_gas_all`, `redeposit_gas`, `get_unspent_gas`, everything else regular), and upstream's
formulas for the non-regular kinds (`HairyCairoSpec.Gas`). `function_call`'s constant must be
`ConstCost::steps(2)`.

What it takes from the cost table (the residual trust, all local, none an amount the solver
assigns): each regular libfunc's constant per branch (upstream's `core_libfunc_cost_base`, which
upstream's own Sierra→CASM compiler checks against the CASM it emits), each `branch_align`'s ap
change (also checked against the bytecode wherever a v1 certificate's `align` is), and each
gas libfunc's precost token usages (builtin counts; zero unless the function uses builtins).

The solution is also checked against `HairyCairoSpec.Gas.WalletCovers` (`walletCovers_sound`):
every statement's wallet covers each branch.
-/

namespace HairyCairoChecker.Gas

open Lean (Json)
open HairyCairoSpec.Gas
open HairyCairoChecker.V1

/-- The cost table (`hc-meta/gas-costs/v1`). -/
structure Costs where
  /-- SHA-256 of the Sierra file it was computed from. -/
  sierraSha256 : String
  /-- Regular libfunc constants: libfunc id → generic id and constant per branch. -/
  libfuncs : List (Nat × String × List Int)
  /-- `branch_align` statement → ap change. -/
  apChanges : List (Nat × Nat)
  /-- Gas statement → precost token usages. -/
  usages : List (Nat × List Nat)
  /-- Verifier-selected Const budgets by function entry. Absent in v1. -/
  entries : List (Nat × Nat)

/-- Parse ordinary local costs (v1) or explicit entry constraints (v2). -/
def Costs.parse (j : Json) (target : Upstream) : Except String Costs := do
  let fmt ← j.getObjValAs? String "format"
  let entries ← match fmt with
    | "hc-meta/gas-costs/v1" => do
      if (j.getObjVal? "entry_costs").isOk then throw "OBL-ENTRY: unexpected v1 entry costs"
      pure []
    | "hc-meta/gas-costs/v2" => do
      let rows ← j.getObjValAs? (Array Json) "entry_costs"
      rows.toList.mapM fun row => do
        let stmt ← row.getObjValAs? Nat "statement"
        let amount ← row.getObjValAs? Nat "cost"
        unless amount ≤ 2147483647 do throw "OBL-ENTRY: entry cost exceeds i32"
        pure (stmt, amount)
    | _ => throw s!"unsupported local gas costs format {fmt}"
  unless (entries.map Prod.fst).Nodup do throw "OBL-ENTRY: duplicate entry cost"
  target.require j "OBL-META-SOLVE"
  let libfuncs ← (← j.getObjValAs? (Array Json) "libfuncs").toList.mapM fun l => do
    pure (← l.getObjValAs? Nat "id", ← l.getObjValAs? String "generic",
      (← l.getObjValAs? (Array Int) "branches").toList)
  let apChanges ← (← j.getObjValAs? (Array Json) "ap_changes").toList.mapM fun a => do
    pure (← a.getObjValAs? Nat "statement", ← a.getObjValAs? Nat "ap_change")
  let usages ← (← j.getObjValAs? (Array Json) "token_usages").toList.mapM fun a => do
    pure (← a.getObjValAs? Nat "statement", (← a.getObjValAs? (Array Nat) "usages").toList)
  unless (libfuncs.map Prod.fst).Nodup && (apChanges.map Prod.fst).Nodup &&
      (usages.map Prod.fst).Nodup do throw "OBL-META-SOLVE: duplicate cost key"
  unless usages.all (·.2.length == 7) do throw "OBL-META-SOLVE: expected seven builtin token counts"
  pure { sierraSha256 := ← j.getObjValAs? String "sierra_sha256", libfuncs, apChanges, usages, entries }

/-- The callee of a `function_call` declaration (`{"UserFunc": {"id": f}}`). -/
def userFunc (d : Decl) : Option Nat := do
  let a ← d.args.head?
  let f ← (a.getObjVal? "UserFunc").toOption
  (idOf f).toOption

/-- The solver's view of the program: every statement's branches with their costs. -/
def build (p : Sierra) (c : Costs) : Except String (Array GStmt) := do
  for fn in p.funcs do
    unless fn.entry < p.stmts.size do throw "OBL-META-SOLVE: function entry out of bounds"
  let isGas (g : String) := ["withdraw_gas", "withdraw_gas_all", "redeposit_gas",
    "get_unspent_gas"].contains g
  let regular := p.libfuncs.filter (fun (_, d) => !isGas d.generic &&
    !["branch_align", "coupon_buy", "coupon_refund"].contains d.generic)
  unless (c.libfuncs.map fun (id, g, _) => (id, g)) ==
      (regular.map fun (id, d) => (id, d.generic)) do
    throw "OBL-META-SOLVE: local cost declarations disagree with Sierra"
  let mut nAlign := 0
  let mut nGas := 0
  let mut out : Array GStmt := #[]
  for h : i in [0:p.stmts.size] do
    match p.stmts[i] with
    | .ret _ => out := out.push none
    | .invoke lf _ branches =>
      let some d := p.libfuncs.lookup lf | throw s!"statement {i}: undeclared libfunc {lf}"
      if d.generic == "branch_align" then nAlign := nAlign + 1
      if isGas d.generic then nGas := nGas + 1
      let targets := branches.map fun b => b.target.getD (i + 1)
      let usages := fun (k : String) => do
        match c.usages.lookup i with
        | some u => pure u
        | none => throw s!"statement {i} ({k}): no token usages in the cost table"
      let costs ← match d.generic with
        | "function_call" => do
          let some f := userFunc d | throw s!"statement {i}: function_call without a user function"
          let some fn := p.funcs.find? (·.id == f) | throw s!"statement {i}: unknown function {f}"
          let some (g, bs) := c.libfuncs.lookup lf | throw s!"statement {i}: libfunc {lf} not in the cost table"
          unless g == "function_call" && bs == [constCost 2 0 0 0] do
            throw s!"statement {i}: function_call costs {bs}, upstream's is ConstCost::steps(2)"
          pure [BCost.call fn.entry (constCost 2 0 0 0) false]
        | "branch_align" =>
          match c.apChanges.lookup i with
          | some ap => pure [BCost.align (alignCost ap)]
          | none => throw s!"statement {i}: branch_align without an ap change in the cost table"
        | "withdraw_gas" => do
          let u ← usages "withdraw_gas"
          pure [BCost.withdraw true (withdrawCost true false u), .withdraw false (withdrawCost false false u)]
        | "withdraw_gas_all" => do
          let u ← usages "withdraw_gas_all"
          pure [BCost.withdraw true (withdrawCost true true u), .withdraw false (withdrawCost false true u)]
        | "redeposit_gas" => do pure [BCost.redeposit (redepositCost (← usages "redeposit_gas"))]
        | "get_unspent_gas" => do pure [BCost.unspent (redepositCost (← usages "get_unspent_gas"))]
        | "coupon_buy" | "coupon_refund" => do
          let some ty := d.args.head? >>= typeArg | throw s!"statement {i}: missing coupon type"
          let some ticket := p.types.lookup ty | throw s!"statement {i}: unknown coupon type"
          unless ticket.generic == "Coupon" do throw s!"statement {i}: expected Coupon"
          let some f := userFunc ticket | throw s!"statement {i}: missing coupon target"
          let some fn := p.funcs.find? (·.id == f) | throw s!"statement {i}: unknown coupon target"
          pure [BCost.call fn.entry 0 (d.generic == "coupon_refund")]
        | g =>
          match c.libfuncs.lookup lf with
          | some (g', bs) =>
            unless g' == g do throw s!"statement {i}: the cost table calls libfunc {lf} {g'}, the program {g}"
            if ["coupon_call", "dummy_function_call"].contains g && bs != [constCost 2 0 0 0] then
              throw s!"statement {i}: invalid call cost"
            pure (bs.map BCost.regular)
          | none => throw s!"statement {i}: libfunc {lf} ({g}) not in the cost table"
      unless costs.length == targets.length do
        throw s!"statement {i}: {targets.length} branches, {costs.length} branch costs"
      for t in targets do
        unless t < p.stmts.size do throw s!"statement {i}: branch target {t} out of range"
      out := out.push (some (targets.zip costs))
  unless nAlign == c.apChanges.length && nGas == c.usages.length do
    throw "OBL-META-SOLVE: unexpected alignment or token rows"
  pure out

/-- `reverse_topological_ordering` over the roots `0..n` (transcribed as written, including the
stale-stack behaviour of its iterative DFS). -/
def revTopo (n : Nat) (detect : Bool) (children : Nat → List Nat) : Except String (Array Nat) := do
  let mut ordering : Array Nat := #[]
  let mut status : Array Nat := Array.replicate n 0  -- 0 not started, 1 in progress, 2 done
  for root in [0:n] do
    let mut stack : Array Nat := #[root]
    while h : stack.size > 0 do
      let idx := stack[stack.size - 1]
      stack := stack.pop
      match status[idx]! with
      | 0 =>
        status := status.set! idx 1
        stack := stack.push idx
        for child in children idx do
          match status[child]! with
          | 1 => if detect then throw s!"unexpected cycle at statement {child}"
          | 0 => stack := stack.push child
          | _ => pure ()
      | 1 =>
        status := status.set! idx 2
        ordering := ordering.push idx
      | _ => pure ()
  pure ordering

/-- `get_branch_requirements_dependencies`. -/
def walletDeps (s : GStmt) : List Nat :=
  match s with
  | none => []
  | some bs => bs.foldl (fun acc (t, c) =>
      let acc := match c with
        | .call e _ _ => if acc.contains e then acc else acc ++ [e]
        | _ => acc
      match c with
      | .withdraw true _ => acc
      | _ => if acc.contains t then acc else acc ++ [t]) []

/-- One pass of `prepare_wallet`: the wallet of every statement, in `order`. `targets` is empty
in the first pass. -/
def prepareWallet (stmts : Array GStmt) (order : Array Nat) (targets : Array Int)
    (fixed : Array (Option Int)) : Array Int := Id.run do
  let mut w : Array Int := Array.replicate stmts.size 0
  for idx in order do
    let v : Int := match stmts[idx]! with
      | none => 0
      | some bs =>
        let reqs := bs.map fun b => max (branchReq (fun k => (fixed[k]!).getD w[k]!) b) 0
        let m := match reqs with
          | [] => 0
          | r :: rs => rs.foldl max r
        let alignOrRedeposit := bs.length > 1 || (match bs with | [(_, .redeposit _)] => true | _ => false)
        match targets[idx]? with
        | some t => if alignOrRedeposit then max m t else m
        | none => m
    w := w.set! idx v
  pure w

/-- `compute_target_values`: wallet plus the excess pushed to each statement. -/
def targetValues (stmts : Array GStmt) (w : Array Int) (fixed : Array (Option Int)) :
    Except String (Array Int) := do
  let atStmt := fun k : Nat => (fixed[k]!).getD w[k]!
  let n := stmts.size
  let order ← revTopo n false fun i => match stmts[i]! with
    | none => []
    | some bs => bs.map (·.1)
  let mut excess : Array (Option Int) := Array.replicate n none
  let mut fin : Array Bool := Array.replicate n false
  for idx in order.reverse do
    let wallet := w[idx]!
    -- Enforced costs are visible to callers even in the first pass.
    -- Inside the function the excess starts at its budget minus its raw need.
    if let some budget := fixed[idx]! then
      excess := excess.set! idx (some (max (budget - wallet) 0))
    fin := fin.set! idx true
    let cur := (excess[idx]!).getD 0
    match stmts[idx]! with
    | none => pure ()
    | some bs =>
      -- upstream returns from the whole statement at the first branch whose target is final
      let mut stop := false
      for b in bs do
        unless stop do
          let (t, c) := b
          if fin[t]! then
            stop := true
          else
            let future := atStmt t
            let req := branchReq atStmt b
            let actual : Int :=
              if bs.length > 1 then
                match c with
                | .withdraw true wc => max (cur - (future + wc - wallet)) 0
                | _ => cur + max (wallet - req) 0
              else match c with
                | .redeposit _ => 0
                | .call _ _ true => cur + max (wallet - req) 0
                | _ => cur
            excess := excess.set! t (some (match excess[t]! with
              | some v => min v actual
              | none => actual))
  pure ((List.range n).toArray.map fun i => w[i]! + (excess[i]!).getD 0)

/-- `analyze_gas_statements`: the variable values (`Const` token) by statement. -/
def variables (stmts : Array GStmt) (w : Array Int) : Except String (Std.HashMap Nat Int) := do
  let mut vars : Std.HashMap Nat Int := {}
  let ins := fun (vars : Std.HashMap Nat Int) (k : Nat) (v : Int) =>
    if vars.contains k then throw s!"statement {k} gets two gas variable values"
    else pure (vars.insert k v)
  for idx in [0:stmts.size] do
    match stmts[idx]! with
    | none => pure ()
    | some bs =>
      let wallet := w[idx]!
      for b in bs do
        let (t, c) := b
        let req := branchReq (fun k => w[k]!) b
        match c with
        | .withdraw true wc =>
          let amount := w[t]! + wc - wallet
          vars ← ins vars idx (max amount 0)
          vars ← ins vars t (max (-amount) 0)
        | .redeposit _ => vars ← ins vars idx (wallet - req)
        | .unspent _ => vars ← ins vars idx wallet
        | .call _ _ true => vars ← ins vars idx (wallet - req)
        | _ => if bs.length > 1 then vars ← ins vars t (wallet - req)
  pure vars

/-- The solver's result. -/
structure Solution where
  /-- The wallet at every statement. -/
  wallet : Array Int
  /-- The `Const` variable value of every gas statement that has one. -/
  vars : Std.HashMap Nat Int

/-- Solve with the verifier's fixed function budgets. Admission requires
    both exact equality at each entry and branch coverage by the raw solution. -/
private def construct (stmts : Array GStmt) (entries : List (Nat × Nat)) : Except String Solution := do
  let mut fixed : Array (Option Int) := Array.replicate stmts.size none
  for (i, amount) in entries do
    unless i < stmts.size do throw "OBL-ENTRY: invalid function entry"
    fixed := fixed.set! i (some (Int.ofNat amount))
  let order ← revTopo stmts.size true fun i => walletDeps stmts[i]!
  let w0 := prepareWallet stmts order #[] fixed
  let targets ← targetValues stmts w0 fixed
  let w := prepareWallet stmts order targets fixed
  for (i, amount) in entries do
    unless w[i]? == some (Int.ofNat amount) do
      throw s!"OBL-ENTRY: could not enforce budget at statement {i}"
  unless walletCovers stmts (fun k => w[k]!) do
    throw "the solved wallet does not cover every branch (WalletCovers)"
  pure { wallet := w, vars := ← variables stmts w }

/-- Total wallet lookup. The verified graph bounds every traversed position. -/
def Solution.reserve (s : Solution) (i : Nat) : Int := s.wallet[i]?.getD 0

/-- Read the same variables later used by solveMeta. -/
def Solution.amount (s : Solution) (i : Nat) : Int := s.vars.getD i 0

/-- Check the actual solution after deriving the gas variables. -/
def solve (stmts : Array GStmt) (entries : List (Nat × Nat)) : Except String Solution :=
  match construct stmts entries with
  | .error reason => .error reason
  | .ok s =>
    if funded stmts s.reserve s.amount then .ok s
    else .error "OBL-META-PATH: insufficient reserve or incorrect gas transfer"

/-- Every accepted Const solution covers each finite execution prefix. -/
theorem solve_funded {g : Array GStmt} {entries : List (Nat × Nat)} {s : Solution}
    (h : solve g entries = .ok s) : funded g s.reserve s.amount = true := by
  unfold solve at h
  split at h
  · cases h
  · split at h
    · cases h; assumption
    · cases h

theorem solve_path {g : Array GStmt} {entries : List (Nat × Nat)} {s : Solution}
    (h : solve g entries = .ok s) {i t : Nat} {es : List Edge} (trace : Path g i es t) :
    (es.map (net s.reserve s.amount)).sum + s.reserve t ≤ s.reserve i ∧ 0 ≤ s.reserve t :=
  funded.path (solve_funded h) trace

/-- Enumerate exactly the gas-sensitive actions from Sierra. The verifier chooses
the schedule independently of the program and certificate. -/
def amountRows (p : Sierra) (amount : Nat → Except String Nat) :
    Except String (List (Nat × Nat)) := do
  let mut rows := []
  for h : i in [0:p.stmts.size] do
    if let .invoke lf _ _ := p.stmts[i] then
      match (p.libfuncs.lookup lf).map (·.generic) with
      | some "withdraw_gas" | some "withdraw_gas_all"
      | some "redeposit_gas" | some "get_unspent_gas" =>
        rows := (i, ← amount i) :: rows
      | _ => pure ()
  return rows.reverse

/-- Retain the graph and solution used for the emitted rows. A local
gas proof needs the actual edge and funded wallet at its statement. -/
structure Settlement (p : Sierra) (c : Costs) where
  /-- Branch graph reconstructed from Sierra and this tariff. -/
  graph : Array GStmt
  /-- Wallet and all transfer amounts on this graph. -/
  solution : Solution
  /-- Amounts in statement order. -/
  rows : List (Nat × Nat)
  /-- The exact graph accepted by the pricing solver. -/
  built : build p c = .ok graph
  /-- The amounts and wallet were independently checked for funding. -/
  solved : solve graph c.entries = .ok solution

private def keep {α : Type} (e : Except String α) : Except String {a // e = .ok a} :=
  match e with
  | .error reason => .error reason
  | .ok a => .ok ⟨a,rfl⟩

/-- Compute metered amounts once, retaining the solution that generated them. -/
def settle (p : Sierra) (c : Costs) (sierraDigest : String) :
    Except String (Settlement p c) := do
  unless c.sierraSha256 == sierraDigest do
    throw s!"OBL-META-SOLVE: the gas cost table is for the Sierra file with SHA-256 {c.sierraSha256}, \
      the program under check has {sierraDigest}"
  let ⟨stmts,built⟩ ← keep (build p c)
  for (i, _) in c.entries do
    unless p.funcs.any (·.entry == i) do throw s!"OBL-ENTRY: no function starts at {i}"
  let ⟨sol,solved⟩ ← keep (solve stmts c.entries)
  let rows ← amountRows p fun i => do
    let v := sol.amount i
    if v < 0 then throw s!"OBL-META-SOLVE: statement {i} solves to a negative amount {v}"
    pure v.toNat
  return ⟨stmts,sol,rows,built,solved⟩

/-- A solved table names the digest it was checked against. -/
theorem settle_digest {p : Sierra} {c : Costs} {digest : String} {s : Settlement p c}
    (h : settle p c digest = .ok s) : c.sierraSha256 = digest := by
  unfold settle at h
  by_cases same : c.sierraSha256 = digest
  · exact same
  · simp [same, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- Compute the metadata from verifier-supplied local costs, in statement order. -/
def solveMeta (p : Sierra) (c : Costs) (sierraDigest : String) :
    Except String (List (Nat × Nat)) :=
  (settle p c sierraDigest).map (·.rows)

/-- **OBL-META-SOLVE.** Require the supplied gas rows to match the solution exactly. -/
def checkAmounts (expected md : List (Nat × Nat)) : Except String Nat := do
  unless expected == md do
    let diff := expected.filter fun e => !(md.contains e)
    throw s!"OBL-META-SOLVE: the gas metadata differs from the checked solver's amounts \
      (solver, first differences: {diff.take 4}; metadata rows {md.length}, solver rows {expected.length})"
  pure expected.length

/-- Check a table of precomputed amounts against the derived solution. -/
def checkMeta (p : Sierra) (c : Costs) (sierraDigest : String) (md : List (Nat × Nat)) :
    Except String Nat := do
  checkAmounts (← solveMeta p c sierraDigest) md

end HairyCairoChecker.Gas
