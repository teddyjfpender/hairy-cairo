/-! # Upstream's gas cost model (postcost, `CostTokenType::Const`)

The normative definitions the checked gas solver (`HairyCairoChecker/Gas/Solve.lean`) computes
with. They transcribe `cairo-lang-sierra-gas` 2.19.6 (`objects.rs`, `compute_costs.rs`,
`core_libfunc_cost_base.rs`) and `cairo-lang-sierra` 2.19.6
(`extensions/modules/gas.rs`, `BuiltinCostsType::cost_computation_steps`):

* a constant cost is `100 · steps + 10 · holes + 70 · range checks + 56 · 96-bit range checks`
  (`ConstCost::cost`);
* every branch of a statement has a `BranchCost` (`BCost` here): a constant, a function's cost
  plus a constant, a `branch_align` (alignment holes), a `withdraw_gas` branch, a
  `redeposit_gas` or a `get_unspent_gas`;
* the *wallet* at a statement is the least gas that lets every branch from it complete.

The solver's output is checked against `WalletCovers` (below): every statement's wallet covers
the requirement of each of its branches. That property is what makes the amounts sufficient; the
solver additionally reproduces upstream's exact amounts (equality with `hc-meta/gas/v1`), because
the amounts change what `withdraw_gas` and `redeposit_gas` mean (the Sierra semantics `meaning p
md`).
-/

namespace HairyCairoSpec.Gas

/-- `ConstCost::cost`: the `Const` token value of a constant cost. -/
def constCost (steps holes rc rc96 : Int) : Int := 100 * steps + 10 * holes + 70 * rc + 56 * rc96

/-- `BranchCost::BranchAlign` under the postcost context: one step and `ap` holes when the
alignment is nonzero, else nothing. -/
def alignCost (ap : Nat) : Int := if ap = 0 then 0 else constCost 1 ap 0 0

/-- `BuiltinCostsType::cost_computation_steps`: steps to compute the builtin part of a gas
withdrawal from the precost token usages (in `iter_precost` order). -/
def costComputationSteps (tableAvailable : Bool) (usages : List Nat) : Nat :=
  let s := (usages.map fun u => if u = 0 then 0 else if u = 1 then 2 else 3).foldl (· + ·) 0
  if s > 0 && !tableAvailable then s + 4 else s

/-- `WithdrawGasBranchInfo::const_cost`: the cost of a `withdraw_gas` (`withBuiltinCosts =
false`) or `withdraw_gas_all` (`true`) branch, excluding the withdrawn amount. -/
def withdrawCost (success withBuiltinCosts : Bool) (usages : List Nat) : Int :=
  let cc := costComputationSteps withBuiltinCosts usages
  let steps : Nat := 3 + cc + (if success then 0 else if withBuiltinCosts || cc > 0 then 2 else 1)
  constCost steps 0 1 0

/-- `redeposit_gas` and `get_unspent_gas`: the builtin cost computation only. -/
def redepositCost (usages : List Nat) : Int := constCost (costComputationSteps false usages) 0 0 0

/-- The cost of one branch of a statement (`BranchCost`, postcost). -/
inductive BCost where
  /-- A libfunc whose cost does not depend on other statements. -/
  | regular (c : Int)
  /-- `function_call` (`add = false`) or `coupon_refund` (`add = true`): the callee's wallet at
  its entry statement plus a constant, subtracted from (or added to) the wallet. -/
  | call (entry : Nat) (c : Int) (add : Bool)
  /-- `branch_align`, with its `alignCost`. -/
  | align (c : Int)
  /-- A `withdraw_gas` branch, with its `withdrawCost`. -/
  | withdraw (success : Bool) (c : Int)
  /-- `redeposit_gas`, with its `redepositCost`. -/
  | redeposit (c : Int)
  /-- `get_unspent_gas`. -/
  | unspent (c : Int)
  deriving DecidableEq, Repr, Inhabited

/-- A statement for the solver: `none` is a `return`; an invocation lists, per branch, the
target statement and the branch's cost. -/
abbrev GStmt := Option (List (Nat × BCost))

/-- `get_branch_requirement` (postcost): what the wallet must hold before the statement for one
branch, given the wallet `w` at every statement. A successful `withdraw_gas` needs only its own
cost: the withdrawal pays for what follows. -/
def branchReq (w : Nat → Int) : Nat × BCost → Int
  | (t, .regular c) => c + w t
  | (t, .align c) => c + w t
  | (t, .call e c add) => (if add then -(w e + c) else w e + c) + w t
  | (_, .withdraw true c) => c
  | (t, .withdraw false c) => c + w t
  | (t, .redeposit c) => c + w t
  | (t, .unspent c) => c + w t

/-- **The wallet covers every branch.** For every invocation statement, the wallet before it is
at least the (rectified) requirement of each branch. With the withdrawal amounts derived from it,
no path of the program runs the gas counter below zero between two withdrawals. -/
def WalletCovers (stmts : Array GStmt) (w : Nat → Int) : Prop :=
  ∀ i, i < stmts.size → ∀ bs, stmts[i]? = some (some bs) → ∀ b ∈ bs, max (branchReq w b) 0 ≤ w i

/-- The decidable check of `WalletCovers`. -/
def walletCovers (stmts : Array GStmt) (w : Nat → Int) : Bool :=
  (List.range stmts.size).all fun i =>
    match stmts[i]? with
    | some (some bs) => bs.all fun b => decide (max (branchReq w b) 0 ≤ w i)
    | _ => true

/-- The check is sound for the property. -/
theorem walletCovers_sound {stmts : Array GStmt} {w : Nat → Int} (h : walletCovers stmts w = true) :
    WalletCovers stmts w := by
  intro i hi bs hb b hmem
  unfold walletCovers at h
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [hb] at this
  simpa using List.all_eq_true.mp this b hmem

end HairyCairoSpec.Gas
