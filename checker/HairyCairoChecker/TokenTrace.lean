import HairyCairoSpec.Host.Footprint
import Lean.Data.Json

namespace HairyCairoChecker.TokenTrace

open HairyCairoSpec.Host.Token HairyCairoSpec.Host.Token.Cells
open HairyCairoSpec.Host.Token.ERC20

/-- Resolved storage keys and event identifiers. -/
structure Keys where
  /-- Owner slot. -/
  owner : Nat
  /-- Pending owner slot. -/
  pending : Nat
  /-- Ownership transfer event selector. -/
  ownerEvent : Nat
  /-- Transfer selector. -/
  transfer : Nat
  /-- Approval selector. -/
  approval : Nat
  /-- Supply slot. -/
  supply : Nat
  /-- Name. -/
  name : Nat
  /-- Name data slot. -/
  nameData : Nat
  /-- Symbol slot. -/
  symbol : Nat
  /-- Symbol data slot. -/
  symbolData : Nat
  deriving Lean.FromJson

/-- One specified call, including ordered effects and output cells. -/
structure Call where
  /-- Name. -/
  name : String
  /-- Raw calldata. -/
  args : List Nat
  /-- Token address. -/
  t : Nat
  /-- Caller address. -/
  caller : Nat
  /-- True on success. -/
  ok : Bool
  /-- Return or panic data. -/
  output : List Nat
  /-- Ordered host observations. -/
  effects : List (List Nat)
  deriving Lean.FromJson

private abbrev Trace := List (List Nat)

private def pair (op p n : Nat) : Trace :=
  [[op,p,n % 2^128],[op,p+1,n / 2^128]]

/-- Encode short Starknet identifiers in big-endian order. -/
def short (s : String) : Nat :=
  s.toUTF8.data.foldl (fun x b => 256*x+b.toNat) 0

private def check (ok : Bool) (reason : String) : Except String Unit :=
  unless ok do throw reason

private def expected (c : Call) (ok : Bool) (ret : List Nat) (trace : Trace) : Except String Unit := do
  check (ok == c.ok && ret == c.output) s!"{c.name} return"
  check (trace == c.effects) s!"{c.name} effects"

private def ownership (k : Keys) (a b : Nat) : Trace :=
  [[1,k.pending,0],[0,k.owner,a],[1,k.owner,b],[2,k.ownerEvent,a,b]]

private def issuedTrace (k : Keys) (t n : Nat) : Trace :=
  let base := layout.base t (.balance 11)
  ownership k 0 11 ++
    [[1,k.name,5],[1,k.nameData,short "Token"],[1,k.symbol,3],[1,k.symbolData,short "TKN"]] ++
    pair 0 k.supply 0 ++ pair 1 k.supply n ++
    pair 0 base 0 ++ pair 1 base n ++ [[2,k.transfer,0,11] ++ limbs n]

private def grantTrace (k : Keys) (t n : Nat) : Trace :=
  pair 1 (layout.base t (.allowance 11 33)) n ++ [[2,k.approval,11,33] ++ limbs n]

-- The exact read after the debit matters when both addresses are the same.
private def moveTrace (k : Keys) (s : State) (t a b n : Nat) : Trace :=
  let x := layout.base t (.balance a)
  let y := layout.base t (.balance b)
  let debit := Cells.read layout s t (.balance a)
  let credit := if a == b then debit - n else Cells.read layout s t (.balance b)
  let reads := pair 0 x debit
  if b == 0 then [] else if debit < n then reads else
  reads ++ pair 1 x (debit - n) ++ pair 0 y credit ++ pair 1 y (credit + n) ++
    [[2,k.transfer,a,b] ++ limbs n]

private def panicWord (a : Action) : Fault → String
  | .denied => "ERC20: insufficient allowance"
  | .funds => "ERC20: insufficient balance"
  | .zero => match a with
    | .approve .. => "ERC20: approve to 0"
    | _ => "ERC20: transfer to 0"
  | _ => ""

private def applyCall (c : Call) (s : State) (a : Action) (trace : Trace) :
    Except String State := do
  let log := [[3]] ++ trace
  -- A zero destination fails at the first check, before resolving any cells.
  -- Every other action must bind all its paths to the independently derived keys.
  let plan := [(0, a)]
  let touched := Footprint.paths plan
  let resolved := touched.all fun k => layout.listed k.1 k.2
  let result ← if resolved then do
      let some r := Footprint.checked (2^251) layout.base s plan 0
        | throw "invalid storage footprint"
      pure (match r.failure with | none => Except.ok r.world | some e => Except.error e)
    else do
      match a with
      | .transfer _ _ 0 _ | .approve _ _ 0 _ =>
        let .error .zero := run layout s (lower a) | throw "expected immediate zero rejection"
        pure (.error .zero)
      | _ => throw "unresolved storage path"
  match result, step (view layout s) a with
  | .error f, .error g =>
    let msg := panicWord a f
    check (f == g && !msg.isEmpty) "unmodelled panic"
    expected c false [short msg] log
    return s
  | .ok r, .ok model =>
    expected c true [1] log
    let p := view layout r
    check (p.events == model.events && p.balance c.t 11 == model.balance c.t 11 &&
      p.balance c.t 22 == model.balance c.t 22 &&
      p.allowance c.t 11 33 == model.allowance c.t 11 33) "projection"
    return r
  | _, _ => throw "cell execution disagrees with action"

/-- The preset model on the registered storage footprint. Reject unsupported inputs. -/
def call (k : Keys) (s : State) (c : Call) : Except String State := do
  let t := c.t
  let a := c.caller
  let old := s.mem t k.owner
  let bal := fun x => Cells.read layout s t (.balance x)
  let grant := Cells.read layout s t (.allowance 11 33)
  let approval := layout.base t (.allowance 11 33)
  let who := [[0,k.owner,old],[3]]
  match c.name, c.args with
  | "constructor", [0,name,5,0,symbol,3,lo,hi,11,11] =>
    check (name == short "Token" && symbol == short "TKN" && old == 0) "constructor inputs"
    let n ← fromLimbs lo hi
    expected c true [] (issuedTrace k t n.val)
    let r := put (put (put s t k.owner 11) t k.supply lo) t (k.supply+1) hi
    return write layout r t (.balance 11) n.val
  | "transfer", [b,lo,hi] =>
    let n ← fromLimbs lo hi
    return ← applyCall c s (.transfer t a b n) (moveTrace k s t a b n.val)
  | "approve", [b,lo,hi] =>
    let n ← fromLimbs lo hi
    check (a == 11 && (b == 0 || b == 33)) "approval footprint"
    return ← applyCall c s (.approve t a b n) (if b == 0 then [] else grantTrace k t n.val)
  | "transfer_from", [11,b,lo,hi] | "transferFrom", [11,b,lo,hi] =>
    check (a == 33) "delegated identity"
    let n ← fromLimbs lo hi
    let logs := if grant == unlimited then [] else grantTrace k t (grant - n.val)
    let tail := if grant < n.val then [] else logs ++ moveTrace k s t 11 b n.val
    return ← applyCall c s (.delegated t a 11 b n) (pair 0 approval grant ++ tail)
  | "total_supply", [] | "totalSupply", [] =>
    let n := s.mem t k.supply + s.mem t (k.supply+1)*2^128
    expected c true (limbs n) (pair 0 k.supply n)
  | "balance_of", [x] | "balanceOf", [x] =>
    expected c true (limbs (bal x)) (pair 0 (layout.base t (.balance x)) (bal x))
  | "allowance", [11,33] => expected c true (limbs grant) (pair 0 approval grant)
  | "owner", [] => expected c true [old] [[0,k.owner,old]]
  | "decimals", [] => expected c true [18] []
  | "name", [] => expected c true [0,short "Token",5] [[0,k.name,5],[0,k.nameData,short "Token"]]
  | "symbol", [] => expected c true [0,short "TKN",3] [[0,k.symbol,3],[0,k.symbolData,short "TKN"]]
  | "upgrade", [_] | "transferOwnership", [_] | "transfer_ownership", [_]
  | "renounceOwnership", [] | "renounce_ownership", [] =>
    if old != a then expected c false [short "Caller is not the owner"] who
    else
      check (c.name != "upgrade") "replacement outside scope"
      let next := c.args.headD 0
      expected c true [] (who ++ ownership k old next)
      return put s t k.owner next
  | _, _ => throw s!"unsupported entry {c.name}"
  return s

end HairyCairoChecker.TokenTrace
