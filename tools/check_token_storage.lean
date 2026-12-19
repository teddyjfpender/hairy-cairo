import HairyCairoSpec.Host.Footprint
import Lean.Data.Json

open HairyCairoSpec.Host.Token HairyCairoSpec.Host.Token.Cells
open HairyCairoSpec.Host.Token.ERC20

private structure Keys where
  owner : Nat
  pending : Nat
  ownerEvent : Nat
  transfer : Nat
  approval : Nat
  supply : Nat
  name : Nat
  nameData : Nat
  symbol : Nat
  symbolData : Nat
  deriving Lean.FromJson

private structure Call where
  name : String
  args : List Nat
  t : Nat
  caller : Nat
  ok : Bool
  output : List Nat
  effects : List (List Nat)
  deriving Lean.FromJson

private abbrev Trace := List (List Nat)

private def pair (op p n : Nat) : Trace :=
  [[op,p,n % 2^128],[op,p+1,n / 2^128]]

private def short (s : String) : Nat :=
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

private def call (k : Keys) (s : State) (c : Call) : Except String State := do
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

-- Three holders and a spender outside the fixture, including an aliased
-- self-transfer, a cross-contract transfer and a rollback after approval.
private def probes : Except String Unit := do
  let f : Footprint.Resolve := fun _ k => match k with
    | .balance a => 2*a
    | .allowance .. => 50
  let p : List (Nat × Action) :=
    [(2,.approve 1 1 4 7), (3,.delegated 1 4 1 2 7), (1,.transfer 1 2 2 6),
     (1,.transfer 1 2 3 5), (1,.transfer 2 1 3 1)]
  let ks := Footprint.paths p
  let l := Footprint.layout f ks
  let s := write l (write l (put ERC20.empty 1 99 41) 1 (.balance 1) 10) 2 (.balance 1) 8
  let some r := Footprint.checked 52 f s p 8 | throw "valid batch refused"
  let v := view l r.world
  check (r.failure.isNone && r.gas == 0 && v.balance 1 1 == 3 && v.balance 1 2 == 2 &&
    v.balance 1 3 == 5 && v.balance 2 1 == 7 && v.balance 2 3 == 1 && v.allowance 1 1 4 == 0 &&
    r.world.mem 1 99 == 41) "multi-contract projection"
  let some failed := Footprint.checked 52 f s p 7 | throw "exhausted batch refused"
  check (failed.failure == some .exhausted && failed.world.events == s.events &&
    (List.range 100).all fun i => [1,2].all fun t => failed.world.mem t i == s.mem t i) "rollback"
  let overlap : Footprint.Resolve := fun t k => if k = .balance 2 then 3 else f t k
  check ((Footprint.checked 52 overlap s p 8).isNone &&
    (Footprint.checked 52 (fun _ _ => 2) s p 8).isNone &&
    (Footprint.checked 51 f s p 8).isNone) "overlap or upper bound"
  for i in [2,3,50,51] do
    check ((Footprint.checked 52 f (put s 1 i (2^128)) p 8).isNone) "noncanonical limb"
  check ((Footprint.checked 52 f s [] 0).isSome) "empty batch"

private def verify (j : Lean.Json) : Except String Unit := do
  probes
  let k ← j.getObjValAs? Keys "keys"
  let rows ← j.getObjValAs? (List Call) "calls"
  let slots ← j.getObjValAs? (List Nat) "slots"
  check (slots == [layout.base 12345 (.balance 11),layout.base 12345 (.balance 22),
    layout.base 12345 (.allowance 11 33)]) "layout mismatch"
  let mut s := ERC20.empty
  for c in rows do
    let next ← call k s c
    for i in [0:c.effects.length] do
      let error := s!"{c.name} effects"
      let changed := c.effects.modify i fun e => e.reverse.modify 0 (·+1) |>.reverse
      for bad in [changed, c.effects.eraseIdx i] do
        let .error e := call k s {c with effects := bad} | throw "altered syscall accepted"
        check (e == error) "wrong syscall rejection"
    let .error e := call k s {c with output := c.output ++ [0]} | throw "altered ABI accepted"
    check (e == s!"{c.name} return") "wrong ABI rejection"
    s := next
  check (s.mem 12345 k.owner == 0 && s.mem 12346 k.owner == 11) "owner isolation"
  for t in [12345,12346] do
    let x := view layout s
    check (x.balance t 11 + x.balance t 22 == s.mem t k.supply + s.mem t (k.supply+1)*2^128)
      "fixed supply"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected trace")
  IO.ofExcept (verify (← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))))
