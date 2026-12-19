import HairyCairoSpec.Host.Pool
import Lean.Data.Json

/-! Thin trace adapter outside the trusted specification. A failed comparison
rejects the entire corpus. There is no certificate issuance in this program. -/

open Lean (FromJson)
open HairyCairoSpec HairyCairoSpec.Host.V1

private abbrev Check := Except String

private def ensure (ok : Bool) (reason : String) : Check Unit :=
  if ok then pure () else throw reason

private def felt (n : Nat) : Check Felt :=
  if h : n < PRIME then pure ⟨n, h⟩ else throw "noncanonical felt"

private def felts (ns : List Nat) : Check (List Felt) := ns.mapM felt

/- Quint nested call traces have one transaction per step. Each integer record
is a complete observation for this finite alphabet, including frame identities. -/

private structure Tx where
  mode : Nat
  amount : Nat
  a : Nat
  b : Nat
  budget : Nat
  spent : Nat
  held : Nat
  trace : List (List Nat)
  published : List (List Nat)
  deriving FromJson

private def observation (address : Felt) (op : Request) (data : List Felt) : List Nat :=
  match op with
  | .read k => [1, address.val, k.val] ++ data.map Fin.val
  | .write k v => [2, address.val, k.val, v.val]
  | .emit keys payload => [3, address.val] ++ keys.map Fin.val ++ payload.map Fin.val
  | .message dest payload => [4, address.val, dest.val] ++ payload.map Fin.val
  | .info => 5 :: data.map Fin.val

private def record : Record → List Nat
  | .enter f => [0, f.caller.val, f.target.address.val, f.target.classTag, f.target.entry] ++
      f.target.args.map Fin.val
  | .effect f op data _ _ => observation f.target.address op data
  | .leave f result => [6, f.target.address.val] ++ match result with
    | .returned vs => 1 :: vs.map Fin.val
    | .panic vs => 2 :: vs.map Fin.val
    | .exhausted => [3]
    | .invalid => [4]

private def nested (w : World) (t : Tx) : Check World := do
  ensure (t.mode ≤ 6 && 0 < t.amount && t.amount ≤ 5) "invalid host input"
  let mode ← felt t.mode
  let step ← felt t.amount
  let x := w.read 11 0 + step
  let y := w.read 22 0 + 1
  let callback := Code.perform (.read 0) <| .perform (.write 0 (x+2)) <|
    .perform (.emit [2] [x+2]) <| .ret [x+2]
  let failed := t.mode == 1 || t.mode == 2
  let child := Code.perform .info <| .perform (.read 0) <| .perform (.write 0 y) <|
    .perform (.message 99 [y]) <| .call ⟨11, 101, 3, [x]⟩ false callback <|
      if failed then .revert [70,step] else .ret [y]
  let last := if failed then x else x+2
  let target : Target := ⟨22, if t.mode == 5 then 999 else 102, 2, [step]⟩
  let script := Code.perform (.read 0) <| .perform (.write 0 x) <|
    .perform (.emit [1] [x]) <| .meter (.reserve 37) <|
    .call target (t.mode != 2) child <| .meter (.release (if t.mode == 6 then 38 else 37)) <|
    .perform (.read 0) <| .perform (.message 99 [last]) <|
      if t.mode == 3 then .revert [71] else .ret [last]
  let d : Registry := fun addr => if addr == 11 then some 101 else if addr == 22 then some 102 else none
  let root : Frame := ⟨9, 11, 101, 1, [mode,step]⟩
  let r := run d script root w t.budget
  let after := r.state.world
  let gas := r.state.gas
  ensure (r.state.trace.map record == t.trace) "ordered frame or effect mismatch"
  ensure (gas.total == t.budget && gas.spent == t.spent && gas.held == t.held) "nested gas mismatch"
  ensure ((after.read 11 0).val == t.a && (after.read 22 0).val == t.b) "nested storage mismatch"
  let encode := fun (pair : Felt × Request) => observation pair.1 pair.2 []
  ensure (after.published.map encode == w.published.map encode ++ t.published) "publication mismatch"
  return after

private structure Book where
  price : Nat
  active : Nat
  growth : Nat
  fees : Nat
  x : Nat
  y : Nat
  debtX : Nat
  debtY : Nat
  savedX : Nat
  savedY : Nat
  deriving FromJson, DecidableEq

private structure Call where
  name : String
  address : Nat
  classTag : Nat
  entry : Nat
  caller : Nat
  data : List Nat
  seeded : Bool
  status : String
  values : List Nat
  budget : Nat
  gas : Nat
  effects : List (List Nat)
  events : List (List (List Nat))
  book : Book
  deriving FromJson

private structure Corpus where
  host : List (List Tx)
  calls : List Call
  deriving FromJson

/- Interpret a measured top-level Ekubo invocation. The VM supplies guest
charges, requests and the outcome. The host computes the reply, rollback,
publication and storage semantics. The pool model checks the token accounting. -/

private def tag : Nat := 0x4acb78565bea40aa5ddb76988330ac1e211081479ee651838cb9ee34d1a851e0
private def budget : Nat := 2 ^ 40

private def seed (w : World) (addr : Felt) : World :=
  let count := 377984135588928609411982273024014220837273424499845643132689057232583990983
  let tokenX := 2574646209910192291532682806466644035543529745380755564680672358847791947947
  let tokenY := 1333412108241503963044355876779644451395555612711230868618423013436728532009
  (((w.write addr count 1).write addr 0 11).write addr tokenX 10000000).write addr tokenY 10000000

private def parseOp (f : Frame) (op : List Nat) : Check (Request × List Felt) := do
  match op with
  | [0,k,v] => return (.read (← felt k), [← felt v])
  | [1,k,v] => return (.write (← felt k) (← felt v), [])
  | 2 :: count :: ns =>
    ensure (count ≤ ns.length) "missing event key"
    return (.emit (← felts (ns.take count)) (← felts (ns.drop count)), [])
  | [3] => return (.info, [f.caller, f.target.address])
  | _ => throw "unsupported host effect"

private def movement (a b : Nat) : Charge :=
  if a ≤ b then .release (b-a) else .reserve (a-b)

private def build (f : Frame) (initial endGas : Nat) (out : Code) (prev paid : Nat)
    (ops : List (List Nat)) : Check (Code × List Record) := do
  match ops with
  | [] =>
    let held := initial - endGas - paid
    let finish := Code.meter (.release held) <| .meter (.burn held) out
    return (.meter (movement prev endGas) finish, [])
  | (op :: before :: after :: data) :: rest =>
    let (request, response) ← parseOp f (op :: data)
    let (tail, trace) ← build f initial endGas out after (paid + request.price) rest
    let script := Code.meter (movement prev before) <| .perform request tail
    return (script, .effect f request response before after :: trace)
  | _ => throw "malformed gas record"

private def host (w : World) (c : Call) : Check World := do
  let addr ← felt c.address
  let f : Frame := ⟨← felt c.caller, addr, c.classTag, c.entry, ← felts c.data⟩
  let prior := if c.seeded then seed w addr else w
  let values ← felts c.values
  ensure (c.status == "success" || c.status == "panic") "bad exit tag"
  let ok := c.status == "success"
  let status := if ok then Exit.returned values else Exit.panic values
  let out := if ok then Code.ret values else Code.revert values
  let (script, trace) ← build f c.budget c.gas out c.budget 0 c.effects
  let registry : Registry := fun account => if account == addr then some tag else none
  let r := run registry script f prior c.budget
  ensure (r.status == status) "host execution rejected the frame"
  ensure (r.state.trace == [.enter f] ++ trace ++ [.leave f status]) "host reply or gas mismatch"
  ensure (r.state.gas == (⟨c.gas, 0, c.budget - c.gas⟩ : Meter)) "final gas mismatch"
  let events ← c.events.mapM fun e => do
    let [keys, payload] := e | throw "malformed event"
    return (addr, Request.emit (← felts keys) (← felts payload))
  ensure (r.state.world.published == prior.published ++ events) "committed event mismatch"
  ensure (ok || r.state.world == prior) "panic leaked state"
  return r.state.world


/- Reconstruct the active position set from calldata. Prices below are the four
boundary inputs shared with Quint and independently regenerated by host_ekubo. -/

private def lo2 := 336913347720158848945395098951172491857
private def lo := 338593667113655301727428434399998770004
private def hi := 341979488938428412554101695816734290317
private def hi2 := 343685075171000415393788887805167131661

private structure Wallet where
  x : Pool.Ledger := ⟨10000000,0,0,0⟩
  y : Pool.Ledger := ⟨10000000,0,0,0⟩
  price : Nat := 0
  left : Nat := 0
  center : Nat := 0
  right : Nat := 0
  up : Bool := false
  growth : Nat := 0

private def Wallet.active (w : Wallet) : Nat :=
  if w.price < lo2 || hi2 ≤ w.price then 0
  else if w.price < lo then w.left else if w.price < hi then w.center else w.right

private def Wallet.check (w : Wallet) (b : Book) : Check Unit := do
  ensure (w.x.total == 10000000 && w.y.total == 10000000) "conservation"
  ensure (w.price == b.price && w.active == b.active && w.growth == b.growth)
    "price, liquidity or growth"
  ensure (w.x.principal == b.x && w.y.principal == b.y && w.x.accrued + w.y.accrued == b.fees)
    "principal or fee mismatch"
  ensure (w.x.saved == b.savedX && w.y.saved == b.savedY && w.x.debt == b.debtX &&
          w.y.debt == b.debtY) "settlement mismatch"

private def Wallet.resize (w : Wallet) (c : Call) : Check Wallet := do
  let [_,_,_,_,_,0,a,sa,b,sb,n,sign] := c.data | throw "position calldata"
  let deposit := sign == 0
  let (low, high, old, side) ← match (a,sa,b,sb) with
    | (9950,1,9950,0) => pure (lo,hi,w.center,0)
    | (19900,1,9950,1) => pure (lo2,lo,w.left,1)
    | (9950,0,19900,0) => pure (hi,hi2,w.right,2)
    | _ => throw "unknown price range"
  let some (x,y) := Pool.position deposit n w.price low high | throw "invalid position"
  ensure (deposit || n ≤ old) "excessive withdrawal"
  ensure (c.values == [x,sign,y,sign]) "deposit or withdrawal rounding"
  let delta := fun amount : Nat => if deposit then (amount : Int) else -(amount : Int)
  let total := if deposit then old + n else old - n
  let w := {w with x := w.x.post (delta x) 0, y := w.y.post (delta y) 0}
  if side == 0 then return {w with center := total}
  if side == 1 then return {w with left := total}
  return {w with right := total}

private def Wallet.trade (w : Wallet) (c : Call) : Check Wallet := do
  let [_,_,rate,_,_,amount,sign,coin,low,high,0] := c.data | throw "swap calldata"
  let up := coin != sign
  let limit := low + high * Pool.unit
  let order : Pool.Order := ⟨up, sign == 1, rate, w.price, limit, amount⟩
  let bands : List Pool.Band :=
    if up then [⟨hi,w.center⟩, ⟨hi2,w.right⟩, ⟨limit,0⟩]
    else [⟨lo,w.center⟩, ⟨lo2,w.left⟩, ⟨limit,0⟩]
  let some q := order.quote bands | throw "invalid trade"
  let values := if up then [q.received,1,q.paid,0] else [q.paid,0,q.received,1]
  ensure (values == c.values) "swap quote"
  let input := (if up then w.y else w.x).post q.paid q.fees
  let output := (if up then w.x else w.y).post (-(q.received : Int)) 0
  return {w with price := q.price, up := up, growth := q.growth,
                  x := if up then output else input, y := if up then input else output}

private def Wallet.apply (w : Wallet) (c : Call) : Check Wallet := do
  if c.status == "panic" then return w
  match c.name with
  | "initialize_pool" => return {w with price := Pool.unit}
  | "update_position" => w.resize c
  | "swap" => w.trade c
  | "collect_fees" =>
    let rebate := w.growth * w.center / Pool.unit
    let values := if w.up then [0,1,rebate,1] else [rebate,1,0,1]
    ensure (values == c.values) "fee collection"
    let collect := fun a : Pool.Ledger => a.post (-(rebate : Int)) (-(rebate : Int))
    return if w.up then {w with y := collect w.y} else {w with x := collect w.x}
  | "load" =>
    let [token,0,n] := c.data | throw "payment calldata"
    let some paid := (if token == 1 then w.x else w.y).pay n | throw "unfunded payment"
    ensure (c.values == [paid.saved] && paid.debt == 0) "unsettled payment"
    return if token == 1 then {w with x := paid} else {w with y := paid}
  | "get_locker_state" =>
    let count := (if w.x.debt == 0 then 0 else 1) + (if w.y.debt == 0 then 0 else 1)
    ensure (c.values == [11,count]) "outstanding delta count"
    return w
  | "get_pool_liquidity" =>
    ensure (c.values == [w.active]) "position liquidity"
    return w
  | _ => return w

private def validate (corpus : Corpus) : Check Unit := do
  ensure (!corpus.host.isEmpty && !corpus.calls.isEmpty) "empty corpus"
  for trace in corpus.host do
    let mut world : World := {}
    for tx in trace do world ← nested world tx
  let mut world : World := {}
  let mut wallet : Wallet := {}
  for c in corpus.calls do
    if c.name == "constructor" then
      ensure (Pool.settled wallet.x wallet.y) "previous locker still owes funds"
      world := {}
      wallet := {}
    try
      world ← host world c
      wallet ← wallet.apply c
      wallet.check c.book
    catch reason =>
      throw s!"address {c.address} {c.name} failed {reason}"
  ensure (Pool.settled wallet.x wallet.y) "final locker still owes funds"

/- Run after a clean replay. Mutants must fail at the named semantic check.
No parse errors or unrelated replay failures count as a rejection. -/
private def rejects {α : Type} (reason : String) (trial : Check α) : Check Unit := do
  match trial with
  | .error e => ensure (e == reason) s!"control expected {reason}, got {e}"
  | .ok _ => throw s!"surviving mutation at {reason}"

private def controls (corpus : Corpus) : Check Nat := do
  let some c := corpus.calls.head? | throw "missing constructor control"
  let (0 :: g :: h :: k :: [v]) :: ops := c.effects | throw "missing initial read"
  rejects "host execution rejected the frame" (host {} {c with classTag := c.classTag+1})
  rejects "host reply or gas mismatch" (host {} {c with effects := [0,g,h,k,v+1] :: ops})
  rejects "host reply or gas mismatch" (host {} {c with effects := [0,g,h+1,k,v] :: ops})
  rejects "host execution rejected the frame" (host {} {c with gas := budget+1})
  rejects "committed event mismatch" (host {} {c with events := []})
  let mut count := 5
  for trace in corpus.host do
    let mut world : World := {}
    for t in trace do
      rejects "nested storage mismatch" (nested world {t with b := t.b+1})
      rejects "ordered frame or effect mismatch" (nested world {t with trace := t.trace.reverse})
      rejects "publication mismatch" (nested world {t with published := [4,22,99,t.b] :: t.published})
      rejects "nested gas mismatch" (nested world {t with spent := t.spent+1})
      world ← nested world t
      count := count + 4
  let mut wallet : Wallet := {}
  for call in corpus.calls do
    if call.name == "constructor" then wallet := {}
    let reason := match call.name with
      | "swap" => "swap quote"
      | "update_position" => "deposit or withdrawal rounding"
      | "collect_fees" => "fee collection"
      | "get_locker_state" => "outstanding delta count"
      | _ => ""
    if call.status == "success" && !reason.isEmpty then
      let x :: xs := call.values | throw "missing ABI value"
      let changed := if call.name == "get_locker_state" then [x,42] else (x+1) :: xs
      rejects reason (wallet.apply {call with values := changed})
      count := count + 1
    wallet ← wallet.apply call
  return count

private def accept {α : Type} (r : Check α) : IO α :=
  match r with | .ok a => pure a | .error e => throw (IO.userError e)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a normalized corpus path")
  let data ← accept (Lean.Json.parse (← IO.FS.readFile path))
  let corpus : Corpus ← accept (Lean.fromJson? data)
  accept (validate corpus)
  let rejected ← accept (controls corpus)
  IO.println s!"Lean replayed {corpus.host.flatten.length} nested transactions and {corpus.calls.length} Core calls. Rejected {rejected} mutations."
