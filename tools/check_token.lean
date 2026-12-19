import HairyCairoSpec.Host.Settlement
import Lean.Data.Json

open HairyCairoSpec.Host.Token

private def initial : Ledger :=
  ⟨fun t x => if t = 12345 ∧ x = 11 then 1000 else 0, fun _ _ _ => 0, []⟩

private def check (b : Bool) (msg : String) : Except String Unit :=
  unless b do throw msg

private def word (lo hi : Nat) : Except String Amount := do
  unless lo < 2^128 && hi < 2^128 do throw "noncanonical u256"
  let n := lo + hi * 2^128
  if h : n < 2^256 then return ⟨n,h⟩ else throw "oversized amount"

private def limbs (n : Nat) := [n % 2^128, n / 2^128]

private structure Call where
  name : String
  caller : Nat
  address : Nat
  args : List Nat
  values : List Nat
  emissions : Nat
  deriving Lean.FromJson

-- Replay the constructor-funded preset scenario. Inputs and output observations
-- come from distinct files. The grant/move answers come from the trusted model.
private def replayOZ (calls : List Call) : Except String Unit := do
  check (calls.length == 11) "ERC20 workload size"
  let mut s := initial
  for c in calls do
    let t := c.address
    let a := c.caller
    check (t == 12345) "asset"
    let mut count := 0
    let mut out := []
    match c.name, c.args with
    | "constructor", args =>
      check (args.reverse.take 4 == [11,11,0,1000]) "constructor"
      count := 2
    | "total_supply", [] => out := limbs (s.balance t 11 + s.balance t 22)
    | "owner", [] => out := [11]
    | "balance_of", [b] => out := limbs (s.balance t b)
    | "allowance", [b,d] => out := limbs (s.allowance t b d)
    | name, args =>
      let call ← match name, args with
        | "transfer", [b,l,h] => do pure (Request.send t b (← word l h))
        | "approve", [b,l,h] => do pure (Request.approve t b (← word l h))
        | "transfer_from", [b,d,l,h] => do pure (Request.collect t b d (← word l h))
        | _, _ => throw "unexpected entry or ABI"
      let r := batch exec s (compile (account a [(1,call)])) s 1
      check (r.failure.isNone && r.gas == 0) "ERC20 failure"
      count := r.world.events.length - s.events.length
      s := r.world
      out := [1]
    check (out == c.values && count == c.emissions) s!"ERC20 observation {c.name}"
  check (s.events == [.transfer 12345 11 22 125, .approval 12345 11 33 90,
    .approval 12345 11 33 50, .transfer 12345 11 22 40]) "ERC20 model event order"

-- Quint supplies the complete post-state after each new transaction.
private def replay (rows : List (List Nat)) : Except String Unit := do
  let mut s := initial
  for row in rows do
    let [m,n,g,budgetLeft,code,a,b,allowed,logs] := row | throw "trace shape"
    let x ← word n 0
    let y ← word (n+1) 0
    let actions ← match m with
      | 0 => pure [(2, Action.transfer 12345 11 22 x)]
      | 1 => pure [(2, .approve 12345 11 33 x)]
      | 2 => pure [(2, .delegated 12345 33 11 22 x)]
      | 3 => pure [(2, .transfer 12345 11 11 x)]
      | 4 => pure [(2, .transfer 12345 11 22 x), (3, .transfer 12345 22 11 y)]
      | _ => throw "mode"
    let r := batch exec s (compile actions) s g
    let status := match r.failure with
      | none => 0 | some .exhausted => 1 | some .denied => 2 | some .funds => 3 | _ => 4
    s := r.world
    check (code == status && budgetLeft == r.gas && a == s.balance 12345 11 &&
      b == s.balance 12345 22 && allowed == s.allowance 12345 11 33 && logs == s.events.length)
      "Quint transition mismatch"

private def boundary : Except String Unit := do
  let max ← word (2^128-1) (2^128-1)
  check (max.val == unlimited && (word 0 (2^128)).toOption.isNone &&
    (word (2^128) 0).toOption.isNone) "limb boundaries"
  let s : Ledger := ⟨fun _ _ => max.val, fun _ _ _ => max.val, []⟩
  let ok := batch exec s (compile [(1,.delegated 1 3 2 2 max)]) s 1
  check (ok.failure.isNone && ok.world.balance 1 2 == unlimited &&
    ok.world.allowance 1 2 3 == unlimited && ok.world.events == [.transfer 1 2 2 unlimited])
    "self-transfer with infinite approval"
  let bad := batch exec s (compile [(2,.approve 1 2 3 8),(3,.delegated 1 3 2 4 7)]) s 5
  check (bad.failure == some .overflow && bad.world.events.isEmpty &&
    bad.world.allowance 1 2 3 == unlimited && bad.gas == 0) "rollback after credit overflow"
  let zero := batch exec s (compile [(2,.transfer 1 2 0 0)]) s 2
  check (zero.failure == some .zero) "zero address"
  for (dst, amount) in [(11,41),(22,40),(22,42)] do
    let (r,p) := settle initial {saved := 0, debt := 41} 12345 11 dst amount 3 4
    check (r.failure == some .denied && p.debt == 41 && r.world.events.isEmpty &&
      r.gas == 4) "aliased or wrong payment"
  for g in [0,1,2,3,4] do
    let (r,p) := settle initial {saved := 0, debt := 41} 12345 11 22 41 3 g
    check (if g < 3 then r.failure == some .exhausted && p.debt == 41 && r.world.events.isEmpty
      else p.debt == 0 && r.world.balance 12345 22 == 41 && r.gas == g-3) "pool payment"

private def walletTrace (calls : List Call) : Except String Unit := do
  let c :: rest := calls | throw "empty multisig history"
  let q :: size :: keys := c.args | throw "signers"
  let mut w : Wallet := ⟨c.address,keys,q⟩
  check (calls.length == 14 && c.name == "constructor" && c.values == [] &&
    size == keys.length && c.emissions == size + 1 && w.valid) "multisig constructor"
  for call in rest do
    check (call.address == w.address) "switched wallet"
    let mut value := []
    let mut count := 0
    match call.name, call.args with
    | "get_quorum", [] => value := [w.quorum]
    | "is_signer", [k] => value := [if w.signers.contains k then 1 else 0]
    | "replace_signer", [a,b] =>
      check (w.signers.contains a && !w.signers.contains b) "invalid replacement"
      let some r := w.replace call.caller (w.signers.replace a b) w.quorum | throw "privilege"
      w := r
      count := 2
    | name, q' :: n :: edited =>
      check (n == edited.length && decide edited.Nodup) "signer list"
      let keys' ← match name with
        | "add_signers" => pure (w.signers ++ edited)
        | "remove_signers" => do
          check (edited.all w.signers.contains) "missing signer"
          pure (w.signers.filter fun k => !edited.contains k)
        | _ => throw "unexpected operation"
      let some r := w.replace call.caller keys' q' | throw "privilege"
      count := n + (if q' == w.quorum then 0 else 1)
      w := r
    | _, _ => throw "multisig ABI"
    check (call.values == value && call.emissions == count) "multisig observation"
  check (w.allows [55,66] && !w.allows [55,55] && !w.allows [55,22] &&
    !w.allows [55] && (w.replace 11 [1] 1).isNone) "quorum"
  let calls := [(1,Request.send 12345 11 7)]
  let s : Ledger := ⟨fun _ x => if x == w.address then 10 else 0, fun _ _ _ => 0, []⟩
  let approved := invoke w [55,66] calls s 1
  let denied := invoke w [55,55] calls s 1
  check (approved.world.balance 12345 11 == 7 && approved.world.balance 12345 w.address == 3 &&
    denied.failure == some .denied && denied.gas == 1 && denied.world.events.isEmpty) "wallet batch"

-- The signature primitive is outside the model. Use the independently supplied
-- public fixture verdicts as inputs to the SRC6 return-value convention.
private def accountTrace (calls : List Call) : Except String Unit := do
  let [init,get,a,b,c] := calls | throw "account history"
  let [key] := init.args | throw "account key"
  let w : Wallet := ⟨init.address,[key],1⟩
  check (init.name == "constructor" && init.values == [] && init.emissions == 1 &&
    get.name == "get_public_key" && get.values == [key] && get.emissions == 0 &&
    get.address == w.address && w.valid) "SRC6 constructor"
  for (call, authenticated) in [(a,true),(b,false),(c,false)] do
    let allowed := w.allows (if authenticated then [key] else [])
    check (call.address == w.address && call.name == "is_valid_signature" &&
      call.values == [if allowed then 0x56414c4944 else 0] && call.emissions == 0) "SRC6 return"

private def poolTrace (row : Call) : Except String Unit := do
  let [a,b,rate,_,_,n,sign,up,limit,_,_] := row.args | throw "swap input"
  check (a == 1 && b == 2 && sign == 0 && up == 0 && row.name == "swap") "swap ABI"
  let some (quote,calls) := exchange
    ⟨false,false,rate,2^128,limit,n⟩ [⟨338593667113655301727428434399998770004,1000000000⟩]
    a b row.address row.caller 2 3 | throw "missing fill"
  check (row.values == [quote.paid,0,quote.received,1] && quote.paid == 1000 &&
    quote.received == 989) "quote disagreement"
  let funded := fun (k : Nat) => (⟨fun t x =>
      if t == a && x == row.caller then n else if t == b && x == row.address then k else 0,
    fun _ _ _ => 0, []⟩ : Ledger)
  for k in [988,989] do
    for g in [1,2,4,5,6] do
      let s := funded k
      let r := batch exec s (compile calls) s g
      if k == 989 && g >= 5 then
        check (r.failure.isNone && r.world.balance a row.address == 1000 &&
          r.world.balance b row.caller == 989 && r.gas == g-5 &&
          r.world.events == [.transfer a row.caller row.address 1000,
            .transfer b row.address row.caller 989]) "swap settlement"
      else
        check (r.world.balance a row.caller == n && r.world.balance b row.address == k &&
          r.world.events.isEmpty && r.failure == some (if g < 5 then .exhausted else .funds))
          "unpaid exchange committed"

private def rejected (r : Except String Unit) (reason : String) : Bool :=
  match r with | .error e => e == reason | .ok _ => false

private def verify (j : Lean.Json) : Except String Unit := do
  let calls ← j.getObjValAs? (List Call) "calls"
  let traces ← j.getObjValAs? (List (List (List Nat))) "traces"
  check (traces.length == 16) "trace count"
  boundary
  let wallets ← j.getObjValAs? (List Call) "multisig"
  walletTrace wallets
  accountTrace (← j.getObjValAs? (List Call) "account")
  poolTrace (← j.getObjValAs? Call "swap")
  for i in [0:wallets.length] do
    let bad := wallets.modify i fun c => {c with values := c.values ++ [0]}
    check (rejected (walletTrace bad) (if i == 0 then "multisig constructor" else "multisig observation"))
      "mutated quorum trace accepted"
  replayOZ calls
  for trace in traces do
    check (trace.length == 12) "trace length"
    replay trace
    for i in [3:9] do
      let bad := trace.modify 0 fun r => r.modify i (· + 1)
      check (rejected (replay bad) "Quint transition mismatch") "altered state accepted"
  for i in [0:calls.length] do
    let bad := calls.modify i fun c => {c with values := c.values ++ [0]}
    check (rejected (replayOZ bad) s!"ERC20 observation {((calls[i]?).map Call.name).getD ""}")
      "altered return accepted"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected observations")
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  IO.ofExcept (verify j)
  IO.println "Checked 30 OZ calls, one Ekubo quote, 192 Quint actions, 121 observation mutations and boundary cases"
