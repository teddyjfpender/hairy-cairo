import HairyCairoSpec.Starknet.Exec
import Lean.Data.Json

/-!
Replay recorded transactions on `HairyCairoSpec.Starknet.host`.

A frame is replayed as the list of its requests with the replies that the runner gave. When the
host answers differently, the replay gets stuck and `exec` has no result. The host decides which
frames start, with which class, caller, address, arguments and gas.
-/

open HairyCairoSpec HairyCairoSpec.EndToEnd HairyCairoSpec.Starknet

private abbrev limit : Nat := 65536

private def check (ok : Bool) (reason : String) : Except String Unit := do
  unless ok do throw reason

private def nat (j : Lean.Json) : Except String Nat := do
  let some n := (← j.getStr?).toNat? | throw "expected a decimal string"
  pure n

private def felt (j : Lean.Json) : Except String Felt := do
  let n ← nat j
  check (n < PRIME) "word outside the field"
  pure (Felt.ofNat' n)

private def list {α : Type} (f : Lean.Json → Except String α) (j : Lean.Json) :
    Except String (List α) := do
  (← j.getArr?).toList.mapM f

private def bounded (n : Nat) (j : Lean.Json) : Except String (Fin n) := do
  let v ← nat j
  if h : v < n then pure ⟨v, h⟩ else throw "number out of range"

private def hash : Lean.Json → Except String Hash := bounded _

private def span (j : Lean.Json) : Except String (Span limit) := do
  let l ← list felt j
  if h : l.length ≤ limit then pure ⟨l, h⟩ else throw "list too long"

private def pair {α β : Type} (f : Lean.Json → Except String α) (g : Lean.Json → Except String β)
    (j : Lean.Json) : Except String (α × β) := do
  match (← j.getArr?).toList with
  | [a, b] => pure (← f a, ← g b)
  | _ => throw "expected a pair"

/-- A frame as it was seen: what starts it, its calls, and its end. -/
private structure Seen where
  gas : Nat
  data : List Felt
  calls : List (Request × Reply)
  finish : Outcome

private def ending (kind : String) (data : List Felt) : Except String Ending :=
  match kind with
  | "returned" => pure (.returned data)
  | "panicked" => pure (.panicked data)
  | _ => throw "unknown ending"

private def call (j : Lean.Json) : Except String (Request × Reply) := do
  match (← j.getArr?).toList with
  | [s, g, args, after, flag, data] =>
    let q : Request := ⟨← felt s, ← nat g, ← list (list felt) args⟩
    let answer ← match ← flag.getStr? with
      | "done" => pure (.done (← list (list felt) data))
      | "failed" => pure (.failed (← list felt data))
      | _ => throw "unknown reply"
    pure (q, ⟨← nat after, answer⟩)
  | _ => throw "bad call"

private def seen (j : Lean.Json) : Except String Seen := do
  let out ← list felt (← j.getObjVal? "out")
  pure ⟨← nat (← j.getObjVal? "gas"), ← list felt (← j.getObjVal? "data"),
    ← list call (← j.getObjVal? "calls"),
    ⟨← ending (← j.getObjValAs? String "ending") out, ← nat (← j.getObjVal? "left")⟩⟩

/-- Ask what was asked, and go on only after the recorded reply. -/
private def replay (o : Outcome) : List (Request × Reply) → Tree Request Reply Outcome
  | [] => .done o
  | (q, r) :: l => .ask q fun x => if x = r then replay o l else .stuck

/-- Gas falls strictly along a transaction, so the budget of a frame identifies it. -/
private def code (l : List Seen) : Code limit := fun i =>
  match l.find? (·.gas = i.gas.val) with
  | some s => if s.data = i.calldata.val then replay s.finish s.calls else .stuck
  | none => .stuck

private def frame (tx : Tx limit) (j : Lean.Json) : Except String (Frame limit) := do
  pure ⟨tx, .external, ← hash (← j.getObjVal? "cls"), ← hash (← j.getObjVal? "caller"),
    ← hash (← j.getObjVal? "address"), ← felt (← j.getObjVal? "selector"),
    ← span (← j.getObjVal? "data"), ← bounded _ (← j.getObjVal? "gas")⟩

private def transaction (j : Lean.Json) : Except String (Tx limit) := do
  let none' : Span limit := ⟨[], Nat.zero_le _⟩
  let get {α : Type} (f : Lean.Json → Except String α) (k : String) : Except String α := do
    f (← j.getObjVal? k)
  pure {
    block := ← get (bounded _) "set_block_number", time := ← get (bounded _) "set_block_timestamp",
    sequencer := ← get hash "set_sequencer_address", version := ← get felt "set_version",
    account := ← get hash "set_account_contract_address", maxFee := ← get (bounded _) "set_max_fee",
    signature := ← get span "set_signature", hash := ← get felt "set_transaction_hash",
    chain := ← get felt "set_chain_id", nonce := ← get felt "set_nonce",
    bounds := ⟨[], Nat.zero_le _⟩, tip := 0, paymaster := none', nonceMode := 0, feeMode := 0,
    deployment := none', facts := none' }

private def declared (j : Lean.Json) : Except String (Hash × List Felt × Bool) := do
  match (← j.getArr?).toList with
  | [c, s, k] => pure (← hash c, ← list felt s, ← k.getBool?)
  | _ => throw "bad class"

private def derived (j : Lean.Json) :
    Except String ((Felt × Hash × List Felt × Felt) × Hash) := do
  match (← j.getArr?).toList with
  | [s, c, d, by', a] => pure ((← felt s, ← hash c, ← list felt d, ← felt by'), ← hash a)
  | _ => throw "bad address"

/-- The final state in the form that the runner shows: per contract, not in one order. -/
private structure Final where
  cells : List (Hash × Felt × Felt)
  classes : List (Hash × Felt)
  events : List (Hash × List (List Felt))
  messages : List (Hash × List (List Felt))

private def final (j : Lean.Json) : Except String Final := do
  let cell (j : Lean.Json) : Except String (Hash × Felt × Felt) := do
    match (← j.getArr?).toList with
    | [a, k, v] => pure (← hash a, ← felt k, ← felt v)
    | _ => throw "bad cell"
  let logs := list (pair hash (list (list felt)))
  pure ⟨← list cell (← j.getObjVal? "cells"), ← list (pair hash felt) (← j.getObjVal? "classes"),
    ← logs (← j.getObjVal? "events"), ← logs (← j.getObjVal? "messages")⟩

private def count (l : List Felt) : Felt := Felt.ofNat' l.length

/-- Compare the world with the recorded state, and require that nothing is outside the record. -/
private def agrees (w : World) (f : Final) : Except String Unit := do
  check (w.stop = none) "transaction given up"
  for (a, k, v) in f.cells do check (w.read a k = v) "storage mismatch"
  check (w.cells.all fun c => f.cells.any fun d => d.1 = c.1.1 && d.2.1 = c.1.2) "unread cell"
  for (a, c) in f.classes do
    check (((w.classes.lookup a).map Hash.felt).getD 0 = c) "class mismatch"
  check (w.classes.all fun c => f.classes.any (·.1 = c.1)) "unread class"
  let of (a : Hash) (g : Notice → Option (List Felt)) : List (List Felt) :=
    w.notices.filterMap fun n => if n.1 = a then g n.2 else none
  for (a, l) in f.events do
    check (of a (fun | .event ks ds => some (count ks :: ks ++ count ds :: ds) | _ => none) = l)
      "event mismatch"
  for (a, l) in f.messages do
    check (of a (fun | .message to p => some (to :: count p :: p) | _ => none) = l)
      "message mismatch"
  check (w.notices.all fun n => f.events.any (·.1 = n.1)) "unread notice"

private def run (n : Net) (w : World) (i : Frame limit) (l : List Seen) : Except String World := do
  let some (o, v) := exec n (code l) 32 i w | throw "reply or frame mismatch"
  let some s := l.head? | throw "no frame"
  check (o = s.finish) "outcome mismatch"
  check (v.stop = none) "transaction given up"
  pure v

/-- One episode. Returns the numbers of transactions, frames and calls. -/
private def episode (j : Lean.Json) : Except String (Nat × Nat × Nat) := do
  let tx ← transaction (← j.getObjVal? "tx")
  let table ← list derived (← j.getObjVal? "derive")
  let n : Net := {
    declared := ← list declared (← j.getObjVal? "declared")
    blocks := ← list (pair (bounded _) felt) (← j.getObjVal? "blocks")
    derive := fun s c d a => (table.lookup (s, c, d, (a.map Hash.felt).getD 0)).getD 0 }
  let mut w : World := {}
  let mut frames := 0
  let mut calls := 0
  let steps := (← (← j.getObjVal? "steps").getArr?).toList
  for s in steps do
    let i ← frame tx (← s.getObjVal? "frame")
    let l ← list seen (← s.getObjVal? "frames")
    -- Negative control: a reply with one more unit of gas must not be accepted.
    if let ⟨g, d, (q, r) :: more, o⟩ :: rest := l then
      let bad : List Seen := ⟨g, d, (q, { r with gas := r.gas + 1 }) :: more, o⟩ :: rest
      check (exec n (code bad) 32 i w).isNone "changed reply accepted"
    w ← run n w i l
    frames := frames + l.length
    calls := calls + (l.map (·.calls.length)).sum
  let f ← final (← j.getObjVal? "world")
  -- The one pinned difference: a refused second deployment replaces the class in the runner.
  match (← (← j.getObjVal? "differs").getArr?).toList with
  | [] => agrees w f
  | [a, model, runner] =>
    let a ← hash a
    let (model, runner) := (← felt model, ← felt runner)
    check (model ≠ runner && f.classes.lookup a = some runner) "pinned difference is gone"
    agrees w { f with classes := f.classes.map fun c => if c.1 = a then (a, model) else c }
  | _ => throw "bad difference"
  pure (steps.length, frames, calls)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one path")
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let mut (steps, frames, calls) := (0, 0, 0)
  for e in (← IO.ofExcept j.getArr?) do
    let name ← IO.ofExcept (e.getObjValAs? String "name")
    match episode e with
    | .ok (a, b, c) => (steps, frames, calls) := (steps + a, frames + b, calls + c)
    | .error why => throw (IO.userError s!"{name}: {why}")
  IO.println s!"{(← IO.ofExcept j.getArr?).size} episodes, {steps} transactions, {frames} frames, {calls} calls agree"
