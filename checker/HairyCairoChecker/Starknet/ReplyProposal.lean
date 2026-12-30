import HairyCairoChecker.Starknet.Typing

/-!
# Candidate type table for replaying a System chain

One function can require credit for refunds in another. In particular the
compiler can reuse an earlier helper in a later entry point. Compute a guess
on the call graph before walking the statements. A self call can spend the
credit of its loop withdrawal. The ordinary typed call rule checks that every
caller actually has the proposed credit, including on recursive edges.

This file only proposes a table. It provides no typing evidence. The checker
in `ReplyTyping` verifies every row against the program and validates the
opening bounds of each selected entry.
-/

namespace HairyCairoChecker.V1.Starknet.ReplyChain

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow
open HairyCairoSpec.Refine.TypedFlow.Safe
open HairyCairoChecker.V1.AutomaticSafe (spare merge)

/-- Compute the actual charge at the prices checked by `PriceTable`.
Builtin counts and price slots use different orders. -/
def amount (k : Nat) (counts : List Nat) : Nat :=
  (Sierra.Price.terms counts).foldl
    (fun cost item => cost + (Felt.ofNat' (prices.getD item.1 0)).val * item.2) k

private structure Need where
  entry : Nat
  refunds : Nat
  calls : List Nat

private abbrev Credits := List (Nat × Nat)

private def graph (p : Sierra) (md : Meta) : List Need := Id.run do
  let entries := p.funcs.map SFunc.entry
  let mut nodes : List Need := []
  let mut cost := 0
  let mut calls : List Nat := []
  for i in (List.range p.stmts.size).reverse do
    match directCallAt p md i with
    | some (f, _, _) => calls := f.entry :: calls
    | none =>
      cost := cost + match sourceAt p md i with
        | some (.pricedRefund _ _ k counts, _, _) => amount k counts
        | some (.redepositGas k, _, _) | some (.unspentGas k, _, _) => k
        | _ => 0
    if entries.contains i then
      nodes := ⟨i, cost, calls.filter (· != i)⟩ :: nodes
      cost := 0
      calls := []
  return nodes

/-- Stop once every credit is stable, or after one round per function.
A cycle with no adequate credit can still be proposed but cannot pass the
row and entry checks. -/
private def credits (nodes : List Need) : Nat → Credits → Credits
  | 0, old => old
  | fuel + 1, old =>
    let next := nodes.map fun n =>
      (n.entry, n.calls.foldl (fun a i => min limit (a + (old.lookup i).getD 0)) n.refunds)
    if old == next then old else credits nodes fuel next

private def signature (p : Sierra) (reserve : Credits) (fn : SFunc) : Except String Fun := do
  let some ins := AutomaticSafe.inputs p fn unbounded | throw s!"HOST-CHAIN: parameter of {fn.entry}"
  let some outs := AutomaticSafe.outputs p fn unbounded | throw s!"HOST-CHAIN: result of {fn.entry}"
  let credit := (reserve.lookup fn.entry).getD 0
  let args := ins.map fun | .gas a => .gas (a + credit) | s => s
  return ⟨fn.entry, fn.params.map Prod.fst, args, outs⟩

private abbrev Row := Nat × Fun × Refine.Env Shape

/-- Optional additional output guesses. No proposed shape is accepted until a
separate proof rule checks the actual relation and branch targets. -/
abbrev Hints := Nat → Impl → List Nat → List Shape → Option (List (List Shape))

private def successors (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid)
    (reserve : Credits) (hints : Hints) (i : Nat) (f : Fun) (T : Refine.Env Shape) : Except String (List Row) := do
  let fail := fun (why : String) => s!"HOST-CHAIN: statement {i}: {why}"
  match p.stmts[i]? with
  | none => throw (fail "missing statement")
  | some (.ret xs) =>
    let some ss := T.get xs | throw (fail "missing return value")
    unless subs ss f.outs do throw (fail "return types")
    return []
  | some (.invoke lf _ _) =>
    if let some (fn, args, xs) := directCallAt p md i then
      let g ← signature p reserve fn
      let some inputs := T.get args | throw (fail "missing call operand")
      let saved := spare inputs g.ins
      unless passed saved inputs g.ins do throw (fail s!"insufficient credit or wrong argument type calling {fn.entry}")
      return [(g.entry, g, Refine.Env.ofList g.params g.ins),
        (i + 1, f, (T.drop args).setAll xs (g.outs.map (lift saved)))]
    let some d := p.libfuncs.lookup lf | throw (fail "undeclared libfunc")
    match src : sourceAt p md i with
    | none => throw (fail "unknown implementation")
    | some (impl, args, brs) =>
      let some ss := T.get args | throw (fail "missing operand")
      let rows := fun (outs : List (List Shape)) =>
        (outs.zip (branchTargets i brs)).map fun (ts, t, xs) => (t, f, (T.drop args).setAll xs ts)
      if let some outs := hints f.entry impl args ss then return rows outs
      match impl, ss with
      | .syscallFrame op, .gas a :: _ =>
        return rows [.gas a :: .cells 1 :: op.outputs.map .cells, [.gas a, .cells 1, .cells 2]]
      | .pricedWithdrawal _ k counts, [_, .gas a] =>
        return rows [[.cells 1, .gas (a + amount k counts)], [.cells 1, .gas a]]
      | .pricedRefund false _ k counts, [.gas a] =>
        unless amount k counts ≤ a do throw (fail "insufficient credit for a priced refund")
        return rows [[.gas (a - amount k counts)]]
      | _, _ =>
        if let some u := rawUse p md i T then return rows u.rule.outputs
        match AutomaticSafe.useAt false p md i T d src with
        | .ok u => return rows u.rule.outputs
        | .error e =>
          let some u := hostUse p md paid same i T | throw (fail e)
          return rows u.rule.outputs

private structure Queue where
  todo : List Nat
  rows : AutomaticSafe.Rows

private def enqueue (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => if i < j then i :: j :: js else if i = j then j :: js else j :: enqueue i js

private def add (state : Queue) (row : Row) : Except String Queue := do
  let (i, f, T) := row
  let put := fun (U : Refine.Env Shape) => Queue.mk (enqueue i state.todo) (state.rows.setIfInBounds i (some (f, U)))
  match (state.rows[i]?).join with
  | none => return put T
  | some (g, U) =>
    unless f.entry = g.entry do throw s!"HOST-CHAIN: functions share statement {i}"
    let merged := merge U T
    return if merged == U then state else put merged

private def explore (p : Sierra) (md : Meta) (paid : Bool) (same : charged p md = paid)
    (reserve : Credits) (hints : Hints) : Nat → Queue → Except String AutomaticSafe.Rows
  | _, ⟨[], rows⟩ => .ok rows
  | 0, _ => .error "HOST-CHAIN: no fixed point of types"
  | fuel + 1, ⟨i :: rest, rows⟩ => do
    let some (f, T) := (rows[i]?).join | throw s!"HOST-CHAIN: missing row {i}"
    let next ← successors p md paid same reserve hints i f T
    explore p md paid same reserve hints fuel (← next.foldlM add ⟨rest, rows⟩)

/-- Propose rows for a set of roots. Only the checked table can justify a replay. -/
def proposeChain (p : Sierra) (md : Meta) (doors : List SFunc)
    (hints : Hints := fun _ _ _ _ => none) : Except String AutomaticSafe.Rows := do
  let nodes := graph p md
  let reserve := credits nodes nodes.length []
  let mut state : Queue := ⟨[], Array.replicate p.stmts.size none⟩
  for fn in doors do
    let f ← signature p reserve fn
    state ← add state (f.entry, f, Refine.Env.ofList f.params f.ins)
  explore p md (charged p md) rfl reserve hints (64 * (p.stmts.size + 1)) state

end HairyCairoChecker.V1.Starknet.ReplyChain
