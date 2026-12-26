import MeteredOZProgress

/-! Exercise the concrete witness at both edges of the public budget range.
Challenge the accepted evidence independently of the source-file pins. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredPayment (B)

namespace MeteredOZ

def View.entryName : View → String
  | .owner => "owner"
  | .supply => "total_supply"
  | .alias => "totalSupply"

def verify (table : Table) (cls : Class) (q : Query) (p : View) :
    Except String Evidence := do
  unless q.valid p do throw s!"outside typed, funded {p.entryName} profile"
  let ev := build cls q p
  unless accepted table ev do throw s!"rejected {p.entryName} evidence"
  unless decide (ev.entry = p.entry) && ev.request.args.isEmpty &&
      ev.request.ctx.caller == q.caller && ev.request.ctx.address == q.address &&
      ev.request.budget == q.budget && ev.request.stepLimit == q.limit &&
      decide (ev.request.before = q.before) && decide (ev.result.after = q.before) &&
      !ev.result.outcome.panic && ev.result.outcome.words == values p q.before &&
      ev.result.remaining == q.budget-p.cost && ev.result.steps == p.steps do
    throw "accepted case does not match public inputs"
  return ev

/-- Newest bindings precede stale values. Each query starts with duplicate
events and a value outside the other getter's input domain. -/
def exampleCall (p : View) : Query :=
  let a := 2^251-1
  let s : World := ⟨[(ownerKey,if p = .owner then a else a+1),
    (supplyKey,if p = .owner then B else 4),(supplyKey+1,B-1),
    (ownerKey,2),(supplyKey,5),(supplyKey+1,6)],[([4],[3]),([4],[3])]⟩
  ⟨s,a,a,p.prepay,p.steps⟩

private def receipts (table : Table) (cls : Class) (p : View) : Except String Nat := do
  let input := exampleCall p
  let ev ← verify table cls input p
  let large ← verify table cls ⟨⟨[],[]⟩,0,77,2^63,256⟩ p
  unless large.result.outcome.words == (if p = .owner then [0] else [0,0]) do
    throw "missing keys did not default to zero"
  let r := ev.result
  let corrupted := {input.before with events := input.before.events.drop 1}
  let stale := {input.before with cells := [(ownerKey,3),(supplyKey,7)]}
  let forged := {r.outcome with words := if p = .owner then [2] else r.outcome.words.reverse}
  let bad : List Evidence :=
    [{ev with result := {r with outcome := forged}},
     {ev with result := {r with after := corrupted}},
     {ev with result := {r with remaining := r.remaining+1}},
     {ev with request := {ev.request with before := stale},result := {r with after := stale}},
     {ev with request := {ev.request with args := #[Felt.ofNat 0]}},
     {ev with request := {ev.request with ctx := {ev.request.ctx with selector := 0}}}]
  let tests := if p = .owner then bad else {ev with result := {r with ops := r.ops.reverse}} :: bad
  if tests.any (accepted table) then throw s!"forged {p.entryName} evidence accepted"
  let key := if p = .owner then ownerKey else supplyKey
  let value := if p = .owner then 2^251 else B
  let wrong := {input.before with cells := (key,value)::input.before.cells}
  let cases := [{input with budget := p.prepay-1},{input with limit := p.steps-1},
    {input with before := wrong},{input with caller := 2^251},{input with budget := 2^63+1}]
  if cases.any (fun q => (verify table cls q p).isOk) then throw "accepted invalid public data"
  return tests.length

def controls (table : Table) (cls : Class) : Except String Nat := do
  for (atPc,p) in [(144,View.owner),(191,.owner),(613,.supply),(629,.supply),
      (2494,.alias),(2510,.alias),(4218,.supply)] do
    unless atPc < cls.code.size do throw "missing mutant instruction"
    let bad := {cls with code := cls.code.setIfInBounds atPc (Felt.ofNat 0)}
    if recognizes bad p then throw s!"accepted changed instruction at {atPc}"
  let mut n := 0
  for p in views do
    let e := p.entry
    for bad in [{e with selector := 0},{e with offset := e.offset+1}] do
      let rows := table.map fun (x,s) => (if x = e then bad else x,s)
      if target rows {cls with entries := rows.map Prod.fst} then
        throw "accepted a forged dispatch"
    let missing := if p = .owner then 151 else 4225
    if target table {cls with sites := cls.sites.filter (·.pc != missing)} then
      throw "accepted a missing system site"
    n := n + (← receipts table cls p)
  return n

end MeteredOZ
