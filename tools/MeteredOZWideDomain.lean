import MeteredOZWideAffine

/-! Public u256 amounts, openings and dispatch. The register path depends
on the two halves of each comparison. In particular a wrapped low debit
is legitimate if the high half has a unit left to borrow. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredPayment (B)
open MeteredOZ.Spend
open MeteredOZ.Pay (Actors)

namespace MeteredOZ.Wide

structure Pair where
  lo : Nat
  hi : Nat
  deriving Repr

def Pair.small (v : Pair) : Prop := v.lo < B ∧ v.hi < B
def Pair.num (v : Pair) := v.lo + B * v.hi
def Pair.get (s : World) (k : Nat) : Pair := ⟨s.get k,s.get (k+1)⟩

inductive Cut where
  | under | short | equal | borrow | spare
  deriving DecidableEq, Repr

def cuts := [Cut.under,.short,.equal,.borrow,.spare]

def cut (v n : Pair) : Cut :=
  if v.hi < n.hi then .under
  else if v.hi = n.hi then if v.lo < n.lo then .short else .equal
  else if v.lo < n.lo then .borrow else .spare

def Cut.denied : Cut → Bool
  | .under | .short => true
  | _ => false

def Cut.tie : Cut → Bool
  | .short | .equal => true
  | _ => false

def Cut.wrap : Cut → Bool
  | .short | .borrow => true
  | _ => false

inductive Rise where
  | ok | carry | cliff | overflow | both
  deriving DecidableEq, Repr

def rises := [Rise.ok,.carry,.cliff,.overflow,.both]

def rise (v n : Pair) : Rise :=
  if B ≤ v.lo+n.lo then
    if B ≤ v.hi+n.hi then .both else if v.hi+n.hi = B-1 then .cliff else .carry
  else if B ≤ v.hi+n.hi then .overflow else .ok

def Rise.denied : Rise → Bool
  | .ok | .carry => false
  | _ => true

inductive Gate where
  | direct | unlimited | finite (last : Bool) (sub : Cut)
  deriving DecidableEq, Repr

def Gate.directCall : Gate → Bool
  | .direct => true
  | _ => false

def Gate.denied : Gate → Bool
  | .finite _ sub => sub.denied
  | _ => false

def Gate.charges : Gate → Bool
  | .finite _ sub => !sub.denied
  | _ => false

structure Data where
  amount : Pair
  payer : Pair
  recipient : Pair
  grant : Pair

def Data.gate (x : Data) (delegated : Bool) : Gate :=
  if !delegated then .direct
  else if x.grant.lo = B-1 ∧ x.grant.hi = B-1 then .unlimited
  else .finite (x.grant.lo == B-1) (cut x.grant x.amount)

structure Branch where
  gate : Gate
  debit : Cut
  credit : Rise
  deriving DecidableEq, Repr

def Data.select (x : Data) (d : Bool) : Branch :=
  let g := x.gate d
  let left := if g.denied then .under else cut x.payer x.amount
  ⟨g,left,if left.denied then .ok else rise x.recipient x.amount⟩

def Branch.panic (u : Branch) := u.debit.denied || u.credit.denied

def Branch.answer (u : Branch) :=
  if u.gate.denied then ascii "ERC20: insufficient allowance"
  else if u.debit.denied then ascii "ERC20: insufficient balance"
  else if u.credit.denied then ascii "u256_add Overflow" else 1

def Branch.entry (u : Branch) := if u.gate.directCall then sendEntry else spendEntry

def Branch.context (u : Branch) (a : Actors) : Context :=
  ⟨if u.gate.directCall then a.payer.val else a.spender.val,a.token.val,u.entry.selector,false⟩

structure Query where
  before : World
  delegated : Bool
  amount : Amount
  limit : Nat

def Query.data (q : Query) (a : Actors) : Data :=
  ⟨⟨q.amount.lo.val,q.amount.hi.val⟩,Pair.get q.before a.source,Pair.get q.before a.sink,
    if q.delegated then Pair.get q.before a.authority else ⟨0,0⟩⟩

def Query.branch (q : Query) (a : Actors) := (q.data a).select q.delegated

def Query.valid (q : Query) (a : Actors) :=
  let s := q.before
  1024 ≤ q.limit && s.cells.all (fun kv => kv.1 < 2^251 && kv.2 < feltModulus) &&
    readable s a.source && readable s a.sink && (!q.delegated || readable s a.authority)

def Query.command (q : Query) (a : Actors) : Spend.Command :=
  if q.delegated then .transferFrom a.payer a.recipient q.amount else .transfer a.recipient q.amount

def Query.request (q : Query) (a : Actors) (cls : Class) : Request :=
  let c := q.command a
  ⟨.cairoTesting222,cls,.external,
    ⟨if q.delegated then a.spender.val else a.payer.val,a.token.val,c.entry.selector,false⟩,
    c.args,1000000,q.before,q.limit⟩

structure Fits (u : Branch) (x : Data) : Prop where
  amount : x.amount.small
  payer : x.payer.small
  recipient : x.recipient.small
  grant : x.grant.small
  gate : (∃ d, x.gate d = u.gate)
  debit : ¬u.gate.denied → cut x.payer x.amount = u.debit
  credit : ¬u.debit.denied → rise x.recipient x.amount = u.credit

structure Opening (a : Actors) (u : Branch) (s : World) (x : Data) : Prop where
  valid : s.cells.all (fun kv => kv.1 < 2^251 && kv.2 < feltModulus)
  payer : Pair.get s a.source = x.payer
  recipient : Pair.get s a.sink = x.recipient
  grant : ¬u.gate.directCall → Pair.get s a.authority = x.grant

end MeteredOZ.Wide
