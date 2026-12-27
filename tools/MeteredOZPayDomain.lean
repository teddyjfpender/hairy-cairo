import MeteredOZApproval

/-! A bounded public payment domain. Balances, the amount and any
finite grant are u128. A credit can set the high limb. An unlimited
grant uses the full 256-bit sentinel and skips the approval writes. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredPayment.Progress MeteredOZ.Spend

namespace MeteredOZ.Pay

/-- Cache the three checked map calculations once per deployment. -/
structure Actors where
  token : Account
  payer : Account
  recipient : Account
  spender : Account
  source : Nat
  sink : Nat
  authority : Nat
  from_key : source = balance payer.val
  to_key : sink = balance recipient.val
  grant_key : authority = grant payer.val spender.val

def Actors.make (token payer recipient spender : Account) : Actors :=
  ⟨token,payer,recipient,spender,balance payer.val,balance recipient.val,
    grant payer.val spender.val,rfl,rfl,rfl⟩

def Actors.separate (a : Actors) :=
  a.payer.val != 0 && a.recipient.val != 0 && a.spender.val != 0 &&
    decide ([a.source,a.source+1,a.sink,a.sink+1,a.authority,a.authority+1].Nodup)

inductive Route where
  | send | funds | pay | quota | rollback | free | unfunded
  deriving DecidableEq, Repr

def Route.direct : Route → Bool
  | .send | .funds => true
  | _ => false

def Route.finite : Route → Bool
  | .pay | .quota | .rollback => true
  | _ => false

def Route.panic : Route → Bool
  | .send | .pay | .free => false
  | _ => true

def Route.answer (r : Route) : Nat :=
  if r = .quota then ascii "ERC20: insufficient allowance"
  else if r.panic then ascii "ERC20: insufficient balance"
  else 1

def Route.entry (r : Route) := if r.direct then sendEntry else spendEntry

def Route.context (r : Route) (a : Actors) : Context :=
  ⟨if r.direct then a.payer.val else a.spender.val,a.token.val,r.entry.selector,false⟩

structure Branch where
  route : Route
  carry : Bool
  maxLow : Bool
  deriving DecidableEq, Repr

def Branch.path (_ : Branch) := Path.init

structure Query where
  before : World
  delegated : Bool
  amount : MeteredPayment.Small
  limit : Nat

def Query.route (q : Query) (a : Actors) : Route :=
  let poor := q.before.get a.source < q.amount.val
  let limit := q.before.get a.authority
  if !q.delegated then if poor then .funds else .send
  else if amountAt q.before a.authority = 2^256-1 then if poor then .unfunded else .free
  else if limit < q.amount.val then .quota
  else if poor then .rollback else .pay

def Query.branch (q : Query) (a : Actors) : Branch :=
  let r := q.route a
  ⟨r,!r.panic && MeteredPayment.B ≤ q.before.get a.sink + q.amount.val,
    r.finite && q.before.get a.authority == MeteredPayment.B - 1⟩

/-- The unbounded sparse tail and previous events are retained.
Require a canonical unlimited grant, including both limbs. -/
def Query.valid (q : Query) (a : Actors) : Bool :=
  let s := q.before
  let narrow := fun k => s.get k < MeteredPayment.B && s.get (k+1) == 0
  1024 ≤ q.limit && s.cells.all (fun kv => kv.1 < 2^251 && kv.2 < feltModulus) &&
    narrow a.source && narrow a.sink &&
    (!q.delegated || narrow a.authority ||
      (s.get a.authority == MeteredPayment.B - 1 && s.get (a.authority+1) == MeteredPayment.B - 1))

def Query.values (q : Query) (a : Actors) : Data :=
  let n := if (q.route a).finite then q.before.get a.authority else 0
  ⟨n,a.token.val,MeteredPayment.B-1,q.before.get a.source,q.before.get a.sink,n,
    q.amount.val,1000000⟩

def Query.command (q : Query) (a : Actors) : Spend.Command :=
  let amount : Spend.Amount := ⟨q.amount,⟨0,by decide⟩⟩
  if q.delegated then .transferFrom a.payer a.recipient amount else .transfer a.recipient amount

def Query.request (q : Query) (a : Actors) (cls : Class) : Request :=
  let c := q.command a
  ⟨.cairoTesting222,cls,.external,
    ⟨if q.delegated then a.spender.val else a.payer.val,a.token.val,c.entry.selector,false⟩,
    c.args,1000000,q.before,q.limit⟩

/-- Conditions for the arithmetic fragments that actually execute.
In particular, an insufficient allowance is handled before any balance check. -/
structure Fits (b : Branch) (x : Data) : Prop where
  ready : Ready b.path x
  source : x.caller = x.grant
  cap : x.spender = MeteredPayment.B-1
  max : x.grant = MeteredPayment.B-1 ↔ b.maxLow
  debit : b.route ≠ .quota → (x.payer < x.amount ↔ b.route.panic)
  allowance : b.route.finite → (x.grant < x.amount ↔ b.route = .quota)
  credit : ¬b.route.panic → (MeteredPayment.B ≤ x.recipient + x.amount ↔ b.carry)

def At (s : World) (k v : Nat) : Prop := s.get k = v ∧ s.get (k+1) = 0

structure Opening (a : Actors) (b : Branch) (s : World) (x : Data) : Prop where
  valid : s.cells.all (fun kv => kv.1 < 2^251 && kv.2 < feltModulus)
  payer : At s a.source x.payer
  recipient : At s a.sink x.recipient
  finite : b.route.finite → At s a.authority x.grant
  unlimited : ¬b.route.direct → ¬b.route.finite →
    s.get a.authority = MeteredPayment.B - 1 ∧ s.get (a.authority+1) = MeteredPayment.B - 1

end MeteredOZ.Pay
