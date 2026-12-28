import HairyCairoSpec.Host.Semantics

/-! # A bounded concentrated-liquidity pool

A bounded concentrated-liquidity challenge. This specification operates on
mathematical integers with explicit rounding. It supports externally supplied
tick boundaries, contiguous active bands, and a final inactive band. The host
replay tests validate the band list and tick prices independently.
-/

namespace HairyCairoSpec.Host.V1.Pool

/-- One in Q128.128. -/
def unit : Nat := 2 ^ 128

/-- Round a nonnegative rational up. Callers establish denominator positivity. -/
def ceil (n d : Nat) : Nat := (n + d - 1) / d

/-- Every floor quote lies between the two successive multiples of the denominator. -/
theorem floor_bounds (n d : Nat) (positive : 0 < d) :
    n / d * d ≤ n ∧ n < (n / d + 1) * d :=
  ⟨Nat.div_mul_le_self n d, by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ n positive⟩

/-- The ceiling overcharges by strictly less than one unit, including at zero. -/
theorem ceil_bounds (n d : Nat) (positive : 0 < d) :
    n ≤ ceil n d * d ∧ ceil n d * d < n + d := by
  have h := floor_bounds (n + d - 1) d positive
  rw [Nat.succ_mul] at h
  unfold ceil
  omega

/-- General fee policy. Input is charged before the trade and rounds up. -/
def fee (gross rate : Nat) : Nat := ceil (gross * rate) unit

/-- Least gross input for a specified net amount, for rates below one. -/
def gross (net rate : Nat) : Nat := ceil (net * unit) (unit - rate)

/-- The fee charged on a positive or zero input cannot exceed the input. -/
theorem fee_le (x r : Nat) (bound : r ≤ unit) : fee x r ≤ x := by
  have u : 0 < unit := by decide
  have hi := (ceil_bounds (x * r) unit u).2
  have le := Nat.mul_le_mul_left x bound
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_right (a := unit)
  rw [Nat.succ_mul]
  unfold fee
  omega

/-- Characterisation of upward rounding as the least covering integer. -/
theorem ceil_le (n d q : Nat) (positive : 0 < d) : ceil n d ≤ q ↔ n ≤ q * d := by
  have bounds := ceil_bounds n d positive
  constructor
  · intro h
    exact Nat.le_trans bounds.1 (Nat.mul_le_mul_right d h)
  · intro h
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    rw [Nat.succ_mul]
    omega

/-- An exact-output quote asks for the least gross input covering the net requirement. -/
theorem gross_minimal (net paid r : Nat) (bound : r < unit) :
    gross net r ≤ paid ↔ net ≤ paid - fee paid r := by
  have u : 0 < unit := by decide
  have f := fee_le paid r (Nat.le_of_lt bound)
  unfold gross
  rw [ceil_le _ _ _ (by omega), Nat.mul_sub]
  have p := Nat.mul_le_mul_left paid (Nat.le_of_lt bound)
  have e₁ := ceil_bounds (paid * r) unit u
  unfold fee at *
  constructor
  · intro h
    have hx : (net + ceil (paid * r) unit) * unit < (paid + 1) * unit := by
      rw [Nat.add_mul, Nat.succ_mul]
      omega
    have hy := Nat.lt_of_mul_lt_mul_right hx
    omega
  · intro h
    have he := Nat.mul_le_mul_right unit h
    rw [Nat.sub_mul] at he
    omega

/-- Magnitude of the change in the virtual reserves between positive prices.
The two reserves are L divided by the price and L times the price. -/
def delta (token1 roundUp : Bool) (liquidity a b : Nat) : Nat :=
  let width := max a b - min a b
  let n := if token1 then liquidity * width else liquidity * width * unit
  let d := if token1 then unit else a * b
  if roundUp then ceil n d else n / d

/-- Value a deposit or withdrawal after clamping the spot price to the position. -/
def position (deposit : Bool) (liquidity spot lo hi : Nat) : Option (Nat × Nat) :=
  if lo = 0 ∨ lo ≥ hi ∨ spot = 0 then none else
  let s := max lo (min spot hi)
  some (delta false deposit liquidity s hi, delta true deposit liquidity lo s)

/-- One trade across one or more consecutive price bands. -/
structure Order where
  /-- Token 1 is the input if the price increases. -/
  increasing : Bool
  /-- Specified amount is received rather than paid. -/
  exactOut : Bool
  /-- Fixed point fee rate. -/
  rate : Nat
  /-- Initial square root of price. -/
  spot : Nat
  /-- Bound on the square root of price. -/
  limit : Nat
  /-- Requested amount, in integral token units. -/
  amount : Nat

/-- A price boundary with the liquidity available up to it. -/
structure Band where
  /-- Target price. -/
  edge : Nat
  /-- Active position sum. -/
  liquidity : Nat

/-- Incremental receipt of a trade. -/
structure Quote where
  /-- Current square root of price. -/
  price : Nat
  /-- Cumulative input inclusive of fees. -/
  paid : Nat := 0
  /-- Cumulative output net of rounding. -/
  received : Nat := 0
  /-- Total fees in the input token. -/
  fees : Nat := 0
  /-- Q128 fee growth per unit of liquidity. -/
  growth : Nat := 0
  deriving DecidableEq

/-- Debit without silently truncating any overfill. -/
def Order.remaining (o : Order) (q : Quote) : Option Nat :=
  let used := if o.exactOut then q.received else q.paid
  if used ≤ o.amount then some (o.amount - used) else none

/-- Solve the one-sided reserve equation, with output always rounded in favour
of the pool. None denotes a request past the asymptote. -/
def Order.move (o : Order) (s l n : Nat) : Option Nat :=
  if o.increasing != o.exactOut then
    if o.exactOut then some (s - ceil (n * unit) l)
    else some (s + n * unit / l)
  else
    let d := if o.exactOut then l * unit - n * s else l * unit + n * s
    if d = 0 then none else some (ceil (l * unit * s) d)

/-- Move through one band. A price limit yields a partial fill. Every range
rounds its own charges and growth, even when successive liquidities coincide. -/
def Order.step (o : Order) (q : Quote) (b : Band) : Option Quote := do
  let left ← o.remaining q
  if left = 0 ∨ q.price = o.limit then return q
  let s := q.price
  let l := b.liquidity
  let edge := b.edge
  guard (if o.increasing then s < edge ∧ edge ≤ o.limit else o.limit ≤ edge ∧ edge < s)
  if l = 0 then return {q with price := edge}
  let impact := if o.exactOut then left else left - fee left o.rate
  let proposed := o.move s l impact
  let atEdge := match proposed with
    | none => true
    | some p => if o.increasing then decide (p > edge) else decide (p ≤ edge)
  let p := if atEdge then edge else proposed.getD edge
  if p = s then
    guard (!o.exactOut)
    return {q with paid := q.paid + left, fees := q.fees + left,
                   growth := q.growth + left * unit / l}
  let net := if o.exactOut || atEdge then delta o.increasing true l s p else impact
  let input := if o.exactOut || atEdge then gross net o.rate else left
  let output := if o.exactOut && !atEdge then left else delta (!o.increasing) false l s p
  let charge := input - net
  return ⟨p, q.paid + input, q.received + output, q.fees + charge,
    q.growth + charge * unit / l⟩

/-- Require an admissible direction, fee rate, positive prices and full consumption
of the request unless its limit was reached. -/
def Order.quote (o : Order) (bands : List Band) : Option Quote := do
  guard (o.rate < unit ∧ 0 < o.spot ∧ 0 < o.limit)
  guard (if o.increasing then o.spot < o.limit else o.limit < o.spot)
  let q ← bands.foldlM o.step {price := o.spot}
  let left ← o.remaining q
  guard (left = 0 ∨ q.price = o.limit)
  return q

/-- Across any finite band sequence a successful quote never overfills its
specified token. Every partial fill reaches the requested price limit. -/
theorem Order.fill {o : Order} {bands : List Band} {q : Quote} (h : o.quote bands = some q) :
    let used := if o.exactOut then q.received else q.paid
    used ≤ o.amount ∧ (used = o.amount ∨ q.price = o.limit) := by
  simp [quote, remaining, guard, Option.bind_eq_some_iff] at h
  rcases h with ⟨_,_,r,_,left,⟨bound,eq⟩,stopped,rfl⟩
  exact ⟨bound, by omega⟩

/-- Single-asset ledger for a saved balance, pool, accrued fees and signed
liability. A trade or position update may create debt inside an open lock. -/
structure Ledger where
  /-- Pre-funded account. -/
  saved : Nat
  /-- Current principal excluding fees. -/
  principal : Int := 0
  /-- Uncollected fees. -/
  accrued : Int := 0
  /-- Outstanding balance owed by the locker. -/
  debt : Int := 0
  deriving DecidableEq

/-- Accounted token total, subtracting the still-unpaid portion. -/
def Ledger.total (a : Ledger) : Int := a.saved + a.principal + a.accrued - a.debt

/-- Book trade, liquidity or collection amounts. -/
def Ledger.post (a : Ledger) (amount charge : Int) : Ledger :=
  {a with principal := a.principal + amount - charge,
          accrued := a.accrued + charge, debt := a.debt + amount}

/-- Pay a liability from a saved balance. -/
def Ledger.pay (a : Ledger) (payment : Nat) : Option Ledger :=
  if payment ≤ a.saved then
    some {a with saved := a.saved - payment, debt := a.debt - payment}
  else none

/-- Arbitrary signed deltas conserve the total, including the unpaid portion. -/
theorem Ledger.post_conserves (a : Ledger) (amount charge : Int) :
    (a.post amount charge).total = a.total := by
  simp only [total, post]
  omega

/-- Every accepted payment conserves the asset and updates the remaining debt exactly. -/
theorem Ledger.pay_conserves {a b : Ledger} {payment : Nat} (h : a.pay payment = some b) :
    b.total = a.total ∧ b.debt = a.debt - payment := by
  unfold pay at h
  split at h <;> cases h <;> simp [total] <;> omega

/-- A lock may close only when both asset balances settle. -/
def settled (a b : Ledger) : Bool := a.debt == 0 && b.debt == 0

/-- On a successful close, the actual holdings in each token equal the accounted totals. -/
theorem settled_assets {a b : Ledger} (closed : settled a b) :
    a.saved + a.principal + a.accrued = a.total ∧
    b.saved + b.principal + b.accrued = b.total := by
  simp [settled] at closed
  simp [Ledger.total, closed.1, closed.2]

end HairyCairoSpec.Host.V1.Pool
