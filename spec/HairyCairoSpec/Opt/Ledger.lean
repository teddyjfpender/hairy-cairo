/-! # A guarded reduction of symmetric transfers

A round visits each key once in ascending order. Key k transfers
rate * round + k + fee to its opposite key. Funds must be available
at the time of each transfer, including when source and recipient
coincide. Account values and counts are bounded independently of the
number of dictionary accesses. -/

namespace HairyCairoSpec.Opt.Ledger

/-- Runtime parameters of the batch and the coefficients of the amount. -/
structure Batch where
  /-- Number of accounts. -/
  n : Nat
  /-- Number of rounds. -/
  t : Nat
  /-- Common opening balance. -/
  s : Nat
  /-- Per-round increment in the amount. -/
  rate : Nat
  /-- Initial transfer at key zero. -/
  fee : Nat

/-- Side conditions checked before a batch can use the closed form. -/
structure Guard (b : Batch) : Prop where
  /-- Key count bound. -/
  keys : b.n < 2^16
  /-- Round count bound. -/
  rounds : b.t < 2^16
  /-- Balance limit leaves headroom for intermediate credits. -/
  balance : b.s < 2^96
  /-- Maximum cumulative loss. -/
  reserve : b.t * b.n ≤ b.s
  /-- Every amount fits in the opening balance. -/
  liquid : b.rate * b.t + b.n + b.fee ≤ b.s

variable (b : Batch)

/-- The counterparty of account k. -/
def opposite (k : Nat) : Nat := b.n - 1 - k

/-- The amount paid by k during round r. -/
def amount (r k : Nat) : Nat := b.rate * r + k + b.fee

/-- The predicted balance after r whole rounds. -/
def opening (r k : Nat) : Int :=
  (b.s : Int) + ↑(r * opposite b k) - ↑(r*k)

/-- The predicted contents after the first j payments of round r. -/
def current (r j k : Nat) : Int :=
  if k < b.n then
    opening b r k + (if opposite b k < j then ↑(amount b r (opposite b k)) else 0)
      - (if k < j then ↑(amount b r k) else 0)
  else 0

private theorem amount_bound (h : Guard b) {r k : Nat} (hr : r < b.t) (hk : k < b.n) :
    amount b r k ≤ b.s := by
  have := Nat.mul_le_mul_left b.rate (Nat.le_of_lt hr)
  have := h.liquid
  unfold amount
  omega

private theorem start_bound (h : Guard b) {r k : Nat} (hr : r ≤ b.t) (hk : k < b.n) :
    0 ≤ opening b r k ∧ opening b r k ≤ 2*(b.s : Int) := by
  have := Nat.mul_le_mul hr (Nat.le_of_lt hk)
  have := Nat.mul_le_mul hr (show opposite b k ≤ b.n by unfold opposite; omega)
  have := h.reserve
  unfold opening
  omega

private theorem next_round (r k : Nat) :
    opening b r k + amount b r (opposite b k) - amount b r k = opening b (r+1) k := by
  simp only [opening,amount,Nat.add_mul,Nat.one_mul]
  omega

private theorem bounded (h : Guard b) {r k : Nat} (hr : r < b.t) (j : Nat) (hk : k < b.n) :
    0 ≤ current b r j k ∧ current b r j k < 2^128 := by
  have other : opposite b k < b.n := by unfold opposite; omega
  have := amount_bound b h hr hk
  have := amount_bound b h hr other
  have := start_bound b h (Nat.le_of_lt hr) hk
  have := start_bound b h (r:=r+1) hr hk
  have := next_round b r k
  have := h.balance
  rw [current, ite_eq_left hk]
  split <;> split
  · omega
  · omega
  · have l : k ≤ opposite b k := by omega
    have := Nat.mul_le_mul_left r l
    unfold opening at *
    omega
  · omega

private theorem transition (r : Nat) {j : Nat} (hj : j < b.n) (k : Nat) :
    current b r (j+1) k =
      (current b r j k - if k == j then (amount b r j : Int) else 0)
      + if k == opposite b j then (amount b r j : Int) else 0 := by
  have other : opposite b j < b.n := by unfold opposite; omega
  by_cases hk : k < b.n
  · have rev : opposite b k = j ↔ k = opposite b j := by unfold opposite; omega
    have v : opposite b k = j → amount b r (opposite b k) = amount b r j := fun eq => by rw [eq]
    have u : k = j → amount b r k = amount b r j := fun eq => by rw [eq]
    simp only [current,ite_eq_left hk,beq_iff_eq]
    grind
  · have ne : k ≠ j := by omega
    have no : k ≠ opposite b j := by omega
    simp [current,hk,ne,no]

private theorem affordable (h : Guard b) {r j : Nat} (hr : r < b.t) (hj : j < b.n) :
    (amount b r j : Int) ≤ current b r j j := by
  by_cases same : j = opposite b j
  · have := amount_bound b h hr hj
    have mul : r * j = r * opposite b j := congrArg (r * ·) same
    simp only [current,ite_eq_left hj,opening,← same,Nat.lt_irrefl,ite_false]
    omega
  · have l := (bounded b h hr (j+1) hj).1
    rw [transition b r hj j] at l
    simp [same] at l
    omega

/-- Arithmetic obligations of the checked multiplication, index and
fee additions. The bound includes the high limb test. -/
theorem amount_safe (h : Guard b) {r k : Nat} (hr : r < b.t) (hk : k < b.n) :
    b.rate*r < 2^128 ∧ b.rate*r+k < 2^128 ∧ amount b r k < 2^128 ∧ k+1 < 2^32 := by
  have := amount_bound b h hr hk
  have := h.balance
  have := h.keys
  unfold amount at *
  omega

/-- Both right sides of the funding checks fit below the range check
limit, even when the comparisons fail. -/
theorem thresholds (hn : b.n < 2^16) (ht : b.t < 2^16)
    (ha : b.rate < 2^32) (hf : b.fee < 2^32) :
    b.t*b.n < 2^32 ∧ b.rate*b.t + b.n + b.fee < 2^128 := by
  have := Nat.mul_le_mul (show b.t ≤ 2^16-1 by omega) (show b.n ≤ 2^16-1 by omega)
  have := Nat.mul_le_mul (show b.rate ≤ 2^32 by omega) (show b.t ≤ 2^16 by omega)
  omega

/-- Account contents indexed by the original u32 keys. -/
abbrev Accounts := Nat → Int

/-- One successful checked transfer. The destination reads the state
after the debit. A skipped payment or an arithmetic failure returns none
so a successful run certifies both the amount and the accepted count. -/
def transfer (r j : Nat) (xs : Accounts) : Option Accounts := do
  let v := (amount b r j : Int)
  guard (v < 2^128 ∧ v ≤ xs j)
  let debited := fun k => xs k - (if k == j then v else 0)
  let ys := fun k => debited k + (if k == opposite b j then v else 0)
  guard (ys (opposite b j) < 2^128)
  return ys

/-- Payments from the first j accounts in ascending key order. -/
def pay (r : Nat) (xs : Accounts) : Nat → Option Accounts
  | 0 => some xs
  | j+1 => Option.bind (pay r xs j) (transfer b r j)

/-- The opened dictionary and subsequent complete rounds. -/
def execute : Nat → Option Accounts
  | 0 => some (fun k => if k < b.n then (b.s : Int) else 0)
  | r+1 => execute r >>= fun xs => pay b r xs b.n

private theorem payment (h : Guard b) {r j : Nat} (hr : r < b.t) (hj : j < b.n) :
    transfer b r j (current b r j) = some (current b r (j+1)) := by
  have h₁ := affordable b h hr hj
  have h₂ : (amount b r j : Int) < 2^128 := by
    have := amount_bound b h hr hj
    have := h.balance
    omega
  have hm : opposite b j < b.n := by unfold opposite; omega
  have h₃ := (bounded b h hr (j+1) hm).2
  have hc := funext (transition b r hj)
  rw [hc] at h₃ ⊢
  have good := And.intro h₂ h₁
  simp only [transfer,guard,ite_eq_left good,ite_eq_left h₃]
  rfl

private theorem prefix_pay (h : Guard b) {r : Nat} (hr : r < b.t) (j : Nat) (hj : j ≤ b.n) :
    pay b r (current b r 0) j = some (current b r j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pay, ih (by omega)]
    rw [Option.bind_some]
    exact payment b h (r := r) (j := j) hr hj

/-- All payments succeed, including self-transfers at an odd middle key. -/
theorem executed (h : Guard b) (r : Nat) (hr : r ≤ b.t) :
    execute b r = some (current b r 0) := by
  induction r with
  | zero =>
    rw [execute]
    congr 1
    funext k
    simp [current,opening]
  | succ r ih =>
    rw [execute, ih (by omega)]
    change pay b r (current b r 0) b.n = _
    rw [prefix_pay b h (r := r) hr b.n (by omega)]
    congr 1
    funext k
    by_cases hk : k < b.n
    · have hm : opposite b k < b.n := by unfold opposite; omega
      simp [current,hk,hm,next_round]
    · simp [current,hk]

/-- Ordinary sum and index-weighted checksum of the first i balances. -/
def observe (xs : Accounts) : Nat → Int × Int
  | 0 => (0,0)
  | i+1 =>
    let (s,w) := observe xs i
    (s+xs i,w+(i+1 : Int)*xs i)

private theorem totals (i : Nat) (hi : i ≤ b.n) :
    let z := observe (current b b.t 0) i
    z.1 = (i : Int)*b.s + (b.t : Int)*i*((b.n : Int)-i) ∧
    6*z.2 = (i : Int)*(i+1)*(3*(b.s : Int)+(b.t : Int)*(3*(b.n : Int)+1-4*i)) := by
  induction i with
  | zero => simp [observe]
  | succ i ih =>
    obtain ⟨hs,hw⟩ := ih (by omega)
    have he : (opposite b i : Int) = (b.n : Int)-1-i := by unfold opposite; omega
    have hv : current b b.t 0 i =
        (b.s : Int) + (b.t : Int)*((b.n : Int)-1-i) - (b.t : Int)*i := by
      simp [current,show i < b.n from hi,opening,Int.natCast_mul,he]
    simp only [observe, hv, Int.natCast_succ]
    grind

/-- All partial sums fit in u128 and the count fits in u32. -/
theorem observation_bounds (h : Guard b) (i : Nat) (hi : i ≤ b.n) :
    0 ≤ (observe (current b b.t 0) i).1 ∧ (observe (current b b.t 0) i).1 < 2^128 ∧
    b.t*b.n < 2^32 := by
  have ht := Nat.mul_le_mul (show b.t ≤ 2^16-1 by have := h.rounds; omega)
    (show b.n ≤ 2^16-1 by have := h.keys; omega)
  have key := h.keys
  have hb := h.balance
  have hsum : 0 ≤ (observe (current b b.t 0) i).1 ∧
      (observe (current b b.t 0) i).1 ≤ ↑(i*(2*b.s)) := by
    induction i with
    | zero => simp [observe]
    | succ i ih =>
      obtain ⟨hs,hu⟩ := ih (by omega)
      have hv := start_bound b h (r := b.t) (k := i) (by omega) hi
      simp only [observe, current, ite_eq_left (show i < b.n from hi),
        Nat.not_lt_zero, ite_false, Int.add_zero, Int.sub_zero, Nat.add_mul, Nat.one_mul]
      omega
  have := Nat.mul_le_mul (show i ≤ 2^16 by omega) (show 2*b.s ≤ 2^97 by omega)
  omega

/-- Closed forms for the total balance and six times the checksum.
The term t * n also counts all accepted transfers. -/
theorem result (h : Guard b) :
    ∃ xs, execute b b.t = some xs ∧
      (observe xs b.n).1 = (b.n : Int)*b.s ∧
      6*(observe xs b.n).2 = (b.n : Int)*(b.n+1)*
        (3*(b.s : Int)+b.t-(b.n : Int)*b.t) := by
  refine ⟨_,executed b h b.t (by omega),?_⟩
  obtain ⟨hs,hw⟩ := totals b b.n (by omega)
  grind

/-- Each initialized key has one final read. A successful transfer
performs two reads and two writes, including on a self-transfer.
Squash refunds one unit per access after the first access to each key. -/
theorem refund (unit : Nat) :
    ((b.n + 4 * (b.t*b.n) + b.n) - b.n) * unit =
    (b.n + 4 * (b.t*b.n)) * unit := by
  rw [Nat.add_sub_cancel]

end HairyCairoSpec.Opt.Ledger
