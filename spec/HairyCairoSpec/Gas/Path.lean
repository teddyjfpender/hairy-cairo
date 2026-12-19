import HairyCairoSpec.Gas.Cost

/-!
# Const resource bounds along arbitrary control-flow paths

Distinguish the wallet of prepaid work from the caller's remaining gas.
A successful withdrawal transfers funds into the wallet. A redeposit returns
surplus. A call accounts for the callee's entry reservation as one charge.
This is a theorem about the verifier's chosen tariff and graph.
-/

namespace HairyCairoSpec.Gas

/-- A branch with its originating statement. -/
abbrev Edge := Nat × Nat × BCost

/-- Cost of this branch before transfers. Coupon refunds release a reservation. -/
def fee (w : Nat → Int) : BCost → Int
  | .call i c add => if add then -(w i + c) else w i + c
  | .regular c | .withdraw _ c | .redeposit c | .unspent c | .align c => c

/-- Positive means charged to the caller, negative means paid back. -/
def transfer (amount : Nat → Int) (e : Edge) : Int :=
  match e.2.2 with
  | .withdraw true _ => amount e.1
  | .redeposit _ => -(amount e.1)
  | _ => 0

/-- Require the solver's *actual* variables to give the precise visible charges.
There is no dependence on how the solver computed them. -/
def priced (w amount : Nat → Int) (i : Nat) (b : Nat × BCost) : Bool :=
  let gap := w b.1 + fee w b.2 - w i
  match b.2 with
  | .withdraw true _ => amount i == max gap 0
  | .redeposit _ => amount i == -gap
  | .unspent _ => amount i == w i
  | _ => true

/-- Executable check of the local premises, including return wallets. -/
def funded (g : Array GStmt) (w amount : Nat → Int) : Bool :=
  walletCovers g w && (List.range g.size).all fun i =>
    decide (0 ≤ w i) && match g[i]? with
      | some (some bs) => bs.all fun b => decide (b.1 < g.size) && priced w amount i b
      | some none => w i == 0
      | none => false

/-- Any finite prefix, regardless of whether it ends at a return. The graph
may include cycles. A selected withdrawal branch still needs the caller's funds. -/
inductive Path (g : Array GStmt) : Nat → List Edge → Nat → Prop where
  /-- Stop at a real statement. -/
  | stop {i : Nat} : i < g.size → Path g i [] i
  /-- Follow any listed branch. -/
  | next {i t : Nat} {b : Nat × BCost} {bs : List (Nat × BCost)} {es : List Edge} :
      i < g.size → g[i]? = some (some bs) → b ∈ bs → Path g b.1 es t → Path g i ((i,b)::es) t

/-- Net cost charged to the prepaid wallet, excluding funds received. -/
def net (w amount : Nat → Int) (e : Edge) := fee w e.2.2 - transfer amount e

variable {g : Array GStmt} {w amount : Nat → Int} {i t : Nat} {es : List Edge}

theorem funded.statement (h : funded g w amount) (hi : i < g.size) : 0 ≤ w i := by
  have atI := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_range.mpr hi)
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp atI).1

theorem funded.edge (h : funded g w amount) {bs : List (Nat × BCost)} {b : Nat × BCost}
    (hi : i < g.size) (row : g[i]? = some (some bs)) (member : b ∈ bs) :
    priced w amount i b = true ∧ net w amount (i,b) + w b.1 ≤ w i := by
  have cover := walletCovers_sound (Bool.and_eq_true_iff.mp h).1 i hi _ row b member
  have atI := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_range.mpr hi)
  rw [row] at atI
  have cost := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp atI).2 b member)).2
  refine ⟨cost, ?_⟩
  obtain ⟨j, k⟩ := b
  cases k with
  | withdraw ok c =>
    cases ok <;> simp [net, priced, branchReq, fee, transfer] at * <;> omega
  | call entry c refund =>
    cases refund <;> simp [net, priced, branchReq, fee, transfer] at * <;> omega
  | _ => simp [net, priced, branchReq, fee, transfer] at * <;> omega

/-- The entire net cost plus the reservation still needed at the end fits
the entry wallet. This holds independently for every prefix of every path. -/
theorem funded.path (h : funded g w amount) (path : Path g i es t) :
    (es.map (net w amount)).sum + w t ≤ w i ∧ 0 ≤ w t := by
  induction path with
  | stop hi => exact ⟨by simp, funded.statement h hi⟩
  | next hi row member _ ih =>
    have step := (funded.edge h hi row member).2
    simp only [List.map_cons, List.sum_cons]
    exact ⟨by omega, ih.2⟩

/-- Spending the modeled fees after transferring the actual amounts cannot
overdraw the prepaid wallet. The caller must cover each transfer prefix. -/
theorem funded.balance (h : funded g w amount) (path : Path g i es t) (initial : Int)
    (enough : w i ≤ initial) :
    0 ≤ initial + (es.map (transfer amount)).sum - (es.map fun e => fee w e.2.2).sum := by
  have ledger : (es.map (net w amount)).sum =
      (es.map fun e => fee w e.2.2).sum - (es.map (transfer amount)).sum := by
    clear path
    induction es with
    | nil => simp
    | cons a es ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      unfold net
      omega
  have limit := funded.path h path
  omega

end HairyCairoSpec.Gas
