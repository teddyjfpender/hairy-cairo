import HairyCairoChecker.Starknet.Events
import HairyCairoSpec.Refine.AutomaticSafeRules

/-! # Typing under a premise about memory

A rule of `TypedFlow.Safe` holds in every memory. `withdraw_gas` with builtin prices reads its amount
from the price table of the operating system, and in some memories that amount is too large. So its
typing needs a premise about the memory.

`given K P` is the program `P` in memories that satisfy `K`: outside `K` it accepts everything and
does nothing. Every rule for `P` is a rule for `given K P`, and more rules hold there. In a memory
that satisfies `K` the two programs have the same executions (`Returns.given`, `IllTyped.given`). -/

namespace HairyCairoChecker.V1.Starknet

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow
open HairyCairoSpec.Refine.TypedFlow.Safe
open HairyCairoSpec.Sierra (RunContext ExecSem)

/-- Sierra values. -/
local notation "Value" => HairyCairoSpec.Sierra.Value

variable {K : RunContext → Prop} {P : Nat → Option PStmt}

/-- A relation in memories that satisfy `K`. -/
def within (K : RunContext → Prop) (sem : ExecSem) : ExecSem := fun H =>
  { branches := (sem H).branches
    pre := fun vs => K H → (sem H).pre vs
    rel := fun b vs ws => K H ∧ (sem H).rel b vs ws }

/-- One statement in memories that satisfy `K`. -/
def _root_.HairyCairoSpec.Refine.PStmt.given (K : RunContext → Prop) : PStmt → PStmt
  | .invoke sem args brs => .invoke (within K sem) args brs
  | st => st

/-- A program in memories that satisfy `K`. -/
def given (K : RunContext → Prop) (P : Nat → Option PStmt) (i : Nat) : Option PStmt := (P i).map (PStmt.given K)

private theorem given_at {i : Nat} {st : PStmt} (h : P i = some st) : given K P i = some (st.given K) := by
  simp only [given, h, Option.map_some]

/-- An execution in a memory that satisfies `K` stays one. -/
theorem _root_.HairyCairoSpec.Refine.Returns.given {H : RunContext} (k : K H) {i : Nat}
    {V : Refine.Env Value} {vs : List Value} (h : Returns P H i V vs) : Returns (given K P) H i V vs := by
  induction h with
  | ret a b => exact .ret (given_at a) b
  | invoke a b c d e f _ ih => exact .invoke (given_at a) b (fun _ => c) ⟨k, d⟩ e f ih
  | call a b _ d _ ih ih' => exact .call (given_at a) b ih d ih'

/-- So does one that reaches an invocation with forbidden inputs. -/
theorem _root_.HairyCairoSpec.Refine.IllTyped.given {H : RunContext} (k : K H) {i : Nat}
    {V : Refine.Env Value} (h : IllTyped P H i V) : IllTyped (given K P) H i V := by
  induction h with
  | here a b no => exact .here (given_at a) b fun ok => no (ok k)
  | invoke a b c d e f _ ih => exact .invoke (given_at a) b (fun _ => c) ⟨k, d⟩ e f ih
  | callIn a b _ ih => exact .callIn (given_at a) b ih
  | callRet a b c d _ ih => exact .callRet (given_at a) b (c.given k) d ih

/-- A rule that is only claimed in memories that satisfy `K`. -/
def ruleIn {sem : ExecSem} (ins : List Shape) (outs : List (List Shape))
    (h : ∀ n, n < limit → ∀ vs H, K H → All n ins vs → (sem H).pre vs ∧
      ∀ b ys, (sem H).rel b vs ys → ∃ ts, outs[b]? = some ts ∧ All n ts ys) : SRule (within K sem) where
  inputs := ins
  outputs := outs
  valid n lt vs H all := ⟨fun k => (h n lt vs H k all).1, fun b ys ⟨k, rel⟩ => (h n lt vs H k all).2 b ys rel⟩

/-- A rule for every memory. -/
def anywhere {sem : ExecSem} (r : SRule sem) : SRule (within K sem) :=
  ruleIn r.inputs r.outputs fun n lt vs H _ => r.valid n lt vs H

/-- The same for a rule that relies on no condition about the host. -/
def anywhereUnder {sem : ExecSem} (r : RuleUnder (fun _ _ _ => True) sem) : RuleUnder (fun _ _ _ => True) (within K sem) where
  inputs := r.inputs
  outputs := r.outputs
  valid n lt vs H _ all :=
    ⟨fun _ => (r.valid n lt vs H trivial all).1, fun b ys ⟨_, rel⟩ => (r.valid n lt vs H trivial all).2 b ys rel⟩

/-- A row that is checked for `P` is checked for `given K P`. -/
theorem _root_.HairyCairoSpec.Refine.TypedFlow.Safe.Local.given {tab : Table} {i : Nat} {f : Fun}
    {T : Refine.Env Shape} (h : Local P tab i f T) : Local (given K P) tab i f T := by
  cases h with
  | ret a b c => exact .ret (given_at a) b c
  | invoke r a b c d => exact .invoke (anywhereUnder r) (given_at a) b c d
  | call d a b c e f g h => exact .call d (given_at a) b c e f g h

/-! ## Prices -/

/-- Prices of the pinned 2.22.0 runner by slot of its table: Pedersen, Bitwise, EC operation, Poseidon,
modular addition and multiplication, BLAKE (`token_gas_cost`, in the order of `offset_in_builtin_costs`). -/
def prices : List Nat := [4050, 583, 4085, 491, 230, 604, 3334]

/-- **The price table.** It starts behind the word after the code, and its words are the prices. -/
def PriceTable (H : RunContext) : Prop :=
  (H.heap (H.limit + 1)).isSome ∧
    ∀ s < prices.length, H.heap (H.priceTable.val + s) = some (Felt.ofNat' (prices.getD s 0))

/-- Does a statement read a price? -/
def reads (p : Sierra) (md : Meta) (i : Nat) : Bool :=
  match sourceAt p md i with
  | some (.pricedWithdrawal _ _ counts, _, _) | some (.pricedRefund _ _ _ counts, _, _)
  | some (.withdrawGasAll _ counts, _, _) => !(Sierra.Price.terms counts).isEmpty
  | some (.getBuiltinCosts _, _, _) => true
  | _ => false

/-- A program that charges for builtins. -/
def charged (p : Sierra) (md : Meta) : Bool := (List.range p.stmts.size).any (reads p md)

/-- The premise about prices, for programs that read them. -/
def Tabled (p : Sierra) (md : Meta) (H : RunContext) : Prop := charged p md = true → PriceTable H

/-- The premise is the opt-in contract `runtime.builtin_costs`, and exact. -/
theorem PriceTable.costs {H : RunContext} (h : PriceTable H) : Trust.BuiltinCosts H := by
  refine ⟨Option.isSome_iff_exists.mp h.1, fun s mem => ?_⟩
  have lt : s < prices.length := by revert s; decide
  refine ⟨_, h.2 s lt, ?_⟩
  revert s; decide

/-- An amount with every price at the cap. -/
def ceiling (k : Nat) (counts : List Nat) : Nat :=
  (Sierra.Price.terms counts).foldl (fun x t => x + Sierra.Price.cap * t.2) k

private theorem total_le {H : RunContext} (h : Trust.BuiltinCosts H) : ∀ (ts : List (Nat × Nat)),
    (∀ t ∈ ts, t.1 ∈ Sierra.Price.slots) → ∀ {j k : Nat}, j ≤ k →
      Sierra.Price.total H.heap H.priceTable j ts ≤ ts.foldl (fun x t => x + Sierra.Price.cap * t.2) k ∧
        j ≤ Sierra.Price.total H.heap H.priceTable j ts
  | [], _, _, _, le => ⟨le, Nat.le_refl _⟩
  | t :: ts, mem, j, k, le => by
    have one : (Sierra.Price.read H.heap H.priceTable t.1).val * t.2 ≤ Sierra.Price.cap * t.2 :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt (h.read (mem t List.mem_cons_self)).2)
    obtain ⟨a, b⟩ := total_le h ts (fun u m => mem u (List.mem_cons_of_mem _ m)) (Nat.add_le_add le one)
    exact ⟨a, Nat.le_trans (Nat.le_add_right _ _) b⟩

/-- With the table in place an amount is between its constant part and the ceiling. -/
theorem charge_bounds {H : RunContext} (h : PriceTable H) (k : Nat) (counts : List Nat) :
    k ≤ H.charge k counts ∧ H.charge k counts ≤ ceiling k counts := by
  have := total_le h.costs (Sierra.Price.terms counts) (fun t m => by
    have := (List.mem_filter.mp m).1
    exact (List.of_mem_zip this).1) (Nat.le_refl k)
  exact ⟨this.2, this.1⟩

/-- `withdraw_gas` with builtin prices. The constant part of the amount becomes slack. -/
def chargedWithdraw {k a : Nat} {counts : List Nat} (table : ∀ H, K H → PriceTable H)
    (small : ceiling k counts < limit) : SRule (within K (Sierra.pricedWithdrawal k counts)) :=
  ruleIn [.cells 1, .gas a] [[.cells 1, .gas (a + k)], [.cells 1, .gas a]] fun n lt vs H here h => by
    obtain ⟨low, high⟩ := charge_bounds (table H here) k counts
    obtain ⟨pre, all⟩ := (Safe.withdraw (H.charge k counts) a).valid n lt vs H h
    refine ⟨⟨pre, Nat.lt_of_le_of_lt high small⟩, fun b ys rel => ?_⟩
    obtain ⟨ts, at_, good⟩ := all b ys rel
    match b, at_ with
    | 0, at_ =>
      cases at_
      refine ⟨_, rfl, subs_valid ?_ good⟩
      simp only [subs, Shape.sub, Shape.covers, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq]
      exact ⟨.inl (.inl (by simp)), .inl (.inr (by omega))⟩
    | 1, at_ => cases at_; exact ⟨_, rfl, good⟩

end HairyCairoChecker.V1.Starknet
