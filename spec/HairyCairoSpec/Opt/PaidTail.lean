import HairyCairoSpec.Opt.DivisorSharing
import HairyCairoSpec.Refine.Libfuncs.Control

/-! # From a paid recursive call to a paid loop

This is a local rule over an arbitrary, possibly nondeterministic loop body.
The state contains the changing arguments and the external world. Each
iteration first takes the withdrawal branch selected by its wallet. Its
observable history contains that choice and the body's ordered effects.
The result may include a panic and a final world.

The body must pass the same invariant values at every tail call. It must
have the same behavior on both sides once the wallet choice is fixed.
A changed gas schedule may violate agreement of wallet choices. The
simulation states the exact condition along a run and does not assume
agreement at other inputs or budgets.
-/

namespace HairyCairoSpec.Opt.PaidTail

open HairyCairoSpec.Sierra HairyCairoSpec.Refine

/-- The argument tuple, independent of its cell layout. -/
abbrev Args := List HairyCairoSpec.Sierra.Value

/-- A store for each argument, in order. -/
inductive Copy : Args → Args → Prop
  /-- There is nothing to store for the empty tuple. -/
  | nil : Copy [] []
  /-- Store one argument and copy the suffix in order. -/
  | step {x y xs ys} : DivisorSharing.Stores 1 x y → Copy xs ys → Copy (x :: xs) (y :: ys)

theorem copied (xs ys : Args) : Copy xs ys ↔ xs = ys := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | step first _ ih => rw [(DivisorSharing.eliminate _ _ _).mp first, ih]
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons x _ ih => exact .step ((DivisorSharing.eliminate 1 x x).mpr rfl) ih

variable {W E R : Type}

/-- Changing Sierra values with external state. -/
abbrev State (W : Type) := Args × W

/-- An iteration starts with a wallet choice, and either produces the final
result or supplies invariant and changing arguments to the next iteration. -/
abbrev Body (W E R : Type) :=
  Args → State W → Bool → List E → Sum R (Args × State W) → Prop

/-- Input state, withdrawal result and observed events for each iteration. -/
abbrev History (W E : Type) := List (State W × Bool × List E)

/-- A property of all paths to the recursive call, including exceptional paths. -/
def Stable (body : Body W E R) : Prop :=
  ∀ i s b events j t, body i s b events (.inr (j,t)) → j = i

/-- The recursive program stores all the actuals, then returns the callee's
result without consuming it or performing any further effects. -/
inductive Calls (body : Body W E R) (pay : State W → Bool) :
    Args → State W → History W E → R → Prop
  /-- Return directly from the final invocation. -/
  | done {i s events r} : body i s (pay s) events (.inl r) →
      Calls body pay i s [(s, pay s, events)] r
  /-- Copy both sets of arguments into a new frame and return its result. -/
  | recur {i s events j t fresh args rest r} :
      body i s (pay s) events (.inr (j,t)) → Copy j fresh → Copy t.1 args →
      Calls body pay fresh (args,t.2) rest r →
      Calls body pay i s ((s, pay s, events) :: rest) r

/-- The jump retains the first frame's invariant. Only changing arguments
are written before control returns to the withdrawal. -/
inductive Backedges (body : Body W E R) (pay : State W → Bool) (i : Args) :
    State W → History W E → R → Prop
  /-- Exit the loop with the observed result. -/
  | done {s events r} : body i s (pay s) events (.inl r) →
      Backedges body pay i s [(s, pay s, events)] r
  /-- Retain the invariant and pass the updated arguments to the next iteration. -/
  | again {s events j t args rest r} :
      body i s (pay s) events (.inr (j,t)) → Copy t.1 args →
      Backedges body pay i (args,t.2) rest r →
      Backedges body pay i s ((s, pay s, events) :: rest) r

/-- The prologue stores the changing inputs once, even for a zero-trip path. -/
def Loop (body : Body W E R) (pay : State W → Bool) (i : Args)
    (s : State W) (h : History W E) (r : R) : Prop :=
  ∃ args, Copy s.1 args ∧ Backedges body pay i (args,s.2) h r

/-- Restrict repricing obligations to decisions actually observed. -/
def Agrees (a b : State W → Bool) (h : History W E) : Prop :=
  ∀ e ∈ h, a e.1 = b e.1

variable {body : Body W E R} {i : Args} {s : State W} {h : History W E} {r : R}
    {a b : State W → Bool}

theorem toLoop (same : Stable body) (run : Calls body a i s h r) (ok : Agrees a b h) :
    Loop body b i s h r := by
  refine ⟨s.1, (copied _ _).mpr rfl, ?_⟩
  change Backedges body b i s h r
  induction run with
  | @done i s events r last =>
    rw [show a s = b s from ok _ (List.mem_singleton_self _)] at last ⊢
    exact .done last
  | @recur i s events j t fresh args rest r next fixed moving _ ih =>
    have eq : fresh = i := ((copied _ _).mp fixed).symm.trans (same _ _ _ _ _ _ next)
    subst fresh
    rw [show a s = b s from ok _ (List.mem_cons_self)] at next ⊢
    exact .again next moving (ih fun e he => ok e (List.mem_cons_of_mem _ he))

theorem toCalls (same : Stable body) (run : Loop body b i s h r) (ok : Agrees a b h) :
    Calls body a i s h r := by
  obtain ⟨args, copy, steps⟩ := run
  have eq := (copied _ _).mp copy
  subst args
  clear copy
  change Backedges body b i s h r at steps
  induction steps with
  | @done s events r last =>
    rw [← show a s = b s from ok _ (List.mem_singleton_self _)] at last ⊢
    exact .done last
  | @again s events j t args rest r next moving _ ih =>
    have fixed : Copy j i := (copied _ _).mpr (same _ _ _ _ _ _ next)
    rw [← show a s = b s from ok _ (List.mem_cons_self)] at next ⊢
    exact .recur next fixed moving (ih fun e he => ok e (List.mem_cons_of_mem _ he))

/-- Conditional trace equivalence, including wallet decisions and effects. -/
theorem equivalent (same : Stable body) (ok : Agrees a b h) :
    Calls body a i s h r ↔ Loop body b i s h r :=
  ⟨fun run => toLoop same run ok, fun run => toCalls same run ok⟩

/-- Unconditional when both choose the same withdrawal branch on every input. -/
theorem sameWallet (same : Stable body) :
    Calls body a i s h r ↔ Loop body a i s h r :=
  equivalent same (fun _ _ => rfl)

/-- Local materialization charge, including composite and zero-sized values. -/
theorem store {input : RefExpr} {c : Compiled} (built : storeTempImpl [input] = some c) :
    c.Implements identity [input] ∧ c.branches.map (fun x => (x.steps, x.apChange)) =
      [(.fixed input.length, input.length)] := by
  refine ⟨storeTempImpl_sound built, ?_⟩
  simp only [storeTempImpl, Option.bind_eq_bind, Option.bind_eq_some_iff] at built
  obtain ⟨_, _, h⟩ := built
  split at h <;> cases h
  rfl

theorem jump (offset : Int) :
    ∃ c, jumpImpl offset [] = some c ∧ c.Implements nothing [] ∧
      c.branches.map (fun x => (x.steps, x.apChange)) = [(.fixed 1, 0)] :=
  ⟨_, rfl, jumpImpl_sound rfl, rfl⟩

/-- Local steps for the prologue, argument stores and call/return or jump.
The first frame's final return and the loop body are common. The first
taken backedge pays for the prologue if the producer's size test succeeds. -/
theorem improves (fixed moving n : Nat) (large : moving ≤ fixed) (taken : 0 < n) :
    moving + n * (moving + 1) < n * (fixed + moving + 2) := by
  have reserve : moving ≤ n * fixed :=
    Nat.le_trans large (by simpa using Nat.mul_le_mul_right fixed taken)
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_two]
  omega

end HairyCairoSpec.Opt.PaidTail
