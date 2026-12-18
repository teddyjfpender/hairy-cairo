import HairyCairoSpec.Opt.Loop

/-! # Grouping adjacent iterations

Unrolling with a conditional exit at every original back edge preserves
the result at any fuel measured in *complete groups*. In particular a short
last group can return or fail without observing any later external events.
Each original iteration uses its own event stream, even within a group.
-/

namespace HairyCairoSpec.Opt.Unroll

open HairyCairoSpec

/-- Values of the live cells at the cut. -/
abbrev State := Int → Felt
/-- Values returned by the external events, indexed by iteration. -/
abbrev Inputs := Nat → String → Felt

/-- A group ends as soon as the original body returns or fails. -/
def group (body : Tree) (args : State) (χ : Inputs) : Nat → Nat → State → Res
  | 0, _, σ => .next σ
  | k + 1, i, σ =>
    match Tree.eval (env σ args (χ i)) body with
    | .fail => .fail
    | .exit v => .exit v
    | .next σ' => group body args χ k (i + 1) σ'

/-- Continue only after a back edge. -/
def resume (rest : State → Outcome) : Res → Outcome
  | .fail => .fail
  | .exit v => .exit v
  | .next σ => rest σ

/-- Run a fixed number of groups, consuming the same inputs as the original loop. -/
def grouped (body : Tree) (args : State) (χ : Inputs) (width : Nat) : Nat → Nat → State → Outcome
  | 0, _, _ => .running
  | fuel + 1, i, σ =>
    resume (grouped body args χ width fuel (i + width)) (group body args χ width i σ)

theorem group_add (body : Tree) (args : State) (χ : Inputs) (k fuel i : Nat) (σ : State) :
    resume (iterate body args χ fuel (i + k)) (group body args χ k i σ) =
      iterate body args χ (k + fuel) i σ := by
  induction k generalizing i σ with
  | zero => simp [group, resume]
  | succ k ih =>
    rw [Nat.succ_add, iterate, group]
    cases Tree.eval (env σ args (χ i)) body with
    | fail => rfl
    | exit => rfl
    | next s =>
      rw [show i + (k + 1) = i + 1 + k by omega]
      exact ih (i+1) s

theorem grouped_eq (body : Tree) (args : State) (χ : Inputs) (width fuel i : Nat) (σ : State) :
    grouped body args χ width fuel i σ = iterate body args χ (width * fuel) i σ := by
  induction fuel generalizing i σ with
  | zero => simp [grouped, iterate]
  | succ fuel ih =>
    rw [grouped, funext (ih (i + width)), group_add, Nat.mul_succ, Nat.add_comm width]

/-- Entry and zero-trip paths are unchanged. No divisibility assumption on the trip count. -/
theorem unroll_sound (prog : LoopProg) (args : State) (χ : Inputs) (width fuel : Nat) :
    resume (grouped prog.body args χ width fuel 1)
      (prog.entry.eval (env (fun _ => 0) args (χ 0))) = prog.run args χ (width * fuel) := by
  unfold LoopProg.run
  cases prog.entry.eval (env (fun _ => 0) args (χ 0)) with
  | fail => rfl
  | exit => rfl
  | next s => exact grouped_eq _ _ _ _ _ _ s

end HairyCairoSpec.Opt.Unroll
