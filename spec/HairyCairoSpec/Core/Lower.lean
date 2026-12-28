import HairyCairoSpec.Core.Syntax
import HairyCairoSpec.Refine.Typing
import HairyCairoSpec.Sierra.Libfuncs.Felt252

/-! # Lowering straight-line Core

A translation validator for straight-line Core in A-normal form.
The certificate ties de Bruijn slots to actual Sierra operands. It tracks consumption,
so a reused slot needs a separate copy. No assumption of output equivalence is needed.
-/

namespace HairyCairoSpec.Core

open HairyCairoSpec.Sierra HairyCairoSpec.Refine

/-- Binary operations in the supported fragment. -/
inductive Bin where
  /-- Field addition. -/
  | add
  /-- Field subtraction. -/
  | sub
  /-- Field multiplication. -/
  | mul

/-- Source primitive name. -/
def Bin.name : Bin → String
  | .add => "felt252_add"
  | .sub => "felt252_sub"
  | .mul => "felt252_mul"

/-- Arithmetic meaning independent of the destination variable. -/
def Bin.apply : Bin → Felt → Felt → Felt
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- Evaluation of the supported Core fragment, most recent binding first. -/
def evalFelt (env : List Felt) : Expr → Option Felt
  | .var i => env[i]?
  | .lit k => some (Felt.ofInt k)
  | .prim name [i, j] => do
    let x ← env[i]?
    let y ← env[j]?
    if name == "felt252_add" then some (x + y)
    else if name == "felt252_sub" then some (x - y)
    else if name == "felt252_mul" then some (x * y)
    else none
  | .letIn .felt252 bound body => do
    let x ← evalFelt env bound
    evalFelt (x :: env) body
  | _ => none

/-- Local evidence for one source binding, including the concrete input values. -/
inductive Binding (env : List Felt) : Expr → LibfuncSem → List Refine.Value → Felt → Prop where
  /-- Immediate constant. -/
  | lit (n : Int) : Binding env (.lit n) (felt252Const n) [] (Felt.ofInt n)
  /-- Read two live variables. -/
  | bin (op : Bin) {i j : Nat} {x y : Felt} :
    env[i]? = some x → env[j]? = some y →
    Binding env (.prim op.name [i, j]) (felt252BinOp op.apply) [[x], [y]] (op.apply x y)

/-- A binding is well typed, computes the Core result and has no other Sierra outcome. -/
theorem Binding.sound {env : List Felt} {e : Expr} {sem : LibfuncSem} {ins : List Refine.Value}
    {v : Felt} (h : Binding env e sem ins v) :
    sem.pre ins ∧ evalFelt env e = some v ∧
      ∀ b outs, sem.rel b ins outs → b = 0 ∧ outs = [[v]] := by
  cases h with
  | lit n => exact ⟨rfl, rfl, fun _ _ h => ⟨h.1, h.2.2⟩⟩
  | bin op hi hj =>
    refine ⟨⟨_, _, rfl⟩, ?_, ?_⟩
    · cases op <;> simp [evalFelt, Bin.name, Bin.apply, hi, hj]
    · intro b outs h
      exact felt252BinOp_det op.apply _ _ _ _ _ ⟨_, _, rfl⟩ h ⟨rfl, _, _, rfl, rfl⟩

/-- Local translation evidence for a path of let bindings and a final variable. -/
inductive Lowered (P : Nat → Option PStmt) :
    Nat → Env Refine.Value → List Felt → Expr → Prop where
  /-- Matching variable return. -/
  | ret {i : Nat} {V : Env Refine.Value} {env : List Felt} {j x : Nat} {v : Felt} : P i = some (.ret [x]) → env[j]? = some v →
    V.get [x] = some [[v]] → Lowered P i V env (.var j)
  /-- A single invocation and the remaining bindings. -/
  | bind {i : Nat} {V : Env Refine.Value} {env : List Felt} {e body : Expr} {sem : LibfuncSem} {args : List Nat} {ins : List Refine.Value} {v : Felt} {t x : Nat} :
    P i = some (.invoke (fun _ => sem) args [(t, [x])]) →
    V.get args = some ins → Binding env e sem ins v →
    Lowered P t ((V.drop args).setAll [x] [[v]]) (v :: env) body →
    Lowered P i V env (.letIn .felt252 e body)

variable {P : Nat → Option PStmt} {i : Nat} {V : Env Refine.Value} {env : List Felt}
  {e : Expr} {H : RunContext}

/-- Neither an ill-typed invocation nor a different result can explain a validated path. -/
theorem Lowered.sound (h : Lowered P i V env e) :
    (¬ IllTyped P H i V) ∧
    ∀ vs, Returns P H i V vs → ∃ v, evalFelt env e = some v ∧ vs = [[v]] := by
  induction h with
  | ret hp he hv =>
    constructor
    · intro bad; cases bad <;> simp_all
    · intro vs run
      cases run with
      | ret hr hg => rw [hp] at hr; cases hr; rw [hv] at hg; cases hg; exact ⟨_, he, rfl⟩
      | _ => simp_all
  | bind hp hv hb _ ih =>
    obtain ⟨pre, ev, unique⟩ := hb.sound
    constructor
    · intro bad
      cases bad with
      | here hr hg hn => rw [hp] at hr; cases hr; rw [hv] at hg; cases hg; exact hn pre
      | invoke hr hg _ rel br _ tail =>
        rw [hp] at hr; cases hr; rw [hv] at hg; cases hg
        obtain ⟨rfl, rfl⟩ := unique _ _ rel
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at br
        obtain ⟨rfl, rfl⟩ := br
        exact ih.1 tail
      | _ => simp_all
    · intro vs run
      cases run with
      | invoke hr hg _ rel br _ tail =>
        rw [hp] at hr; cases hr; rw [hv] at hg; cases hg
        obtain ⟨rfl, rfl⟩ := unique _ _ rel
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at br
        obtain ⟨rfl, rfl⟩ := br
        obtain ⟨v, ebody, rfl⟩ := ih.2 _ tail
        exact ⟨v, by simp [evalFelt, ev, ebody], rfl⟩
      | _ => simp_all

end HairyCairoSpec.Core
