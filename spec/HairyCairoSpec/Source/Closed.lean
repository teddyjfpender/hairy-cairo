import HairyCairoSpec.Source.Contract
import HairyCairoSpec.Math.Unsigned

/-!
# Closed, host-free Cairo comparisons

A small versioned source language. Each typed projection carries bounds on its
field index and data. Static permission is checked for every declaration. The
runtime compares only the selected fields. The source model has no dependency
on a compiler, on Sierra, or on any example's expected output.
-/

namespace HairyCairoSpec.Source.Closed

/-- The verifier supplies the release independently of the evidence. -/
inductive Profile where
  /-- Legacy constant admission with the resolved runtime meaning. -/
  | cairo219
  /-- Core forwarding requires all arguments to be core in this release. -/
  | cairo222
  deriving DecidableEq, BEq

/-- How the comparison was selected at the original call site. -/
inductive Dispatch where
  /-- Two primitive unsigned arguments. -/
  | primitive
  /-- The method on the nominal user type, including explicit trait syntax. -/
  | direct (declaredConst : Bool)
  /-- The blanket implementation for two snapshots of a user type. -/
  | forwarded
  /-- A composite of populated Option, singleton tuple and snapshot wrappers.
  Keep it distinct so snapshot-specific compatibility exceptions stay narrow. -/
  | composite

/-- Permission for a mandatory constant. A const inner method cannot by itself
authorize an outer generic wrapper in the current profile. -/
def Dispatch.permitted (profile : Profile) (callNe : Bool) : Dispatch → Bool
  | .primitive => true
  -- This language permits an explicit eq declaration only. Direct != calls
  -- the separate default ne method, even when eq was marked constant.
  | .direct declared => declared && !callNe
  | .forwarded | .composite => profile == .cairo219

/-- A monomorphic comparison. The reader resolves both field names independently.
A scalar uses a single field. Both projections address the same declared layout. -/
structure Comparison where
  /-- Common field width. -/
  width : Nat
  /-- Number of declared fields. -/
  arity : Nat
  /-- The complete first operand in declaration order. -/
  left : Fin arity → Fin (2 ^ width)
  /-- The complete second operand in declaration order. -/
  right : Fin arity → Fin (2 ^ width)
  /-- Projection from the first parameter in the method body. -/
  lhs : Fin arity
  /-- Projection from the second parameter in the method body. -/
  rhs : Fin arity
  /-- Whether the method body uses inequality. -/
  bodyNe : Bool
  /-- Whether the caller uses the default inequality method. -/
  callNe : Bool
  /-- The implementation selected before any rewrite. -/
  dispatch : Dispatch
  /-- Only a constant initializer is subject to mandatory folding. -/
  initializer : Bool

/-- Optional Boolean complement. -/
def invert (neg x : Bool) : Bool := if neg then !x else x

/-- The normative operation compares the mathematical values of the selected fields. -/
def Comparison.result (x : Comparison) : Bool :=
  invert x.callNe (invert x.bodyNe (decide ((x.left x.lhs).val = (x.right x.rhs).val)))

/-- A zero-input entry with at least one Boolean result. The reader resolves
constant uses without dropping the original, possibly unused, declarations. -/
structure Program where
  /-- All mandatory initializers. -/
  declarations : List Comparison
  /-- Ordered return expressions with constant references substituted. -/
  outputs : List Comparison

/-- Runtime-only operations do not need permission to appear in a constant. -/
def Program.legal (p : Program) (v : Profile) : Bool :=
  !p.outputs.isEmpty && p.declarations.all (fun x => x.dispatch.permitted v x.callNe) &&
    p.outputs.all (fun x => !x.initializer || x.dispatch.permitted v x.callNe)

/-- Full observation of an unmetered, closed and effect-free program. -/
def Program.result (p : Program) : List Bool := p.outputs.map Comparison.result

/-- Under any surrounding input domain the result is independent of the context. -/
def semantics (v : Profile) (I : Type) : Semantics Program I (List Bool) where
  admissible p := p.legal v = true
  possible p _ o := o = p.result
  honest p _ o := o = some p.result
  honest_possible h := Option.some.inj h

theorem defined_iff (v : Profile) (p : Program) (I : Type) [Nonempty I] :
    Defined (semantics v I) p ↔ p.legal v = true :=
  ⟨fun h => h.legal, fun h => ⟨inferInstance, h, fun _ => ⟨p.result, rfl⟩, fun _ => nofun⟩⟩

/-- Intrinsically typed Core. Width mismatches are unrepresentable. -/
inductive Ty where
  /-- A mathematical unsigned integer of this width. -/
  | uint (width : Nat)
  /-- A Boolean value. -/
  | boolean

/-- The value family used by the Core interpreter. -/
def Ty.Value : Ty → Type
  | .uint width => Fin (2 ^ width)
  | .boolean => Bool

/-- Typed primitive expressions after resolving a method. -/
inductive Expr : Ty → Type where
  /-- Bounded integer literal. -/
  | num {w : Nat} (value : Fin (2 ^ w)) : Expr (.uint w)
  /-- Folded Boolean literal. -/
  | flag (value : Bool) : Expr .boolean
  /-- Primitive numeric equality. -/
  | eq {w : Nat} (a b : Expr (.uint w)) : Expr .boolean
  /-- Boolean complement. -/
  | flip (a : Expr .boolean) : Expr .boolean

/-- Total evaluation is a progress and result-typing witness. -/
def Expr.eval {t : Ty} : Expr t → t.Value
  | .num n => n
  | .flag b => b
  | .eq a b => Math.Unsigned.equalNat a.eval.val b.eval.val
  | .flip a => !(a.eval : Bool)

/-- Resolve the selected projections before performing any simplification. -/
def Comparison.core (x : Comparison) : Expr .boolean :=
  let cmp := Expr.eq (.num (x.left x.lhs)) (.num (x.right x.rhs))
  if x.bodyNe == x.callNe then cmp else .flip cmp

theorem Comparison.core_correct (x : Comparison) : x.core.eval = x.result := by
  change (x.core.eval : Bool) = x.result
  cases x with
  | mk w n a b i j inner outer dispatch _ =>
    cases inner <;> cases outer <;>
      simp [core, Expr.eval, result, invert, Math.Unsigned.equalNat_eq_beq, Lean.Grind.beq_eq_decide_eq] <;> rfl

/-- The proposed optimization is limited to closed, total Boolean expressions. -/
def Expr.fold (e : Expr .boolean) : Expr .boolean := .flag e.eval

theorem Expr.fold_correct (e : Expr .boolean) : e.fold.eval = e.eval := rfl

/-- A small stack representation with dynamic types. -/
inductive Cell where
  /-- Integer operand. -/
  | number (n : Nat)
  /-- Boolean operand. -/
  | bit (b : Bool)

/-- Result representation map from typed Core. -/
def cell : (t : Ty) → t.Value → Cell
  | .uint _, n => .number n.val
  | .boolean, b => .bit b

/-- Primitive lowered instructions. -/
inductive Op where
  /-- Push an immediate. -/
  | push (x : Cell)
  /-- Consume two numeric cells and produce one Boolean. -/
  | equal
  /-- Consume and negate one Boolean. -/
  | flip

/-- Wrong types and empty pops get stuck. -/
def run : List Op → List Cell → Option (List Cell)
  | [], stack => some stack
  | .push x :: more, stack => run more (x :: stack)
  | .equal :: more, .number y :: .number x :: stack => run more (.bit (x == y) :: stack)
  | .flip :: more, .bit b :: stack => run more (.bit (!b) :: stack)
  | _, _ => none

/-- Lower Core expressions in the original operand order. -/
def Expr.lower {t : Ty} : Expr t → List Op
  | .num n => [.push (.number n.val)]
  | .flag b => [.push (.bit b)]
  | .eq a b => a.lower ++ b.lower ++ [.equal]
  | .flip a => a.lower ++ [.flip]

/-- For every continuation and initial stack the compiled prefix makes progress,
returns the right type and value, and leaves the rest of the stack intact. -/
theorem Expr.simulation {t : Ty} (e : Expr t) (tail : List Op) (stack : List Cell) :
    run (e.lower ++ tail) stack = run tail (cell t e.eval :: stack) := by
  induction e generalizing tail stack with
  | num | flag => rfl
  | eq a b ha hb => simp only [lower, List.append_assoc, ha, hb, eval, Math.Unsigned.equalNat_eq_beq]; rfl
  | flip a ha => simp only [lower, List.append_assoc, ha]; rfl

/-- Folding commutes with arbitrary well- or ill-typed continuations. No cost
equivalence is asserted for metered execution. -/
theorem Expr.fold_context (e : Expr .boolean) (tail : List Op) (stack : List Cell) :
    run (e.fold.lower ++ tail) stack = run (e.lower ++ tail) stack := by
  rw [simulation, simulation, fold_correct]

theorem Comparison.lower_correct (x : Comparison) :
    run x.core.lower [] = some [.bit x.result] := by
  have h := x.core.simulation [] []
  rw [List.append_nil, x.core_correct] at h
  exact h

end HairyCairoSpec.Source.Closed
