import HairyCairoSpec.Refine.Field
import HairyCairoSpec.Source.FieldProgram

/-!
# Suggesting a cheaper source

`optimize` factors products in the body of a field program and proves that the value stays the same. `suggest`
prints the result as Cairo source. The printed file, its compilation and the hope that it is faster are not
trusted: `Products` compares the compiled result with the original source.
-/

namespace HairyCairoChecker.Source.Factor

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Source.FieldProgram

private theorem comm (a b : Felt) : a*b = b*a := by
  apply Fin.ext
  rw [Felt.val_mul,Felt.val_mul,Nat.mul_comm]

private theorem distribute (a b c : Felt) : a*b - a*c = a*(b-c) := by
  apply CairoPrime.add_cancel (z := a*c)
  rw [CairoPrime.sub_add,← CairoPrime.mul_add,CairoPrime.sub_add]

private def split (a : Expr) : (x : Expr) →
    Option {b : Expr // ∀ e, x.eval e = a.eval e * b.eval e}
  | .mul u v =>
    if h : u = a then some ⟨v,fun _ => by rw [Expr.eval,h]⟩
    else if h : v = a then some ⟨u,fun _ => by rw [Expr.eval,h,comm]⟩
    else none
  | _ => none

private def join (sub : Bool) (x y : Expr) := if sub then Expr.sub x y else Expr.add x y

private def extract (sub : Bool) (x y a : Expr) :
    Option {z : Expr // ∀ e, (join sub x y).eval e = z.eval e} := do
  let ⟨u,h⟩ ← split a x
  let ⟨v,k⟩ ← split a y
  return ⟨.mul a (join sub u v),fun e => by
    cases sub <;> simp only [join,Bool.false_eq_true,↓reduceIte,Expr.eval,h e,k e]
    · exact (CairoPrime.mul_add ..).symm
    · exact distribute ..⟩

private def factor (sub : Bool) (x y : Expr) :
    {z : Expr // ∀ e, (join sub x y).eval e = z.eval e} :=
  let factors := match x with
    | .mul u v => [u,v]
    | _ => []
  (factors.findSome? (extract sub x y)).getD ⟨join sub x y,fun _ => rfl⟩

/-- Reassociate products on either side of sums and differences, including
inside a branch or an inlined callee. Every rewrite preserves all valuations. -/
def optimize : (x : Expr) → {y : Expr // ∀ e, x.eval e = y.eval e}
  | .arg i => ⟨.arg i,fun _ => rfl⟩
  | .num n => ⟨.num n,fun _ => rfl⟩
  | .add x y =>
    let ⟨a,h⟩ := optimize x
    let ⟨b,k⟩ := optimize y
    let ⟨c,p⟩ := factor false a b
    ⟨c,fun e => by rw [Expr.eval,h e,k e]; exact p e⟩
  | .sub x y =>
    let ⟨a,h⟩ := optimize x
    let ⟨b,k⟩ := optimize y
    let ⟨c,p⟩ := factor true a b
    ⟨c,fun e => by rw [Expr.eval,h e,k e]; exact p e⟩
  | .mul x y =>
    let ⟨a,h⟩ := optimize x
    let ⟨b,k⟩ := optimize y
    ⟨.mul a b,fun e => by rw [Expr.eval,h e,k e,Expr.eval]⟩
  | .test x y z =>
    let ⟨a,h⟩ := optimize x
    let ⟨b,k⟩ := optimize y
    let ⟨c,p⟩ := optimize z
    if eq : b = c then ⟨c,fun e => by simp [Expr.eval,k e,p e,eq]⟩
    else ⟨.test a b c,fun e => by rw [Expr.eval,h e,k e,p e,Expr.eval]⟩

private def render (param : Nat → String) : Expr → String
  | .num v => toString v.val
  | .arg i => param i
  | .add x y => "(" ++ render param x ++ " + " ++ render param y ++ ")"
  | .sub x y => "(" ++ render param x ++ " - " ++ render param y ++ ")"
  | .mul x y => "(" ++ render param x ++ " * " ++ render param y ++ ")"
  | .test x y z => "(if " ++ render param x ++ " == 0 { " ++ render param y ++
      " } else { " ++ render param z ++ " })"

/-- Emit a proposal, never a receipt. Use fresh parameter names after inlining. -/
def suggest (bytes : ByteArray) : Except String String := do
  let fs ← readAll bytes
  let names := fs.map Prod.fst
  let some stem := (List.range (names.length+1)).find? fun i =>
      !(names.any (·.startsWith s!"hc{i}_"))
    | throw "no fresh parameter prefix"
  let param := fun i => s!"hc{stem}_{i}"
  let decls := fs.map fun (name,fn) =>
    let args := (List.range fn.arity).map fun i => param i ++ ": felt252"
    "fn " ++ name ++ "(" ++ String.intercalate ", " args ++ ") -> felt252 { " ++
      render param (optimize fn.body).val ++ " }"
  return String.intercalate "\n" decls

end HairyCairoChecker.Source.Factor
