import HairyCairoSpec.Source.SignedCast
import HairyCairoSpec.Source.Contract
import HairyCairoSpec.Sierra.Libfunc

/-! # Derived source programs: the integer fragment (`derived-int/v1`)

The integer core extends the felt fragment with signed and unsigned words,
Booleans, tuples and `Option`. Its signed operations are exactly the generic
signed laws of `SignedOps` and `SignedCast`, at any of the five widths. The
unsigned operations are ordinary arithmetic modulo `2^bits`:

* literals, checked against their type;
* `<`, `<=`, `==`, `!=` on words of one type;
* `if`/`else` on a Boolean, `match` and `if let` on an `Option`;
* `overflowing_add`/`overflowing_sub`, `wide_mul`, `into` (to felt252) and
  `try_into` (felt252 to a word);
* felt252 addition, calls of earlier declarations and `let` with a single
  name or a tuple pattern.

Every declaration, in source order, is an entry. A declaration whose body uses
a range-checked operation, directly or through a call, receives the implicit
range pointer as its first argument and returns it, advanced by the number of
range cells the operations consume, as its first result. The pointer starts at
the verifier-fixed `cursor`. The consumption of each signed operation is that of
`SignedOps` (`advance`, `consumption`). An unsigned order test or checked sum
consumes one cell, and an unsigned `try_into` the same as the signed one. A
wrong count could only make the checker refuse, because the pointer is part of
the observation; no compiler output is an input.

A unit the reader rejects, or one without declarations, is not admissible.
-/

namespace HairyCairoSpec.Source.Core.Int

open HairyCairoSpec.Source.SignedOps HairyCairoSpec.Math.Signed

/-- Word types: a signedness and a width. -/
inductive Word where
  /-- Signed, two's complement range. -/
  | i (w : Width)
  /-- Unsigned. -/
  | u (w : Width)
  deriving DecidableEq, Repr

/-- Least value of a word type. -/
def Word.lo : Word → Int
  | .i w => -(w.half : Int)
  | .u _ => 0

/-- One more than the greatest value of a word type. -/
def Word.hi : Word → Int
  | .i w => w.half
  | .u w => 2^w.bits

/-- `overflowing_add`/`overflowing_sub`: wrapped value, overflow flag and range cells. -/
def Word.overflowing (sub : Bool) (a b : Int) : Word → Int × Bool × Nat
  | .i w =>
    let r := HairyCairoSpec.Math.Signed.overflowing sub w.half a b
    (r.2, r.1 != .eq, advance w r.1)
  | .u w =>
    let z := arithmetic sub a b
    (z % 2^w.bits, decide (¬ (0 ≤ z ∧ z < 2^w.bits)), 1)

/-- `try_into` from felt252: the converted word and range cells. A signed target
reads the centered representative, an unsigned one the canonical one. -/
def Word.convert (a : Felt) : Word → Option Int × Nat
  | .i w => (converted w a, consumption w (fits w a))
  | .u w =>
    let ok := decide (a.val < 2^w.bits)
    (if ok then some (a.val : Int) else none, consumption w ok)

mutual
/-- Source types of the integer core. -/
inductive Ty where
  /-- The field. -/
  | felt
  /-- A signed or unsigned word. -/
  | int (w : Word)
  /-- `bool`. -/
  | bool
  /-- A tuple, in component order. -/
  | tuple (ts : Tys)
  /-- `Option<T>`. -/
  | option (t : Ty)

/-- A list of types (kept mutual so that equality is derivable). -/
inductive Tys where
  /-- No component. -/
  | nil
  /-- One more component. -/
  | cons (t : Ty) (ts : Tys)
end

deriving instance DecidableEq, Repr for Ty, Tys

instance : Inhabited Ty := ⟨.felt⟩

/-- Components in order. -/
def Tys.toList : Tys → List Ty
  | .nil => []
  | .cons t ts => t :: ts.toList

/-- From a list of components. -/
def Tys.ofList : List Ty → Tys
  | [] => .nil
  | t :: ts => .cons t (.ofList ts)

/-- The four comparison operators on words. -/
inductive Cmp where
  /-- `<`. -/
  | lt
  /-- `<=`. -/
  | le
  /-- `==`. -/
  | eq
  /-- `!=`. -/
  | ne
  deriving DecidableEq, Repr

mutual
/-- Resolved expressions. Variables are de Bruijn indices: 0 is the innermost
binding. Parameters are bound in order, so the last parameter is 0. -/
inductive Expr where
  /-- A literal of a field, word or Boolean type (0 or 1). -/
  | lit (t : Ty) (n : Int)
  /-- A bound variable. -/
  | var (i : Nat)
  /-- A tuple. -/
  | tuple (xs : Exprs)
  /-- Field addition. -/
  | add (x y : Expr)
  /-- A comparison of two words of one type. -/
  | cmp (op : Cmp) (x y : Expr)
  /-- `if c { t } else { e }`. -/
  | cond (c t e : Expr)
  /-- `overflowing_sub` when `sub`, else `overflowing_add`: `(word, overflowed)`. -/
  | ovf (sub : Bool) (x y : Expr)
  /-- `wide_mul` into the next width. -/
  | wide (x y : Expr)
  /-- `into` from a word to felt252. -/
  | into (x : Expr)
  /-- `try_into` from felt252 to `Option` of a word. -/
  | tryInto (w : Word) (x : Expr)
  /-- `match x { Some(v) => some, None => none }`; `some` binds `v` as 0. -/
  | opt (x some none : Expr)
  /-- A call of an earlier declaration. -/
  | call (f : Nat) (args : Exprs)
  /-- `let`: `n = 0` binds the value; `n > 0` destructures an `n`-tuple,
  binding its components in order. -/
  | bind (n : Nat) (x body : Expr)

/-- A list of expressions (kept mutual so that equality is derivable). -/
inductive Exprs where
  /-- No expression. -/
  | nil
  /-- One more expression. -/
  | cons (x : Expr) (xs : Exprs)
end

deriving instance DecidableEq, Repr for Expr, Exprs

instance : Inhabited Expr := ⟨.var 0⟩

/-- From a list of expressions. -/
def Exprs.ofList : List Expr → Exprs
  | [] => .nil
  | x :: xs => .cons x (.ofList xs)

/-- Source values. -/
inductive Val where
  /-- A field element. -/
  | felt (x : Felt)
  /-- A word with its type. -/
  | int (w : Word) (n : Int)
  /-- A Boolean. -/
  | bool (b : Bool)
  /-- A tuple. -/
  | tuple (vs : List Val)
  /-- An option. -/
  | opt (v : Option Val)
  deriving Inhabited

/-- The next width, for `wide_mul`. The product of two 128-bit words is outside the core. -/
def _root_.HairyCairoSpec.Source.SignedOps.Width.double : Width → Option Width
  | .i8 => some .i16
  | .i16 => some .i32
  | .i32 => some .i64
  | .i64 => some .i128
  | .i128 => none

/-- The next word type of the same signedness, for `wide_mul`. -/
def Word.double : Word → Option Word
  | .i w => w.double.map .i
  | .u w => w.double.map .u

/-- A semantic function: arguments in parameter order, value and range cells. -/
abbrev Fn := List Val → Option (Val × Nat)

/-- Range cells consumed by one comparison: one `diff` for an order test. -/
def Cmp.cost : Cmp → Nat
  | .lt | .le => 1
  | .eq | .ne => 0

/-- The comparison itself, on unencoded integers. -/
def Cmp.test (op : Cmp) (a b : Int) : Bool :=
  match op with
  | .lt => decide (a < b)
  | .le => decide (a ≤ b)
  | .eq => decide (a = b)
  | .ne => decide (a ≠ b)

/-- Literal admitted at its type. -/
def literal : Ty → Int → Option Val
  | .felt, n => some (.felt (Felt.ofInt n))
  | .int w, n => if w.lo ≤ n ∧ n < w.hi then some (.int w n) else none
  | .bool, n => if n = 0 then some (.bool false) else if n = 1 then some (.bool true) else none
  | _, _ => none

mutual
/-- Evaluation with the semantic functions of earlier declarations. -/
def eval (fs : List Fn) (env : List Val) : Expr → Option (Val × Nat)
  | .lit t n => (literal t n).map (·, 0)
  | .var i => env[i]?.map (·, 0)
  | .tuple xs => do
    let (vs, k) ← evalList fs env xs
    return (.tuple vs, k)
  | .add x y => do
    let (.felt a, k) ← eval fs env x | none
    let (.felt b, l) ← eval fs env y | none
    return (.felt (a + b), k + l)
  | .cmp op x y => do
    let (.int w a, k) ← eval fs env x | none
    let (.int w' b, l) ← eval fs env y | none
    if w = w' then return (.bool (op.test a b), k + l + op.cost) else none
  | .cond c t e => do
    let (.bool b, k) ← eval fs env c | none
    let (v, l) ← if b then eval fs env t else eval fs env e
    return (v, k + l)
  | .ovf sub x y => do
    let (.int w a, k) ← eval fs env x | none
    let (.int w' b, l) ← eval fs env y | none
    if w = w' then
      let r := w.overflowing sub a b
      return (.tuple [.int w r.1, .bool r.2.1], k + l + r.2.2)
    else none
  | .wide x y => do
    let (.int w a, k) ← eval fs env x | none
    let (.int w' b, l) ← eval fs env y | none
    let v ← w.double
    if w = w' then return (.int v (product a b), k + l) else none
  | .into x => do
    let (.int _ a, k) ← eval fs env x | none
    return (.felt (Felt.ofInt a), k)
  | .tryInto w x => do
    let (.felt a, k) ← eval fs env x | none
    return (.opt ((w.convert a).1.map (.int w)), k + (w.convert a).2)
  | .opt x s n => do
    let (.opt o, k) ← eval fs env x | none
    let (v, l) ← match o with
      | some v => eval fs (v :: env) s
      | none => eval fs env n
    return (v, k + l)
  | .call f args => do
    let (vs, k) ← evalList fs env args
    let g ← fs[f]?
    let (v, l) ← g vs
    return (v, k + l)
  | .bind n x body => do
    let (v, k) ← eval fs env x
    let env' ← match n, v with
      | 0, v => some (v :: env)
      | n+1, .tuple vs => if vs.length = n+1 then some (vs.reverse ++ env) else none
      | _, _ => none
    let (r, l) ← eval fs env' body
    return (r, k + l)

/-- Evaluate a list left to right. -/
def evalList (fs : List Fn) (env : List Val) : Exprs → Option (List Val × Nat)
  | .nil => some ([], 0)
  | .cons x xs => do
    let (v, k) ← eval fs env x
    let (vs, l) ← evalList fs env xs
    return (v :: vs, k + l)
end

mutual
/-- The expression uses a range-checked operation, directly or through a
call of a declaration marked in `ranged`. -/
def Expr.usesRange (ranged : List Bool) : Expr → Bool
  | .lit _ _ | .var _ => false
  | .tuple xs => Exprs.usesRange ranged xs
  | .add x y | .wide x y => x.usesRange ranged || y.usesRange ranged
  | .cmp op x y => op.cost != 0 || x.usesRange ranged || y.usesRange ranged
  | .cond c t e => c.usesRange ranged || t.usesRange ranged || e.usesRange ranged
  | .ovf _ _ _ | .tryInto _ _ => true
  | .into x => x.usesRange ranged
  | .opt x s n => x.usesRange ranged || s.usesRange ranged || n.usesRange ranged
  | .call f args => ranged.getD f false || Exprs.usesRange ranged args
  | .bind _ x body => x.usesRange ranged || body.usesRange ranged

/-- Some expression of the list uses a range-checked operation. -/
def Exprs.usesRange (ranged : List Bool) : Exprs → Bool
  | .nil => false
  | .cons x xs => x.usesRange ranged || Exprs.usesRange ranged xs
end

/-- A resolved declaration. -/
structure Function where
  /-- Parameter types, in order. -/
  params : List Ty
  /-- Return type. -/
  ret : Ty
  /-- Body; parameter `k` of `n` is variable `n - 1 - k`. -/
  body : Expr
  /-- The implicit range pointer is threaded through this declaration. -/
  ranged : Bool
  deriving DecidableEq

/-- Every resolved declaration of a unit, in source order. -/
abbrev Program := List (String × Function)

/-- The semantic function of each declaration, built in source order: a body
sees only earlier declarations. -/
def Program.fns (ds : Program) : List Fn :=
  ds.foldl (fun acc d => acc ++ [fun args => eval acc args.reverse d.2.body]) []

/-- Verifier-fixed address of the first range cell at every entry. -/
def cursor : Nat := 4096

/-- Flat encoding of a value as field cells. -/
def Val.cells : Val → List Felt
  | .felt x => [x]
  | .int _ n => [Felt.ofInt n]
  | .bool b => [if b then 1 else 0]
  | .tuple vs => (vs.attach.map fun ⟨v, _⟩ => v.cells).flatten
  | .opt (some v) => 0 :: v.cells
  | .opt none => [1]

/-- An argument value of a parameter type. Only flat scalar parameters are admitted. -/
def HasTy : Val → Ty → Prop
  | .felt _, .felt => True
  | .int w n, .int w' => w = w' ∧ w.lo ≤ n ∧ n < w.hi
  | _, _ => False

instance (v : Val) (t : Ty) : Decidable (HasTy v t) := by
  cases v <;> cases t <;> unfold HasTy <;> infer_instance

/-- Arguments of the parameter types, pairwise. -/
def Typed : List Val → List Ty → Prop
  | [], [] => True
  | v :: vs, t :: ts => HasTy v t ∧ Typed vs ts
  | _, _ => False

/-- Decide `Typed` by recursion. -/
def Typed.decide : (vs : List Val) → (ts : List Ty) → Decidable (Typed vs ts)
  | [], [] => isTrue trivial
  | [], _ :: _ => isFalse id
  | _ :: _, [] => isFalse id
  | v :: vs, t :: ts =>
    have : Decidable (Typed vs ts) := Typed.decide vs ts
    if h : HasTy v t ∧ Typed vs ts then isTrue h else isFalse h

instance (vs : List Val) (ts : List Ty) : Decidable (Typed vs ts) := Typed.decide vs ts

/-- A declaration exists at `entry` and receives arguments of its parameter types. -/
def Valid (ds : Program) (entry : Nat) (args : List Val) : Prop :=
  match ds[entry]? with
  | some d => Typed args d.2.params
  | none => False

instance (ds : Program) (entry : Nat) (args : List Val) : Decidable (Valid ds entry args) := by
  unfold Valid
  split <;> infer_instance

/-- Zero arguments of a declaration. -/
def Function.zeros (d : Function) : List Val := d.params.map fun t => match t with
  | .int w => .int w 0
  | _ => .felt 0

/-- Zero arguments of the first declaration. -/
def Program.zeros (ds : Program) : List Val := (ds.head?.map (·.2.zeros)).getD []

end HairyCairoSpec.Source.Core.Int
