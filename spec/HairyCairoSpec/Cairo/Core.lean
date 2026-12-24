import HairyCairoSpec.Cairo.Primitive

/-!
# Core syntax of Cairo source

The front end resolves names, traits and methods and writes a program in this syntax. Variables
are slots, counted from the bottom of the frame: first the by-value parameters, then the `ref`
parameters, then one slot for each `let` and each `match` payload in scope. Type annotations
have no effect on a run; they let a checker work without inference. Trusted specification;
see docs/spec/20-cairo-source-semantics.md.
-/

namespace HairyCairoSpec.Cairo

/-- A variable, or a field reached from it. -/
structure Place where
  /-- The variable. -/
  slot : Nat
  /-- Field indices, outermost first. -/
  path : List Nat := []
  deriving DecidableEq, Repr

/-- Expressions. A statement is an expression, and a block is nested `letE` and `seq`. -/
inductive Expr where
  /-- A literal or constant. -/
  | lit (v : Val)
  /-- A variable, a field of one, or a snapshot of either. -/
  | place (p : Place)
  /-- A tuple. A place inside it is read when the tuple is needed, not when it is written. -/
  | tuple (es : List Expr)
  /-- A struct: field indices with their expressions, in the order the source writes them. Each
  field is read at once. Fields taken from `..base` come last. -/
  | struct (fields : List (Nat × Expr))
  /-- A corelib operation or an enum constructor. -/
  | prim (p : Prim) (es : List Expr)
  /-- A direct call: by-value arguments, and then the places passed by `ref`. -/
  | call (f : Nat) (args : List Expr) (refs : List Place)
  /-- `match` on an enum with payload types `ts`, and `if`. Each arm has one new slot for the
  payload, also when that is `()`. No arms means that the scrutinee has type `never`. -/
  | mat (ts : List Ty) (e : Expr) (arms : List Expr)
  /-- `let` of type `t`, with one new slot in `body`. -/
  | letE (t : Ty) (e body : Expr)
  /-- `a;` of type `t`, and then `b`. -/
  | seq (t : Ty) (a b : Expr)
  /-- Assignment, of type `()`. -/
  | assign (p : Place) (e : Expr)
  /-- `loop` whose `break` values have type `t`. -/
  | loop (t : Ty) (body : Expr)
  /-- `break`. -/
  | brk (e : Expr)
  /-- `continue`. -/
  | cont
  /-- `return`. -/
  | ret (e : Expr)

/-- `if c { a } else { b }`. The arms have one slot more than the source shows. -/
abbrev Expr.ite (c a b : Expr) : Expr := .mat [.unit, .unit] c [b, a]

/-- A function. -/
structure Decl where
  /-- Types of the by-value parameters. -/
  args : List Ty
  /-- Types of the `ref` parameters. -/
  refs : List Ty
  /-- The result type. -/
  out : Ty
  /-- The body. -/
  body : Expr
  /-- The unit itself declares the function, and it is not generic. Only such a function can
  start a run. -/
  entry : Bool := true
  /-- Upstream withdraws gas when the function starts, because it lies on a call cycle. -/
  site : Bool := false

/-- A program. A call names a function by its index. -/
abbrev Program := List Decl

/-- One run request. -/
structure Invocation where
  /-- The function. -/
  entry : Nat
  /-- By-value arguments. -/
  args : List Val := []
  /-- Values of the `ref` arguments before the call. -/
  refs : List Val := []
  /-- The gas budget. It is 0 in unmetered mode. -/
  gas : Nat := 0
  deriving DecidableEq

/-- Whether the program was compiled with automatic gas withdrawal. -/
inductive Mode where
  /-- No gas counter. -/
  | unmetered
  /-- With a gas counter. -/
  | metered
  deriving DecidableEq, Repr

/-- Budgets are below this bound, as in the runner's gas counter. -/
def gasLimit : Nat := 2 ^ 64

/-- The declared domain: every entry, every typed argument and every budget. It contains no
condition on how the run ends. -/
def Program.admits (P : Program) (m : Mode) (i : Invocation) : Bool :=
  match P[i.entry]? with
  | some d => d.entry && Ty.hasAll d.args i.args && Ty.hasAll d.refs i.refs &&
      (match m with | .unmetered => i.gas == 0 | .metered => decide (i.gas < gasLimit))
  | none => false

end HairyCairoSpec.Cairo
