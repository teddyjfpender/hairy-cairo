import HairyCairoSpec.Felt

/-! # Independent source meaning for pure, first-order field programs

The reader consumes the entire UTF-8 unit. Helpers are elaborated by capture-free
substitution of positional arguments. Only earlier declarations are in scope.
There is no overloading, ambient module environment, host or failure effect.
-/

namespace HairyCairoSpec.Source.FieldProgram

/-- The field fragment after resolving all local names and calls. -/
inductive Expr where
  /-- Canonical unsigned literal. -/
  | num (v : Felt)
  /-- Argument position in the enclosing definition. -/
  | arg (i : Nat)
  /-- Field addition. -/
  | add (x y : Expr)
  /-- Field subtraction. -/
  | sub (x y : Expr)
  /-- Field multiplication. -/
  | mul (x y : Expr)
  /-- Cairo equality with zero and both continuations. -/
  | test (x yes no : Expr)
  deriving DecidableEq

/-- Source evaluation has no dependency on either IR or the CASM evaluator. -/
def Expr.eval (e : Nat → Felt) : Expr → Felt
  | .num v => v
  | .arg i => e i
  | .add x y => x.eval e + y.eval e
  | .sub x y => x.eval e - y.eval e
  | .mul x y => x.eval e * y.eval e
  | .test x y z => if x.eval e = 0 then y.eval e else z.eval e

-- A short chain of duplicating calls can expand exponentially. Refuse before
-- substituting the next call or traversing an unbounded application tree.
private def fits : Nat → List Expr → Bool
  | _, [] => true
  | 0, _ => false
  | n+1, x :: xs =>
    match x with
    | .arg _ | .num _ => fits n xs
    | .add a b | .sub a b | .mul a b => fits n (a :: b :: xs)
    | .test a b c => fits n (a :: b :: c :: xs)

private def subst (args : List Expr) : Expr → Option Expr
  | .num v => some (.num v)
  | .arg i => args[i]?
  | .add x y => return .add (← subst args x) (← subst args y)
  | .sub x y => return .sub (← subst args x) (← subst args y)
  | .mul x y => return .mul (← subst args x) (← subst args y)
  | .test x y z => return .test (← subst args x) (← subst args y) (← subst args z)

/-- The closed declaration selected by the consumer. -/
structure Function where
  /-- Number of scalar parameters. -/
  arity : Nat
  /-- Fully resolved body. -/
  body : Expr

private abbrev Scope := List (String × Expr)
private abbrev Functions := List (String × Function)
private abbrev Parser := StateT (List String) (Except String)

private def flush (s : String) (a : List String) :=
  if s.isEmpty then a else s :: a

private def lex : List Char → String → List String → Bool → Except String (List String)
  | [], s, a, _ => .ok (flush s a).reverse
  | c :: cs, _, a, true => lex cs "" a (c != '\n')
  | '/' :: '/' :: cs, s, a, false => lex cs "" (flush s a) true
  | '-' :: '>' :: cs, s, a, false => lex cs "" ("->" :: flush s a) false
  | '!' :: '=' :: cs, s, a, false => lex cs "" ("!=" :: flush s a) false
  | '=' :: '=' :: cs, s, a, false => lex cs "" ("==" :: flush s a) false
  | c :: cs, s, a, false =>
    if c.isAlphanum || c == '_' then lex cs (s.push c) a false
    else if c.isWhitespace then lex cs "" (flush s a) false
    else if "#[](){},:;=+-*".toList.contains c then lex cs "" (String.singleton c :: flush s a) false
    else .error s!"unsupported character {c}"

private def peek : Parser String := do return (← get).headD ""

private def next : Parser String := do
  let t :: ts ← get | throw "unexpected end of source"
  set ts
  return t

private def eat (s : String) : Parser Bool := do
  if (← peek) != s then return false
  discard next
  return true

private def expect (s : String) : Parser Unit := do
  let t ← next
  unless t == s do throw s!"expected {s}, found {t}"

private def name : Parser String := do
  let t ← next
  unless t.toList.head?.any (·.isAlpha) && !["fn","const","struct","enum","mod","impl","of",
      "pub","use","ref","mut","let","as","if","macro","else","trait","type","ex" ++ "tern",
      "true","false","match","loop","while","for","return","in","break","continue","implicits",
      "nopanic","super","self","Self","crate","core","felt252","bool"].contains t do
    throw s!"unsupported identifier {t}"
  return t

private def items {α : Type} (item : Parser α) : Parser (List α) := do
  expect "("
  let mut args := []
  for _ in [:(← get).length+1] do
    if ← eat ")" then return args.reverse
    args := (← item) :: args
    if !(← eat ",") then
      expect ")"
      return args.reverse
  throw "unterminated argument list"

private def precedence : String → Nat
  | "*" => 2
  | "+" | "-" => 1
  | _ => 0

private def expr (fs : Functions) : Nat → Scope → Nat → Parser Expr
  | 0, _, _ => throw "source nesting bound"
  | n+1, env, prec => do
    let mut x : Expr ← do
      if ← eat "(" then
        let y ← expr fs n env 1
        expect ")"
        pure y
      else if ← eat "if" then
        let c ← expr fs n env 1
        let ne ← eat "!="
        unless ne do expect "=="
        let rhs ← expr fs n env 1
        expect "{"
        let y ← expr fs n env 1
        expect "}"
        expect "else"
        expect "{"
        let z ← expr fs n env 1
        expect "}"
        let test := match rhs with
          | .num v => if v == 0 then c else Expr.sub c rhs
          | _ => Expr.sub c rhs
        pure (if ne then .test test z y else .test test y z)
      else if let some k := (← peek).toNat? then
        unless k < PRIME && toString k == (← peek) do throw "noncanonical field literal"
        discard next
        pure (.num (Felt.ofNat' k))
      else
        let id ← name
        if (← peek) == "(" then
          let some f := fs.lookup id | throw s!"unresolved callee {id}"
          let args ← items (expr fs n env 1)
          unless args.length == f.arity do throw s!"bad arity at {id}"
          let some y := subst args f.body | throw s!"invalid argument in {id}"
          unless fits 4096 [y] do throw s!"expansion bound at {id}"
          pure y
        else
          let some y := env.lookup id | throw s!"unresolved local {id}"
          pure y
    for _ in [:n+1] do
      let k := precedence (← peek)
      if k < prec then break
      let op ← next
      let y ← expr fs n env (k+1)
      x := if op == "*" then .mul x y else if op == "+" then .add x y else .sub x y
    unless fits 4096 [x] do throw "expression expansion bound"
    return x

private def program (fuel : Nat) : Parser Functions := do
  let mut fs : Functions := []
  for _ in [:fuel] do
    if (← get).isEmpty then break
    if ← eat "#" then
      for tok in ["[","inline","(","never",")","]"] do expect tok
    -- Top-level visibility is immaterial to calls inside this single file.
    discard <| eat "pub"
    expect "fn"
    let id ← name
    if (fs.lookup id).isSome then throw s!"duplicate function {id}"
    let params ← items do
      let a ← name
      expect ":"
      expect "felt252"
      return a
    expect "->"
    expect "felt252"
    expect "{"
    let mut env : Scope := []
    for (a,i) in params.zipIdx do
      if (env.lookup a).isSome || (fs.lookup a).isSome || a == id then throw s!"shadowed name {a}"
      env := (a,.arg i) :: env
    for _ in [:fuel] do
      if !(← eat "let") then break
      let a ← name
      if (env.lookup a).isSome || (fs.lookup a).isSome || a == id then throw s!"shadowed name {a}"
      expect "="
      let v ← expr fs fuel env 1
      expect ";"
      env := (a,v) :: env
    let body ← expr fs fuel env 1
    expect "}"
    fs := (id,⟨params.length,body⟩) :: fs
  return fs.reverse

/-- Resolve all declarations, in source order, before selecting any entry. -/
def readAll (bytes : ByteArray) : Except String (List (String × Function)) := do
  let some s := String.fromUTF8? bytes | throw "invalid UTF-8"
  let ts ← lex s.toList "" [] false
  unless ts.length ≤ 4096 do throw "source token bound"
  let (f,[]) ← (program (ts.length+1)).run ts | throw "trailing tokens"
  return f

/-- Parse one complete unit. Unsupported syntax and ambiguous bindings fail closed. -/
def read (bytes : ByteArray) (entry : String) : Except String Function := do
  let fs ← readAll bytes
  let some f := fs.lookup entry | throw s!"unknown entry {entry}"
  return f

end HairyCairoSpec.Source.FieldProgram
