import HairyCairoSpec.Source.Core.Int

/-! # Reader of the integer core

The reader consumes the entire UTF-8 unit and resolves every name. Typing is
bidirectional: a literal needs an expected type (a `let` annotation, a
parameter, a return type or the other side of an operator) and `into` and
`try_into` need their target from the context. Anything outside the fragment
of `Core.Int`, including an untyped literal, a method outside the table, a
method whose trait is not imported, a width mismatch or an unknown attribute,
is refused. Refusal is always sound; acceptance fixes the meaning.

Only earlier declarations are in scope, so there is no recursion. A local may
shadow an earlier local (de Bruijn resolution) but not a declaration.

A felt252 local declared by `let mut` may be updated by `x += e;`, and by an
`if`/`else` or `if let`/`else` statement whose two branches consist of such
updates of that one local. Both read as a new `let` of the same name. This is
exact because the local must be declared in the *same* block as the statement:
the new binding then has the scope of the old one, and no loop, closure or
reference can observe the difference. Every other assignment is refused.
-/

namespace HairyCairoSpec.Source.Core.Int

open HairyCairoSpec.Source.SignedOps

private abbrev Parser := StateT (List String) (Except String)

private def flush (s : String) (a : List String) := if s.isEmpty then a else s :: a

private def pairs : List (Char × Char × String) :=
  [('-', '>', "->"), ('=', '>', "=>"), ('=', '=', "=="), ('!', '=', "!="), ('<', '=', "<="),
   ('>', '=', ">="), (':', ':', "::"), ('+', '=', "+=")]

private def lex : List Char → String → List String → Bool → Except String (List String)
  | [], s, a, _ => .ok (flush s a).reverse
  | c :: cs, _, a, true => lex cs "" a (c != '\n')
  | '/' :: '/' :: cs, s, a, false => lex cs "" (flush s a) true
  | c :: d :: cs, s, a, false =>
    match pairs.find? (fun (x, y, _) => x == c && y == d) with
    | some (_, _, t) => lex cs "" (t :: flush s a) false
    | none =>
      if c.isAlphanum || c == '_' then lex (d :: cs) (s.push c) a false
      else if c.isWhitespace then lex (d :: cs) "" (flush s a) false
      else if "#[](){},:;=+-*<>.!".toList.contains c then
        lex (d :: cs) "" (String.singleton c :: flush s a) false
      else .error s!"unsupported character {c}"
  | [c], s, a, false =>
    if c.isAlphanum || c == '_' then .ok (flush (s.push c) a).reverse
    else if c.isWhitespace then .ok (flush s a).reverse
    else if "#[](){},:;=+-*<>.!".toList.contains c then .ok (String.singleton c :: flush s a).reverse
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

private def reserved : List String :=
  ["fn", "const", "struct", "enum", "mod", "impl", "of", "pub", "use", "ref", "mut", "let", "as",
   "if", "macro", "else", "trait", "type", "ex" ++ "tern", "true", "false", "match", "loop",
   "while", "for", "return", "in", "break", "continue", "implicits", "nopanic", "super", "self",
   "Self", "crate", "core", "felt252", "bool", "i8", "i16", "i32", "i64", "i128", "u8", "u16",
   "u32", "u64", "u128", "u256", "Option", "Some", "None", "panic", "assert"]

private def name : Parser String := do
  let t ← next
  unless t.toList.head?.any (fun c => c.isAlpha || c == '_') &&
      t.toList.all (fun c => c.isAlphanum || c == '_') && !reserved.contains t do
    throw s!"unsupported identifier {t}"
  return t

private def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Canonical decimal, or `0x` followed by hexadecimal digits. No suffix or separator. -/
def numeral (t : String) : Option Nat :=
  match t.toList with
  | '0' :: 'x' :: ds@(_ :: _) =>
    ds.foldlM (fun acc c => (hexDigit c).map (acc * 16 + ·)) 0
  | ds@(d :: _) =>
    if d.isDigit && ds.all Char.isDigit && (d != '0' || ds.length == 1) then t.toNat? else none
  | [] => none

/-- Surface syntax before name resolution and typing. -/
private inductive Surface where
  | num (n : Int)
  | bool (b : Bool)
  | name (s : String)
  | tuple (xs : List Surface)
  | bin (op : String) (x y : Surface)
  | call (f : String) (args : List Surface)
  | method (x : Surface) (m : String) (args : List Surface)
  | cond (c t e : Surface)
  | opt (x : Surface) (v : String) (some none : Surface)
  | block (lets : List (List String × Option Ty × Surface)) (tail : Surface)
  deriving Inhabited

private def ty : Nat → Parser Ty
  | 0 => throw "type nesting bound"
  | n+1 => do
    let t ← next
    match t with
    | "felt252" => return .felt
    | "i8" => return .int (.i .i8)
    | "i16" => return .int (.i .i16)
    | "i32" => return .int (.i .i32)
    | "i64" => return .int (.i .i64)
    | "i128" => return .int (.i .i128)
    | "u8" => return .int (.u .i8)
    | "u16" => return .int (.u .i16)
    | "u32" => return .int (.u .i32)
    | "u64" => return .int (.u .i64)
    | "u128" => return .int (.u .i128)
    | "bool" => return .bool
    | "Option" =>
      expect "<"
      let u ← ty n
      expect ">"
      return .option u
    | "(" =>
      let mut ts : List Ty := []
      let mut comma := false
      for _ in [:n+1] do
        if ← eat ")" then
          return if ts.length == 1 && !comma then ts.head! else .tuple (.ofList ts.reverse)
        ts := (← ty n) :: ts
        comma ← eat ","
        if !comma then
          expect ")"
          return if ts.length == 1 then ts.head! else .tuple (.ofList ts.reverse)
      throw "unterminated tuple type"
    | _ => throw s!"unsupported type {t}"

private def comparisons : List String := ["<", "<=", "==", "!=", ">", ">="]

/-- After `if`, the first brace outside parentheses opens a block that starts
with an update. The statement parser then rechecks every token. -/
private def updating : List String → Nat → Bool
  | "{" :: ts, 0 => ts[1]? == some "+="
  | "(" :: ts, d => updating ts (d + 1)
  | ")" :: ts, d => updating ts (d - 1)
  | _ :: ts, d => updating ts d
  | [], _ => false

/-- One reading of `x += e;`, as the value of a new `let` of `x`. -/
private abbrev Update := String × Surface

/-- The value of a local after a nonempty list of updates of it. -/
private def Update.join : List Update → Option Update
  | [] => none
  | (x, e) :: us =>
    if (us.map Prod.fst).all (· == x) then
      let es := e :: us.map Prod.snd
      some (x, .block (es.dropLast.map fun e => ([x], some .felt, e)) (es.getLast?.getD e))
    else none

mutual
private def expr : Nat → Parser Surface
  | 0 => throw "source nesting bound"
  | n+1 => do
    let x ← sum n
    if comparisons.contains (← peek) then
      let op ← next
      let y ← sum n
      if comparisons.contains (← peek) then throw "chained comparison"
      return .bin op x y
    return x

private def sum : Nat → Parser Surface
  | 0 => throw "source nesting bound"
  | n+1 => do
    let mut x ← chain n
    for _ in [:n+1] do
      if (← peek) == "+" then
        discard next
        x := .bin "+" x (← chain n)
      else if ["-", "*"].contains (← peek) then throw s!"unsupported operator {← peek}"
      else break
    return x

private def chain : Nat → Parser Surface
  | 0 => throw "source nesting bound"
  | n+1 => do
    let mut x ← primary n
    for _ in [:n+1] do
      if !(← eat ".") then break
      let m ← name
      x := .method x m (← items n)
    return x

private def items : Nat → Parser (List Surface)
  | 0 => throw "source nesting bound"
  | n+1 => do
    expect "("
    let mut args := []
    for _ in [:n+1] do
      if ← eat ")" then return args.reverse
      args := (← expr n) :: args
      if !(← eat ",") then
        expect ")"
        return args.reverse
    throw "unterminated argument list"

/-- `x += e;`. The caller checks that `x` is a mutable local of its block. -/
private def update : Nat → Parser Update
  | 0 => throw "source nesting bound"
  | n+1 => do
    let x ← name
    expect "+="
    let e ← expr n
    expect ";"
    return (x, .bin "+" (.name x) e)

/-- A braced nonempty list of updates of one local. -/
private def updateBlock : Nat → Parser Update
  | 0 => throw "source nesting bound"
  | n+1 => do
    expect "{"
    let mut us := []
    for _ in [:n+1] do
      if ← eat "}" then break
      us := (← update n) :: us
    let some u := Update.join us.reverse | throw "branch without updates of one local"
    return u

/-- The statement form of `if` and `if let`, after the keyword. -/
private def updateIf : Nat → Parser Update
  | 0 => throw "source nesting bound"
  | n+1 => do
    let bound ← if ← eat "let" then do
        expect "Some"
        expect "("
        let v ← name
        expect ")"
        expect "="
        pure (some v)
      else pure none
    let c ← expr n
    let (x, y) ← updateBlock n
    expect "else"
    let (x', z) ← updateBlock n
    unless x == x' do throw "branches update different locals"
    match bound with
    | none => return (x, .cond c y z)
    | some v =>
      if v == x then throw "update of an immutable pattern variable"
      return (x, .opt c v y z)

private def block : Nat → Parser Surface
  | 0 => throw "source nesting bound"
  | n+1 => do
    expect "{"
    let mut lets := []
    -- Mutable locals declared in this block and not shadowed since.
    let mut mutable : List String := []
    for _ in [:n+1] do
      let ts ← get
      let change ← if ts[1]? == some "+=" then some <$> update n
        else if ts.head? == some "if" && updating ts 0 then do
          discard next
          some <$> updateIf n
        else pure none
      if let some (x, e) := change then
        unless mutable.contains x do throw s!"update of {x}, not a mutable local of this block"
        lets := ([x], some .felt, e) :: lets
        continue
      if !(← eat "let") then break
      let mut_ ← eat "mut"
      let pat ← if ← eat "(" then do
          let mut xs := []
          for _ in [:n+1] do
            if ← eat ")" then break
            xs := (← name) :: xs
            if !(← eat ",") then
              expect ")"
              break
          if xs.length < 2 then throw "tuple pattern of fewer than two names"
          pure xs.reverse
        else pure [← name]
      let t ← if ← eat ":" then some <$> ty n else pure none
      expect "="
      let v ← expr n
      expect ";"
      if mut_ && pat.length != 1 then throw "mutable tuple pattern"
      mutable := mutable.filter (!pat.contains ·)
      if mut_ then mutable := pat ++ mutable
      lets := (pat, t, v) :: lets
    let tail ← expr n
    expect "}"
    return .block lets.reverse tail

private def primary : Nat → Parser Surface
  | 0 => throw "source nesting bound"
  | n+1 => do
    let t ← peek
    if t == "-" then
      discard next
      let some k := numeral (← next) | throw "negation of a non-literal"
      return .num (-(k : Int))
    if let some k := numeral t then
      discard next
      return .num k
    if t == "(" then
      discard next
      let mut xs := []
      let mut comma := false
      for _ in [:n+1] do
        if ← eat ")" then
          return if xs.length == 1 && !comma then xs.head! else .tuple xs.reverse
        xs := (← expr n) :: xs
        comma ← eat ","
        if !comma then
          expect ")"
          return if xs.length == 1 then xs.head! else .tuple xs.reverse
      throw "unterminated tuple"
    if t == "{" then return ← block n
    if ← eat "true" then return .bool true
    if ← eat "false" then return .bool false
    if ← eat "if" then
      if ← eat "let" then
        expect "Some"
        expect "("
        let v ← name
        expect ")"
        expect "="
        let x ← expr n
        let y ← block n
        expect "else"
        let z ← if (← peek) == "if" then primary n else block n
        return .opt x v y z
      let c ← expr n
      let y ← block n
      expect "else"
      let z ← if (← peek) == "if" then primary n else block n
      return .cond c y z
    if ← eat "match" then
      let x ← expr n
      expect "{"
      let mut some? : Option (String × Surface) := none
      let mut none? : Option Surface := none
      for _ in [:2] do
        if (← peek) == "}" then break
        if ← eat "Some" then
          expect "("
          let v ← name
          expect ")"
          expect "=>"
          if some?.isSome then throw "repeated match arm"
          some? := some (v, ← expr n)
        else
          expect "None"
          expect "=>"
          if none?.isSome then throw "repeated match arm"
          none? := some (← expr n)
        if !(← eat ",") then break
      expect "}"
      let (some (v, s), some z) := (some?, none?) | throw "non-exhaustive match"
      return .opt x v s z
    let id ← name
    if (← peek) == "(" then return .call id (← items n)
    return .name id
end

private structure Ctx where
  /-- Earlier declarations, in source order. -/
  decls : List (String × Function)
  /-- Imported traits. -/
  traits : List String

private def lookup (scope : List (String × Ty)) (s : String) : Option (Nat × Ty) :=
  match scope.findIdx? (·.1 == s) with
  | some i => scope[i]?.map fun (_, t) => (i, t)
  | none => none

private def cmpOf : String → Option Cmp
  | "<" => some .lt
  | "<=" => some .le
  | "==" => some .eq
  | "!=" => some .ne
  | _ => none

private def need (ctx : Ctx) (trait : String) : Except String Unit :=
  unless ctx.traits.contains trait do throw s!"method of {trait} without importing it"

mutual
private def check (ctx : Ctx) : Nat → List (String × Ty) → Surface → Ty → Except String Expr
  | 0, _, _, _ => throw "elaboration bound"
  | n+1, scope, e, t =>
    match e, t with
    | .bool b, .bool => return .lit .bool (if b then 1 else 0)
    | .num k, t => do
      if t == .bool then throw "integer literal as bool"
      if (literal t k).isNone then throw s!"literal {k} outside its type"
      if t == .felt && !(k.natAbs < PRIME) then throw "field literal out of range"
      return .lit t k
    | .bin "+" x y, .felt => return .add (← check ctx n scope x .felt) (← check ctx n scope y .felt)
    | .cond c x y, t =>
      return .cond (← check ctx n scope c .bool) (← check ctx n scope x t) (← check ctx n scope y t)
    | .opt x v s z, t => do
      let (a, .option u) ← infer ctx n scope x | throw "match on a non-option"
      return .opt a (← check ctx n ((v, u) :: scope) s t) (← check ctx n scope z t)
    | .method x "into" [], .felt => do
      let (a, .int _) ← infer ctx n scope x | throw "into from a non-word value"
      return .into a
    | .method x "try_into" [], .option (.int w) => return .tryInto w (← check ctx n scope x .felt)
    | .tuple xs, .tuple ts => do
      let ts := ts.toList
      unless xs.length == ts.length do throw "tuple arity"
      return .tuple (.ofList (← (xs.zip ts).mapM fun (x, u) => check ctx n scope x u))
    | .block lets tail, t => do
      let (scope', wrap) ← bindings ctx n scope lets
      return wrap (← check ctx n scope' tail t)
    | e, t => do
      let (a, u) ← infer ctx n scope e
      unless u == t do throw "type mismatch"
      return a

private def infer (ctx : Ctx) : Nat → List (String × Ty) → Surface → Except String (Expr × Ty)
  | 0, _, _ => throw "elaboration bound"
  | n+1, scope, e =>
    match e with
    | .name s => do
      let some (i, t) := lookup scope s | throw s!"unresolved local {s}"
      return (.var i, t)
    | .call f args => do
      let some j := ctx.decls.findIdx? (·.1 == f) | throw s!"unresolved callee {f}"
      let some (_, g) := ctx.decls[j]? | throw s!"unresolved callee {f}"
      unless args.length == g.params.length do throw s!"bad arity at {f}"
      let xs ← (args.zip g.params).mapM fun (x, u) => check ctx n scope x u
      return (.call j (.ofList xs), g.ret)
    | .method x m [y] => do
      let (a, .int w) ← infer ctx n scope x | throw s!"{m} on a non-word value"
      let b ← check ctx n scope y (.int w)
      match m with
      | "overflowing_add" => need ctx "OverflowingAdd"; return (.ovf false a b, .tuple (.ofList [.int w, .bool]))
      | "overflowing_sub" => need ctx "OverflowingSub"; return (.ovf true a b, .tuple (.ofList [.int w, .bool]))
      | "wide_mul" => do
        need ctx "WideMul"
        let some v := w.double | throw "no wider word type"
        return (.wide a b, .int v)
      | _ => throw s!"method {m} outside the table"
    | .method _ m _ => throw s!"method {m} outside the table or without a typed target"
    | .bin op x y => do
      let some c := cmpOf op | throw s!"unsupported operator {op}"
      let (a, .int w) ← infer ctx n scope x | throw "comparison of non-word values"
      return (.cmp c a (← check ctx n scope y (.int w)), .bool)
    | .cond c x y => do
      let a ← check ctx n scope c .bool
      let (b, t) ← infer ctx n scope x
      return (.cond a b (← check ctx n scope y t), t)
    | .opt x v s z => do
      let (a, .option u) ← infer ctx n scope x | throw "match on a non-option"
      let (b, t) ← infer ctx n ((v, u) :: scope) s
      return (.opt a b (← check ctx n scope z t), t)
    | .tuple xs => do
      let ys ← xs.mapM (infer ctx n scope)
      return (.tuple (.ofList (ys.map (·.1))), .tuple (.ofList (ys.map (·.2))))
    | .block lets tail => do
      let (scope', wrap) ← bindings ctx n scope lets
      let (a, t) ← infer ctx n scope' tail
      return (wrap a, t)
    | .bool b => return (.lit .bool (if b then 1 else 0), .bool)
    | .num _ => throw "literal without a type"

private def bindings (ctx : Ctx) : Nat → List (String × Ty) → List (List String × Option Ty × Surface) →
    Except String (List (String × Ty) × (Expr → Expr))
  | 0, _, _ => throw "elaboration bound"
  | _, scope, [] => return (scope, id)
  | n+1, scope, (pat, t?, v) :: rest => do
    for x in pat do
      if ctx.decls.any (·.1 == x) then throw s!"local {x} shadows a declaration"
    let (a, t) ← match t? with
      | some t => do pure (← check ctx n scope v t, t)
      | none => infer ctx n scope v
    let (k, scope') ← match pat, t with
      | [x], t => pure (0, (x, t) :: scope)
      | xs, .tuple ts => do
        let ts := ts.toList
        unless xs.length == ts.length do throw "tuple pattern arity"
        pure (xs.length, (xs.zip ts).reverse ++ scope)
      | _, _ => throw "tuple pattern on a non-tuple"
    let (inner, wrap) ← bindings ctx n scope' rest
    return (inner, fun body => .bind k a (wrap body))
end

private def flat : Ty → Bool
  | .felt | .int _ => true
  | _ => false

private def output : Ty → Bool
  | .felt | .int _ => true
  | .tuple ts => ts.toList.all fun t => match t with | .felt | .int _ => true | _ => false
  | _ => false

private def traitNames : List String := ["OverflowingAdd", "OverflowingSub", "WideMul"]

private def unit (fuel : Nat) : Parser Program := do
  let mut traits : List String := []
  for _ in [:fuel] do
    if !(← eat "use") then break
    for tok in ["core", "::", "num", "::", "traits", "::", "{"] do expect tok
    for _ in [:fuel] do
      let t ← next
      unless traitNames.contains t && !traits.contains t do throw s!"unsupported import {t}"
      traits := t :: traits
      if !(← eat ",") then break
      if (← peek) == "}" then break
    expect "}"
    expect ";"
  let mut ds : Program := []
  for _ in [:fuel] do
    if (← get).isEmpty then break
    if ← eat "#" then
      for tok in ["[", "inline", "(", "never", ")", "]"] do expect tok
    -- Top-level visibility is immaterial to calls inside this single file.
    discard <| eat "pub"
    expect "fn"
    let id ← name
    if ds.any (·.1 == id) then throw s!"duplicate function {id}"
    expect "("
    let mut params : List (String × Ty) := []
    for _ in [:fuel] do
      if ← eat ")" then break
      let a ← name
      if ds.any (·.1 == a) || a == id then throw s!"parameter {a} shadows a declaration"
      expect ":"
      let t ← ty fuel
      unless flat t do throw "parameter outside felt252 and words"
      params := (a, t) :: params
      if !(← eat ",") then
        expect ")"
        break
    expect "->"
    let ret ← ty fuel
    unless output ret do throw "return type outside felt252, words and their tuples"
    let ctx : Ctx := ⟨ds, traits⟩
    let b ← block fuel
    let body ← StateT.lift (check ctx fuel params b ret)
    let ranged := ds.map (·.2.ranged)
    ds := ds ++ [(id, ⟨params.reverse.map (·.2), ret, body, body.usesRange ranged⟩)]
  return ds

private def resolve (bytes : ByteArray) : Except String Program := do
  let some s := String.fromUTF8? bytes | throw "invalid UTF-8"
  let ts ← lex s.toList "" [] false
  unless ts.length ≤ 8192 do throw "source token bound"
  let (ds, []) ← (unit (ts.length + 1)).run ts | throw "trailing tokens"
  return ds

/-- Resolve all declarations, in source order. The unit has a first
declaration, and that declaration accepts zero arguments. -/
def read (bytes : ByteArray) : Except String Program :=
  match resolve bytes with
  | .error e => .error e
  | .ok ds => if Valid ds 0 ds.zeros then .ok ds else .error "no declaration with a valid input"

/-- An accepted unit can be entered. -/
theorem read_entry {bytes : ByteArray} {ds : Program} (h : read bytes = .ok ds) :
    Valid ds 0 ds.zeros := by
  unfold read at h
  split at h
  · cases h
  · split at h
    · cases h; assumption
    · cases h

end HairyCairoSpec.Source.Core.Int
