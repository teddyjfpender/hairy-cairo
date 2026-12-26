/-!
# Surface syntax of the Cairo fragment

Tokens, syntax trees, and `SourceUnit.toks`, which writes a tree back as tokens. A tree keeps
everything that its text shows except spaces and comments: parentheses, trailing commas, literal
spelling, `mut`, `ref`, semicolons and attributes. `toks` gives `none` for a tree that groups
operators in a way the text would not be read, so a tree with a wrong precedence has no text.

`toks` and the precedence table are trusted specification. The parser is not: `Reader.lean`
accepts a tree only if its `toks` are the tokens of the file. The levels and the rules for braces
follow `operators.rs` and `parser.rs` of `cairo-lang-parser` 2.22.0. See
docs/spec/20-cairo-source-semantics.md.
-/

namespace HairyCairoSpec.Cairo

/-- Why the reader gives no program. -/
inductive Refusal where
  /-- The text uses something outside the fragment. Cairo may accept it. -/
  | unsupported (what : String)
  /-- The text breaks a rule of Cairo. -/
  | invalid (what : String)
  /-- A cross-check inside the reader failed. -/
  | mismatch (what : String)
  deriving DecidableEq, Repr

/-- A token. Spaces and comments are not tokens. -/
inductive Token where
  /-- An identifier or keyword. -/
  | word (s : String)
  /-- A number with its prefix and suffix, as written. -/
  | num (s : String)
  /-- A short string with its quotes and suffix, as written. -/
  | chars (s : String)
  /-- Punctuation. -/
  | sym (s : String)
  deriving DecidableEq, Repr

/-- The text of a token. -/
def Token.text : Token → String
  | .word s | .num s | .chars s | .sym s => s

/-! ## Trees -/

/-- Words that cannot be names. The Cairo keyword for a foreign declaration is not in the list,
because the source lint of this repository reserves that word for a Lean attribute that no
module may use. `Elab.nameable` refuses every name that starts like it. -/
def keywords : List String :=
  ["as", "const", "false", "true", "type", "fn", "trait", "impl", "of", "mod", "struct",
    "enum", "let", "return", "match", "macro", "if", "loop", "continue", "break", "else", "while",
    "use", "implicits", "ref", "mut", "for", "nopanic", "pub", "_", "self", "Self", "super",
    "crate"]

/-- A type. -/
inductive TyS where
  /-- A name with type arguments. -/
  | name (x : String) (args : List TyS) (trail : Bool)
  /-- A tuple. `trail` records a comma after the last member. -/
  | tuple (ts : List TyS) (trail : Bool)

mutual
/-- A pattern. -/
inductive Pat where
  /-- `_`. -/
  | wild
  /-- A name, which may be a variant without a path. -/
  | bind (mutable : Bool) (x : String)
  /-- A tuple. -/
  | tuple (ps : List Pat) (trail : Bool)
  /-- A variant without payload. -/
  | variant (path : List String)
  /-- A variant with a payload pattern. -/
  | payload (path : List String) (p : Pat)
  /-- A struct. -/
  | struct (x : String) (fs : List PatField) (trail : Bool)
/-- A field of a struct pattern. -/
inductive PatField where
  /-- `x`. -/
  | short (x : String)
  /-- `x: p`. -/
  | full (x : String) (p : Pat)
end

mutual
/-- An expression. A block is a list of statements. -/
inductive Ex where
  /-- A number. -/
  | num (s : String)
  /-- A short string. -/
  | chars (s : String)
  /-- `true` or `false`. -/
  | flag (b : Bool)
  /-- A path without type arguments. -/
  | path (xs : List String)
  /-- A prefix operator. -/
  | un (op : String) (e : Ex)
  /-- An infix operator, including assignment. -/
  | bin (op : String) (a b : Ex)
  /-- Parentheses. -/
  | paren (e : Ex)
  /-- A tuple. -/
  | tuple (es : List Ex) (trail : Bool)
  /-- A call of a path. -/
  | call (f : List String) (args : List Arg) (trail : Bool)
  /-- A method call. -/
  | method (e : Ex) (m : String) (args : List Ex) (trail : Bool)
  /-- A field. -/
  | field (e : Ex) (x : String)
  /-- `e?`. -/
  | try (e : Ex)
  /-- A struct expression. -/
  | struct (x : String) (fs : List Init) (trail : Bool)
  /-- `array![..]`. -/
  | array (es : List Ex) (trail : Bool)
  /-- A block. -/
  | block (b : List Stmt)
  /-- `if` without `else`. -/
  | when (c : Cond) (a : List Stmt)
  /-- `if` with `else`. The second branch is a block or another `if`. -/
  | ite (c : Cond) (a : List Stmt) (b : Ex)
  /-- `match`. -/
  | mat (e : Ex) (arms : List Arm) (trail : Bool)
  /-- `loop`. -/
  | loop (b : List Stmt)
  /-- `while`. -/
  | while (c : Cond) (b : List Stmt)
/-- An argument of a call. -/
inductive Arg where
  /-- By value. -/
  | val (e : Ex)
  /-- `ref e`. -/
  | ref (e : Ex)
/-- A field of a struct expression. -/
inductive Init where
  /-- `x`. -/
  | short (x : String)
  /-- `x: e`. -/
  | full (x : String) (e : Ex)
  /-- `..e`. -/
  | rest (e : Ex)
/-- A condition of `if` or `while`. -/
inductive Cond where
  /-- An expression. -/
  | test (e : Ex)
  /-- `let p = e`. -/
  | bind (p : Pat) (e : Ex)
/-- An arm of `match`. -/
inductive Arm where
  /-- `p => e`. -/
  | mk (p : Pat) (e : Ex)
/-- A statement. -/
inductive Stmt where
  /-- `let p = e;`. -/
  | bind (p : Pat) (e : Ex)
  /-- `let p: t = e;`. -/
  | typed (p : Pat) (t : TyS) (e : Ex)
  /-- An expression, with or without a semicolon. -/
  | expr (e : Ex) (semi : Bool)
  /-- `return;`. -/
  | ret
  /-- `return e;`. -/
  | retVal (e : Ex)
  /-- `break;`. -/
  | brk
  /-- `break e;`. -/
  | brkVal (e : Ex)
  /-- `continue;`. -/
  | cont
end

/-- An attribute with plain words as arguments. -/
structure Attr where
  /-- The name. -/
  name : String
  /-- The arguments. Without any there are no parentheses. -/
  args : List String

/-- How a parameter is passed. -/
inductive Passing where
  /-- By value. -/
  | val
  /-- By value into a mutable variable. -/
  | mut
  /-- By reference. -/
  | ref
  deriving DecidableEq

/-- A parameter. -/
structure Param where
  /-- How it is passed. -/
  how : Passing
  /-- The name. -/
  name : String
  /-- The type. -/
  ty : TyS

/-- A top-level declaration. -/
inductive ItemS where
  /-- `use a::b;`. -/
  | use (path : List String)
  /-- `use a::{b, c};`. -/
  | useMany (path : List String) (names : List String) (trail : Bool)
  /-- A struct with its fields. -/
  | struct (attrs : List Attr) (name : String) (fields : List (String × TyS)) (trail : Bool)
  /-- An enum with its variants and payload types. -/
  | enum (attrs : List Attr) (name : String) (variants : List (String × Option TyS)) (trail : Bool)
  /-- A free function. Retain its visibility for the exact token round trip. -/
  | fn (exported : Bool) (attrs : List Attr) (name : String) (params : List Param) (trail : Bool) (out : Option TyS)
      (body : List Stmt)

/-- A file. -/
abbrev SourceUnit := List ItemS

/-! ## Precedence -/

/-- The level of an infix operator. A lower level binds more tightly. -/
def infixLevel (op : String) : Option Nat :=
  if op ∈ ["*", "/", "%"] then some 2
  else if op ∈ ["+", "-"] then some 3
  else if op = "&" then some 4
  else if op = "^" then some 5
  else if op = "|" then some 6
  else if op ∈ ["==", "!=", "<", ">", "<=", ">="] then some 7
  else if op = "&&" then some 8
  else if op = "||" then some 9
  else if op ∈ ["=", "+=", "-=", "*=", "/=", "%="] then some 11
  else none

/-- The tokens that continue an expression. A new statement cannot start with one of them after a
statement without a semicolon. -/
def continues (s : String) : Bool := (infixLevel s).isSome || s ∈ [".", "?", "[", "..", "..="]

/-- The level of an expression: 0 for one that needs no parentheses, 1 for a prefix operator. -/
def Ex.level : Ex → Nat
  | .un .. => 1
  | .bin op _ _ => (infixLevel op).getD 12
  | _ => 0

/-- The operands of an infix operator are read as a group of their own. Operators are left
associative, comparisons do not chain, and only a place-like operand can stand left of an
assignment. -/
def groups (op : String) (a b : Ex) : Bool :=
  match infixLevel op with
  | none => false
  | some p => decide (b.level < p) &&
      (if p = 7 then decide (a.level < 7) else if p = 11 then a.level == 0
        else decide (a.level ≤ p))

/-- An expression that ends in a block or starts with one, and so has no text in the head of an
`if`, `while` or `match`. Parentheses hide it. -/
def Ex.braced : Ex → Bool
  | .struct .. | .block _ | .when .. | .ite .. | .mat .. | .loop _ | .while .. => true
  | .un _ e | .method e _ _ _ | .field e _ | .try e => e.braced
  | .bin _ a b => a.braced || b.braced
  | _ => false

/-- An expression that can be a statement without a semicolon. -/
def Ex.blockLike : Ex → Bool
  | .block _ | .when .. | .ite .. | .mat .. | .loop _ | .while .. => true
  | _ => false

/-! ## Trees as tokens -/

/-- Tokens, or `none` for a tree without text. -/
abbrev Toks := Option (List Token)

/-- Punctuation. -/
def sy (s : String) : Toks := some [.sym s]
/-- A word. -/
def wd (s : String) : Toks := some [.word s]

/-- A name. A keyword is none, so a tree cannot hide `return (x)` in a call of `return`. -/
def nm (s : String) : Toks := if s ∈ keywords then none else wd s

/-- One piece of text after the other. -/
instance : Append Toks where
  append a b := match a, b with
    | some x, some y => some (List.append x y)
    | _, _ => none

/-- No text unless the test holds. -/
def need (b : Bool) (t : Toks) : Toks := if b then t else none

/-- Texts with commas between them, and one after the last if `trail`. -/
def commas : List Toks → Bool → Toks
  | [], trail => need (!trail) (some [])
  | [x], trail => if trail then x ++ sy "," else x
  | x :: xs, trail => x ++ sy "," ++ commas xs trail

/-- `a::b::c`. -/
def pathToks : List String → Toks
  | [] => none
  | [x] => nm x
  | x :: xs => nm x ++ sy "::" ++ pathToks xs

mutual
/-- The tokens of a type. -/
def TyS.toks : TyS → Toks
  | .name x ts trail =>
      if ts.isEmpty then need (!trail) (nm x)
      else nm x ++ sy "<" ++ commas (TyS.all ts) trail ++ sy ">"
  | .tuple ts trail =>
      need (ts.length != 1 || trail) (sy "(" ++ commas (TyS.all ts) trail ++ sy ")")
/-- The tokens of each type. -/
def TyS.all : List TyS → List Toks
  | [] => []
  | t :: ts => t.toks :: TyS.all ts
end

mutual
/-- The tokens of a pattern. -/
def Pat.toks : Pat → Toks
  | .wild => wd "_"
  | .bind m x => if m then wd "mut" ++ nm x else nm x
  | .tuple ps trail =>
      need (ps.length != 1 || trail) (sy "(" ++ commas (Pat.all ps) trail ++ sy ")")
  | .variant path => need (decide (2 ≤ path.length)) (pathToks path)
  | .payload path p => pathToks path ++ sy "(" ++ p.toks ++ sy ")"
  | .struct x fs trail => nm x ++ sy "{" ++ commas (PatField.all fs) trail ++ sy "}"
/-- The tokens of each pattern. -/
def Pat.all : List Pat → List Toks
  | [] => []
  | p :: ps => p.toks :: Pat.all ps
/-- The tokens of a field pattern. -/
def PatField.toks : PatField → Toks
  | .short x => nm x
  | .full x p => nm x ++ sy ":" ++ p.toks
/-- The tokens of each field pattern. -/
def PatField.all : List PatField → List Toks
  | [] => []
  | f :: fs => f.toks :: PatField.all fs
end

mutual
/-- The tokens of an expression. -/
def Ex.toks : Ex → Toks
  | .num s => some [.num s]
  | .chars s => some [.chars s]
  | .flag b => wd (if b then "true" else "false")
  | .path xs => pathToks xs
  | .un op e => need (decide (op ∈ ["-", "!"] ∧ e.level ≤ 1)) (sy op ++ e.toks)
  | .bin op a b => need (groups op a b) (a.toks ++ sy op ++ b.toks)
  | .paren e => sy "(" ++ e.toks ++ sy ")"
  | .tuple es trail =>
      need (es.length != 1 || trail) (sy "(" ++ commas (Ex.all es) trail ++ sy ")")
  | .call f args trail => pathToks f ++ sy "(" ++ commas (Arg.all args) trail ++ sy ")"
  | .method e m args trail => need (e.level == 0)
      (e.toks ++ sy "." ++ nm m ++ sy "(" ++ commas (Ex.all args) trail ++ sy ")")
  | .field e x => need (e.level == 0) (e.toks ++ sy "." ++ nm x)
  | .try e => need (e.level == 0) (e.toks ++ sy "?")
  | .struct x fs trail => nm x ++ sy "{" ++ commas (Init.all fs) trail ++ sy "}"
  | .array es trail => wd "array" ++ sy "!" ++ sy "[" ++ commas (Ex.all es) trail ++ sy "]"
  | .block b => sy "{" ++ Stmt.all b ++ sy "}"
  | .when c a => wd "if" ++ c.toks ++ sy "{" ++ Stmt.all a ++ sy "}"
  | .ite c a b =>
      need (match b with | .block _ | .when .. | .ite .. => true | _ => false)
        (wd "if" ++ c.toks ++ sy "{" ++ Stmt.all a ++ sy "}" ++ wd "else" ++ b.toks)
  | .mat e arms trail => need (!e.braced)
      (wd "match" ++ e.toks ++ sy "{" ++ commas (Arm.all arms) trail ++ sy "}")
  | .loop b => wd "loop" ++ sy "{" ++ Stmt.all b ++ sy "}"
  | .while c b => wd "while" ++ c.toks ++ sy "{" ++ Stmt.all b ++ sy "}"
/-- The tokens of each expression. -/
def Ex.all : List Ex → List Toks
  | [] => []
  | e :: es => e.toks :: Ex.all es
/-- The tokens of an argument. -/
def Arg.toks : Arg → Toks
  | .val e => e.toks
  | .ref e => wd "ref" ++ e.toks
/-- The tokens of each argument. -/
def Arg.all : List Arg → List Toks
  | [] => []
  | a :: as => a.toks :: Arg.all as
/-- The tokens of a field initialiser. -/
def Init.toks : Init → Toks
  | .short x => nm x
  | .full x e => nm x ++ sy ":" ++ e.toks
  | .rest e => sy ".." ++ e.toks
/-- The tokens of each field initialiser. -/
def Init.all : List Init → List Toks
  | [] => []
  | f :: fs => f.toks :: Init.all fs
/-- The tokens of a condition. In `let p = e`, `e` ends before `&&`. -/
def Cond.toks : Cond → Toks
  | .test e => need (!e.braced) e.toks
  | .bind p e => need (!e.braced && decide (e.level < 8)) (wd "let" ++ p.toks ++ sy "=" ++ e.toks)
/-- The tokens of an arm. -/
def Arm.toks : Arm → Toks
  | .mk p e => p.toks ++ sy "=>" ++ e.toks
/-- The tokens of each arm. -/
def Arm.all : List Arm → List Toks
  | [] => []
  | a :: as => a.toks :: Arm.all as
/-- The tokens of a statement. -/
def Stmt.toks : Stmt → Toks
  | .bind p e => wd "let" ++ p.toks ++ sy "=" ++ e.toks ++ sy ";"
  | .typed p t e => wd "let" ++ p.toks ++ sy ":" ++ t.toks ++ sy "=" ++ e.toks ++ sy ";"
  | .expr e semi => if semi then e.toks ++ sy ";" else e.toks
  | .ret => wd "return" ++ sy ";"
  | .retVal e => wd "return" ++ e.toks ++ sy ";"
  | .brk => wd "break" ++ sy ";"
  | .brkVal e => wd "break" ++ e.toks ++ sy ";"
  | .cont => wd "continue" ++ sy ";"
/-- The tokens of a list of statements. Without a semicolon only the last statement, or one that
ends in a block, can stand, and the next token must not continue it. -/
def Stmt.all : List Stmt → Toks
  | [] => some []
  | s :: ss =>
      let after := Stmt.all ss
      let joined := match s, after with
        | .expr _ false, some [] => false
        | .expr e false, some (.sym x :: _) => !e.blockLike || continues x
        | .expr e false, _ => !e.blockLike
        | _, _ => false
      need (!joined) (s.toks ++ after)
end

/-- The tokens of attributes. -/
def Attr.all : List Attr → Toks
  | [] => some []
  | ⟨x, args⟩ :: rest =>
      sy "#" ++ sy "[" ++ nm x ++
        (if args.isEmpty then some [] else sy "(" ++ commas (args.map nm) false ++ sy ")") ++
        sy "]" ++ Attr.all rest

/-- The tokens of a parameter. -/
def Param.toks (p : Param) : Toks :=
  (match p.how with | .val => some [] | .mut => wd "mut" | .ref => wd "ref") ++
    nm p.name ++ sy ":" ++ p.ty.toks

/-- The tokens of a declaration. -/
def ItemS.toks : ItemS → Toks
  | .use path => wd "use" ++ pathToks path ++ sy ";"
  | .useMany path names trail =>
      wd "use" ++ pathToks path ++ sy "::" ++ sy "{" ++ commas (names.map nm) trail ++ sy "}" ++
        sy ";"
  | .struct attrs x fs trail => Attr.all attrs ++ wd "struct" ++ nm x ++ sy "{" ++
      commas (fs.map fun f => nm f.1 ++ sy ":" ++ f.2.toks) trail ++ sy "}"
  | .enum attrs x vs trail => Attr.all attrs ++ wd "enum" ++ nm x ++ sy "{" ++
      commas (vs.map fun v => match v.2 with
        | none => nm v.1 | some t => nm v.1 ++ sy ":" ++ t.toks) trail ++ sy "}"
  | .fn exported attrs x ps trail out body =>
      Attr.all attrs ++ (if exported then wd "pub" else some []) ++ wd "fn" ++ nm x ++ sy "(" ++
      commas (ps.map Param.toks) trail ++ sy ")" ++
      (match out with | none => some [] | some t => sy "->" ++ t.toks) ++
      sy "{" ++ Stmt.all body ++ sy "}"

/-- The tokens of a file. -/
def SourceUnit.toks : SourceUnit → Toks
  | [] => some []
  | i :: is => i.toks ++ SourceUnit.toks is

end HairyCairoSpec.Cairo
