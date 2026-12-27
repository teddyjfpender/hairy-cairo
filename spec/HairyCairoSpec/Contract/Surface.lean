import HairyCairoSpec.Cairo.Lexer

/-!
# Syntax trees of contract files

The declarations of a file with Starknet contracts, and `FileC.toks`, which writes a tree back as tokens.
Bodies are the statements of `Cairo/Surface.lean`. A name there cannot be the keyword `self`, so `mark` gives
that token another spelling that no text can have, in the file and in the tree alike.

As in the reader for programs, `toks` is trusted and the parser is not: a tree counts only if its tokens are
those of the file. See docs/spec/24-source-to-sierra.md, section 24.8.
-/

namespace HairyCairoSpec.Contract

open HairyCairoSpec.Cairo

/-- The word that stands for `self`. The lexer makes no word with this character. -/
def me : String := "self$"

/-- Writes `self` as `me`. -/
def mark : Token → Token
  | .word "self" => .word me
  | t => t

/-- A type, with paths and snapshots. -/
inductive TyC where
  /-- `@t`. -/
  | snap (t : TyC)
  /-- `a::b<t, u>`. -/
  | path (xs : List String) (args : List TyC) (trail : Bool)
  /-- A tuple. -/
  | tuple (ts : List TyC) (trail : Bool)

/-- An attribute: `#[a::b(c, d::e)]`. -/
structure Tag where
  /-- The name. -/
  name : List String
  /-- The arguments. Without any there are no parentheses. -/
  args : List (List String)
  /-- A comma after the last argument. -/
  trail : Bool
  deriving DecidableEq

/-- A member of a struct or a parameter. -/
structure Member where
  /-- Attributes. -/
  tags : List Tag
  /-- `pub`. -/
  exported : Bool
  /-- `ref` or `mut`, for a parameter. -/
  how : Passing
  /-- The name. -/
  name : String
  /-- The type. -/
  ty : TyC

/-- The head of a function. -/
structure Head where
  /-- Attributes. -/
  tags : List Tag
  /-- `pub`. -/
  exported : Bool
  /-- The name. -/
  name : String
  /-- The parameters. -/
  params : List Member
  /-- A comma after the last one. -/
  trail : Bool
  /-- The result. -/
  out : Option TyC

/-- A declaration. -/
inductive ItemC where
  /-- `use a::b;`, or `use a::{b, c};` with the names. -/
  | use (exported : Bool) (path : List String) (names : Option (List String × Bool))
  /-- A struct. -/
  | struct (tags : List Tag) (exported : Bool) (name : String) (fields : List Member) (trail : Bool)
  /-- An enum. -/
  | enum (tags : List Tag) (exported : Bool) (name : String) (variants : List (List Tag × String × Option TyC))
      (trail : Bool)
  /-- A function. -/
  | fn (head : Head) (body : List Stmt)
  /-- `trait X<T> { .. }` with heads of functions. -/
  | trait (tags : List Tag) (exported : Bool) (name : String) (param : String) (fns : List Head)
  /-- `impl X of a::T<S> { .. }`. -/
  | impl (tags : List Tag) (exported : Bool) (name : String) (of_ : TyC) (fns : List (Head × List Stmt))
  /-- `impl X = a::T<S>;`. -/
  | alias (tags : List Tag) (exported : Bool) (name : String) (is_ : TyC)
  /-- `component!(path: a, storage: b, event: c);`. -/
  | component (args : List (String × List String)) (trail : Bool)
  /-- A module. -/
  | mod (tags : List Tag) (exported : Bool) (name : String) (items : List ItemC)

/-- A file. -/
abbrev FileC := List ItemC

/-! ## Trees as tokens -/

/-- A step of a path. It may be a keyword that names a module. -/
def pathWord (s : String) : Toks := if s ∈ ["super", "crate"] then wd s else nm s

/-- A path. -/
def pathC : List String → Toks
  | [] => none
  | [x] => pathWord x
  | x :: xs => pathWord x ++ sy "::" ++ pathC xs

mutual
/-- The tokens of a type. -/
def TyC.toks : TyC → Toks
  | .snap t => sy "@" ++ t.toks
  | .path xs ts trail =>
      if ts.isEmpty then need (!trail) (pathC xs)
      else pathC xs ++ sy "<" ++ commas (TyC.all ts) trail ++ sy ">"
  | .tuple ts trail => need (ts.length != 1 || trail) (sy "(" ++ commas (TyC.all ts) trail ++ sy ")")
/-- The tokens of each type. -/
def TyC.all : List TyC → List Toks
  | [] => []
  | t :: ts => t.toks :: TyC.all ts
end

/-- Texts one after the other. -/
def joined : List Toks → Toks
  | [] => some []
  | t :: ts => t ++ joined ts

/-- The tokens of an attribute. -/
def Tag.toks (a : Tag) : Toks :=
  sy "#" ++ sy "[" ++ pathC a.name ++
    (if a.args.isEmpty then need (!a.trail) (some []) else sy "(" ++ commas (a.args.map pathC) a.trail ++ sy ")") ++
    sy "]"

/-- The tokens of attributes. -/
def tagsToks (as : List Tag) : Toks := joined (as.map Tag.toks)

/-- `pub`, if it is there. -/
def pubToks (b : Bool) : Toks := if b then wd "pub" else some []

/-- The tokens of a member. -/
def Member.toks (m : Member) : Toks :=
  tagsToks m.tags ++ pubToks m.exported ++
    (match m.how with | .val => some [] | .mut => wd "mut" | .ref => wd "ref") ++ nm m.name ++ sy ":" ++ m.ty.toks

/-- The tokens of the head of a function. -/
def Head.toks (h : Head) : Toks :=
  tagsToks h.tags ++ pubToks h.exported ++ wd "fn" ++ nm h.name ++ sy "(" ++
    commas (h.params.map Member.toks) h.trail ++ sy ")" ++
    (match h.out with | none => some [] | some t => sy "->" ++ t.toks)

/-- The tokens of a function. -/
def fnToks (h : Head) (b : List Stmt) : Toks := h.toks ++ sy "{" ++ Stmt.all b ++ sy "}"

mutual
/-- The tokens of a declaration. -/
def ItemC.toks : ItemC → Toks
  | .use e path names => pubToks e ++ wd "use" ++ pathC path ++
      (match names with
        | none => some []
        | some (xs, trail) => sy "::" ++ sy "{" ++ commas (xs.map nm) trail ++ sy "}") ++ sy ";"
  | .struct as e x fs trail => tagsToks as ++ pubToks e ++ wd "struct" ++ nm x ++ sy "{" ++
      commas (fs.map Member.toks) trail ++ sy "}"
  | .enum as e x vs trail => tagsToks as ++ pubToks e ++ wd "enum" ++ nm x ++ sy "{" ++
      commas (vs.map fun (bs, y, t) => tagsToks bs ++ nm y ++
        (match t with | none => some [] | some t => sy ":" ++ t.toks)) trail ++ sy "}"
  | .fn h b => fnToks h b
  | .trait as e x t fs => tagsToks as ++ pubToks e ++ wd "trait" ++ nm x ++ sy "<" ++ nm t ++ sy ">" ++ sy "{" ++
      joined (fs.map fun h => h.toks ++ sy ";") ++ sy "}"
  | .impl as e x t fs => tagsToks as ++ pubToks e ++ wd "impl" ++ nm x ++ wd "of" ++ t.toks ++ sy "{" ++
      joined (fs.map fun f => fnToks f.1 f.2) ++ sy "}"
  | .alias as e x t => tagsToks as ++ pubToks e ++ wd "impl" ++ nm x ++ sy "=" ++ t.toks ++ sy ";"
  | .component args trail => wd "component" ++ sy "!" ++ sy "(" ++
      commas (args.map fun a => nm a.1 ++ sy ":" ++ pathC a.2) trail ++ sy ")" ++ sy ";"
  | .mod as e x is => tagsToks as ++ pubToks e ++ wd "mod" ++ nm x ++ sy "{" ++ ItemC.all is ++ sy "}"
/-- The tokens of declarations. -/
def ItemC.all : List ItemC → Toks
  | [] => some []
  | i :: is => i.toks ++ ItemC.all is
end

/-- The tokens of a file. -/
def FileC.toks (f : FileC) : Toks := ItemC.all f

end HairyCairoSpec.Contract
