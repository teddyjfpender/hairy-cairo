import HairyCairoSpec.Cairo.Lexer

/-!
# Syntax trees of contract files

The declarations of a file with Starknet contracts, and `FileC.toks`, which writes a tree back as tokens.
Bodies are the statements of `Cairo/Surface.lean`. A name there cannot be the keyword `self`, so `mark` gives
that token another spelling that no text can have, in the file and in the tree alike.

As in the reader for programs, `toks` is trusted and the parser is not: a tree counts only if its tokens are
those of the file. A body that the parser cannot read stays in the tree as its tokens, and whoever uses it is
refused. See docs/spec/24-source-to-sierra.md, section 24.8.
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

/-- What a `use` names. -/
inductive Use where
  /-- `a::b`, or `a::b as c`. -/
  | one (path : List String) (as_ : Option String)
  /-- `a::{b, c::d}`. -/
  | group (path : List String) (uses : List Use) (trail : Bool)

/-- A generic parameter. -/
inductive Generic where
  /-- `T`. -/
  | type (name : String)
  /-- `impl X: a::T<S>`, or `+a::T<S>` without a name. -/
  | impl (name : Option String) (of_ : TyC)

/-- The body of a function. One that the parser cannot read stays as text, with the reason. -/
inductive Body where
  /-- Statements. -/
  | read (b : List Stmt)
  /-- Tokens in which every brace has its partner. -/
  | text (ts : List Token) (reason : Refusal)

/-- A member of a trait or an impl. -/
inductive Part where
  /-- A function. A trait can leave the body out. -/
  | fn (head : Head) (body : Option Body)
  /-- `const X: T = e;`. A trait can leave the value out. -/
  | const (name : String) (ty : TyC) (value : Option Ex)

/-- A declaration. -/
inductive ItemC where
  /-- `use ..;`. -/
  | use (tags : List Tag) (exported : Bool) (what : Use)
  /-- `const X: T = e;`. -/
  | const (tags : List Tag) (exported : Bool) (name : String) (ty : TyC) (value : Ex)
  /-- A struct. -/
  | struct (tags : List Tag) (exported : Bool) (name : String) (fields : List Member) (trail : Bool)
  /-- An enum. -/
  | enum (tags : List Tag) (exported : Bool) (name : String) (variants : List (List Tag × String × Option TyC))
      (trail : Bool)
  /-- A function. -/
  | fn (head : Head) (body : Body)
  /-- `trait X<..> { .. }`. -/
  | trait (tags : List Tag) (exported : Bool) (name : String) (generics : List Generic × Bool) (parts : List Part)
  /-- `impl X<..> of a::T<S> { .. }`. -/
  | impl (tags : List Tag) (exported : Bool) (name : String) (generics : List Generic × Bool) (of_ : TyC)
      (parts : List Part)
  /-- `impl X = a::T<S>;`. -/
  | alias (tags : List Tag) (exported : Bool) (name : String) (is_ : TyC)
  /-- `component!(path: a, storage: b, event: c);`. -/
  | component (args : List (String × List String)) (trail : Bool)
  /-- A module. -/
  | mod (tags : List Tag) (exported : Bool) (name : String) (items : List ItemC)
  /-- `mod x;`: a module in a file of its own. -/
  | file (tags : List Tag) (exported : Bool) (name : String)
  /-- A declaration that the parser cannot read, such as a generic function. Only its kind and its name have a
  meaning. `inner` is `pub(crate)`, and `rest` goes up to its end. -/
  | raw (tags : List Tag) (inner : Bool) (exported : Bool) (kind name : String) (rest : List Token) (reason : Refusal)

/-- A file. -/
abbrev FileC := List ItemC

/-! ## Trees as tokens -/

/-- A step of a path. It may be a keyword that names a module, but not `self`. -/
def pathWord (s : String) : Toks := if s ∈ ["super", "crate"] then wd s else need (s != me) (nm s)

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

/-- Every brace has its partner, after `n` open ones. So the text cannot leave the body that it stands in. -/
def balanced : Nat → List Token → Bool
  | n, [] => n = 0
  | n, .sym "{" :: ts => balanced (n + 1) ts
  | 0, .sym "}" :: _ => false
  | n + 1, .sym "}" :: ts => balanced n ts
  | n, _ :: ts => balanced n ts

/-- The words that begin a declaration with a name. -/
def kinds : List String := ["struct", "enum", "fn", "trait", "impl", "const", "mod", "type"]

/-- The tokens end where the declaration does: at the first `;` outside braces, or where the first braces close. So such a
text cannot hide the next declaration. -/
def ended : Nat → List Token → Bool
  | 0, [.sym ";"] | 1, [.sym "}"] => true
  | 0, .sym ";" :: _ | 0, .sym "}" :: _ | 1, .sym "}" :: _ | _, [] => false
  | n, .sym "{" :: ts => ended (n + 1) ts
  | n + 1, .sym "}" :: ts => ended n ts
  | n, _ :: ts => ended n ts

/-- The tokens of a body with its braces. -/
def Body.toks : Body → Toks
  | .read b => sy "{" ++ Stmt.all b ++ sy "}"
  | .text ts _ => sy "{" ++ need (balanced 0 ts) (some ts) ++ sy "}"

/-- The tokens of a value behind `=`. -/
def valueToks : Option Ex → Toks
  | none => some []
  | some e => sy "=" ++ e.toks

/-- The tokens of a member of a trait or an impl. -/
def Part.toks : Part → Toks
  | .fn h none => h.toks ++ sy ";"
  | .fn h (some b) => h.toks ++ b.toks
  | .const x t e => wd "const" ++ nm x ++ sy ":" ++ t.toks ++ valueToks e ++ sy ";"

/-- The tokens of a generic parameter. -/
def Generic.toks : Generic → Toks
  | .type x => nm x
  | .impl none t => sy "+" ++ t.toks
  | .impl (some x) t => wd "impl" ++ nm x ++ sy ":" ++ t.toks

/-- The tokens of generic parameters. Without any there are no brackets. -/
def genericsToks : List Generic × Bool → Toks
  | ([], trail) => need (!trail) (some [])
  | (gs, trail) => sy "<" ++ commas (gs.map Generic.toks) trail ++ sy ">"

mutual
/-- The tokens of what a `use` names. -/
def Use.toks : Use → Toks
  | .one path none => pathC path
  | .one path (some x) => pathC path ++ wd "as" ++ need (x != me) (nm x)
  | .group path us trail => pathC path ++ sy "::" ++ sy "{" ++ commas (Use.all us) trail ++ sy "}"
/-- The tokens of each of them. -/
def Use.all : List Use → List Toks
  | [] => []
  | u :: us => u.toks :: Use.all us
end

mutual
/-- The tokens of a declaration. -/
def ItemC.toks : ItemC → Toks
  | .use as e u => tagsToks as ++ pubToks e ++ wd "use" ++ u.toks ++ sy ";"
  | .const as e x t v => tagsToks as ++ pubToks e ++ wd "const" ++ nm x ++ sy ":" ++ t.toks ++ valueToks (some v) ++ sy ";"
  | .struct as e x fs trail => tagsToks as ++ pubToks e ++ wd "struct" ++ nm x ++ sy "{" ++
      commas (fs.map Member.toks) trail ++ sy "}"
  | .enum as e x vs trail => tagsToks as ++ pubToks e ++ wd "enum" ++ nm x ++ sy "{" ++
      commas (vs.map fun (bs, y, t) => tagsToks bs ++ nm y ++
        (match t with | none => some [] | some t => sy ":" ++ t.toks)) trail ++ sy "}"
  | .fn h b => h.toks ++ b.toks
  | .trait as e x gs ps => tagsToks as ++ pubToks e ++ wd "trait" ++ nm x ++ genericsToks gs ++ sy "{" ++
      joined (ps.map Part.toks) ++ sy "}"
  | .impl as e x gs t ps => tagsToks as ++ pubToks e ++ wd "impl" ++ nm x ++ genericsToks gs ++ wd "of" ++ t.toks ++
      sy "{" ++ joined (ps.map Part.toks) ++ sy "}"
  | .alias as e x t => tagsToks as ++ pubToks e ++ wd "impl" ++ nm x ++ sy "=" ++ t.toks ++ sy ";"
  | .component args trail => wd "component" ++ sy "!" ++ sy "(" ++
      commas (args.map fun a => nm a.1 ++ sy ":" ++ pathC a.2) trail ++ sy ")" ++ sy ";"
  | .mod as e x is => tagsToks as ++ pubToks e ++ wd "mod" ++ nm x ++ sy "{" ++ ItemC.all is ++ sy "}"
  | .file as e x => tagsToks as ++ pubToks e ++ wd "mod" ++ nm x ++ sy ";"
  | .raw as inner e k x ts _ => tagsToks as ++
      (if inner then need (!e) (wd "pub" ++ sy "(" ++ wd "crate" ++ sy ")") else pubToks e) ++
      need (k ∈ kinds && ended 0 ts) (wd k ++ nm x ++ some ts)
/-- The tokens of declarations. -/
def ItemC.all : List ItemC → Toks
  | [] => some []
  | i :: is => i.toks ++ ItemC.all is
end

/-- The tokens of a file. -/
def FileC.toks (f : FileC) : Toks := ItemC.all f

end HairyCairoSpec.Contract
