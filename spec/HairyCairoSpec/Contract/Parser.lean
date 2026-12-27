import HairyCairoSpec.Cairo.Parser
import HairyCairoSpec.Contract.Surface

/-!
# Parser of contract files

From tokens to the trees of `Contract/Surface.lean`. **It is not trusted**: `Contract/Reader.lean` compares the
tokens of the tree with those of the file. The number in each function is fuel.
-/

namespace HairyCairoSpec.Contract.Parser

open HairyCairoSpec.Cairo
open HairyCairoSpec.Cairo.Parser (P unsupported peek skip eat expect name list)

/-- A step of a path. -/
def step : P String := do
  let s ← peek
  if s = "super" ∨ s = "crate" then skip; return s
  name

/-- A path. It stops before `::{`, `::<` and gives `true` then. -/
def path : Nat → P (List String × Bool)
  | 0 => unsupported "a path that is too long"
  | n + 1 => do
      let x ← step
      if ← eat "::" then
        if (← peek) = "{" ∨ (← peek) = "<" then return ([x], true)
        let (xs, more) ← path n
        return (x :: xs, more)
      return ([x], false)

/-- A path without a group behind it. -/
def plain (n : Nat) : P (List String) := do
  let (xs, more) ← path n
  if more then unsupported "`::` before a group"
  return xs

/-- A type. -/
def type : Nat → P TyC
  | 0 => unsupported "a type that is too deep"
  | n + 1 => do
      if ← eat "@" then return .snap (← type n)
      if ← eat "(" then
        let (ts, trail) ← list ")" (type n) n
        return .tuple ts trail
      if (← peek) = "[" then unsupported "fixed-size array type"
      let xs ← plain n
      if ← eat "<" then
        let (ts, trail) ← list ">" (type n) n
        if ts.isEmpty then unsupported "empty type arguments"
        return .path xs ts trail
      return .path xs [] false

/-- Attributes. -/
def tags : Nat → P (List Tag)
  | 0 => unsupported "too many attributes"
  | n + 1 => do
      unless ← eat "#" do return []
      expect "["
      let x ← plain n
      let (args, trail) ← if ← eat "(" then list ")" (plain n) n else pure ([], false)
      if ← eat ":" then unsupported "named attribute argument"
      expect "]"
      return ⟨x, args, trail⟩ :: (← tags n)

/-- A member or a parameter. -/
def member (n : Nat) : P Member := do
  let as ← tags n
  let e ← eat "pub"
  let how ← if ← eat "mut" then pure Passing.mut else if ← eat "ref" then pure .ref else pure .val
  let x ← name
  expect ":"
  return ⟨as, e, how, x, ← type n⟩

/-- What a `use` names. -/
def use : Nat → P Use
  | 0 => unsupported "a `use` that is too deep"
  | n + 1 => do
      let (xs, more) ← path n
      if more then
        expect "{"
        let (us, trail) ← list "}" (use n) n
        return .group xs us trail
      return .one xs (← if ← eat "as" then some <$> name else pure none)

/-- Generic parameters, if there are any. -/
def generics (n : Nat) : P (List Generic × Bool) := do
  unless ← eat "<" do return ([], false)
  let (gs, trail) ← list ">" (do
    if ← eat "+" then return .impl none (← type n)
    if ← eat "impl" then
      let x ← name
      expect ":"
      return .impl (some x) (← type n)
    if (← peek) ∈ ["const", "-"] then unsupported s!"generic parameter with `{← peek}`"
    return .type (← name)) n
  if gs.isEmpty then unsupported "empty generic parameters"
  return (gs, trail)

/-- The tokens up to the brace that closes a body. -/
def upTo : Nat → List Token → Option (List Token × List Token)
  | _, [] => none
  | 0, .sym "}" :: ts => some ([], ts)
  | n, t :: ts =>
      let n := match t with | .sym "{" => n + 1 | .sym "}" => n - 1 | _ => n
      (upTo n ts).map fun (a, b) => (t :: a, b)

/-- A body. One that the parser cannot read stays as text. -/
def body (n : Nat) : P Body := fun ts =>
  match Cairo.Parser.body n ts with
  | .ok (b, rest) => .ok (.read b, rest)
  | .error e => match ts with
    | .sym "{" :: ts => match upTo 0 ts with
      | some (a, rest) => .ok (.text a e, rest)
      | none => .error e
    | _ => .error e

/-- The rest of the head of a function after `fn`. -/
def head (n : Nat) (as : List Tag) (e : Bool) : P Head := do
  let x ← name
  if (← peek) = "<" then unsupported "generic function"
  expect "("
  let (ps, trail) ← list ")" (member n) n
  let out ← if ← eat "->" then some <$> type n else pure none
  if (← peek) = "implicits" ∨ (← peek) = "nopanic" then unsupported s!"`{← peek}`"
  return ⟨as, e, x, ps, trail, out⟩

/-- Items up to `}`. -/
def braced {α : Type} (item : P α) : Nat → P (List α)
  | 0 => unsupported "a list that is too long"
  | n + 1 => do
      if ← eat "}" then return []
      let x ← item
      return x :: (← braced item n)

/-- A constant after `const`: name, type and value. -/
def constant (n : Nat) : P (String × TyC × Option Ex) := do
  let x ← name
  expect ":"
  let t ← type n
  let e ← if ← eat "=" then some <$> Cairo.Parser.expr n 100 true else pure none
  expect ";"
  return (x, t, e)

/-- A member of a trait or an impl. -/
def part (n : Nat) : P Part := do
  let as ← tags n
  if (← peek) = "const" ∧ as.isEmpty then
    skip
    let (x, t, e) ← constant n
    return .const x t e
  expect "fn"
  let h ← head n as false
  if ← eat ";" then return .fn h none
  return .fn h (some (← body n))

/-- The tokens up to the end of a declaration, `n` braces deep. -/
def toEnd : Nat → List Token → Option (List Token × List Token)
  | _, [] => none
  | 0, .sym ";" :: ts => some ([.sym ";"], ts)
  | 1, .sym "}" :: ts => some ([.sym "}"], ts)
  | n, t :: ts =>
      let n := match t with | .sym "{" => n + 1 | .sym "}" => n - 1 | _ => n
      (toEnd n ts).map fun (a, b) => (t :: a, b)

/-- A declaration as text. -/
def raw (n : Nat) (e : Refusal) : P ItemC := do
  let as ← tags n
  let shown ← eat "pub"
  let inner ← if shown then eat "(" else pure false
  if inner then expect "crate"; expect ")"
  let k ← peek
  unless k ∈ kinds do throw e
  skip
  let x ← name
  match toEnd 0 (← get) with
  | some (ts, rest) => set rest; return .raw as inner (shown && !inner) k x ts e
  | none => throw e

/-- A declaration, or its text if the parser cannot read it. -/
def orRaw (n : Nat) (read : P ItemC) : P ItemC := fun ts =>
  match read ts with
  | .ok r => .ok r
  | .error e => raw n e ts

/-- One declaration. -/
def item : Nat → P ItemC
  | 0 => unsupported "a module that is too deep"
  | n + 1 => orRaw n do
      let as ← tags n
      let e ← eat "pub"
      if (← peek) = "(" then unsupported "scoped visibility"
      match ← peek with
      | "use" =>
          skip
          let u ← use n
          expect ";"
          return .use as e u
      | "const" =>
          skip
          let (x, t, some v) ← constant n | unsupported "a constant without a value"
          return .const as e x t v
      | "struct" =>
          skip
          let x ← name
          if (← peek) = "<" then unsupported "generic struct"
          expect "{"
          let (fs, trail) ← list "}" (member n) n
          return .struct as e x fs trail
      | "enum" =>
          skip
          let x ← name
          if (← peek) = "<" then unsupported "generic enum"
          expect "{"
          let (vs, trail) ← list "}" (do
            let bs ← tags n
            let y ← name
            return (bs, y, ← if ← eat ":" then some <$> type n else pure none)) n
          return .enum as e x vs trail
      | "fn" =>
          skip
          let h ← head n as e
          return .fn h (← body n)
      | "trait" =>
          skip
          let x ← name
          let gs ← generics n
          expect "{"
          return .trait as e x gs (← braced (part n) n)
      | "impl" =>
          skip
          let x ← name
          if ← eat "=" then
            let t ← type n
            expect ";"
            return .alias as e x t
          let gs ← generics n
          expect "of"
          let t ← type n
          if (← peek) = ";" then unsupported "an impl without a body"
          expect "{"
          return .impl as e x gs t (← braced (part n) n)
      | "component" =>
          skip
          expect "!"
          if e then unsupported "`pub` before a macro"
          if let a :: _ := as then unsupported s!"attribute `{"::".intercalate a.name}` on a macro"
          expect "("
          let (xs, trail) ← list ")" (do let x ← name; expect ":"; return (x, ← plain n)) n
          expect ";"
          return .component xs trail
      | "mod" =>
          skip
          let x ← name
          if ← eat ";" then return .file as e x
          expect "{"
          return .mod as e x (← braced (item n) n)
      | other => unsupported s!"`{other}` declaration"

/-- Declarations up to the end of the file. -/
def items (m : Nat) : Nat → P FileC
  | 0 => unsupported "a file that is too long"
  | n + 1 => do
      if (← get).isEmpty then return []
      let i ← item m
      return i :: (← items m n)

/-- The tree of a file. -/
def parse (ts : List Token) : Except Refusal FileC := do
  let n := 4 * ts.length + 8
  let (u, rest) ← items n n ts
  if rest.isEmpty then .ok u else .error (.mismatch "tokens after the last declaration")

end HairyCairoSpec.Contract.Parser
