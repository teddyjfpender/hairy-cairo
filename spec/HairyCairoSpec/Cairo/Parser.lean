import HairyCairoSpec.Cairo.Lexer

/-!
# Parser of the Cairo fragment

A recursive descent parser from tokens to the trees of `Surface.lean`. **It is not trusted.**
`Reader.lean` writes the tree back as tokens and compares them with the tokens of the file, so a
wrong tree is refused whatever this module does. Its own duty is to name what it does not know.
The number in each function is fuel; the number of tokens bounds the depth.
-/

namespace HairyCairoSpec.Cairo.Parser

/-- A parser. The state holds the tokens that are left. -/
abbrev P := StateT (List Token) (Except Refusal)

/-- Refuses a construct by name. -/
def unsupported {α : Type} (what : String) : P α := throw (.unsupported what)

/-- The next token as text. The end of the file is the empty text. -/
def peek : P String := do return match ← get with | [] => "" | t :: _ => t.text

/-- Drops one token. -/
def skip : P Unit := modify (·.drop 1)

/-- Drops the next token if its text is `s`. -/
def eat (s : String) : P Bool := do
  if (← peek) = s then skip; return true
  return false

/-- Drops the next token, which must be `s`. -/
def expect (s : String) : P Unit := do
  unless ← eat s do
    unsupported s!"`{← peek}` where `{s}` was expected"

/-- A name. -/
def name : P String := do
  match ← get with
  | .word s :: _ => if s ∈ keywords then unsupported s!"`{s}`" else skip; return s
  | [] => unsupported "the end of the file inside a declaration"
  | t :: _ => unsupported s!"`{t.text}`"

/-- Items separated by commas up to `stop`, and whether a comma is last. -/
def list {α : Type} (stop : String) (item : P α) : Nat → P (List α × Bool)
  | 0 => unsupported "a list that is too long"
  | n + 1 => do
      if ← eat stop then return ([], false)
      let x ← item
      if ← eat "," then
        if ← eat stop then return ([x], true)
        let (xs, trail) ← list stop item n
        return (x :: xs, trail)
      expect stop
      return ([x], false)

/-- `a::b::c`, or `a::b::` with `true` if an opening brace follows. -/
def path : Nat → P (List String × Bool)
  | 0 => unsupported "a path that is too long"
  | n + 1 => do
      let x ← name
      if ← eat "::" then
        if (← peek) = "{" then return ([x], true)
        if (← peek) = "<" then unsupported "explicit type arguments"
        let (xs, brace) ← path n
        return (x :: xs, brace)
      return ([x], false)

/-- A path without a brace. -/
def plainPath (n : Nat) : P (List String) := do
  let (xs, brace) ← path n
  if brace then unsupported "`::{`"
  return xs

/-- A type. -/
def type : Nat → P TyS
  | 0 => unsupported "a type that is too deep"
  | n + 1 => do
      if ← eat "(" then
        let (ts, trail) ← list ")" (type n) n
        return .tuple ts trail
      if (← peek) = "@" then unsupported "snapshot type"
      if (← peek) = "[" then unsupported "fixed-size array type"
      let x ← name
      if (← peek) = "::" then unsupported "path in a type"
      if ← eat "<" then
        let (ts, trail) ← list ">" (type n) n
        if ts.isEmpty then unsupported "empty type arguments"
        return .name x ts trail
      return .name x [] false

/-- A pattern. -/
def pattern : Nat → P Pat
  | 0 => unsupported "a pattern that is too deep"
  | n + 1 => do
      if ← eat "_" then return .wild
      if ← eat "mut" then return .bind true (← name)
      if ← eat "(" then
        let (ps, trail) ← list ")" (pattern n) n
        return .tuple ps trail
      match ← get with
      | .num _ :: _ | .chars _ :: _ | .word "true" :: _ | .word "false" :: _ =>
          unsupported "literal pattern"
      | _ => pure ()
      let xs ← plainPath n
      if ← eat "(" then
        let p ← pattern n
        expect ")"
        return .payload xs p
      match xs with
      | [x] =>
          if ← eat "{" then
            let (fs, trail) ← list "}" (do
              if (← peek) = ".." then unsupported "`..` in a pattern"
              let y ← name
              if ← eat ":" then return PatField.full y (← pattern n)
              return .short y) n
            return .struct x fs trail
          return .bind false x
      | _ => return .variant xs

/-- The binding strength of a token that continues an expression, as in `infixLevel`. -/
def strength (s : String) : Option Nat :=
  if s = "." ∨ s = "?" ∨ s = "[" then some 0 else infixLevel s

mutual
/-- An expression whose operators all have a level below `limit`. Without `brace` it cannot
contain a block or a struct outside parentheses. -/
def expr (n : Nat) (limit : Nat) (brace : Bool) : P Ex :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do more n limit brace (← prefixed n brace)
/-- The operators after an expression. -/
def more (n : Nat) (limit : Nat) (brace : Bool) (a : Ex) : P Ex :=
  match n with
  | 0 => unsupported "an expression that is too long"
  | n + 1 => do
      match ← get with
      | .sym op :: _ => match strength op with
          | none => if op = ".." ∨ op = "..=" then unsupported "range" else return a
          | some p =>
              if limit ≤ p then return a
              skip
              if op = "?" then more n limit brace (.try a)
              else if op = "[" then unsupported "indexing"
              else if op = "." then
                let x ← name
                if ← eat "(" then
                  let (es, trail) ← list ")" (expr n 100 true) n
                  more n limit brace (.method a x es trail)
                else more n limit brace (.field a x)
              else more n limit brace (.bin op a (← expr n p brace))
      | _ => return a
/-- An expression with its prefix operators. -/
def prefixed (n : Nat) (brace : Bool) : P Ex :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      let op ← peek
      if op = "-" ∨ op = "!" then skip; return .un op (← expr n 1 brace)
      if op = "@" then unsupported "snapshot"
      if op = "*" then unsupported "`*` on a snapshot"
      if op = "&" ∨ op = "~" then unsupported s!"prefix `{op}`"
      if op = "|" ∨ op = "||" then unsupported "closure"
      if op = "[" then unsupported "fixed-size array"
      atom n brace
/-- An expression without operators around it. -/
def atom (n : Nat) (brace : Bool) : P Ex :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      match ← get with
      | .num s :: _ => skip; return .num s
      | .chars s :: _ => skip; return .chars s
      | _ => pure ()
      if ← eat "true" then return .flag true
      if ← eat "false" then return .flag false
      if ← eat "(" then
        let (es, trail) ← list ")" (expr n 100 true) n
        return match es, trail with | [e], false => .paren e | _, _ => .tuple es trail
      if brace then
        if (← peek) = "{" then return .block (← body n)
        if (← peek) = "if" then return ← choice n
        if ← eat "loop" then return .loop (← body n)
        if ← eat "while" then return .while (← condition n) (← body n)
        if ← eat "match" then
          let e ← expr n 100 false
          expect "{"
          let (arms, trail) ← list "}" (arm n) n
          return .mat e arms trail
      let xs ← plainPath n
      if ← eat "(" then
        let (as, trail) ← list ")" (argument n) n
        return .call xs as trail
      if ← eat "!" then
        unless xs = ["array"] do unsupported s!"macro `{"::".intercalate xs}!`"
        expect "["
        let (es, trail) ← list "]" (expr n 100 true) n
        return .array es trail
      match xs, brace, ← peek with
      | [x], true, "{" =>
          skip
          let (fs, trail) ← list "}" (field n) n
          return .struct x fs trail
      | _, _, _ => return .path xs
/-- An argument. -/
def argument (n : Nat) : P Arg :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      if ← eat "ref" then return .ref (← expr n 100 true)
      let e ← expr n 100 true
      if (← peek) = ":" then unsupported "named argument"
      return .val e
/-- A field of a struct expression. -/
def field (n : Nat) : P Init :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      if ← eat ".." then return .rest (← expr n 100 true)
      let x ← name
      if ← eat ":" then return .full x (← expr n 100 true)
      return .short x
/-- `if`, with its branches. -/
def choice (n : Nat) : P Ex :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      expect "if"
      let c ← condition n
      let a ← body n
      if ← eat "else" then
        if (← peek) = "if" then return .ite c a (← choice n)
        return .ite c a (.block (← body n))
      return .when c a
/-- A condition. -/
def condition (n : Nat) : P Cond :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      let c ← if ← eat "let" then do
          let p ← pattern n
          if (← peek) = "|" then unsupported "`|` between patterns"
          expect "="
          pure (Cond.bind p (← expr n 8 false))
        else pure (Cond.test (← expr n 100 false))
      if (← peek) = "&&" then unsupported "`&&` after `let`"
      return c
/-- An arm of `match`. -/
def arm (n : Nat) : P Arm :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      let p ← pattern n
      if (← peek) = "|" then unsupported "`|` between patterns"
      expect "=>"
      return .mk p (← expr n 100 true)
/-- A block with its braces. -/
def body (n : Nat) : P (List Stmt) :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do expect "{"; statements n
/-- Statements up to the closing brace. -/
def statements (n : Nat) : P (List Stmt) :=
  match n with
  | 0 => unsupported "a block that is too long"
  | n + 1 => do
      if ← eat "}" then return []
      let s ← statement n
      return s :: (← statements n)
/-- One statement. -/
def statement (n : Nat) : P Stmt :=
  match n with
  | 0 => unsupported "an expression that is too deep"
  | n + 1 => do
      let head ← peek
      if head = "for" ∨ head = "const" ∨ head = "use" ∨ head = "type" ∨ head = "#" then
        unsupported s!"`{head}` in a function"
      if ← eat "let" then
        let p ← pattern n
        let t ← if ← eat ":" then some <$> type n else pure none
        if (← peek) = ";" then throw (.invalid "`let` without a value")
        expect "="
        let e ← expr n 100 true
        if (← peek) = "else" then unsupported "`let` with `else`"
        expect ";"
        return match t with | none => .bind p e | some t => .typed p t e
      if ← eat "continue" then expect ";"; return .cont
      if ← eat "return" then
        if ← eat ";" then return .ret
        let e ← expr n 100 true
        expect ";"
        return .retVal e
      if ← eat "break" then
        if ← eat ";" then return .brk
        let e ← expr n 100 true
        expect ";"
        return .brkVal e
      let e ← expr n 100 true
      if ← eat ";" then return .expr e true
      return .expr e false
end

/-- The attributes before a declaration. -/
def attributes : Nat → P (List Attr)
  | 0 => unsupported "too many attributes"
  | n + 1 => do
      unless ← eat "#" do return []
      expect "["
      let x ← name
      let mut args := []
      if ← eat "(" then
        let (xs, trail) ← list ")" name n
        if trail ∨ xs.isEmpty then unsupported "attribute arguments"
        args := xs
      expect "]"
      return ⟨x, args⟩ :: (← attributes n)

/-- A parameter. -/
def parameter (n : Nat) : P Param := do
  let how ← if ← eat "mut" then pure Passing.mut
    else if ← eat "ref" then pure .ref else pure .val
  let x ← name
  expect ":"
  return ⟨how, x, ← type n⟩

/-- One declaration. -/
def item (n : Nat) : P ItemS := do
  let attrs ← attributes n
  let exported ← eat "pub"
  if exported then
    if (← peek) = "(" then unsupported "scoped visibility"
    unless (← peek) = "fn" do unsupported "visibility outside a free function"
  match ← peek with
  | "use" =>
      skip
      if let a :: _ := attrs then unsupported s!"attribute `{a.name}` on `use`"
      let (xs, brace) ← path n
      if brace then
        expect "{"
        let (names, trail) ← list "}" name n
        expect ";"
        return .useMany xs names trail
      expect ";"
      return .use xs
  | "struct" =>
      skip
      let x ← name
      if (← peek) = "<" then unsupported "generic struct"
      expect "{"
      let (fs, trail) ← list "}" (do let y ← name; expect ":"; return (y, ← type n)) n
      return .struct attrs x fs trail
  | "enum" =>
      skip
      let x ← name
      if (← peek) = "<" then unsupported "generic enum"
      expect "{"
      let (vs, trail) ← list "}" (do
        let y ← name
        return (y, ← if ← eat ":" then some <$> type n else pure none)) n
      return .enum attrs x vs trail
  | "fn" =>
      skip
      let x ← name
      if (← peek) = "<" then unsupported "generic function"
      expect "("
      let (ps, trail) ← list ")" (parameter n) n
      let out ← if ← eat "->" then some <$> type n else pure none
      if (← peek) = "implicits" ∨ (← peek) = "nopanic" then unsupported s!"`{← peek}`"
      return .fn exported attrs x ps trail out (← body n)
  | other => unsupported s!"`{other}` declaration"

/-- Declarations up to the end of the file. -/
def items : Nat → P SourceUnit
  | 0 => unsupported "a file that is too long"
  | n + 1 => do
      if (← get).isEmpty then return []
      let i ← item n
      return i :: (← items n)

/-- The tree of a file. -/
def parse (ts : List Token) : Except Refusal SourceUnit := do
  let (u, rest) ← items (4 * ts.length + 8) ts
  if rest.isEmpty then .ok u else .error (.mismatch "tokens after the last declaration")

end HairyCairoSpec.Cairo.Parser
