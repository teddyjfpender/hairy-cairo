import HairyCairoSpec.Cairo.Surface

/-!
# Tokens of Cairo source

The lexer cuts the text into pieces: tokens, spaces and comments. `munch` chooses the length and
the kind of the next piece, and `lex` takes that many characters. So no character can be lost or
changed, which `lex_text` proves. `munch` follows `lexer.rs` of `cairo-lang-parser` 2.22.0.
Characters outside printable ASCII, strings in double quotes and escapes are refused by name.
Trusted specification; see docs/spec/20-cairo-source-semantics.md.
-/

namespace HairyCairoSpec.Cairo

/-- The kind of a piece of text. -/
inductive Kind where
  /-- Spaces, line ends and comments. -/
  | space
  /-- An identifier or keyword. -/
  | word
  /-- A number. -/
  | num
  /-- A short string. -/
  | chars
  /-- Punctuation. -/
  | sym
  deriving DecidableEq

/-- Punctuation, with every symbol before its prefixes. `::`, `->` and `=>` are symbols too. -/
def symbols : List String :=
  ["..=", "..", "*=", "/=", "%=", "+=", "-=", "->", "<=", ">=", "::", "!=", "==", "=>", "&&", "||",
    ",", ";", "?", "{", "}", "[", "]", "(", ")", ".", "*", "/", "%", "+", "-", "#", "$", "<", ">",
    ":", "!", "~", "=", "&", "|", "^", "@"]

/-- A character of an identifier. -/
def wordChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- A digit after `0x`. -/
def hexChar (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- The length of a prefix whose characters pass a test. -/
def run (p : Char → Bool) : List Char → Nat
  | [] => 0
  | c :: cs => if p c then run p cs + 1 else 0

/-- A suffix that starts with `_`. -/
def suffixed (n : Nat) (cs : List Char) : Nat :=
  if (cs.drop n).head? = some '_' then n + run wordChar (cs.drop n) else n

/-- The kind and the length of the next piece. -/
def munch : List Char → Except Refusal (Kind × Nat)
  | [] => .ok (.space, 0)
  | '/' :: '/' :: cs => .ok (.space, 2 + run (· != '\n') cs)
  | '0' :: 'x' :: cs => .ok (.num, 2 + suffixed (run hexChar cs) cs)
  | '0' :: 'o' :: cs => .ok (.num, 2 + suffixed (run (fun c => '0' ≤ c && c ≤ '7') cs) cs)
  | '0' :: 'b' :: cs => .ok (.num, 2 + suffixed (run (fun c => c == '0' || c == '1') cs) cs)
  | '\'' :: cs =>
      let n := run (fun c => c != '\'' && c != '\\' && ' ' ≤ c && c ≤ '~') cs
      match cs.drop n with
      | '\'' :: _ => .ok (.chars, 1 + suffixed (n + 1) cs)
      | '\\' :: _ => .error (.unsupported "escape in a short string")
      | _ => .error (.unsupported "short string without end or with special characters")
  | '"' :: _ => .error (.unsupported "string in double quotes")
  | c :: cs =>
      if c == ' ' || c == '\n' || c == '\t' || c == '\r' then
        .ok (.space, 1 + run (fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r') cs)
      else if c.isDigit then .ok (.num, suffixed (1 + run Char.isDigit cs) (c :: cs))
      else if wordChar c then .ok (.word, 1 + run wordChar cs)
      else match symbols.find? (·.toList.isPrefixOf (c :: cs)) with
        | some s => .ok (.sym, s.length)
        | none => .error (.unsupported s!"character {c.toNat}")

/-- Cuts a text into pieces. The first argument is fuel; the length of the text is enough. -/
def lex : Nat → List Char → Except Refusal (List (Kind × List Char))
  | _, [] => .ok []
  | 0, _ :: _ => .error (.mismatch "the lexer stopped early")
  | n + 1, cs => do
      let (k, len) ← munch cs
      let rest ← lex n (cs.drop len)
      .ok ((k, cs.take len) :: rest)

/-- **The lexer loses nothing.** The pieces, one after the other, are the text. -/
theorem lex_text : ∀ {n : Nat} {cs : List Char} {ps : List (Kind × List Char)},
    lex n cs = .ok ps → ps.flatMap (·.2) = cs
  | n, [], _, h => by cases n <;> (cases h; rfl)
  | 0, _ :: _, _, h => nomatch h
  | n + 1, c :: cs, ps, h => by
    simp only [lex, bind, Except.bind] at h
    split at h
    · cases h
    next p e =>
      split at h
      · cases h
      next rest r =>
        cases h
        simp [lex_text r]

/-- The token of a piece. -/
def token? : Kind × List Char → Option Token
  | (.space, _) => none
  | (.word, cs) => some (.word (String.ofList cs))
  | (.num, cs) => some (.num (String.ofList cs))
  | (.chars, cs) => some (.chars (String.ofList cs))
  | (.sym, cs) => some (.sym (String.ofList cs))

/-- The characters of a file. Every byte must be ASCII, so a byte is a character. -/
def decode (src : ByteArray) : Except Refusal (List Char) :=
  if src.data.toList.all (· < 128) then .ok (src.data.toList.map fun b => Char.ofNat b.toNat)
  else .error (.unsupported "byte outside ASCII")

/-- The tokens of a text. -/
def tokenize (cs : List Char) : Except Refusal (List Token) := do
  .ok ((← lex cs.length cs).filterMap token?)

/-! ## Numbers -/

/-- The value of a digit. -/
def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if 'a' ≤ c then c.toNat - 87 else c.toNat - 55

/-- Cuts a text at every `_`. -/
def splitWords : List Char → List (List Char)
  | [] => [[]]
  | '_' :: cs => [] :: splitWords cs
  | c :: cs => match splitWords cs with
      | [] => [[c]]
      | w :: ws => (c :: w) :: ws

/-- The value and the type suffix of a number as it is written. Digit groups may be separated by
one `_`. A last group that is not a number is the suffix. -/
def numeral (s : String) : Option (Nat × Option String) :=
  let (base, isDigit, body) : Nat × (Char → Bool) × List Char := match s.toList with
    | '0' :: 'x' :: cs => (16, hexChar, cs)
    | '0' :: 'o' :: cs => (8, fun c => '0' ≤ c && c ≤ '7', cs)
    | '0' :: 'b' :: cs => (2, fun c => c == '0' || c == '1', cs)
    | cs => (10, Char.isDigit, cs)
  let groups := splitWords body
  let last := groups.getLastD []
  let (digits, suffix) :=
    if last.all isDigit then (groups, none) else (groups.dropLast, some (String.ofList last))
  if digits.isEmpty || digits.any (fun g => g.isEmpty || !g.all isDigit) then none
  else some (digits.flatten.foldl (fun n c => n * base + digit c) 0, suffix)

/-- The value and the type suffix of a short string as it is written. -/
def shortString (s : String) : Option (Nat × Option String) :=
  match s.toList with
  | '\'' :: cs =>
      let n := run (· != '\'') cs
      let value := (cs.take n).foldl (fun n c => n * 256 + c.toNat) 0
      match cs.drop n with
      | ['\''] => some (value, none)
      | '\'' :: '_' :: suffix => some (value, some (String.ofList suffix))
      | _ => none
  | _ => none

end HairyCairoSpec.Cairo
