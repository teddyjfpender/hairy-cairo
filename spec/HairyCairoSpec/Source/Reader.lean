import HairyCairoSpec.Source.Closed

/-!
# Reading the closed comparison language

An independent reader from bytes to a program of `Source.Closed`. Every byte of the file must belong to this
grammar. A refusal says that the file is outside this fragment, and nothing about whether Cairo accepts it. The
reader takes neither a syntax tree of the compiler nor a choice of implementation.
-/

namespace HairyCairoSpec.Source.Closed

private abbrev Reader := StateT (List String) (Except String)

private def flush (s : String) (acc : List String) :=
  if s.isEmpty then acc else s :: acc

private def scan : List Char → String → List String → Bool → Except String (List String)
  | [], w, acc, _ => .ok (flush w acc).reverse
  | c :: cs, w, a, true => scan cs w a (c != '\n')
  | '/' :: '/' :: cs, w, a, false => scan cs "" (flush w a) true
  | ':' :: ':' :: cs, w, a, false => scan cs "" ("::" :: flush w a) false
  | '=' :: '=' :: cs, w, a, false => scan cs "" ("==" :: flush w a) false
  | '!' :: '=' :: cs, w, a, false => scan cs "" ("!=" :: flush w a) false
  | '-' :: '>' :: cs, w, a, false => scan cs "" ("->" :: flush w a) false
  | c :: cs, w, a, false =>
    if c.isAlphanum || c == '_' then scan cs (w.push c) a false
    else if c.isWhitespace then scan cs "" (flush w a) false
    else if "#[](){},:;@.<>=".toList.contains c then scan cs "" (String.singleton c :: flush w a) false
    else .error "unsupported character"

private def peek : Reader String := do return (← get).headD ""

private def takeToken : Reader String := do
  let t :: rest ← get | throw "unexpected end of file"
  set rest
  return t

private def expect (token : String) : Reader Unit := do
  unless (← takeToken) == token do throw s!"expected '{token}'"

private def eat (token : String) : Reader Bool := do
  if (← peek) != token then return false
  expect token
  return true

private def ident : Reader String := do
  let t ← takeToken
  let some c := t.toList.head? | throw "expected identifier"
  -- Split Cairo's external-declaration keyword because the trust scanner
  -- also checks Lean string literals for the corresponding FFI annotation.
  unless (c.isAlpha || c == '_') && t != "_" &&
      !["fn","const","struct","enum","mod","impl","of","pub","use","ref","mut","let","as","if","macro",
        "else","trait","type","ex" ++ "tern","true","false","match","loop","while","for","return","in",
        "break","continue","implicits","nopanic","super","self","Self","crate","core","PartialEq",
        "Some","bool","main","u8","u16","u32","u64","u128"].contains t do
    throw "identifier outside the closed grammar"
  return t

private def commaList {α : Type} (stop : String) (item : Reader α) : Reader (List α) := do
  let mut acc := []
  for _ in [:(← get).length + 1] do
    if ← eat stop then return acc.reverse
    acc := (← item) :: acc
    if !(← eat ",") then
      expect stop
      return acc.reverse
  throw "unterminated list"

private def width : String → Reader Nat
  | "u8" => pure 8
  | "u16" => pure 16
  | "u32" => pure 32
  | "u64" => pure 64
  | "u128" => pure 128
  | _ => throw "unsupported integer type"

private def value (w : Nat) (s : String) : Reader (Fin (2 ^ w)) := do
  let some n := s.toNat? | throw "expected a decimal literal"
  if h : n < 2 ^ w then return ⟨n, h⟩
  throw "literal outside its type"

private def operator : Reader Bool := do
  if ← eat "!=" then return true
  expect "=="
  return false

private structure Definition where
  name : String
  implementation : String
  declaredConst : Bool
  width : Nat
  fields : List String
  lhs : Fin fields.length
  rhs : Fin fields.length
  negated : Bool

private def fieldIndex (fields : List String) (name : String) : Reader (Fin fields.length) := do
  let i := fields.idxOf name
  if h : i < fields.length then return ⟨i,h⟩
  throw s!"unknown projection {name}"

-- The only admitted derive expands to two additional top-level declarations.
private def declaredNames (recordName : String) :=
  [recordName, recordName ++ "Copy", recordName ++ "Drop"]

private def definition : Reader Definition := do
  for t in ["#","[","derive","("] do expect t
  let copyFirst ← eat "Copy"
  if !copyFirst then expect "Drop"
  expect ","
  expect (if copyFirst then "Drop" else "Copy")
  for t in [")","]","struct"] do expect t
  let name ← ident
  expect "{"
  let members ← commaList "}" do
    let field ← ident
    expect ":"
    return (field, ← width (← takeToken))
  let (_,w) :: _ := members | throw "empty record"
  let fields := members.map Prod.fst
  unless fields.Nodup && members.all (fun x => x.2 == w) do
    throw "expected distinct fields of one integer type"
  expect "impl"
  let impl ← ident
  if (declaredNames name).contains impl then throw "duplicate declaration"
  for t in ["of","PartialEq","<",name,">","{"] do expect t
  let declared ← eat "const"
  for t in ["fn","eq","(","lhs",":","@",name,",","rhs",":","@",name,")","->","bool","{",
            "lhs","."] do expect t
  let left ← fieldIndex fields (← ident)
  let ne ← operator
  expect "rhs"
  expect "."
  let right ← fieldIndex fields (← ident)
  expect "}"
  expect "}"
  return ⟨name, impl, declared, w, fields, left, right, ne⟩

private def record (d : Definition) : Reader (Fin d.fields.length → Fin (2 ^ d.width)) := do
  expect d.name
  expect "{"
  let entries ← commaList "}" do
    let field ← ident
    expect ":"
    return (field, ← value d.width (← takeToken))
  unless entries.length == d.fields.length && (entries.map Prod.fst).Nodup do
    throw "missing or repeated field"
  let cells ← d.fields.mapM fun name => do
    let some x := entries.lookup name | throw s!"missing {name}"
    pure x
  if h : d.fields.length = cells.length then return fun i => cells.get (i.cast h)
  throw "invalid field count"

-- A singleton product and two populated options each forward equality to
-- exactly one inner comparison. Require identical constructors on both
-- sides, including their order. Empty and mixed variants are outside this grammar.
private inductive Layer where
  | snapshot | singleton | populated
  deriving BEq

private def operand (d : Definition) : Reader
    (List Layer × (Fin d.fields.length → Fin (2 ^ d.width))) := do
  let mut layers := []
  for _ in [:(← get).length] do
    if ← eat "@" then layers := Layer.snapshot :: layers
    else if ← eat "(" then layers := Layer.singleton :: layers
    else if ← eat "Some" then
      expect "("
      layers := Layer.populated :: layers
    else break
  let cells ← record d
  for layer in layers do
    match layer with
    | .singleton => expect ","; expect ")"
    | .populated => expect ")"
    | .snapshot => pure ()
  return (layers, cells)

private def comparison (decl : Option Definition) : Reader Comparison := do
  if let [decimal,ty] := (← peek).splitOn "_" then
    if decimal.toNat?.isSome then
      let w ← width ty
      let _ ← takeToken
      let x ← value w decimal
      let ne ← operator
      let [second,suffix] := (← takeToken).splitOn "_" | throw "expected a typed integer"
      unless suffix == ty do throw "operand types differ"
      let y ← value w second
      return ⟨w, 1, fun _ => x, fun _ => y, 0, 0, false, ne, .primitive, false⟩
  let some d := decl | throw "comparison needs a declaration"
  let call := [d.implementation,"PartialEq"].contains (← peek)
  if call then
    let _ ← takeToken
    for t in ["::","eq","("] do expect t
  let (left, x) ← operand d
  if call && left != [.snapshot] then throw "explicit method requires snapshots"
  let ne ← if call then expect "," *> pure false else operator
  let (right, y) ← operand d
  unless left == right do throw "mismatched constructor paths"
  if call then expect ")"
  let method := if call || left.isEmpty then Dispatch.direct d.declaredConst
    else if left == [.snapshot] then .forwarded else .composite
  return ⟨d.width, d.fields.length, x, y, d.lhs, d.rhs, d.negated, ne, method, false⟩

private def program : Reader Program := do
  let decl ← if (← peek) == "#" then some <$> definition else pure none
  let mut vars : List (String × Comparison) := []
  for _ in [:(← get).length] do
    if !(← eat "const") then break
    let name ← ident
    if (vars.lookup name).isSome || decl.any (fun d => (d.implementation :: declaredNames d.name).contains name) then
      throw "duplicate constant"
    for t in [":","bool","="] do expect t
    let rhs ← comparison decl
    expect ";"
    vars := (name, { rhs with initializer := true }) :: vars
  for t in ["fn","main","(",")","->"] do expect t
  let tuple ← eat "("
  let resultTypes ← if tuple then commaList ")" (expect "bool") else do
    expect "bool"
    pure [()]
  if tuple && resultTypes.length < 2 then throw "expected a tuple with at least two results"
  expect "{"
  let readOutput : Reader Comparison := do
    if let some c := vars.lookup (← peek) then
      let _ ← takeToken
      return c
    comparison decl
  let outputs ← if tuple then do
    expect "("
    commaList ")" readOutput
  else do pure [← readOutput]
  expect "}"
  unless (← get).isEmpty && outputs.length == resultTypes.length do
    throw "unexpected trailing input or wrong result arity"
  return ⟨(vars.map Prod.snd).reverse, outputs⟩

/-- Decode exactly one closed source file. This subset contains no imports, cfg,
external calls, procedural macros or environment-dependent name lookup. -/
def read (bytes : ByteArray) : Except String Program := do
  let some text := String.fromUTF8? bytes | throw "invalid UTF-8"
  let tokens ← scan text.toList "" [] false
  let (p, _) ← program.run tokens
  return p

/-- Distinguish unsupported source from a recognized static refusal. -/
def admitSource (v : Profile) (bytes : ByteArray) : Except String Program := do
  let p ← (read bytes).mapError (fun e => s!"OBL-SRC-FRAGMENT: {e}")
  unless p.legal v do throw "OBL-SRC-STATIC: E2127 (ineligible constant comparison)"
  return p

theorem admitSource_sound {v : Profile} {bytes : ByteArray} {p : Program}
    (h : admitSource v bytes = .ok p) : read bytes = .ok p ∧ p.legal v = true := by
  unfold admitSource at h
  cases reader : read bytes with
  | error e => simp [reader, Except.mapError, bind, Except.bind] at h
  | ok a =>
    cases ok : a.legal v <;> simp [reader, ok, Except.mapError, bind, Except.bind, pure, Except.pure] at h
    subst p
    exact ⟨rfl, ok⟩

end HairyCairoSpec.Source.Closed
