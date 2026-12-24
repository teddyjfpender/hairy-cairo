import Lean.Data.Json

/-!
# The functions of a file and the functions of a Sierra program

The theorems about a source file speak about its functions by position. A Sierra program names each of its
functions, and people use these names to choose what they run. `pair` connects the two. It reads the
declarations of the source text and the debug names of the Sierra program, and it accepts only if

* each function of the file is the only Sierra function with its full name `HOME::NAME`, and
* every other Sierra function is a part: a loop or a copy of a function of the file, an instance of a generic
  function, a method of an `impl`, or library code.

So a compiler that exchanges, drops, renames or repeats a function gets a refusal. One that adds a function gets
a refusal only if its name is not the name of a part: this file does not check that the source has such a loop or
copy, or that the library has such a function. No claim is about a part, and the receipt lists all of them. This is
a check of names. The theorems do not contain it, and it says nothing about what a function does. Every command that
makes a claim about a source file runs it. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.Source.Pairing

open Lean (Json)

/-! ## The declarations of a file -/

/-- A piece of the text. Strings are only marked, because no name is inside. -/
inductive Token where
  /-- A name, keyword or number. -/
  | word (s : String)
  /-- One character of punctuation. -/
  | sym (c : Char)
  /-- A string in single or double quotes. -/
  | text
  deriving DecidableEq

/-- Where the scanner is. -/
inductive Place where
  /-- Outside comments and strings. -/
  | code
  /-- In a comment, up to the end of the line. -/
  | comment
  /-- In a string with this quote. After a backslash the next character is skipped. -/
  | text (quote : Char) (skip : Bool)

private def flush (w : String) (acc : List Token) : List Token := if w.isEmpty then acc else .word w :: acc

/-- Cuts a text into tokens. The list is reversed. -/
def scan : List Char → Place → String → List Token → Except String (List Token)
  | [], .text .., _, _ => .error "a string without end"
  | [], _, w, acc => .ok (flush w acc)
  | c :: cs, .comment, _, acc => scan cs (if c == '\n' then .code else .comment) "" acc
  | _ :: cs, .text q true, _, acc => scan cs (.text q false) "" acc
  | c :: cs, .text q false, _, acc =>
    if c == '\\' then scan cs (.text q true) "" acc
    else scan cs (if c == q then .code else .text q false) "" acc
  | '/' :: '/' :: cs, .code, w, acc => scan cs .comment "" (flush w acc)
  | c :: cs, .code, w, acc =>
    if c.isAlphanum || c == '_' then scan cs .code (w.push c) acc
    else if c == '"' || c == '\'' then scan cs (.text c false) "" (.text :: flush w acc)
    else if c.isWhitespace then scan cs .code "" (flush w acc)
    else if c.val < 128 then scan cs .code "" (.sym c :: flush w acc)
    else .error s!"the character {c.val}"

/-- What a file declares, in the order of the text. -/
structure Declared where
  /-- The functions with a body and without generic parameters. The compiler makes one Sierra function for each. -/
  functions : List String := []
  /-- The generic functions. Only their instances occur in Sierra. -/
  generic : List String := []
  /-- The names of `impl` and `trait` blocks, and of the `impl` blocks that `derive` makes. -/
  impls : List String := []
  /-- The names in the last `derive`, up to the type that it belongs to. -/
  derives : List String := []

/-- Attributes that do not change which functions a program has. -/
def attributes : List String := ["inline", "derive", "feature", "allow", "must_use", "doc", "generate_trait"]

/-- What the scan is in, outside all other brackets. -/
inductive Inside where
  /-- Between two declarations, or in one that needs no care. -/
  | file
  /-- In an `impl` or a `trait`, before its block. -/
  | header
  /-- In the block of an `impl` or a `trait`. -/
  | block
  /-- In a function, before its body. If a `;` comes first, it has no body. Then it stands for a library function,
  and the compiler makes no Sierra function for it. -/
  | signature (generic : Bool) (name : String)
  deriving DecidableEq

/-- Collects the declarations. The number counts the open brackets. -/
def collect : List Token → Nat → Inside → Declared → Except String Declared
  | [], 0, .file, d => .ok d
  | [], _, _, _ => .error "a block without end"
  | .sym '#' :: .sym '[' :: .word a :: ts, n, k, d =>
    if !attributes.contains a then .error s!"the attribute `{a}`"
    else if a == "derive" then
      let names := (ts.takeWhile (· != .sym ']')).filterMap fun | .word x => some x | _ => none
      collect ts (n + 1) k { d with derives := d.derives ++ names }
    else collect ts (n + 1) k d
  | .sym '#' :: _, _, _, _ => .error "an attribute of an unknown form"
  | .word "fn" :: .word x :: .sym '(' :: ts, 0, .file, d => collect ts 1 (.signature false x) d
  | .word "fn" :: .word x :: .sym '<' :: ts, 0, .file, d => collect ts 0 (.signature true x) d
  | .word "fn" :: ts, n, k, d =>
    -- A method belongs to its block.
    if n == 1 && k == .block then collect ts n k d else .error "a function at an unexpected place"
  | .word "impl" :: .word x :: ts, 0, .file, d => collect ts 0 .header { d with impls := d.impls ++ [x] }
  | .word "trait" :: .word x :: ts, 0, .file, d => collect ts 0 .header { d with impls := d.impls ++ [x] }
  | .word "struct" :: .word x :: ts, 0, .file, d =>
    collect ts 0 .file { d with impls := d.impls ++ d.derives.map (x ++ ·), derives := [] }
  | .word "enum" :: .word x :: ts, 0, .file, d =>
    collect ts 0 .file { d with impls := d.impls ++ d.derives.map (x ++ ·), derives := [] }
  | .word "mod" :: ts, n, k, d => if n == 0 then .error "a module" else collect ts n k d
  | .word "macro" :: ts, n, k, d => if n == 0 then .error "a macro" else collect ts n k d
  | .sym '{' :: ts, n, k, d =>
    if n != 0 then collect ts (n + 1) k d else match k with
      | .header => collect ts 1 .block d
      | .signature false x => collect ts 1 .file { d with functions := d.functions ++ [x] }
      | .signature true x => collect ts 1 .file { d with generic := d.generic ++ [x] }
      | _ => collect ts 1 k d
  | .sym '(' :: ts, n, k, d | .sym '[' :: ts, n, k, d => collect ts (n + 1) k d
  | .sym '}' :: ts, n, k, d =>
    if n == 0 then .error "a closing bracket without an open one"
    else collect ts (n - 1) (if n == 1 && k == .block then .file else k) d
  | .sym ')' :: ts, n, k, d | .sym ']' :: ts, n, k, d =>
    if n == 0 then .error "a closing bracket without an open one" else collect ts (n - 1) k d
  | .sym ';' :: ts, n, k, d => collect ts n (if n == 0 then .file else k) d
  | _ :: ts, n, k, d => collect ts n k d

/-- The declarations of a file. -/
def declarations (src : ByteArray) : Except String Declared := do
  let some s := String.fromUTF8? src | throw "the source is not UTF-8"
  (do collect (← scan s.toList .code "" []).reverse 0 .file {}).mapError
    fun e => s!"cannot list the functions of the source: {e}"

/-! ## The names of a Sierra program -/

/-- The debug names of the functions of a Sierra program, by position. -/
def debugNames (sierra : Json) : Except String (List String) := do
  let fs ← sierra.getObjVal? "funcs"
  (← fs.getArr?).toList.mapM fun f => do
    match (← f.getObjVal? "id").getObjVal? "debug_name" >>= (·.getStr?) with
    | .ok name => return name
    | .error _ => throw "a Sierra function has no name"

/-- The full name of a function. `home` is the path of the module that the file holds. -/
def path (home x : String) : String := home ++ "::" ++ x

/-- The names of parts start with the name of their function. The compiler names a loop `f::{loop#0}`, a copy with
some arguments built in `f{15, }`, an instance `f::<u8>` and a method `Impl::f`. -/
def part (d : Declared) (home name : String) : Bool :=
  name.startsWith "core::" ||
  d.functions.any (fun x => name.startsWith (path home x ++ "{") || name.startsWith (path home x ++ "::{")) ||
  d.generic.any (fun x => name.startsWith (path home x ++ "::<")) ||
  d.impls.any (fun x => name.startsWith (path home x ++ "::"))

/-! ## The pairing -/

/-- Function `j` of the file is the Sierra function at position `ks[j]`. -/
structure Paired (d : Declared) (debug : List String) (home : String) (ks : List Nat) : Prop where
  /-- Each function of the file has the Sierra function with its full name. -/
  named : ks.map (debug[·]?) = d.functions.map (some <| path home ·)
  /-- No other Sierra function has that name. -/
  once : ∀ x ∈ d.functions, debug.count (path home x) = 1
  /-- Every other Sierra function is a part. -/
  rest : ∀ name ∈ debug, name ∈ d.functions.map (path home) ∨ part d home name = true

/-- An accepted pairing of these two files. -/
structure Pairing (src : ByteArray) (sierra : Json) where
  /-- The declarations of the source. -/
  declared : Declared
  /-- The names of the Sierra functions. -/
  debug : List String
  /-- The path of the module that the file holds. -/
  home : String
  /-- For each function of the file, the position of its Sierra function. -/
  positions : List Nat
  /-- The declarations come from the text. -/
  read : declarations src = .ok declared
  /-- The names come from the program. -/
  seen : debugNames sierra = .ok debug
  /-- They belong together. -/
  right : Paired declared debug home positions

/-- **Each function of an accepted file has exactly one Sierra function with its full name, at the listed
position.** -/
theorem Pairing.unique {src : ByteArray} {sierra : Json} (t : Pairing src sierra) {j : Nat} {x : String}
    (h : t.declared.functions[j]? = some x) :
    (∃ k, t.positions[j]? = some k ∧ t.debug[k]? = some (path t.home x)) ∧
      t.debug.count (path t.home x) = 1 := by
  refine ⟨?_, t.right.once x (List.mem_of_getElem? h)⟩
  have same := congrArg (·[j]?) t.right.named
  simp only [List.getElem?_map, h, Option.map_some] at same
  cases e : t.positions[j]? with
  | none => simp [e] at same
  | some k => exact ⟨k, rfl, by simpa [e] using same⟩

/-- Why a pairing for this module fails. -/
def problem (d : Declared) (debug : List String) (home : String) : String :=
  match d.functions.find? fun x => debug.count (path home x) != 1 with
  | some x =>
    if debug.count (path home x) == 0 then s!"no Sierra function has the name {(path home x).quote}, which the source declares"
    else s!"two Sierra functions have the name {(path home x).quote}"
  | none =>
    if d.functions.eraseDups.length != d.functions.length then "the source declares two functions with one name"
    else match debug.find? fun n => !(d.functions.map (path home)).contains n && !part d home n with
      | some n => s!"the source does not declare the Sierra function {n.quote}"
      | none => "the names do not fit"

/-- Pairs a file with a Sierra program. Without `home`, the names must have one module in common that fits. -/
def pair (src : ByteArray) (sierra : Json) (home : Option String := none) :
    Except String (Pairing src sierra) :=
  match read : declarations src with
  | .error e => .error e
  | .ok d => match seen : debugNames sierra with
    | .error e => .error e
    | .ok debug =>
      let first := d.functions.headD ""
      let homes := match home with
        | some m => [m]
        | none => (debug.filter fun n => n.endsWith (path "" first) && !n.startsWith "core::").map
            fun n => (n.dropEnd (path "" first).length).toString
      let tried := homes.findSome? fun m =>
        let ks := d.functions.map fun x => debug.idxOf (path m x)
        if named : ks.map (debug[·]?) = d.functions.map (some <| path m ·) then
          if once : ∀ x ∈ d.functions, debug.count (path m x) = 1 then
            if rest : ∀ name ∈ debug, name ∈ d.functions.map (path m) ∨ part d m name = true then
              if d.functions.Nodup then some (⟨d, debug, m, ks, read, seen, named, once, rest⟩ : Pairing src sierra)
              else none
            else none
          else none
        else none
      if d.functions.isEmpty then .error "the source declares no function without generic parameters"
      else match tried, homes with
        | some t, _ => .ok t
        | none, m :: _ => .error (problem d debug m)
        | none, [] => .error s!"no Sierra function has the name of the source function {first.quote}"

/-- The Sierra functions that are only parts of other functions. -/
def Pairing.parts {src : ByteArray} {sierra : Json} (t : Pairing src sierra) : List Nat :=
  (List.range t.debug.length).filter fun k => !t.positions.contains k

/-- The refusal of a check whose theorem speaks about other functions than the names. -/
def refusal : String := "OBL-SRC-NAMES: "

/-- For the checks whose theorem is about the Sierra functions in the order of the file, and about all of them.
`names` are the functions that the reader of the check found, if it lists them. -/
def inOrder (src : ByteArray) (sierra : Json) (names : Option (List String) := none) : Except String Unit := do
  let t ← (pair src sierra).mapError (refusal ++ ·)
  unless t.positions == List.range t.debug.length do
    throw s!"{refusal}the Sierra functions are not the ones of the source in the same order"
  unless names.all (· == t.declared.functions) do throw s!"{refusal}two readers of the source found other functions"

/-- For the check of one function: the source function `x` is the Sierra function at position `k`. -/
def selects (src : ByteArray) (sierra : Json) (names : List String) (x : String) (k : Nat) : Except String Unit := do
  let t ← (pair src sierra).mapError (refusal ++ ·)
  unless names == t.declared.functions do throw s!"{refusal}two readers of the source found other functions"
  unless (t.declared.functions.zip t.positions).contains (x, k) do
    throw s!"{refusal}the chosen Sierra function has another name than the source function {x.quote}"

/-- The receipt of `hc-check source-names`, without the digests of the two files. -/
def Pairing.json {src : ByteArray} {sierra : Json} (t : Pairing src sierra) : Json :=
  Json.mkObj [("format", .str "hc-check/source-names/v1"), ("scope", .str "names-only"),
    ("module", .str t.home), ("production", .bool false),
    ("functions", .arr ((t.declared.functions.zip t.positions).map fun (x, k) =>
      Json.arr #[.str x, .num k]).toArray),
    ("parts", .arr (t.parts.map fun (k : Nat) => Json.num k).toArray)]

end HairyCairoChecker.Source.Pairing
