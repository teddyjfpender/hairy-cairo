import HairyCairoSpec.Cairo.Reader
import HairyCairoSpec.Cairo.Examples
import HairyCairoSpec.Cairo.Equal

/-!
# Source bytes of six corpus programs

Each text below is a corpus file. `tools/check_cairo_semantics.py` compares it with the file. The
reader gives exactly the core program that `Examples.lean` has written by hand, so the two
translations check each other. All six files are defined and end by the general theorems of
`Reader.lean`: the only facts about each program are its text and one admitted input. The refusals
at the end are controls. The kernel computes everything.
-/

namespace HairyCairoSpec.Cairo.SourceExamples

open Examples Expr

/-! ## Texts -/

/-- `conformance/corpus/panic_path/program.cairo`. -/
def panicPathText : String := "// A run that panics: the oracle reports status `panic` and the panic data.
fn checked_div(a: u32, b: u32) -> u32 {
    assert(b != 0, 'division by zero');
    a / b
}

fn main() -> u32 {
    checked_div(10, 2) + checked_div(1, 0)
}
"

/-- `conformance/corpus/div_rem/program.cairo`. -/
def divRemText : String := "// DivRem on u32, u64 and u128 with NonZero divisors.
#[inline(never)]
fn mix(a: u32, b: u64, c: u128) -> u128 {
    let (q1, r1) = DivRem::div_rem(a, 7_u32.try_into().unwrap());
    let (q2, r2) = DivRem::div_rem(b, 1000003_u64.try_into().unwrap());
    let (q3, r3) = DivRem::div_rem(c, 0xfffffffffffffffb_u128.try_into().unwrap());
    q1.into() + r1.into() + q2.into() + r2.into() + q3 + r3
}

fn main() -> u128 {
    mix(4000000000, 0xfedcba9876543210, 0xfedcba9876543210fedcba9876543210)
}
"

/-- `conformance/corpus/small_checks/program.cairo`. -/
def smallChecksText : String := "#[inline(never)]
fn score(a: u16, b: u16, c: u8, d: u8) -> u16 {
    if c == d { (a + b) - 1 } else { (a - b) + 1 }
}

fn main() -> (u16, u16) {
    (score(60000, 210, 7, 7), score(712, 59, 0, 255))
}
"

/-- `conformance/corpus/tuple_struct/program.cairo`. -/
def tupleStructText : String := "// Structs, tuples, destructuring and derived traits over i64.
#[derive(Copy, Drop, PartialEq)]
struct Point {
    x: i64,
    y: i64,
}

#[inline(never)]
fn manhattan(a: Point, b: Point) -> (i64, bool) {
    let dx = if a.x > b.x { a.x - b.x } else { b.x - a.x };
    let dy = if a.y > b.y { a.y - b.y } else { b.y - a.y };
    (dx + dy, a == b)
}

fn main() -> i64 {
    let (d, same) = manhattan(Point { x: -3, y: 7 }, Point { x: 10, y: -2 });
    if same { 0 } else { d }
}
"

/-- `conformance/corpus/struct_option/program.cairo`. -/
def structOptionText : String := "// Structs, signed integers, Option and early return with `?`.
#[derive(Drop, Copy)]
struct Point {
    x: i64,
    y: i64,
}

#[inline(never)]
fn manhattan(p: Point) -> Option<u64> {
    let dx: u64 = if p.x < 0 {
        (-p.x).try_into()?
    } else {
        p.x.try_into()?
    };
    let dy: u64 = if p.y < 0 {
        (-p.y).try_into()?
    } else {
        p.y.try_into()?
    };
    Option::Some(dx + dy)
}

fn main() -> u64 {
    manhattan(Point { x: -17, y: 25 }).unwrap_or(0) + manhattan(Point { x: 3, y: -4 }).unwrap_or(0)
}
"

/-- `conformance/corpus/u128_math/program.cairo`. -/
def u128MathText : String := "// u128 overflowing add, checked mul and division.
use core::num::traits::OverflowingAdd;

#[inline(never)]
fn mix(x: u128, y: u128) -> u128 {
    let (sum, overflow) = x.overflowing_add(y);
    let prod = (y + 0x1_0000_0000_0000_0000) * 0xffff;
    if overflow {
        sum + prod / 3
    } else {
        prod % 7
    }
}

fn main() -> u128 {
    mix(0xffffffffffffffffffffffffffffffff, 5)
}
"

/-- The texts with their corpus names, for the comparison tool. -/
def texts : List (String × String) :=
  [("panic_path", panicPathText),
    ("div_rem", divRemText),
    ("small_checks", smallChecksText),
    ("tuple_struct", tupleStructText),
    ("struct_option", structOptionText),
    ("u128_math", u128MathText)]

/-! ## The reader agrees with the transcription -/

/-- The bytes of a text. -/
abbrev bytes (s : String) : ByteArray := s.toUTF8

/-- The reader accepts the text and gives this program. -/
def readsAs (s : String) (P : Program) : Bool :=
  match read (bytes s) with
  | .ok Q => Program.same Q P
  | .error _ => false

theorem read_of_readsAs {s : String} {P : Program} (h : readsAs s P = true) :
    read (bytes s) = .ok P := by
  unfold readsAs at h
  split at h
  · next r => rw [r, Program.eq_of_same h]
  · cases h

/-- `panic_path` as read. -/
theorem read_panic_path : read (bytes panicPathText) = .ok panicPath :=
  read_of_readsAs (by decide +kernel)

/-- `div_rem` as read. -/
theorem read_div_rem : read (bytes divRemText) = .ok divRem :=
  read_of_readsAs (by decide +kernel)

/-- `small_checks` as read. -/
theorem read_small_checks : read (bytes smallChecksText) = .ok smallChecks :=
  read_of_readsAs (by decide +kernel)

/-- `tuple_struct` as read. -/
theorem read_tuple_struct : read (bytes tupleStructText) = .ok tupleStruct :=
  read_of_readsAs (by decide +kernel)

/-- `struct_option` as read. -/
theorem read_struct_option : read (bytes structOptionText) = .ok structOption :=
  read_of_readsAs (by decide +kernel)

/-- `u128_math` as read. -/
theorem read_u128_math : read (bytes u128MathText) = .ok u128Math :=
  read_of_readsAs (by decide +kernel)

/-! ## The files are defined and end

Each statement is about the exact bytes of a file. It covers every function, every argument, every
budget, both gas modes and every tariff. The only input to the general theorems is that the
reader accepts the text and that `main` takes no arguments. -/

/-- `main` of each file, without arguments. It is admitted in both modes. -/
abbrev mainCall : Invocation := ⟨1, [], [], 0⟩

/-- `panic_path` is defined. -/
theorem panic_path_source (m : Mode) (τ : Tariff) :
    Source.Defined (meaning (bytes panicPathText) m τ) (bytes panicPathText) :=
  source_defined read_panic_path (i := mainCall) (by cases m <;> decide +kernel) τ

/-- `div_rem` is defined. -/
theorem div_rem_source (m : Mode) (τ : Tariff) :
    Source.Defined (meaning (bytes divRemText) m τ) (bytes divRemText) :=
  source_defined read_div_rem (i := mainCall) (by cases m <;> decide +kernel) τ

/-- `small_checks` is defined. -/
theorem small_checks_source (m : Mode) (τ : Tariff) :
    Source.Defined (meaning (bytes smallChecksText) m τ) (bytes smallChecksText) :=
  source_defined read_small_checks (i := mainCall) (by cases m <;> decide +kernel) τ

/-- `tuple_struct` is defined. -/
theorem tuple_struct_source (m : Mode) (τ : Tariff) :
    Source.Defined (meaning (bytes tupleStructText) m τ) (bytes tupleStructText) :=
  source_defined read_tuple_struct (i := mainCall) (by cases m <;> decide +kernel) τ

/-- `struct_option` is defined. -/
theorem struct_option_source (m : Mode) (τ : Tariff) :
    Source.Defined (meaning (bytes structOptionText) m τ) (bytes structOptionText) :=
  source_defined read_struct_option (i := mainCall) (by cases m <;> decide +kernel) τ

/-- `u128_math` is defined. -/
theorem u128_math_source (m : Mode) (τ : Tariff) :
    Source.Defined (meaning (bytes u128MathText) m τ) (bytes u128MathText) :=
  source_defined read_u128_math (i := mainCall) (by cases m <;> decide +kernel) τ

/-- None of the six programs has a loop or a call cycle. -/
theorem six_halt : [panicPath, divRem, smallChecks, tupleStruct, structOption, u128Math].all
    (·.halts .unmetered) = true := by decide +kernel

/-- **Each run of the six files shows exactly one ending, and none diverges.** -/
theorem six_end {s : String} {P : Program} (r : read (bytes s) = .ok P)
    (h : P ∈ [panicPath, divRem, smallChecks, tupleStruct, structOption, u128Math]) {m : Mode}
    {τ : Tariff} (i : SourceInput (bytes s) m) : ∃ o, o.ending ≠ .diverged ∧
      ∀ x, (meaning (bytes s) m τ).possible (bytes s) i x ↔ x = o :=
  source_ends r (.inl (List.all_eq_true.mp six_halt P h)) i

/-- `six_end` for `panic_path`. -/
theorem panic_path_source_ends {m : Mode} {τ : Tariff}
    (i : SourceInput (bytes panicPathText) m) : ∃ o, o.ending ≠ .diverged ∧
      ∀ x, (meaning (bytes panicPathText) m τ).possible (bytes panicPathText) i x ↔ x = o :=
  six_end read_panic_path (by simp) i

/-- `six_end` for `div_rem`. -/
theorem div_rem_source_ends {m : Mode} {τ : Tariff}
    (i : SourceInput (bytes divRemText) m) : ∃ o, o.ending ≠ .diverged ∧
      ∀ x, (meaning (bytes divRemText) m τ).possible (bytes divRemText) i x ↔ x = o :=
  six_end read_div_rem (by simp) i

/-- Without a gas counter, every admitted run of `panic_path` returns or panics. -/
theorem panic_path_source_result (i : SourceInput (bytes panicPathText) .unmetered) :
    ∃ o, (meaning (bytes panicPathText) .unmetered .free).possible (bytes panicPathText) i o ∧
      ((∃ d, o.ending = .panicked d) ∨ ∃ x, o.ending = .returned x []) := by
  obtain ⟨i, P, r, a⟩ := i
  rw [read_panic_path] at r; cases r
  rcases panic_path_ends a with ⟨d, b⟩ | ⟨x, b⟩
  · exact ⟨⟨_, 0⟩, ⟨rfl, _, read_panic_path, rfl, b⟩, .inl ⟨d, rfl⟩⟩
  · exact ⟨⟨_, 0⟩, ⟨rfl, _, read_panic_path, rfl, b⟩, .inr ⟨x, rfl⟩⟩

/-! Both endings occur, so the statements are not about an empty case: `checked_div(7, 2)` returns,
`checked_div(7, 0)` panics, and `mix(8, 9, 10)` of `div_rem` returns. -/

example : go panicPath 0 [.int u32 7, .int u32 2] = returns (.int u32 3) ∧
    go panicPath 0 [.int u32 7, .int u32 0] = panics "division by zero" ∧
    go divRem 0 [.int u32 8, .int u64 9, .int u128 10] = returns (.int u128 21) := by
  decide +kernel

/-! ## Controls -/

/-- The refusal of a text. -/
def refusal (s : String) : Option Refusal :=
  match read (bytes s) with | .ok _ => none | .error r => some r

/-- One function with a body. -/
abbrev f8 (body : String) : String := "fn f(x: u8) -> u8 { " ++ body ++ " }"

/-- The control program itself is read. -/
example : refusal (f8 "x") = none := by decide +kernel
example : refusal ("pub " ++ f8 "x") = none := by decide +kernel
example : refusal ("pub(crate) " ++ f8 "x") = some (.unsupported "scoped visibility") := by
  decide +kernel
example : refusal ("#[extra] pub " ++ f8 "x") = some (.unsupported "attribute `extra`") := by
  decide +kernel
example : refusal ("pub " ++ f8 "x" ++ f8 "x") = some (.invalid "a name declared twice") := by
  decide +kernel

/-! Text outside the fragment is refused by name. -/

example : refusal "fn f(mut x: u8) -> u8 { x = loop {}; x }" =
    some (.unsupported "a jump where a value is needed") := by decide +kernel
example : refusal "const N: u8 = 1;" = some (.unsupported "`const` declaration") := by
  decide +kernel
example : refusal "fn external() {}" =
    some (.unsupported "a name that starts with `exter`, like a Cairo keyword") := by
  decide +kernel
example : refusal (f8 "for i in 0..x {} x") = some (.unsupported "`for` in a function") := by
  decide +kernel
example : refusal "fn f(x: bytes31) {}" = some (.unsupported "type `bytes31`") := by decide +kernel
example : refusal (f8 "assert!(x == 1); x") = some (.unsupported "macro `assert!`") := by
  decide +kernel
example : refusal (f8 "*@x") = some (.unsupported "`*` on a snapshot") := by decide +kernel
example : refusal "#[derive(Drop)] struct S { a: u8 }" =
    some (.unsupported "a type that does not derive both `Copy` and `Drop`") := by decide +kernel

/-! Programs that break a rule of Cairo are refused: types, mutability, literals, `match` without
an arm, missing imports and chained comparisons. -/

/-- The text breaks a rule of Cairo. -/
def broken (s : String) : Bool := match refusal s with | some (.invalid _) => true | _ => false

example : broken (f8 "x + 1_u16") = true := by decide +kernel
example : broken (f8 "x = 1; x") = true := by decide +kernel
example : broken (f8 "x + 256") = true := by decide +kernel
example : broken (f8 "match Some(x) { Some(y) => y }") = true := by decide +kernel
example : broken (f8 "let (y, _) = x.overflowing_add(x); y") = true := by decide +kernel
example : broken "fn f(x: u8) -> bool { x < 3 == true }" = true := by decide +kernel
example : broken "#[derive(Copy, Drop)] struct A { a: u8 }\n\
    #[derive(Copy, Drop)] struct B { a: u8 }\n\
    fn f(x: A) -> B { x }" = true := by decide +kernel

/-! `inline(always)` is not read on a call cycle, and `derive` declares an `impl` whose name can
collide. The same texts without the mistake are read. -/

/-- A function that calls itself, with an attribute. -/
abbrev again (attr : String) : String :=
  attr ++ " fn f(x: u8) -> u8 { if x == 0 { 0 } else { f(x - 1) } }"
/-- A type with an `impl` for each trait, and another declaration. -/
abbrev beside (other : String) : String := "#[derive(Copy, Drop)] struct A { a: u8 }\n" ++ other

example : refusal (again "#[inline(always)]") =
      some (.unsupported "`inline(always)` on a function that may call itself") ∧
    refusal (again "#[inline(never)]") = none := by decide +kernel
example : refusal ("#[inline(always)] fn g(x: u8) -> u8 { f(x) }\n\
    fn f(x: u8) -> u8 { if x == 0 { 0 } else { g(x - 1) } }") =
    some (.unsupported "`inline(always)` on a function that may call itself") := by decide +kernel
/-- Only a function on the cycle itself is refused. -/
example : refusal ("#[inline(always)] fn g(x: u8) -> u8 { f(x) }\n" ++ again "") = none := by
  decide +kernel
example : broken (beside "fn ACopy() {}") = true ∧ broken (beside "fn ADrop() {}") = true ∧
    refusal (beside "fn APartialEq() {}") = none := by decide +kernel
example : broken "#[derive] #[derive(Copy, Drop)] struct A { a: u8 }" = true := by decide +kernel

/-! Names that the elaborator resolves itself cannot be declared. -/

example : ["core", "assert", "panic"].map (fun x => refusal ("fn " ++ x ++ "() {}")) =
    ["core", "assert", "panic"].map (fun x =>
      some (.unsupported ("a declaration of `" ++ x ++ "`"))) := by decide +kernel

/-! A variant inside another pattern is legal in `match` and `if let`, but not in `let`. -/

example : refusal "fn f(x: Option<Option<u8>>) -> u8 { match x { Some(Some(y)) => y, _ => 0 } }" =
    some (.unsupported "an enum variant inside another pattern") := by decide +kernel
example : broken "fn f(x: Option<u8>) -> u8 { let (Some(y), _) = (x, 1_u8); y }" = true := by
  decide +kernel

/-! The head of a `while` is outside its loop, so a jump there has no loop. With a loop around it
Cairo sometimes accepts the jump, and the reader does not. `return` and jumps of a loop inside the
head are read. -/

/-- A loop with this head. -/
abbrev headed (head : String) : String := f8 ("while ({ " ++ head ++ " false }) {} x")

example : broken (headed "if x > 3 { break; }") = true ∧
    broken (headed "if x > 3 { continue; }") = true ∧
    broken (f8 "while let Some(_) = ({ if x > 3 { break; } Some(x) }) {} x") = true := by
  decide +kernel
example : refusal (f8 "loop { while ({ if x > 3 { break; } false }) {} break 5; }") =
    some (.unsupported "`break` in the head of a `while`") := by decide +kernel
example : refusal (headed "if x > 3 { return 7; }") = none ∧
    refusal (headed "loop { break; }") = none ∧
    refusal (f8 "while x > 3 { if x > 4 { break; } }  x") = none := by decide +kernel

/-! A loop body gives no value, and a type that is only inferred to be `()` does not count. A
`break` with a jump as its value does not merge with other ones. -/

example : broken (f8 "while x > 3 { 5_u8 } x") = true ∧
    refusal (f8 "while x > 3 { () } x") = none ∧
    refusal (f8 "while x > 3 { loop { break; } } x") = none := by decide +kernel
example : [f8 "while x > 3 { None.unwrap() } x",
      f8 "while x > 3 { loop { if x > 4 { break None.unwrap(); } break; } } x"].map refusal =
    List.replicate 2 (some (.unsupported "the end of a loop body with an inferred type")) := by
  decide +kernel
example : refusal (f8 "loop { if x > 3 { break { return 1; }; } break 5; }") =
    some (.unsupported "a jump where a value is needed") := by decide +kernel
/-- Cairo drops the value of a block without a semicolon. The reader refuses it. -/
example : refusal (f8 "{ 5_u8 } x") =
    some (.unsupported "a block whose value is not used") := by decide +kernel

/-! A type is known where the expression ends that made it, and only a number may wait longer. A
compound assignment has a type for each side, so the right side says nothing about the left one. -/

/-- The variable that these texts leave open. -/
abbrev waits (x : String) : Option Refusal :=
  some (.unsupported ("the variable `" ++ x ++ "` with a type that is not known yet"))

example : refusal (f8 "let mut n = x.into(); n *= 1_u16; 5") = waits "n" ∧
    refusal (f8 "let mut y = None.unwrap(); y -= 1_u16; 5") = waits "y" ∧
    refusal (f8 "let y = None; let _z: Option<u8> = y; x") = waits "y" ∧
    refusal (f8 "let mut n = 1; n *= x; n") = none ∧
    refusal (f8 "let mut n: u16 = x.into(); n *= 1_u16; 5") = none := by decide +kernel
example : refusal ("use core::num::traits::WrappingAdd;\n" ++
      f8 "let mut n = 1; n += x; n.wrapping_add(x)") =
    some (.unsupported "`wrapping_add` of a number without a suffix") := by decide +kernel

/-! The right side of `&&` and `||` has to give a value on some path. The compiler of 2.22.0 crashes
on the others, also if the jump is deep inside. -/

/-- A test whose right side is this text. -/
abbrev guarded (op right : String) : Option Refusal :=
  refusal ("fn g(b: bool) -> bool { b }\n\
    fn f(x: u8) -> bool { x != 0 " ++ op ++ " " ++ right ++ " }")

example : ["g({ return false; })", "g(loop { return true; })", "g(panic(array![1]))",
      "g(g({ if x == 1 { return true; } else { return false; } }))",
      "{ let y = g({ return true; }); y }",
      "(true == g({ return true; }))"].map (guarded "&&") =
    List.replicate 6 (some (.unsupported "a right side of `&&` that never gives a value")) := by
  decide +kernel
/-- If the jump is the operand itself, its type is enough for the refusal. -/
example : ["{ return false; }", "loop { return true; }", "panic(array![1])"].map (guarded "||") =
    List.replicate 3 (some (.unsupported "a jump where a value is needed")) := by decide +kernel
example : guarded "||" "g({ return false; })" =
    some (.unsupported "a right side of `||` that never gives a value") := by decide +kernel
example : ["{ if x == 1 { return true; } false }", "loop { break true; }",
      "match Some(x) { Some(_) => { return true; }, None => false }",
      "{ while x != 0 { return true; } true }"].map (guarded "&&") = List.replicate 4 none := by
  decide +kernel
/-- The left side may leave the function. -/
example : refusal "fn f(x: u8) -> bool { g({ return false; }) && x != 0 } fn g(b: bool) -> bool { b }" =
    none := by decide +kernel

/-! A variant without its value is a value only if its payload is declared as `()`. -/

example : broken "fn f() -> Result<(), u8> { Ok }" = true ∧
    broken "fn f() -> Option<()> { Option::Some }" = true ∧
    broken (f8 "if Some == Some(()) { x } else { 1 }") = true ∧
    refusal "fn f() -> Option<()> { None }" = none ∧
    refusal "fn f() -> Result<(), u8> { Ok(()) }" = none := by decide +kernel

/-! `array!` declares a variable around its elements. -/

example : refusal ("fn f(__array_builder_macro_result__: felt252) {\n\
      panic(array![__array_builder_macro_result__]) }") =
    some (.unsupported "a name that starts with `__`, like in macros") := by decide +kernel

/-! `u256` is in the prelude of Cairo, and `u512` needs its import. Both are structs of `u128` limbs. -/

example : refusal (f8 "let _y = 5_u256; x") = none ∧
    refusal (f8 "let _y = u256 { low: 1, high: 2 }; x") = none ∧
    broken (f8 "let u256 { low: _, high: _ } = x; x") = true ∧
    broken (f8 "let y = 5_u256 + x; x") = true ∧
    refusal "fn f(x: u512) {}" = some (.unsupported "type `u512`") ∧
    refusal "use core::integer::u512;\nfn f(x: u512) -> u128 {\n    x.limb3\n}\n" = none := by
  decide +kernel

/-- A refused text has no meaning. -/
example : ¬ Source.Defined (meaning (bytes "const N: u8 = 1;") .unmetered .free)
    (bytes "const N: u8 = 1;") :=
  refused_undefined (r := .unsupported "`const` declaration") (by rfl)

/-- An ill-typed core program does not pass the check, and neither does a call cycle without a gas
site. -/
example : (single .felt (brk (f 1))).check = false ∧ (single (.int u8) (n u16 1)).check = false ∧
    triangle.check = true ∧ Program.check (triangle.map ({ · with site := false })) = false := by
  decide +kernel

/-! ## The text of a tree -/

/-- `a - b`. -/
abbrev minus (a b : Ex) : Ex := .bin "-" a b
/-- A variable. -/
abbrev name (x : String) : Ex := .path [x]

/-- Subtraction groups to the left. The tree that groups to the right has no text, and neither has
a sum below a product. So a parser with a wrong precedence cannot pass. -/
example : (minus (minus (name "a") (name "b")) (name "c")).toks =
      some [.word "a", .sym "-", .word "b", .sym "-", .word "c"] ∧
    (minus (name "a") (minus (name "b") (name "c"))).toks = none ∧
    (Ex.bin "*" (minus (name "a") (name "b")) (name "c")).toks = none ∧
    (Ex.bin "*" (.paren (minus (name "a") (name "b"))) (name "c")).toks.isSome := by decide +kernel
/-- A statement without a semicolon cannot stand before `-`, which Cairo reads as an operator. -/
example : Stmt.all [.expr (.block []) false, .expr (.un "-" (name "x")) false] = none := by
  decide +kernel
/-- A struct cannot stand in the head of an `if`. -/
example : (Ex.when (.test (.struct "S" [] false)) []).toks = none := by decide +kernel
/-- A keyword is no name. So `return (x);` is not also the text of a call, and `if (x) {}` not that
of a call and a block. -/
example : (Ex.path ["true"]).toks = none ∧ (Pat.bind false "_").toks = none ∧
    (Ex.call ["return"] [.val (name "x")] false).toks = none ∧
    (Ex.call ["if"] [.val (name "x")] false).toks = none ∧
    (Ex.struct "loop" [] false).toks = none ∧ (Ex.flag true).toks = some [.word "true"] := by
  decide +kernel
/-- `ref`, `mut`, semicolons and trailing commas are part of the text. -/
example : (Arg.ref (name "x")).toks ≠ (Arg.val (name "x")).toks ∧
    (Pat.bind true "x").toks ≠ (Pat.bind false "x").toks ∧
    (Stmt.expr (name "x") true).toks ≠ (Stmt.expr (name "x") false).toks ∧
    (Ex.tuple [name "x"] true).toks ≠ (Ex.paren (name "x")).toks := by decide +kernel

end HairyCairoSpec.Cairo.SourceExamples
