import HairyCairoSpec.Cairo.Meaning

/-!
# Examples and controls for the source semantics

Six corpus programs and a table of evaluation-order probes, written by hand in the core. The
kernel computes their results. `tools/check_cairo_semantics.py` runs the same functions, on more
arguments, through the pinned 2.22.0 compiler. The controls show what the semantics rejects. The
transcriptions are not a binding to source bytes; that needs the reader.
-/

namespace HairyCairoSpec.Cairo.Examples

open Expr

/-! ## Shorthand -/

/-- An integer literal. -/
abbrev n (t : IntTy) (z : Int) : Expr := lit (.int t z)
/-- A `felt252` literal. -/
abbrev f (x : Felt) : Expr := lit (.felt x)
/-- A variable, or a field of one. -/
abbrev v (slot : Nat) (path : List Nat := []) : Expr := place ⟨slot, path⟩
/-- An operation on two operands. -/
abbrev op (p : Prim) (a b : Expr) : Expr := prim p [a, b]
/-- `+`. -/
abbrev add (t : IntTy) : Expr → Expr → Expr := op (.ar .add t)
/-- `-`. -/
abbrev sub (t : IntTy) : Expr → Expr → Expr := op (.ar .sub t)
/-- `*`. -/
abbrev mul (t : IntTy) : Expr → Expr → Expr := op (.ar .mul t)
/-- `+` on `felt252`. -/
abbrev fadd : Expr → Expr → Expr := op (.feltAr .add)
/-- `Option::unwrap`. -/
abbrev unwrap (t : Ty) (e : Expr) : Expr := op (.expect t) e (f (short "Option::unwrap failed."))
/-- Runs a function without a gas counter. -/
def go (P : Program) (entry : Nat) (args : List Val := []) (cut : Option Nat := none)
    (fuel : Nat := 60) : Option (Option Ending) := (exec P cut fuel ⟨entry, args, [], 0⟩).ending?
/-- A normal return. -/
abbrev returns (x : Val) : Option (Option Ending) := some (some (.returned x []))
/-- A panic with one short string. -/
abbrev panics (s : String) : Option (Option Ending) := some (some (.panicked [short s]))
/-- A stuck run. -/
abbrev isStuck : Option (Option Ending) := some none

/-! ## Corpus programs -/

/-- `panic_path`: `checked_div` and `main`, in source order. -/
def panicPath : Program := [
  ⟨[.int u32, .int u32], [], .int u32,
    seq .unit (op .assert (prim .not [op (.eq (.int u32)) (v 1) (n u32 0)])
      (f (short "division by zero"))) (op (.div u32) (v 0) (v 1)), true, false⟩,
  ⟨[], [], .int u32,
    add u32 (call 0 [n u32 10, n u32 2] []) (call 0 [n u32 1, n u32 0] []), true, false⟩]

/-- `DivRem::div_rem(a, d.try_into().unwrap())`. -/
abbrev divRemLit (t : IntTy) (a : Expr) (d : Int) : Expr :=
  op (.divRem t) a (unwrap (.nonzero (.int t)) (prim (.toNonZero (.int t)) [n t d]))
/-- The type of a quotient and a remainder. -/
abbrev pair (t : IntTy) : Ty := .tup [.int t, .int t]
/-- `into::<u128>`. -/
abbrev up (t : IntTy) (e : Expr) : Expr := prim (.into t u128) [e]

/-- `div_rem`: `mix` and `main`, in source order. -/
def divRem : Program := [
  ⟨[.int u32, .int u64, .int u128], [], .int u128,
    letE (pair u32) (divRemLit u32 (v 0) 7) <| letE (pair u64) (divRemLit u64 (v 1) 1000003) <|
    letE (pair u128) (divRemLit u128 (v 2) 0xfffffffffffffffb) <|
    add u128 (add u128 (add u128 (add u128 (add u128 (up u32 (v 3 [0])) (up u32 (v 3 [1])))
      (up u64 (v 4 [0]))) (up u64 (v 4 [1]))) (v 5 [0])) (v 5 [1]), true, false⟩,
  ⟨[], [], .int u128, call 0 [n u32 4000000000, n u64 0xfedcba9876543210,
    n u128 0xfedcba9876543210fedcba9876543210] [], true, false⟩]

/-- `small_checks`: `score` and `main`, in source order. -/
def smallChecks : Program := [
  ⟨[.int u16, .int u16, .int u8, .int u8], [], .int u16,
    ite (op (.eq (.int u8)) (v 2) (v 3)) (sub u16 (add u16 (v 0) (v 1)) (n u16 1))
      (add u16 (sub u16 (v 0) (v 1)) (n u16 1)), true, false⟩,
  ⟨[], [], pair u16, tuple [call 0 [n u16 60000, n u16 210, n u8 7, n u8 7] [],
    call 0 [n u16 712, n u16 59, n u8 0, n u8 255] []], true, false⟩]

/-- `Point { x, y }` with literals. -/
abbrev point (x y : Int) : Expr := struct [(0, n i64 x), (1, n i64 y)]
/-- The distance of one coordinate. -/
abbrev distance (k : Nat) : Expr :=
  ite (op (.cmp .gt i64) (v 0 [k]) (v 1 [k])) (sub i64 (v 0 [k]) (v 1 [k]))
    (sub i64 (v 1 [k]) (v 0 [k]))

/-- `tuple_struct`: `manhattan` and `main`, in source order. -/
def tupleStruct : Program := [
  ⟨[pair i64, pair i64], [], .tup [.int i64, .bool],
    letE (.int i64) (distance 0) <| letE (.int i64) (distance 1) <|
    tuple [add i64 (v 2) (v 3), op (.eq (pair i64)) (v 0) (v 1)], true, false⟩,
  ⟨[], [], .int i64, letE (.tup [.int i64, .bool]) (call 0 [point (-3) 7, point 10 (-2)] [])
    (ite (v 0 [1]) (n i64 0) (v 0 [0])), true, false⟩]

/-- `e?` on an `Option<u64>`, whose payload lands in `slot`. -/
abbrev try? (e : Expr) (slot : Nat) : Expr :=
  mat [.int u64, .unit] e [v slot, ret (lit (.option none))]
/-- The magnitude of coordinate `k`, with `slot` the first free slot. -/
abbrev magnitude (k slot : Nat) : Expr :=
  ite (op (.cmp .lt i64) (v 0 [k]) (n i64 0))
    (try? (prim (.tryInto i64 u64) [prim (.neg i64) [v 0 [k]]]) (slot + 1))
    (try? (prim (.tryInto i64 u64) [v 0 [k]]) (slot + 1))
/-- `manhattan(point).unwrap_or(0)`. -/
abbrev magnitudeOr0 (x y : Int) : Expr :=
  op (.unwrapOr (.int u64)) (call 0 [point x y] []) (n u64 0)

/-- `struct_option`: `manhattan` and `main`, in source order. -/
def structOption : Program := [
  ⟨[pair i64], [], .option (.int u64),
    letE (.int u64) (magnitude 0 1) <| letE (.int u64) (magnitude 1 2) <|
    prim (.variant [.int u64, .unit] 0) [add u64 (v 1) (v 2)], true, false⟩,
  ⟨[], [], .int u64, add u64 (magnitudeOr0 (-17) 25) (magnitudeOr0 3 (-4)), true, false⟩]

/-- `u128_math`: `mix` and `main`, in source order. -/
def u128Math : Program := [
  ⟨[.int u128, .int u128], [], .int u128,
    letE (.tup [.int u128, .bool]) (op (.overflowing .add u128) (v 0) (v 1)) <|
    letE (.int u128) (mul u128 (add u128 (v 1) (n u128 0x10000000000000000)) (n u128 0xffff)) <|
    ite (v 2 [1]) (add u128 (v 2 [0]) (op (.div u128) (v 3) (n u128 3)))
      (op (.rem u128) (v 3) (n u128 7)), true, false⟩,
  ⟨[], [], .int u128, call 0 [n u128 0xffffffffffffffffffffffffffffffff, n u128 5] [],
    true, false⟩]

/-! The results that the corpus pins for `main`. -/

example : go panicPath 1 = some (some (.panicked [133470392427646278640911107583063192175])) := by
  decide +kernel
example : go divRem 1 = returns (.int u128 36319607808179287520) := by decide +kernel
example : go smallChecks 1 = returns (.tup [.int u16 60209, .int u16 654]) := by decide +kernel
example : go tupleStruct 1 = returns (.int i64 22) := by decide +kernel
example : go structOption 1 = returns (.int u64 49) := by decide +kernel
example : go u128Math 1 = returns (.int u128 402969124290185155160749) := by decide +kernel

/-! The helpers panic with the data of the operation that fails. -/

example : go smallChecks 0 [.int u16 65535, .int u16 1, .int u8 0, .int u8 0] =
    panics "u16_add Overflow" := by decide +kernel
example : go smallChecks 0 [.int u16 0, .int u16 0, .int u8 0, .int u8 0] =
    panics "u16_sub Overflow" := by decide +kernel
example : go tupleStruct 0 [.tup [.int i64 (2 ^ 63 - 1), .int i64 0],
    .tup [.int i64 (-1), .int i64 0]] = panics "i64_sub Overflow" := by decide +kernel
example : go structOption 0 [.tup [.int i64 (-2 ^ 63), .int i64 0]] =
    panics "i64_neg Underflow" := by decide +kernel

/-! ## Evaluation order -/

/-- A probe: a function of `mut x: felt252`, with its value at `x = 1`. The Cairo text with the
same name is in `tools/check_cairo_semantics.py`. -/
structure Probe where
  /-- The Cairo function. -/
  name : String
  /-- The result type. -/
  out : Ty
  /-- The body. `x` is slot 0. -/
  body : Expr
  /-- The value at 1, as observed with the pinned compiler. -/
  value : Val

/-- `{ x = 7; x }`. -/
abbrev x7 : Expr := seq .unit (assign ⟨0, []⟩ (f 7)) (v 0)
/-- `{ x += 1; x }`. -/
abbrev next : Expr := seq .unit (assign ⟨0, []⟩ (fadd (v 0) (f 1))) (v 0)
/-- Two fields. -/
abbrev two : Ty := .tup [.felt, .felt]
/-- A tuple of felts. -/
abbrev felts (xs : List Felt) : Val := .tup (xs.map .felt)
/-- `let mut s = S { a: x, b: 2 }; body`, with `s` in slot 1. -/
abbrev withStruct (body : Expr) : Expr := letE two (struct [(0, v 0), (1, f 2)]) body
/-- `{ s.a = 9; s.a }`, or the same for field `b`. -/
abbrev s9 (k : Nat) : Expr := seq .unit (assign ⟨1, [k]⟩ (f 9)) (v 1 [k])

/-- Functions that the probes call: `inc(ref r)`, `inc_by(v, ref r)`, `both(ref a, ref b)` and
`digits(a, b)`. -/
def helpers : Program := [
  ⟨[], [.felt], .felt, next, true, false⟩,
  ⟨[.felt], [.felt], .felt, seq .unit (assign ⟨1, []⟩ (fadd (v 1) (v 0))) (v 1), true, false⟩,
  ⟨[], [.felt, .felt], .unit, seq .unit (assign ⟨0, []⟩ (fadd (v 0) (f 10)))
    (assign ⟨1, []⟩ (op (.feltAr .mul) (v 1) (f 3))), true, false⟩,
  ⟨[.felt, .felt], [], .felt, fadd (op (.feltAr .mul) (v 0) (f 10)) (v 1), true, false⟩]

/-- The probes. -/
def probes : List Probe := [
  ⟨"tuple_place", two, tuple [v 0, x7], felts [7, 7]⟩,
  ⟨"tuple_sum", two, tuple [fadd (v 0) (f 0), x7], felts [1, 7]⟩,
  ⟨"tuple_struct", .tup [two, .felt], withStruct (tuple [v 1, seq .felt (s9 0) (v 0)]),
    .tup [felts [9, 2], .felt 1]⟩,
  ⟨"tuple_blocks", .tup [.felt, .felt, .felt], tuple [next, next, next], felts [4, 4, 4]⟩,
  ⟨"struct_written", two, struct [(0, v 0), (1, x7)], felts [1, 7]⟩,
  ⟨"struct_reversed", two, struct [(1, x7), (0, v 0)], felts [7, 7]⟩,
  ⟨"struct_base", two,
    withStruct (struct [(0, seq .felt (s9 1) (f 1)), (1, v 1 [1])]), felts [1, 9]⟩,
  ⟨"struct_base_kept", .tup [two, .felt],
    withStruct (tuple [struct [(0, f 5), (1, v 1 [1])], s9 1]), .tup [felts [5, 2], .felt 9]⟩,
  ⟨"and_strict", .tup [.bool, .felt],
    tuple [ite (op (.eq .felt) (v 0) (f 1)) (lit (.bool true)) (lit (.bool false)), x7],
    .tup [.bool true, .felt 7]⟩,
  ⟨"snapshot_late", two, withStruct (letE two (tuple [v 1 [0], s9 0])
    (tuple [prim (.desnap .felt) [v 2 [0]], v 2 [1]])), felts [9, 9]⟩,
  ⟨"desnap_strict", two, letE .felt (v 0) (tuple [prim (.desnap .felt) [v 1], x7]), felts [1, 7]⟩,
  ⟨"some_tuple", .option two, prim (.variant [two, .unit] 0) [tuple [v 0, x7]],
    .option (some (felts [7, 7]))⟩,
  ⟨"some_strict", .tup [.option .felt, .felt], tuple [prim (.variant [.felt, .unit] 0) [v 0], x7],
    .tup [.option (some (.felt 1)), .felt 7]⟩,
  ⟨"match_strict", two,
    tuple [mat [.felt, .unit] (prim (.variant [.felt, .unit] 0) [f 1]) [v 0, f 0], x7],
    felts [1, 7]⟩,
  ⟨"if_strict", two, tuple [ite (op (.eq .felt) (v 0) (f 1)) (v 0) (f 0), x7], felts [1, 7]⟩,
  ⟨"block_let", two, tuple [letE .felt (v 0) (v 1), x7], felts [1, 7]⟩,
  ⟨"block_outer", two, tuple [letE .felt (f 3) (v 0), x7], felts [7, 7]⟩,
  ⟨"block_mixed", .tup [two, .felt], tuple [letE .felt (f 3) (tuple [v 0, v 1]), x7],
    .tup [felts [7, 3], .felt 7]⟩,
  ⟨"member_strict", two,
    tuple [prim (.proj [.felt, .felt] 0) [struct [(0, v 0), (1, f 0)]], x7], felts [1, 7]⟩,
  ⟨"let_tuple", two, letE two (tuple [v 0, x7]) (v 1), felts [7, 7]⟩,
  ⟨"let_strict", two, letE .felt (v 0) (seq .unit (assign ⟨0, []⟩ (f 7)) (tuple [v 1, v 0])),
    felts [1, 7]⟩,
  ⟨"return_tuple", two,
    seq .unit (ite (op (.eq .felt) (v 0) (f 1)) (ret (tuple [v 0, x7])) (lit .unit))
      (lit (felts [0, 0])), felts [7, 7]⟩,
  ⟨"break_tuple", two, loop two (brk (tuple [v 0, x7])), felts [7, 7]⟩,
  ⟨"loop_strict", two, tuple [loop .felt (brk (v 0)), x7], felts [1, 7]⟩,
  ⟨"operand_strict", .felt, op (.feltAr .sub) (v 0) x7, .felt (-6)⟩,
  ⟨"argument_strict", .felt, call 3 [v 0, x7] [], .felt 17⟩,
  ⟨"operands", .felt, fadd (op (.feltAr .mul) (v 0) (f 10)) x7, .felt 17⟩,
  ⟨"assign_last", .felt,
    seq .unit (assign ⟨0, []⟩ (seq .unit (assign ⟨0, []⟩ (f 5)) (fadd (v 0) (f 1)))) (v 0),
    .felt 6⟩,
  ⟨"compound_last", .felt,
    seq .unit (letE .felt (seq .unit (assign ⟨0, []⟩ (f 5)) (f 1))
      (assign ⟨0, []⟩ (fadd (v 0) (v 1)))) (v 0), .felt 6⟩,
  ⟨"ref_last", .felt, call 1 [seq .unit (assign ⟨0, []⟩ (f 100)) (v 0)] [⟨0, []⟩], .felt 200⟩,
  ⟨"ref_tuple", two, tuple [v 0, call 0 [] [⟨0, []⟩]], felts [2, 2]⟩,
  ⟨"ref_alias", .felt, seq .unit (call 2 [] [⟨0, []⟩, ⟨0, []⟩]) (v 0), .felt 3⟩,
  ⟨"ref_fields", two, withStruct (seq .unit (call 2 [] [⟨1, [0]⟩, ⟨1, [1]⟩]) (v 1)),
    felts [11, 6]⟩,
  ⟨"loop_count", .felt, letE .felt (f 0) (loop .felt (seq .unit
    (ite (op (.eq .felt) (v 0) (f 5)) (brk (v 1)) (lit .unit))
    (seq .unit (assign ⟨0, []⟩ (fadd (v 0) (f 1)))
      (assign ⟨1, []⟩ (fadd (v 1) (v 0)))))), .felt 14⟩]

/-- The helpers, and then the probes in order. -/
def order : Program :=
  helpers ++ probes.map fun p => ⟨[.felt], [], p.out, p.body, true, false⟩

/-- **Every probe has the observed value.** -/
theorem probes_agree : (List.range probes.length).all (fun k =>
    decide (go order (helpers.length + k) [.felt 1] = probes[k]?.map fun p =>
      some (.returned p.value []))) = true := by decide +kernel

/-- Control: reading a tuple strictly from left to right gives another answer than upstream. -/
example : go order helpers.length [.felt 1] ≠ returns (felts [1, 7]) := by decide +kernel

/-! ## Arithmetic controls -/

/-- One operation on `i8` literals. -/
def onI8 (p : Prim) (out : Ty) (xs : List Int) : Option (Option Ending) :=
  go [⟨[], [], out, prim p (xs.map (n i8)), true, false⟩] 0

example : onI8 (.ar .add i8) (.int i8) [127, 1] = panics "i8_add Overflow" := by decide +kernel
example : onI8 (.ar .add i8) (.int i8) [-128, -1] = panics "i8_add Underflow" := by decide +kernel
example : onI8 (.ar .sub i8) (.int i8) [-128, 1] = panics "i8_sub Underflow" := by decide +kernel
example : onI8 (.ar .mul i8) (.int i8) [127, -2] = panics "i8_mul Overflow" := by decide +kernel
/-- The least value by `-1` panics in all three operations, also where only the remainder is
used. -/
example : onI8 (.div i8) (.int i8) [-128, -1] = panics "attempt to divide with overflow" ∧
    onI8 (.rem i8) (.int i8) [-128, -1] = panics "attempt to divide with overflow" ∧
    onI8 (.divRem i8) (pair i8) [-128, -1] = panics "attempt to divide with overflow" := by
  decide +kernel
/-- Division truncates. Floor division would give -4 and 1. -/
example : onI8 (.div i8) (.int i8) [-7, 2] = returns (.int i8 (-3)) ∧
    onI8 (.rem i8) (.int i8) [-7, 2] = returns (.int i8 (-1)) := by decide +kernel
/-- Zero is not a `NonZero`, so `div_rem` by zero is stuck and `/` by zero panics. -/
example : onI8 (.divRem i8) (pair i8) [1, 0] = isStuck ∧
    onI8 (.div i8) (.int i8) [1, 0] = panics "Division by 0" := by decide +kernel
/-- Arrays have no silent equality, and `u8` does not convert into `i8` without a test. -/
example : (Prim.eq (.arr .felt)).sig = none ∧ (Prim.into u8 i8).sig = none ∧
    (Prim.into u8 i16).sig.isSome ∧ (Prim.overflowing .mul i8).sig = none := by decide +kernel

/-! ## Outcomes stay apart -/

/-- One closed function. -/
abbrev single (out : Ty) (e : Expr) : Program := [⟨[], [], out, e, true, false⟩]
/-- `panic(array![xs])`. -/
abbrev panicWith (xs : List Expr) : Expr := prim .panic [prim (.array .felt xs.length) xs]

/-- The sum of 0 to `k`, by recursion. The function lies on a call cycle. -/
def triangle : Program := [⟨[.felt], [], .felt, ite (op (.eq .felt) (v 0) (f 0)) (f 0)
  (fadd (v 0) (call 0 [op (.feltAr .sub) (v 0) (f 1)] [])), true, true⟩]

example : go triangle 0 [.felt 3] = returns (.felt 6) := by decide +kernel
/-- Four gas sites: four successful withdrawals are enough, and three are not. -/
example : go triangle 0 [.felt 3] (some 4) = returns (.felt 6) ∧
    go triangle 0 [.felt 3] (some 3) = some (some .outOfGas) := by decide +kernel
/-- Low fuel shows nothing. It is not a panic, out of gas or divergence. -/
example : go triangle 0 [.felt 3] none 5 = none := by decide +kernel
/-- A program that panics with upstream's gas message has panicked. -/
example : go (single .never (panicWith [f (short "Out of gas")])) 0 = panics "Out of gas" ∧
    panics "Out of gas" ≠ some (some .outOfGas) := by decide +kernel
/-- Panic data may be empty, and an inner panic replaces the outer one. -/
example : go (single .never (panicWith [])) 0 = some (some (.panicked [])) ∧
    go (single .never (panicWith [mat [] (panicWith [f 65]) []])) 0 =
      some (some (.panicked [65])) := by decide +kernel
/-- A skipped operand cannot panic. -/
example : go (single .bool (ite (lit (.bool false)) (mat [] (panicWith [f 65]) [])
    (lit (.bool false)))) 0 = returns (.bool false) := by decide +kernel

/-! Ill-typed programs and inputs are stuck: a sum of two types, a stray `break`, a result of the
wrong width, an argument of the wrong width, an argument out of range and a missing entry. -/

example : go (single .felt (fadd (f 1) (n u16 1))) 0 = isStuck := by decide +kernel
example : go (single .felt (brk (f 1))) 0 = isStuck := by decide +kernel
example : go (single (.int u8) (n u16 1)) 0 = isStuck := by decide +kernel
example : go panicPath 0 [.int u16 1, .int u32 1] = isStuck := by decide +kernel
example : go panicPath 0 [.int u32 (2 ^ 32), .int u32 1] = isStuck := by decide +kernel
example : go panicPath 2 = isStuck := by decide +kernel

/-- An entry may take `ref` parameters, and their final values are observed. -/
example : (exec helpers none 9 ⟨2, [], [.felt 1, .felt 2], 0⟩).ending? =
    some (some (.returned .unit [.felt 11, .felt 6])) := by decide +kernel

/-! ## A whole domain: `panic_path` -/

theorem has_quotient {a b : Int} (ha : u32.has a = true) (hb : u32.has b = true) :
    u32.has (a.tdiv b) = true := by
  rw [IntTy.has_iff] at *
  simp only [IntTy.lo, IntTy.hi] at *
  have := Int.tdiv_nonneg ha.1 hb.1
  have := Int.tdiv_le_self b ha.1
  simp at *; omega

/-- The three operations of `checked_div`. -/
theorem checked_div_ops {a b : Int} (ha : u32.has a = true) (hb : u32.has b = true) :
    (Prim.eq (.int u32)).eval [.int u32 b, .int u32 0] = .value (.bool (decide (b = 0))) ∧
    Prim.not.eval [.bool (decide (b = 0))] = .value (.bool (decide (b ≠ 0))) ∧
    Prim.assert.eval [.bool (decide (b ≠ 0)), .felt (short "division by zero")] =
      (if b = 0 then .panic [short "division by zero"] else .value .unit) ∧
    (b ≠ 0 → (Prim.div u32).eval [.int u32 a, .int u32 b] = .value (.int u32 (a.tdiv b))) := by
  have zero : u32.has 0 = true := by decide
  refine ⟨?_, ?_, ?_, fun z => ?_⟩
  · rw [Prim.eval_row rfl (by simp [Ty.hasAll, Ty.has, hb, zero])]
    unfold Prim.row
    simp
  · by_cases z : b = 0 <;> simp only [z, ne_eq, not_true_eq_false, not_false_eq_true,
      decide_true, decide_false] <;> decide +kernel
  · by_cases z : b = 0 <;> simp only [z, ne_eq, not_true_eq_false, not_false_eq_true,
      decide_true, decide_false, ite_true, ite_false] <;> decide +kernel
  · rw [Prim.eval_row rfl (by simp [Ty.hasAll, Ty.has, ha, hb])]
    unfold Prim.row
    simp [dividedChecked, divided, z, has_quotient ha hb]

/-- `checked_div` on all arguments, by one symbolic run. -/
theorem checked_div_run {a b : Int} (ha : u32.has a = true) (hb : u32.has b = true) :
    go panicPath 0 [.int u32 a, .int u32 b] none 8 = if b = 0 then panics "division by zero"
      else returns (.int u32 (a.tdiv b)) := by
  obtain ⟨equal, negate, test, divide⟩ := checked_div_ops ha hb
  have args : Ty.hasAll [.int u32, .int u32] [.int u32 a, .int u32 b] = true := by
    simp [Ty.hasAll, Ty.has, ha, hb]
  have result : (Ty.int u32).has (.int u32 (a.tdiv b)) = true := by
    simp [Ty.has, has_quotient ha hb]
  have none : Ty.hasAll [] [] = true := rfl
  by_cases z : b = 0
  · subst z
    simp only [decide_true, ne_eq, not_true_eq_false, decide_false] at equal negate test
    simp [go, exec, eval, step, panicPath, values, value, force, Opd.force, Place.read, Val.get,
      bind, M.seq, pure, getEnv, setEnv, lift, require, reply, enter, panic, Place.slots,
      Place.readAll, args, none, equal, negate, test, Res.ending?]
  · have divide := divide z
    simp only [z, decide_false, ne_eq, not_false_eq_true, decide_true, ite_false]
      at equal negate test
    simp [go, exec, eval, step, panicPath, values, value, force, Opd.force, Place.read, Val.get,
      bind, M.seq, pure, getEnv, setEnv, lift, require, reply, enter, returned, leaveCall,
      Place.slots, Place.readAll, writeAll, args, none, equal, negate, test, divide, result,
      Res.ending?, z]

/-- Every admitted invocation of `panic_path`: `main`, and `checked_div` on two `u32`. -/
theorem panic_path_domain {i : Invocation} (h : panicPath.admits .unmetered i = true) :
    i = ⟨1, [], [], 0⟩ ∨ ∃ a b, u32.has a = true ∧ u32.has b = true ∧
      i = ⟨0, [.int u32 a, .int u32 b], [], 0⟩ := by
  obtain ⟨entry, args, refs, gas⟩ := i
  match entry with
  | 1 =>
    simp only [Program.admits, panicPath, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Bool.true_and, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨a, r⟩, rfl⟩ := h
    have a := Ty.hasAll_length a
    have r := Ty.hasAll_length r
    simp only [List.length_nil, List.length_eq_zero_iff] at a r
    exact .inl (by rw [a, r])
  | 0 =>
    simp only [Program.admits, panicPath, List.getElem?_cons_zero, Bool.true_and,
      Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨pair, r⟩, rfl⟩ := h
    have r := Ty.hasAll_length r
    simp only [List.length_nil, List.length_eq_zero_iff] at r
    obtain ⟨x, y, rfl, hx, hy⟩ := Ty.hasAll_two pair
    obtain ⟨a, rfl, ha⟩ := Ty.has_int hx
    obtain ⟨b, rfl, hb⟩ := Ty.has_int hy
    exact .inr ⟨a, b, ha, hb, by rw [r]⟩
  | k + 2 => simp [Program.admits, panicPath] at h

/-- Every admitted run of `panic_path` returns or panics. In particular none is stuck and none
diverges. Both endings occur. -/
theorem panic_path_ends {i : Invocation} (h : panicPath.admits .unmetered i = true) :
    (∃ d, Behaves panicPath .free i (some (.panicked d))) ∨
      ∃ x, Behaves panicPath .free i (some (.returned x [])) := by
  rcases panic_path_domain h with rfl | ⟨a, b, ha, hb, rfl⟩
  · exact .inl ⟨[short "division by zero"], .done 60 _ rfl (by decide +kernel)⟩
  · have run := checked_div_run ha hb
    by_cases z : b = 0
    · exact .inl ⟨_, .done 8 _ rfl (run.trans (ite_eq_left z))⟩
    · exact .inr ⟨_, .done 8 _ rfl (run.trans (ite_eq_right z))⟩

/-- The contract instance holds for a program that panics, over its whole domain. -/
theorem panic_path_defined :
    Source.Defined (panicPath.meaning .unmetered .free) panicPath := by
  refine Program.defined_iff.mpr
    ⟨⟨⟨1, [], [], 0⟩, by decide +kernel⟩, fun ⟨i, h⟩ stuck => ?_⟩
  rcases panic_path_ends h with ⟨_, b⟩ | ⟨_, b⟩
  · exact nomatch stuck.unique b
  · exact nomatch stuck.unique b

/-- Control: a stray `break` is not defined, although its domain is not empty. -/
example : ¬ Source.Defined ((single .felt (brk (f 1))).meaning .unmetered .free)
    (single .felt (brk (f 1))) := fun h =>
  h.safe ⟨⟨0, [], [], 0⟩, by decide +kernel⟩ ⟨rfl, .done 9 _ rfl (by decide +kernel)⟩

/-- Control: a tariff that refuses everything also satisfies `Source.Defined`. A claim that a
metered program does its work needs a separate statement about sufficient gas. -/
theorem refusing_defined :
    Source.Defined (panicPath.meaning .metered ⟨fun _ => true, fun _ => none, fun _ => 0⟩)
      panicPath :=
  Program.defined_iff.mpr ⟨⟨⟨1, [], [], 0⟩, by decide +kernel⟩, fun _ stuck =>
    nomatch stuck.unique (.refused rfl)⟩

/-! ## Loops -/

/-- `loop {}`. -/
abbrev spin : Expr := loop .unit (lit .unit)

theorem spin_timeout : ∀ n s, eval (single .unit spin) none n spin s = .timeout
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, s => by
    have := spin_timeout (n + 1) { s with visits := s.visits + 1 }
    simp [eval, step, visit, bind, M.seq, pure] at this ⊢
    exact this

/-- An endless loop has an ending of its own, which `Source.Defined` allows. -/
theorem spin_diverges : Behaves (single .unit spin) .free ⟨0, [], [], 0⟩ (some .diverged) := by
  refine .diverged rfl fun n => ?_
  match n with
  | 0 => rfl
  | n + 1 =>
    have := spin_timeout n ⟨[], 0⟩
    simp [Tariff.free, exec, eval, step, bind, M.seq, pure, lift, values, getEnv, setEnv,
      Place.slots, Place.readAll, require, Ty.hasAll, enter, value, this]

/-- A gas counter ends it. -/
example : go (single .unit spin) 0 [] (some 9) = some (some .outOfGas) := by decide +kernel

/-- One round of `loop { if x == 0 { break x; } x -= 1; }`. -/
abbrev round : Expr := seq .unit (ite (op (.eq .felt) (v 0) (f 0)) (brk (v 0)) (lit .unit))
  (assign ⟨0, []⟩ (op (.feltAr .sub) (v 0) (f 1)))

theorem round_den (P : Program) (x : Felt) (m : Nat) : den P none round ⟨[.felt x], m⟩ =
    if x = 0 then .jump (.brk (.felt x)) ⟨[.felt x], m⟩
    else .ok (.val .unit) ⟨[.felt (x - 1)], m⟩ := by
  have test : (Prim.eq .felt).eval [.felt x, .felt 0] = .value (.bool (decide (x = 0))) := by
    rw [Prim.eval_row rfl (by simp [Ty.hasAll, Ty.has])]
    unfold Prim.row
    simp
  have less : (Prim.feltAr .sub).eval [.felt x, .felt 1] = .value (.felt (x - 1)) := by
    rw [Prim.eval_row rfl (by simp [Ty.hasAll, Ty.has])]; rfl
  apply den_of_eval (n := 7)
  · by_cases z : x = 0 <;> simp only [z, decide_true, decide_false] at test <;>
      simp [eval, step, values, value, force, Opd.force, Place.read, Val.get, Val.set, bind, M.seq,
        pure, getEnv, setEnv, lift, reply, inScope, leaveScope, Opd.close, writePlace, M.jump, z,
        test, less]
  · split <;> nofun

/-- The loop ends for every field element. The proof uses no fuel. -/
theorem countdown_den (P : Program) : ∀ (k : Nat) (hk : k < PRIME) (m : Nat),
    den P none (loop .felt round) ⟨[.felt ⟨k, hk⟩], m⟩ =
      .ok (.val (.felt 0)) ⟨[.felt 0], m + k + 1⟩
  | 0, _, m => by
    rw [den_unfold]
    have b := round_den P 0 (m + 1)
    simp only [ite_true] at b
    simp [step, visit, bind, M.seq, show (⟨0, _⟩ : Felt) = 0 from rfl, b, pure]
  | k + 1, hk, m => by
    have nz : (⟨k + 1, hk⟩ : Felt) ≠ 0 := fun h => nomatch congrArg Fin.val h
    have less : (⟨k + 1, hk⟩ : Felt) - 1 = ⟨k, by omega⟩ := by
      have p := PRIME_eq
      have one : (1 : Felt).val = 1 := by decide
      apply Fin.ext
      rw [Fin.sub_def]; simp only [one]; rw [p] at hk ⊢; omega
    have b := round_den P ⟨k + 1, hk⟩ (m + 1)
    simp only [nz, ite_false, less] at b
    have rest := countdown_den P k (by omega) (m + 1)
    rw [den_unfold]
    simp only [step, visit, bind, M.seq, reduceCtorEq, ite_false, b, rest]
    congr 2; omega

end HairyCairoSpec.Cairo.Examples
