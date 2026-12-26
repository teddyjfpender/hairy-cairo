import HairyCairoChecker.Source.IntDerived

/-! # Integer-core semantics against compiled Sierra, and the reader's refusals

For every declaration of the supplied units and ten edge inputs each, the
source value *and* the advanced range pointer must equal the checked Sierra
evaluation of the compiled function. This covers the unsigned operations, which
no generic machine law uses yet. It is a test of the trusted specification, not
a proof, and it registers nothing.
-/

open HairyCairoSpec HairyCairoSpec.Source HairyCairoChecker HairyCairoChecker.V1
open HairyCairoChecker.Source.IntDerived

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def edges (second : Bool) : Core.Int.Ty → List Core.Int.Val
  | .int w =>
    let near := fun n => if w.lo ≤ n ∧ n < w.hi then n else 0
    (if second then [w.hi - 1, w.lo, 5, 9, w.lo, w.hi - 1, 1, near (-1), 3, w.hi - 1]
      else [w.lo, w.hi - 1, 5, 7, w.lo, w.hi - 1, w.hi - 1, w.lo, near (-7), 1]).map (.int w)
  | _ => [0, 255, 256, Felt.ofInt (-1), Felt.ofInt (2^31), Felt.ofNat' (2^64), Felt.ofInt (2^127),
      Felt.ofInt (-(2^127)), Felt.ofNat' (2^128 - 1), Felt.ofNat' (2^128)].map .felt

private def compare (src : ByteArray) (p : V1.Sierra) : IO Nat := do
  let ds ← IO.ofExcept (Core.Int.read src)
  require (p.funcs.length == ds.length) "declaration count"
  let mut count := 0
  for ((name, d), j) in ds.zipIdx do
    let rounds := if d.params.isEmpty then 1 else 10
    for k in [:rounds] do
      let xs := d.params.zipIdx.map fun (t, i) => ((edges (i == 1) t)[k]?).getD (.felt 0)
      if h : Core.Int.InputValid src j xs then
        let i : Core.Int.Input src := ⟨j, xs, h⟩
        let vs ← IO.ofExcept (Automatic.evaluate p {} (function p i) (Core.Int.args src i))
        require (vs.flatten == (Core.Int.result src i).flatten)
          s!"{name} {k}: {(Core.Int.result src i).map (·.map (·.val))}, Sierra {vs.map (·.map (·.val))}"
        count := count + 1
      else throw (IO.userError s!"{name}: invalid sample {k}")
  return count

private def unit (body : String) : String :=
  "use core::num::traits::{OverflowingAdd};\nfn f(a: i8, b: i8, x: felt252) -> felt252 { " ++ body ++ " }\n"

/-- The reader accepts the first list and refuses every member of the second. -/
private def reader : IO Nat := do
  let ok := fun s => (Core.Int.read s.toUTF8).isOk
  for body in ["x", "if a < b { 1 } else { 0 }", "let (s, o) = a.overflowing_add(b); if o { 1 } else { s.into() }",
      "let v: Option<i8> = x.try_into(); if let Some(w) = v { w.into() } else { -1 }",
      "let x = a; x.into()", "let t: bool = true; if t { 1 } else { 0 }", "let mut y = x; y",
      "let mut r: felt252 = 0; r += x; r += r; r", "let mut r = x; if a < b { r += 1; } else { r += 2; r += r; } r",
      "let v: Option<i8> = x.try_into(); let mut r = x; if let Some(w) = v { r += w.into(); } else { r += 1; } r"] do
    require (ok (unit body)) s!"refused {body}"
  let bad := ["a", "1_felt252", "a + b", "x - x", "x * x", "if x == x { 1 } else { 0 }", "if a > b { 1 } else { 0 }",
    "if a < 128 { 1 } else { 0 }", "if a < x { 1 } else { 0 }", "if 1 { 1 } else { 0 }", "if a < b { 1 }",
    "let y = 1; x", "let (s, o) = a.wrapping_add(b); x", "let (s, o) = a.overflowing_sub(b); x",
    "let w = a.wide_mul(b); x", "let (s, o, p) = a.overflowing_add(b); x", "let s = a.overflowing_add(b); s.into()",
    "a.overflowing_add(b)", "a.try_into()", "x.into()", "x.try_into()", "a.into(b)", "a.into().into()",
    "let v: Option<i8> = x.try_into(); match v { Some(w) => w.into() }",
    "let v: Option<i8> = x.try_into(); if let None = v { 1 } else { 0 }",
    "let v: Option<i8> = x.try_into(); match v { Some(w) => w, None => 0 }",
    "let v: Option<u256> = x.try_into(); x", "f(a, b, x)", "g(x)", "x; x",
    -- Updates: only of a felt252 local declared `mut` in the same block.
    "x += 1; x", "let r = x; r += 1; r", "let mut r = x; let r = x; r += 1; r", "let mut r = x; r = 1; r",
    "let mut r = x; r -= 1; r", "let mut r = x; r += a; r", "let mut r = a; r += 1; x", "let mut r = x; r += 1 r",
    "let mut r = x; if a < b { r += 1; } r", "let mut r = x; if a < b { r += 1; } else { } r",
    "let mut r = x; let mut s = x; if a < b { r += 1; } else { s += 1; } r",
    "let mut r = x; let mut s = x; if a < b { r += 1; s += 1; } else { r += 1; } r",
    "let mut r = x; if a < b { let q = x; r += q; } else { r += 1; } r",
    "let mut r = x; let y: felt252 = { r += 1; r }; y", "let mut r = x; if a < b { r += 1; x } else { x }",
    "let v: Option<felt252> = x.try_into(); x",
    "let v: Option<i8> = x.try_into(); let mut r = x; if let Some(r) = v { r += 1; } else { r += 1; } r",
    "let (mut s, o) = a.overflowing_add(b); x", "let mut (s, o) = a.overflowing_add(b); x", "return x", "y",
    "assert(a < b, 'm'); x", "let f = x; let g = f; h", "0x", "00", "-x"]
  for body in bad do require (!ok (unit body)) s!"accepted {body}"
  let whole := ["", "fn f() -> felt252 { 0 } fn f() -> felt252 { 0 }", "fn f(a: bool) -> felt252 { 0 }",
    "fn f() -> bool { true }", "fn f() -> Option<i8> { None }", "use core::num::traits::{WrappingAdd}; fn f() -> felt252 { 0 }",
    "use core::num::traits::WideMul; fn f() -> felt252 { 0 }", "#[inline] fn f() -> felt252 { 0 }",
    "fn f() -> i8 { 128 }", "fn f() -> i8 { -129 }", "fn f() -> u8 { -1 }", "fn f() -> u8 { 256 }", "fn f() { }",
    "fn f() -> felt252 { g() } fn g() -> felt252 { 0 }", "fn f() -> felt252 { 0 } }", "pub(crate) fn f() -> felt252 { 0 }",
    "const C: i8 = 1; fn f() -> felt252 { 0 }", "fn f() -> felt252 { 0 } /* c */"]
  require (ok "pub fn f() -> felt252 { 0 }") "exported free function"
  for text in whole do require (!ok text) s!"accepted {text}"
  return bad.length + whole.length

/-- Arguments: pairs of a source file and its compiled Sierra JSON. -/
def main (args : List String) : IO Unit := do
  let refused ← reader
  let rec go : List String → Nat → IO Nat
    | source :: sierra :: rest, n => do
      let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile sierra))
      let p ← IO.ofExcept (V1.Sierra.parse j)
      go rest (n + (← compare (← IO.FS.readBinFile source) p))
    | [], n => return n
    | _, _ => throw (IO.userError "expected pairs of source and Sierra files")
  let count ← go args 0
  require (0 < count) "supply at least one unit"
  IO.println s!"integer core: {count} evaluations equal Sierra, {refused} units refused by the reader."
