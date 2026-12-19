import HairyCairoChecker.SierraCasm.Sierra

/-! # Symbolic paths through an unmetered Sierra integer loop

Only variables and the values they denote matter here, not the spelling of
their names. Every narrowing, carry and discarded high limb records a range
obligation. The caller must discharge all obligations, establish which range
was popped, and check the continuation at both boundaries of the fold.
Unsupported operations and multiple pops fail closed. -/

namespace HairyCairoChecker.Opt.Fold

open Lean (Json)
open V1

/-- Unbounded integer expressions on paths where the obligations hold. -/
inductive E where
  /-- Unsigned constant. -/
  | lit (n : Nat)
  /-- Main ABI parameter index, including the leading range check pointer. -/
  | arg (i : Nat)
  /-- A component of the current recursive state. -/
  | slot (i : Nat)
  /-- Current index. -/
  | idx
  /-- Addition. -/
  | add (a b : E)
  /-- Multiplication. -/
  | mul (a b : E)
  /-- Quotient by a known positive constant. -/
  | quo (a : E) (d : Nat)
  /-- Remainder by a known positive constant. -/
  | rem (a : E) (d : Nat)
  deriving BEq, Repr, Inhabited

/-- Abstract value of a live Sierra variable. -/
inductive Val where
  /-- Linear range check token. -/
  | rc
  /-- Product verification token. -/
  | guarantee
  /-- A dead result whose value is never used by an admitted transition. -/
  | ignored
  /-- Start and end of a half-open range. -/
  | range (start : E) (stop : Nat)
  /-- Scalar. -/
  | num (a : E)
  /-- Struct fields in layout order. -/
  | tuple (xs : List Val)
  /-- Variant number and payload. -/
  | tag (k : Nat) (payload : Val)
  deriving Inhabited

/-- Number of unsigned bits. -/
def width (p : Sierra) (t : Nat) : Option Nat := do
  let d ← p.types.lookup t
  guard d.args.isEmpty
  match d.generic with
  | "u8" => some 8
  | "u16" => some 16
  | "u32" => some 32
  | "u64" => some 64
  | "u128" => some 128
  | _ => none

/-- The scalar folds inspect a two-way enum value directly. Both dispatch
instructions preserve its variant number and payload. A boxed or snapshot
operand to `enum_match_v2` would require a different symbolic value. -/
def binaryMatch (p : Sierra) (d : Decl) : Option (Nat × Nat) := do
  guard (d.generic == "enum_match" || d.generic == "enum_match_v2")
  let [a] := d.args | none
  let ty ← typeArg a
  let [left, right] ← p.enumVariants ty | none
  guard (p.matchV2Sizes d == some (false, [left, right]))
  return (left, right)

/-- A checked expression must be strictly below two to the given power. -/
abbrev Bound := Nat × E

private structure Step where
  out : List Val
  branch : Nat := 0
  bound : Option Bound := none
  pop : Option (E × Nat) := none

private def castWidth (p : Sierra) (d : Decl) : Except String Nat := do
  let [a,b] := d.args | throw "cast arguments"
  let some w := typeArg b >>= width p | throw "cast destination"
  let some (lo,hi) := typeArg a >>= p.rangeOf | throw "cast source"
  unless 0 ≤ lo && lo < hi && (d.generic != "upcast" || hi ≤ 2^w) do throw "cast outside unsigned domain"
  return w

/-- One of four paths through a two-limb product and addition. The
caller checks both possible comparisons and both possible carries. -/
structure Split where
  /-- High input limb. -/
  high : E
  /-- Product of the two low limbs. -/
  product : E
  /-- Result of the high-limb test. -/
  nonzero : Bool
  /-- Overflow of the low-limb addition. -/
  carry : Bool

-- Only the actual product may be split without a no-overflow
-- obligation. The zero cross term and comparison against zero are
-- recognized independently of variable numbering and function layout.
private def splitStep (s : Split) (op : String) (vs : List Val) : Option Step := do
  match op, vs with
  | "u128_guarantee_mul", [.num a, .num b] =>
    if .mul a b == s.product then
      return {out := [.num (.quo s.product (2^128)), .num (.rem s.product (2^128)), .guarantee]}
    guard (a == .lit 0 || b == .lit 0)
    return {out := [.num (.lit 0), .num (.lit 0), .guarantee]}
  | "u128_overflowing_add", [.rc, .num (.slot 0), .num b] =>
    guard (b == .rem s.product (2^128))
    return {out := [.rc, .num (.rem (.add (.slot 0) b) (2^128))], branch := if s.carry then 1 else 0}
  | "u128_is_zero", [.num b] =>
    guard (b == s.high)
    if s.nonzero then return {out := vs, branch := 1}
    return {out := []}
  | "u128_overflowing_sub", [.rc, .num (.lit 0), .num b] =>
    if b == .lit 0 then return {out := [.rc,.num (.lit 0)]}
    guard (b == s.high)
    return {out := [.rc,.ignored], branch := if s.nonzero then 1 else 0}
  | "bool_not_impl", [.tag i (.tuple [])] =>
    guard (i < 2)
    return {out := [.tag (1-i) (.tuple [])]}
  | _, _ => none

private def eval (p : Sierra) (more : Bool) (wide : Option Split) (d : Decl)
    (vs : List Val) : Except String Step := do
  if let some s := wide.bind (fun w => splitStep w d.generic vs) then return s
  match d.generic, vs with
  | "disable_ap_tracking", [] | "enable_ap_tracking", [] | "branch_align", [] | "jump", []
  | "drop", [_] => return {out := []}
  | "store_temp", [v] | "rename", [v] => return {out := [v]}
  | "dup", [v] => return {out := [v,v]}
  | "struct_construct", xs => return {out := [.tuple xs]}
  | "struct_deconstruct", [.tuple xs] => return {out := xs}
  | "enum_match", [.tag k v] | "enum_match_v2", [.tag k v] =>
    unless (binaryMatch p d).isSome && k < 2 do throw "expected binary enum"
    return {out := [v], branch := k}
  | "enum_init", [v] =>
    let [_,k] := d.args | throw "enum arguments"
    let some (.ofNat i) := valueArg k | throw "variant number"
    return {out := [.tag i v]}
  | "const_as_immediate", [] =>
    let [a] := d.args | throw "constant argument"
    let some c := typeArg a | throw "constant type"
    if p.constCells 3 c == some [0,0] then
      let some cd := p.types.lookup c | throw "unknown constant"
      let some t := cd.args.head? >>= typeArg >>= (fun id => p.types.lookup id) | throw "unknown pair type"
      unless t.generic == "Struct" && (t.args.drop 1).map (fun v => typeArg v >>= width p) ==
          [some 128, some 128] do throw "expected a pair of u128 limbs"
      return {out := [.tuple [.num (.lit 0),.num (.lit 0)]]}
    let some (_, .ofNat v) := p.constValue 3 c | throw "constant value"
    unless v < 2^128 do throw "large constant"
    return {out := [.num (.lit v)]}
  | "int_range_try_new", [.rc, .num (.lit 0), .num (.arg n)] =>
    return {out := [.rc, .range (.lit 0) n]}
  | "int_range_pop_front", [.range i n] =>
    return {out := if more then [.range (.add i (.lit 1)) n, .num i] else [],
            branch := if more then 1 else 0, pop := some (i,n)}
  -- Upstream can implement checked +1 by branching on the maximum
  -- value, narrowing the type, then using a total bounded addition.
  | "bounded_int_trim_max", [.num v] =>
    let [a] := d.args | throw "trim arguments"
    let some w := typeArg a >>= width p | throw "unsigned trim source"
    return {out := [.num v], branch := 1, bound := some (w,.add v (.lit 1))}
  | "bounded_int_add", [.num v, .num (.lit 1)] =>
    let [a,b] := d.args | throw "bounded increment arguments"
    let some (0,hi) := typeArg a >>= p.rangeOf | throw "bounded increment source"
    unless (hi == 2^32-1 || hi == 2^64-1 || (wide.isSome && hi == 2^128-1)) && (typeArg b >>= p.rangeOf) == some (1,2) do
      throw "expected trimmed integer and a singleton one"
    return {out := [.num (.add v (.lit 1))]}
  | "upcast", [.num v] =>
    let _ ← castWidth p d
    return {out := [.num v]}
  | "downcast", [.rc, .num v] =>
    return {out := [.rc, .num v], bound := some (← castWidth p d, v)}
  | "u32_wide_mul", [.num a, .num b] | "u64_wide_mul", [.num a, .num b] =>
    return {out := [.num (.mul a b)]}
  | "u128_guarantee_mul", [.num a, .num b] =>
    return {out := [.num (.lit 0), .num (.mul a b), .guarantee], bound := some (128,.mul a b)}
  | "u128_mul_guarantee_verify", [.rc,.guarantee] => return {out := [.rc]}
  | "u128_to_felt252", [.num v] => return {out := [.num v]}
  | "u32_safe_divmod", [.rc, .num v, .num (.lit d)] =>
    unless 0 < d && d < 2^32 do throw "invalid divisor"
    return {out := [.rc, .num (.quo v d), .num (.rem v d)]}
  | op, [.rc, .num a, .num b] =>
    let w ← match op with
      | "u32_overflowing_add" => pure 32
      | "u64_overflowing_add" => pure 64
      | "u128_overflowing_add" => pure 128
      | _ => throw s!"unsupported arithmetic {op}"
    return {out := [.rc, .num (.add a b)], bound := some (w, .add a b)}
  | op, [.num (.lit k)] =>
    unless ["u32_is_zero","u128_is_zero","felt252_is_zero"].contains op do throw s!"unsupported {op}"
    if k == 0 then return {out := []}
    return {out := vs, branch := 1}
  | op, _ => throw s!"unsupported fold operation {op}"

/-- Local variable map. -/
abbrev Env := List (Nat × Val)

private def assign (env : Env) (vars : List Nat) (vs : List Val) : Except String Env := do
  unless vars.length == vs.length do throw "wrong arity"
  return vars.zip vs ++ env

/-- Saved continuation at a call. -/
structure Cont where
  /-- Next instruction. -/
  pc : Nat
  /-- Local variables at call. -/
  env : Env
  /-- Variables to bind to results. -/
  bind : List Nat

/-- Summary of the path up to the next call of the loop, or final return. -/
structure Path where
  /-- Actual arguments at the call, or returned values. -/
  values : List Val
  /-- A nonempty continuation means that a call to the loop was reached. -/
  stack : List Cont
  /-- Every assumption about arithmetic along the path. -/
  bounds : List Bound
  /-- The unique range popped on this path, if any. -/
  pop : Option (E × Nat)

/-- Read the numerical target of a Sierra call. -/
def callId (d : Decl) : Option Nat := do
  guard (d.generic == "function_call")
  let [a] := d.args | none
  (idOf (← (a.getObjVal? "UserFunc").toOption)).toOption

private def enter (f : SFunc) (vs : List Val) : Except String Env :=
  assign [] (f.params.map Prod.fst) vs

private def walk (p : Sierra) (stop : Nat) (more : Bool) (wide : Option Split) : Nat → Nat → Env → List Cont →
    List Bound → Option (E × Nat) → Except String Path
  | 0, _, _, _, _, _ => throw "fold path exceeds fuel"
  | fuel+1, pc, env, stack, bounds, pop => do
    let some stmt := p.stmts[pc]? | throw "invalid statement"
    let args := fun (xs : List Nat) => xs.mapM fun x => do
      let some v := env.lookup x | throw s!"missing variable {x}"
      pure v
    match stmt with
    | .ret xs =>
      let vs ← args xs
      let c :: cs := stack | return ⟨vs, [], bounds, pop⟩
      walk p stop more wide fuel c.pc (← assign c.env c.bind vs) cs bounds pop
    | .invoke id xs bs =>
      let some d := p.libfuncs.lookup id | throw "unknown declaration"
      let vs ← args xs
      if let some target := callId d then
        let [b] := bs | throw "call branches"
        let cs := ⟨b.target.getD (pc+1), env, b.results⟩ :: stack
        if target == stop then return ⟨vs, cs, bounds, pop⟩
        let some f := p.funcs.find? (·.id == target) | throw "unknown callee"
        walk p stop more wide fuel f.entry (← enter f vs) cs bounds pop
      else
        let s ← eval p more wide d vs
        let some b := bs[s.branch]? | throw "invalid branch"
        if s.pop.isSome && pop.isSome then throw "multiple range pops"
        walk p stop more wide fuel (b.target.getD (pc+1)) (← assign env b.results s.out)
          stack (s.bound.toList ++ bounds) (s.pop <|> pop)

/-- Evaluate a path, inlining helper calls up to a bounded depth. -/
def run (p : Sierra) (stop : Nat) (more : Bool) (f : SFunc) (args : List Val)
    (cs : List Cont := []) (wide : Option Split := none) : Except String Path := do
  walk p stop more wide 512 f.entry (← enter f args) cs [] none

end HairyCairoChecker.Opt.Fold
