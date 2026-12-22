import HairyCairoSpec.Cairo.Examples
import Lean.Data.Json

/-!
Evaluates the Cairo source semantics on finite inputs for `check_cairo_semantics.py`. Each output
line is one JSON object: a corelib item behind an operation, or a call with the result that the
semantics gives. Values are flattened to felts as the runner prints them.
-/

open HairyCairoSpec HairyCairoSpec.Cairo Lean

/-- The cells of a value. An enum has its tag, padding up to the longest payload, and the payload.
Only enums with at most two variants occur here, and for them the tag is the index. -/
partial def cells : Ty → Val → List Felt
  | .felt, .felt x => [x]
  | .int _, .int _ z | .nonzero _, .int _ z => [Felt.ofInt z]
  | .tup ts, .tup vs => (ts.zip vs).flatMap fun (t, v) => cells t v
  | .enm ts, .enm k v =>
    let size := (ts.map width).foldl max 0
    let payload := (ts[k]?.map (cells · v)).getD []
    Felt.ofNat' k :: (List.replicate (size - payload.length) 0 ++ payload)
  | _, _ => []
where
  /-- The number of cells. -/
  width : Ty → Nat
    | .tup ts => (ts.map width).sum
    | .enm ts => 1 + (ts.map width).foldl max 0
    | .arr _ => 2
    | _ => 1

/-- Values at the edges of a type. -/
partial def samples : Ty → List Val
  | .felt => [0, 1, 7, Felt.ofInt (-1), Felt.ofNat' (2 ^ 128), Felt.ofNat' (PRIME / 2)].map .felt
  | .int t => (ints t).map (.int t)
  | .nonzero t => (ints t).filter (· != 0) |>.map (.int t)
  | .tup ts => (product (ts.map samples)).map .tup
  | .enm ts => (List.range ts.length).flatMap fun k =>
      (samples (ts.getD k .unit)).map (.enm k)
  | .arr _ => []
where
  /-- The least and greatest values, their neighbours, and the values around zero. -/
  ints (t : IntTy) : List Int :=
    [t.lo, t.lo + 1, -7, -1, 0, 1, 2, 10, t.hi - 1, t.hi].filter t.has |>.eraseDups
  /-- All combinations. -/
  product : List (List Val) → List (List Val)
    | [] => [[]]
    | xs :: rest => xs.flatMap fun x => (product rest).map (x :: ·)

/-- At most `cap` members, spread over the list. The step is a prime above every list length's
prime factors, so no member repeats. -/
def spread {α : Type} (cap : Nat) (xs : List α) : List α :=
  let a := xs.toArray
  if a.size ≤ cap then xs else (List.range cap).filterMap fun k => a[k * 7919 % a.size]?

/-- A Cairo function under test. -/
structure Case where
  /-- The Cairo unit. -/
  unit : String
  /-- The function. -/
  name : String
  /-- The program that contains it. -/
  program : Program
  /-- Its index. -/
  entry : Nat
  /-- Arguments. -/
  inputs : List (List Val)

/-- Runs one call and prints the arguments and the result. -/
def report (c : Case) (args : List Val) : IO Unit := do
  let some d := c.program[c.entry]? | throw (IO.userError s!"{c.name}: no such function")
  let invocation : Invocation := ⟨c.entry, args, [], 0⟩
  unless c.program.admits .unmetered invocation do
    throw (IO.userError s!"{c.name}: input outside the domain")
  let shown (status : String) (xs : List Felt) : Json := Json.mkObj [
    ("unit", c.unit), ("name", c.name), ("status", status),
    ("args", toJson (((d.args.zip args).flatMap fun (t, v) => cells t v).map (toString ·.val))),
    ("values", toJson (xs.map (toString ·.val)))]
  match (exec c.program none 200 invocation).ending? with
  | some (some (.returned v _)) => IO.println (shown "success" (cells d.out v)).compress
  | some (some (.panicked xs)) => IO.println (shown "panic" xs).compress
  | some none => throw (IO.userError s!"{c.name}: stuck on an admitted input")
  | _ => throw (IO.userError s!"{c.name}: no result")

/-- One operation applied to the parameters of a function. -/
def ofPrim (name : String) (p : Prim) (inputs : Option (List (List Val)) := none) :
    IO (Prim × Case) := do
  let some (ts, out) := p.sig | throw (IO.userError s!"{name}: no signature")
  let body : Expr := .prim p ((List.range ts.length).map fun k => .place ⟨k, []⟩)
  let all := inputs.getD (samples.product (ts.map samples))
  pure (p, ⟨"operations", name, [⟨ts, [], out, body, true, false⟩], 0, all⟩)

/-- Felts around the range of an integer type. -/
def around (t : IntTy) : List (List Val) :=
  ([t.lo - 1, t.lo, t.lo + 1, -1, 0, 1, t.hi - 1, t.hi, t.hi + 1].eraseDups).map fun z =>
    [.felt (Felt.ofInt z)]

/-- Every operation at every type it has, except those that only build arrays. -/
def operations : IO (List (Prim × Case)) := do
  let mut out := #[]
  for t in IntTy.all do
    let u := t.name
    for o in [Ar.add, .sub, .mul] do
      out := out.push (← ofPrim s!"{o.name}_{u}" (.ar o t))
      unless t.signed do out := out.push (← ofPrim s!"overflowing_{o.name}_{u}" (.overflowing o t))
    for (name, c) in [("lt", Cmp.lt), ("le", .le), ("gt", .gt), ("ge", .ge)] do
      out := out.push (← ofPrim s!"{name}_{u}" (.cmp c t))
    out := out ++ [← ofPrim s!"div_{u}" (.div t), ← ofPrim s!"rem_{u}" (.rem t),
      ← ofPrim s!"divrem_{u}" (.divRem t), ← ofPrim s!"eq_{u}" (.eq (.int t)),
      ← ofPrim s!"tofelt_{u}" (.toFelt t), ← ofPrim s!"offelt_{u}" (.ofFelt t) (some (around t)),
      ← ofPrim s!"tononzero_{u}" (.toNonZero t), ← ofPrim s!"ofnonzero_{u}" (.ofNonZero t)]
    if t.signed then out := out.push (← ofPrim s!"neg_{u}" (.neg t))
    for s in IntTy.all do
      if (Prim.into t s).sig.isSome then
        out := out.push (← ofPrim s!"into_{u}_{s.name}" (.into t s))
      if (Prim.tryInto t s).sig.isSome then
        out := out.push (← ofPrim s!"tryinto_{u}_{s.name}" (.tryInto t s))
  let opt : Ty := .option (.int u8)
  pure (out.toList ++ [← ofPrim "add_felt252" (.feltAr .add), ← ofPrim "sub_felt252" (.feltAr .sub),
    ← ofPrim "mul_felt252" (.feltAr .mul), ← ofPrim "neg_felt252" .feltNeg,
    ← ofPrim "eq_felt252" (.eq .felt), ← ofPrim "eq_bool" (.eq .bool),
    ← ofPrim "eq_pair" (.eq (.tup [.int u8, .bool])), ← ofPrim "eq_option" (.eq opt),
    ← ofPrim "not_bool" .not, ← ofPrim "and_bool" (.boolOp .and), ← ofPrim "or_bool" (.boolOp .or),
    ← ofPrim "xor_bool" (.boolOp .xor), ← ofPrim "tofelt_bool" .boolToFelt,
    ← ofPrim "expect_u8" (.expect (.int u8)), ← ofPrim "unwrapor_u8" (.unwrapOr (.int u8)),
    ← ofPrim "assert_felt" .assert, ← ofPrim "some_u8" (.variant [.int u8, .unit] 0),
    ← ofPrim "second_pair" (.proj [.int u8, .felt] 1), ← ofPrim "desnap_u8" (.desnap (.int u8))])

/-- Panics with array data. -/
def arrays : List (Prim × Case) :=
  let x : Nat → Expr := fun k => .place ⟨k, []⟩
  let whole (name : String) (n : Nat) (data : Expr) (p : Prim) : Prim × Case :=
    let ts := List.replicate n .felt
    (p, ⟨"operations", name, [⟨ts, [], .unit, .mat [] (.prim .panic [data]) [], true, false⟩], 0,
      spread 20 (samples.product (ts.map samples))⟩)
  [whole "panic_0" 0 (.prim (.array .felt 0) []) .panic,
    whole "panic_2" 2 (.prim (.array .felt 2) [x 0, x 1]) (.array .felt 2),
    whole "panic_append" 2 (.prim (.append .felt) [x 1, .prim (.array .felt 1) [x 0]])
      (.append .felt)]

/-- The hand-written corpus programs, function by function. -/
def corpus : List Case :=
  [("panic_path", Examples.panicPath, "checked_div"), ("div_rem", Examples.divRem, "mix"),
    ("small_checks", Examples.smallChecks, "score"),
    ("tuple_struct", Examples.tupleStruct, "manhattan"),
    ("struct_option", Examples.structOption, "manhattan"),
    ("u128_math", Examples.u128Math, "mix")].flatMap fun (unit, program, helper) =>
      [⟨unit, "main", program, 0, [[]]⟩, ⟨unit, helper, program, 1,
        spread 200 (samples.product ((program.getD 1 ⟨[], [], .unit, .cont, true, false⟩).args.map
          samples))⟩]

/-- The evaluation-order probes. -/
def order : List Case := Examples.probes.mapIdx fun k p =>
  ⟨"order", p.name, Examples.order, Examples.helpers.length + k, [0, 1, 5].map fun x => [.felt x]⟩

def main : IO Unit := do
  let ops := (← operations) ++ arrays
  for (p, c) in ops do
    for item in p.upstream do
      IO.println (Json.mkObj [("item", c.name), ("file", item.file), ("text", item.text)]).compress
  for c in ops.map (·.2) ++ corpus ++ order do
    for args in c.inputs do report c args
