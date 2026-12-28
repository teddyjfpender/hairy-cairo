import HairyCairoSpec.Cairo.Cells
import HairyCairoSpec.Cairo.LoopExamples
import Lean.Data.Json

/-!
Evaluates the Cairo source semantics on finite inputs for `check_cairo_semantics.py`. Each output
line is one JSON object. `Ty.cells` and `Ending.fold` write the values as the runner prints them.
The modes are:

- `table`: the corelib items behind the operations, and calls of the programs written by hand;
- `texts DIR`: the same calls through the reader, for each function whose text is in `DIR`. The
  reader's program must give the same results as the one written by hand;
- `files CAP FUEL FILE...`: reads each file, and runs its functions on at most `CAP` inputs. Each
  row has the gas sites that the run passed, and says whether the function can reach one;
- `trees`: checks that no two small trees have the same text.
-/

open HairyCairoSpec HairyCairoSpec.Cairo Lean

/-- At most `cap` members, spread over the list. The step is a prime above every list length's
prime factors, so no member repeats. -/
def spread {α : Type} (cap : Nat) (xs : List α) : List α :=
  let a := xs.toArray
  if a.size ≤ cap then xs else (List.range cap).filterMap fun k => a[k * 7919 % a.size]?

/-- Values at the edges of a type. -/
partial def samples : Ty → List Val
  | .felt => [0, 1, 7, Felt.ofInt (-1), Felt.ofNat' (2 ^ 128), Felt.ofNat' (PRIME / 2)].map .felt
  | .int t => (ints t).map (.int t)
  | .nonzero t => (samples t).filter (!·.zero)
  | .tup ts =>
      -- The number of combinations is exponential in the length of the tuple.
      let width := if ts.length ≤ 4 then 12 else if ts.length ≤ 8 then 3 else 1
      (product (ts.map fun t => spread width (samples t))).map .tup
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

/-- At most `cap` argument lists. Large domains are sampled with a fixed generator. -/
def arguments (cap : Nat) (ts : List Ty) : List (List Val) := Id.run do
  let choices := ts.map fun t => (samples t).toArray
  if choices.foldl (fun n c => n * c.size) 1 ≤ cap then
    return samples.product (choices.map (·.toList))
  let mut seed := 2463534242
  let mut out := []
  for _ in List.range cap do
    let mut args := []
    for c in choices do
      seed := (seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
      if let some v := c[seed / 2 ^ 33 % c.size]? then args := args ++ [v]
    out := args :: out
  return out.eraseDups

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

/-- One result as JSON. -/
def shown (unit name status : String) (args xs : List Felt)
    (more : List (String × Json) := []) : Json :=
  let fields : List (String × Json) := [("unit", unit), ("name", name), ("status", status),
    ("args", toJson (args.map (toString ·.val))),
    ("values", toJson (xs.map (toString ·.val)))]
  Json.mkObj (fields ++ more)

/-- The cells of the arguments in the order of the parameters. An invocation has the by-value
arguments and the `ref` arguments in two lists, and the compiled function has one list. -/
def inOrder : List Passing → List (Ty × Val) → List (Ty × Val) → List Felt
  | .ref :: hows, vals, (t, v) :: refs => t.cells v ++ inOrder hows vals refs
  | _ :: hows, (t, v) :: vals, refs => t.cells v ++ inOrder hows vals refs
  | _, _, _ => []

/-- Runs one call. A call that needs more fuel is `unsettled`. Without `hows` there are no `ref`
parameters. -/
def call (unit name : String) (P : Program) (entry : Nat) (args : List Val) (fuel : Nat := 200)
    (refs : List Val := []) (hows : Option (List Passing) := none) : IO Json := do
  let some d := P[entry]? | throw (IO.userError s!"{name}: no such function")
  let invocation : Invocation := ⟨entry, args, refs, 0⟩
  unless P.admits .unmetered invocation do
    throw (IO.userError s!"{name}: input outside the domain")
  let run := exec P none fuel invocation
  let metered := !(P.settled .unmetered P.length).contains entry
  let cells := inOrder (hows.getD (d.args.map fun _ => .val)) (d.args.zip args) (d.refs.zip refs)
  let shown (status : String) (xs : List Felt) : Json := shown unit name status cells xs
    [("metered", metered), ("sites", toJson run.visits), ("refs", d.refs.length)]
  match run.ending? with
  | some (some e) =>
    let some row := e.fold d (some <| shown "success" ·) (some <| shown "panic" ·) none none
      | throw (IO.userError s!"{unit} {name}: an ending that unmetered runs cannot have")
    return row
  | some none => throw (IO.userError s!"{unit} {name}: stuck on an admitted input")
  | none => return shown "unsettled" []

/-- Runs one call of a program written by hand. -/
def report (c : Case) (args : List Val) : IO Json := do
  let row ← call c.unit c.name c.program c.entry args
  if row.getObjValAs? String "status" matches .ok "unsettled" then
    throw (IO.userError s!"{c.name}: no result")
  return row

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

/-- Numbers for the operations modulo a number: two primes near `2 ^ 256`, a power of two, and small ones.
The number under test is around the modulus, around zero, or shares a factor with it. -/
def modular : List (Int × Int) :=
  let primes : List Int := [2 ^ 256 - 2 ^ 32 - 977, 2 ^ 255 - 19]
  (primes ++ [2 ^ 255, 2 ^ 128, 2 ^ 128 + 1, 97, 12, 2, 1]).flatMap fun m =>
    ([0, 1, 2, 3, 65537, m / 2, m - 1, m, m + 1, 2 ^ 256 - 1].filter fun (a : Int) =>
      0 ≤ a && a < 2 ^ 256).eraseDups.map (·, m)

/-- The operations on `u256` and `u512`. -/
def wides : IO (List (Prim × Case)) := do
  let mut out := #[]
  let pick := fun (name : String) (o : WideOp) (cap : Nat) => do
    let some (ts, _) := (Prim.wide o).sig | throw (IO.userError s!"{name}: no signature")
    ofPrim name (.wide o) (arguments cap ts)
  for o in [Ar.add, .sub, .mul] do
    out := out ++ [← pick s!"{o.name}_u256" (.ar o) 120,
      ← pick s!"overflowing_{o.name}_u256" (.overflowing o) 120,
      ← pick s!"wrapping_{o.name}_u256" (.wrapping o) 60]
  for (name, c) in [("lt", Cmp.lt), ("le", .le), ("gt", .gt), ("ge", .ge)] do
    out := out.push (← pick s!"{name}_u256" (.cmp c) 60)
  for (name, o) in [("and", BoolOp.and), ("or", .or), ("xor", .xor)] do
    out := out.push (← pick s!"{name}_u256" (.bit o) 60)
  for t in IntTy.all do
    if (Prim.wide (.into t)).sig.isSome then
      out := out.push (← ofPrim s!"into_{t.name}_u256" (.wide (.into t)))
    if (Prim.wide (.tryInto t)).sig.isSome then
      out := out.push (← ofPrim s!"tryinto_u256_{t.name}" (.wide (.tryInto t)))
    if (Prim.wide (.sqrt t)).sig.isSome then
      -- The squares of the greatest roots, and their neighbours.
      let top := (2 ^ (t.width.bits / 2) - 1 : Int)
      let near := [top * top - 1, top * top, top * top + 1, 3, 4, 8, 9].filter t.has
      out := out.push (← ofPrim s!"sqrt_{t.name}" (.wide (.sqrt t))
        ((samples (.int t) ++ near.map (Val.int t)).map ([·])))
  let two := fun (z : Int) => Val.wide 2 z
  let roots : List Int := [2 ^ 128 - 1, 2 ^ 127, 2 ^ 64, 3 * 2 ^ 126 + 5]
  let felts : List Val := ([PRIME - 1, PRIME, PRIME + 1, 2 ^ 251, 2 ^ 252] : List Nat).map fun (z : Nat) => two z
  return out.toList ++ [← pick "div_u256" .div 150, ← pick "rem_u256" .rem 150,
    ← pick "divrem_u256" .divRem 150, ← pick "divrem_u512" .divRemLong 200,
    ← ofPrim "eq_u256" (.eq .u256) (arguments 60 [.u256, .u256] ++ (samples .u256).map (fun x => [x, x]) : List (List Val)),
    ← ofPrim "tononzero_u256" (.toNonZero .u256), ← ofPrim "ofnonzero_u256" (.ofNonZero .u256),
    ← ofPrim "offelt_u256" (.wide .ofFelt),
    ← ofPrim "tofelt_u256" (.wide .toFelt) ((samples .u256 ++ felts).map ([·]) : List (List Val)),
    ← pick "wide_u128" .mul 100, ← pick "wide_u256" .mulLong 150, ← pick "narrow_u512" .narrow 120,
    ← ofPrim "sqrt_u256" (.wide .sqrtWide) ((samples .u256 ++
      roots.flatMap fun r => [two (r * r - 1), two (r * r), two (r * r + 1)]).map ([·]) : List (List Val)),
    ← ofPrim "mulmod_u256" (.wide .mulMod) (arguments 60 [.u256, .u256, .nonzero .u256] ++
      modular.map (fun (a, m) => [two a, two (2 ^ 255 + 12345), two m]) : List (List Val)),
    ← ofPrim "invmod_u256" (.wide .inverse) (arguments 60 [.u256, .nonzero .u256] ++
      modular.map (fun (a, m) => [two a, two m]) : List (List Val)),
    ← ofPrim "divmod_u256" (.wide .divMod) (arguments 40 [.u256, .u256, .nonzero .u256] ++
      modular.map (fun (a, m) => [two (2 ^ 200 + 7), two a, two m]) : List (List Val))]

/-- Every operation at every type it has, except those that only build arrays. -/
def operations : IO (List (Prim × Case)) := do
  let mut out := #[]
  for t in IntTy.all do
    let u := t.name
    for o in [Ar.add, .sub, .mul] do
      out := out.push (← ofPrim s!"{o.name}_{u}" (.ar o t))
      if (Prim.wrapping o t).sig.isSome then
        out := out ++ [← ofPrim s!"overflowing_{o.name}_{u}" (.overflowing o t),
          ← ofPrim s!"wrapping_{o.name}_{u}" (.wrapping o t)]
    for (name, c) in [("lt", Cmp.lt), ("le", .le), ("gt", .gt), ("ge", .ge)] do
      out := out.push (← ofPrim s!"{name}_{u}" (.cmp c t))
    out := out ++ [← ofPrim s!"div_{u}" (.div t), ← ofPrim s!"rem_{u}" (.rem t),
      ← ofPrim s!"divrem_{u}" (.divRem t), ← ofPrim s!"eq_{u}" (.eq (.int t)),
      ← ofPrim s!"tofelt_{u}" (.toFelt t), ← ofPrim s!"offelt_{u}" (.ofFelt t) (some (around t)),
      ← ofPrim s!"tononzero_{u}" (.toNonZero (.int t)),
      ← ofPrim s!"ofnonzero_{u}" (.ofNonZero (.int t))]
    if t.signed then out := out.push (← ofPrim s!"neg_{u}" (.neg t))
    if t.double.isSome then out := out.push (← ofPrim s!"wide_{u}" (.wideMul t))
    unless t.signed do
      for (name, o) in [("and", BoolOp.and), ("or", .or), ("xor", .xor)] do
        out := out.push (← ofPrim s!"{name}_{u}" (.bit o t))
    for s in IntTy.all do
      if (Prim.into t s).sig.isSome then
        out := out.push (← ofPrim s!"into_{u}_{s.name}" (.into t s))
      if (Prim.tryInto t s).sig.isSome then
        out := out.push (← ofPrim s!"tryinto_{u}_{s.name}" (.tryInto t s))
  let opt : Ty := .option (.int u8)
  pure (out.toList ++ [← ofPrim "add_felt252" (.feltAr .add), ← ofPrim "sub_felt252" (.feltAr .sub),
    ← ofPrim "mul_felt252" (.feltAr .mul), ← ofPrim "neg_felt252" .feltNeg,
    ← ofPrim "div_felt252" .feltDiv, ← ofPrim "tononzero_felt252" (.toNonZero .felt),
    ← ofPrim "ofnonzero_felt252" (.ofNonZero .felt),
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
      [⟨unit, "main", program, 1, [[]]⟩, ⟨unit, helper, program, 0,
        arguments 200 (program.getD 0 ⟨[], [], .unit, .cont, true, false⟩).args⟩]

/-- The evaluation-order probes. -/
def order : List Case := Examples.probes.mapIdx fun k p =>
  ⟨"order", p.name, Examples.order, Examples.helpers.length + k, [0, 1, 5].map fun x => [.felt x]⟩

/-- The calls of the programs written by hand. -/
def cases : IO (List (Prim × Case) × List Case) := do
  let ops := (← operations) ++ (← wides) ++ arrays
  return (ops, ops.map (·.2) ++ corpus ++ order)

/-- `table`. -/
def table : IO Unit := do
  let (ops, all) ← cases
  for (p, c) in ops do
    for item in p.upstream do
      IO.println (Json.mkObj [("item", c.name), ("file", item.file), ("text", item.text)]).compress
  for c in all do for args in c.inputs do IO.println (← report c args).compress
  for (name, text) in SourceExamples.texts ++ LoopExamples.texts do
    IO.println (Json.mkObj [("embedded", name), ("text", text)]).compress
  IO.println (Json.mkObj [("gas", toJson (gasMessage.map (toString ·.val)))]).compress

/-- The verdict of the reader as JSON. -/
def verdict (unit : String) (r : Except Refusal (List String × Program)) : Json :=
  let (kind, reason) := match r with
    | .ok _ => ("accepted", "")
    | .error (.unsupported s) => ("unsupported", s)
    | .error (.invalid s) => ("invalid", s)
    | .error (.mismatch s) => ("mismatch", s)
  Json.mkObj [("file", unit), ("verdict", kind), ("reason", reason)]

/-- `texts DIR`. -/
def texts (dir : System.FilePath) : IO Unit := do
  for c in (← cases).2 do
    let path := dir / c.unit / s!"{c.name}.cairo"
    if ← path.pathExists then
      let r := readFile (← IO.FS.readBinFile path)
      IO.println (verdict s!"{c.unit}/{c.name}" r).compress
      if let .ok (names, P) := r then
        let some entry := names.idxOf? c.name | throw (IO.userError s!"{c.name} is not read")
        for args in c.inputs do
          let (a, b) := (← report c args, ← call c.unit c.name P entry args)
          unless a.compress = b.compress do
            throw (IO.userError s!"by hand {a.compress}, read {b.compress}")

/-- How each function of an accepted file passes its parameters. -/
def passing (src : ByteArray) : Except Refusal (List (List Passing)) := do
  let u ← Parser.parse (← tokenize (← decode src))
  return u.filterMap fun | .fn _ _ _ ps _ _ _ => some (ps.map (·.how)) | _ => none

/-- `files CAP FUEL FILE...`. -/
def files (cap fuel : Nat) (paths : List String) : IO Unit := do
  for path in paths do
    let src ← IO.FS.readBinFile path
    let r := readFile src
    IO.println (verdict path r).compress
    if let (.ok (names, P), .ok hows) := (r, passing src) then
      for ((name, hows), k) in (names.zip hows).zipIdx do
        let some d := P[k]? | throw (IO.userError s!"{path}: {name} is missing")
        for inputs in arguments cap (d.args ++ d.refs) do
          let (args, refs) := inputs.splitAt d.args.length
          IO.println (← call path name P k args fuel refs hows).compress

deriving instance Repr for TyS, Pat, PatField, Ex, Arg, Init, Cond, Arm, Stmt

/-- Expressions around the given ones: every construct, with one operator for each level. -/
def grown (es : List Ex) (stmts : List (List Stmt)) : List Ex :=
  let pats : List Pat := [.wild, .bind false "p", .bind true "p", .tuple [.bind false "p"] true,
    .variant ["E", "V"], .payload ["V"] .wild, .struct "S" [.short "p", .full "q" .wild] false]
  let one := es.flatMap fun e =>
    [.un "-" e, .un "!" e, .paren e, .tuple [e] false, .tuple [e] true, .tuple [e, e] false,
      .call ["f"] [.val e] false, .call ["E", "V"] [.ref e] true,
      .call ["f"] [.val e, .ref e] false,
      .method e "m" [] false, .method e "m" [e] false, .field e "x", .try e, .array [e] false,
      .struct "S" [.full "x" e] false, .struct "S" [.short "x", .rest e] false,
      .mat e [] false, .mat e [.mk .wild e] true,
      .mat (.path ["x"]) [.mk (.bind false "p") e] false,
      .when (.test e) [], .while (.test e) [.expr e false],
      .ite (.test (.path ["x"])) [.expr e false] (.block [.expr e true])] ++
    pats.map fun p => .when (.bind p e) []
  let two := es.flatMap fun a => es.flatMap fun b =>
    ["*", "+", "-", "&", "^", "|", "==", "<", "&&", "||", "=", "+="].map (Ex.bin · a b)
  let blocks := stmts.flatMap fun b => [.block b, .loop b, .when (.test (.path ["x"])) b,
    .ite (.test (.path ["x"])) b (.when (.test (.path ["x"])) b),
    .mat (.path ["x"]) [.mk .wild (.block b)] false]
  one ++ two ++ blocks

/-- Statement lists of up to two statements with the given expressions. -/
def statements (es : List Ex) : List (List Stmt) :=
  let ones := [Stmt.ret, .brk, .cont] ++ es.flatMap fun e => [.expr e true, .expr e false,
    .retVal e, .brkVal e, .bind (.bind false "p") e, .typed .wild (.name "u8" [] false) e]
  [[]] ++ ones.map ([·]) ++ ones.flatMap fun a => ones.map fun b => [a, b]

/-- `trees`. The parser must give back each tree that has a text. So these trees have different
texts. A text without a tree would be a mistake of the parser, which the reader refuses. -/
def trees : IO Unit := do
  let leaves : List Ex := [.path ["x"], .num "1", .path ["E", "V"], .flag true]
  let small := leaves ++ grown leaves (statements (leaves.take 2))
  let short := small.filter fun e => (repr e).pretty.length < 90
  let all := small ++ grown short (statements short)
  let mut written : Nat := 0
  for e in all do
    if let some ts := e.toks then
      written := written + 1
      let file : List Token := [.word "fn", .word "f", .sym "(", .sym ")", .sym "{"] ++ ts ++
        [.sym ";", .sym "}"]
      match Parser.parse file with
      | .ok [.fn false [] "f" [] false none [.expr e' true]] =>
          unless toString (repr e') = toString (repr e) do
            throw (IO.userError s!"two trees for one text: {repr e} and {repr e'}")
      | .ok u => match u with
          | [.fn _ _ _ _ _ _ b] => throw (IO.userError s!"{repr e} is read as {repr b}")
          | _ => throw (IO.userError s!"{repr e} is not read")
      | .error r => throw (IO.userError s!"{repr e} is refused: {repr r}")
  IO.println (Json.mkObj [("trees", all.length), ("written", written)]).compress

def main (args : List String) : IO Unit := do
  match args with
  | ["trees"] => trees
  | ["table"] => table
  | ["texts", dir] => texts dir
  | "files" :: cap :: fuel :: paths => files cap.toNat! fuel.toNat! paths
  | _ => throw (IO.userError "expected `table`, `texts DIR`, `files CAP FUEL FILE...` or `trees`")
