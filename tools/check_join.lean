import HairyCairoChecker.Improve.JoinTyped
import HairyCairoChecker.SierraCasm.VmRecording
import HairyCairoChecker.Sha256

/-! Test `Improve.Join.lifts` on runs of the Cairo VM, and measure the premises of `Joined`.

`Join.lifts` proves that a raw run of Sierra is a run on contents, under premises about the run. `runs`
tests the claim and these premises on runs that the VM made. It takes a recorded run (`hc-oracle vm-run`), reads the cells of every variable off the
references that the checker derived, and so gets the raw run as a list of invocations. Then it
walks the machine of the comparison along the list. At each statement it computes what that machine
does with the operands and compares the result with the cells that the VM had. At the end it
compares the results and the gas.

`forge` changes one thing and requires that the walk or the check of the declarations notices it.
`calls` does the same for system calls, on records that this file writes, since the recorded runs
have none. `measure` reports for a pair of programs which premises of `Joined` hold.

`typed` tests the premises of `JoinedTyped` (`Join.Supplied`) on the same runs: every result is a value of its
declared type, with what its pointers lead to, and no system call gives back more gas than it got. `left`
counts the statements for which these premises are needed. -/

open Lean (Json toJson)
open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.EndToEnd HairyCairoSpec.Refine
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.V1.VmRecording
open HairyCairoChecker.Improve (Join Pair Signature shapeTable)
open HairyCairoSpec.Sierra (RunContext Heap)

private abbrev Cells := List Felt

/-! ## Inputs -/

private def load (path : String) : IO Json := do IO.ofExcept (Json.parse (← IO.FS.readFile path))

private def signatures (j : Json) : Except String (Std.HashMap Nat Signature) := do
  let mut out := {}
  for row in ← j.getObjValAs? (List Json) "signatures" do
    let types (key : String) (j : Json) : Except String (List Nat) := do
      (← j.getObjValAs? (List Json) key).mapM (·.getObjValAs? Nat "type")
    out := out.insert (← row.getObjValAs? Nat "id")
      ⟨← types "params" row, ← (← row.getObjValAs? (List Json) "branches").mapM (types "results")⟩
  return out

private def amounts (p : V1.Sierra) (costs : Json) (digest : String) : Except String V1.Meta := do
  let table ← Gas.Costs.parse costs .cairo222
  return { gas := ← Gas.solveMeta p table digest, usages := table.usages.filter (·.2.any (· != 0)) }

/-- The rows of a program with one entry point. -/
private def listed (p : V1.Sierra) (entry : Nat) : HairyCairoSpec.Simulation.Listing :=
  { Matching.listing p with funcs := ((Matching.listing p).funcs.filter (·.1 == entry)) }

/-- A program compared with itself. The prices are the solved ones. -/
private def alone (p : V1.Sierra) (md : V1.Meta) (entry : Nat := 0) : Pair :=
  let shapes := p.stmts.foldl (init := ({} : Std.HashMap Nat (List Nat))) fun out s => match s with
    | .invoke lf _ brs => out.insertIfNew lf (brs.map (·.results.length))
    | .ret _ => out
  let one : HairyCairoChecker.Improve.Priced := ⟨p, listed p entry,
    ⟨fun i => (md.gas.lookup i).getD 0, fun i => (md.usages.lookup i).getD []⟩, md.gas.length⟩
  ⟨one, one, HairyCairoChecker.Improve.meanings p shapes, []⟩

/-! ## The raw run -/

/-- One segment after the other, with room for the last record of a builtin. -/
private def places (r : Raw) : Array Nat :=
  (r.segments.foldl (init := (#[], 1)) fun (out, b) g => (out.push b, b + g.size + 8)).1

/-- What the VM did, as the raw semantics sees it. -/
private structure Run where
  args : List Cells
  rets : List Cells
  log : List Join.Entry

private structure Context where
  p : V1.Sierra
  cert : Cert
  envs : Array (Option V1.Env)
  mem : Casm.Memory
  base : Nat
  rows : Array Casm.Registers

private def Context.cells (x : Context) (i k : Nat) (vars : List Nat) : Except String (List Cells) := do
  let some env := envAt x.envs i | throw s!"statement {i} has no references"
  let some refs := Refine.Env.get env vars | throw s!"statement {i}: unknown variable"
  let some vs := evalRefs x.mem x.rows[k]! refs | throw s!"statement {i}: unreadable reference"
  return vs

private def Context.pc (x : Context) (i : Nat) : Nat := x.base + pcOfCert x.cert i

/-- Follow the trace statement by statement. -/
private def Context.follow (x : Context) (f : SFunc) : Except String Run := do
  let args ← x.cells f.entry 0 (f.params.map (·.1))
  let mut log := #[]
  let mut stack : List Nat := []
  let mut (i, k) := (f.entry, 0)
  for _ in [0:x.rows.size * 40 + 1000] do
    unless x.rows[k]!.pc == x.pc i do throw s!"statement {i}: the trace is elsewhere"
    match x.p.stmts[i]? with
    | none => throw "no statement"
    | some (.ret vars) =>
      let vs ← x.cells i k vars
      match stack with
      | [] => return ⟨args, vs, log.toList⟩
      | back :: rest => (i, k, stack) := (back, k + 1, rest)
    | some (.invoke lf vars brs) =>
      let some d := x.p.libfuncs.lookup lf | throw "no libfunc"
      if d.generic == "function_call" then
        let some g := calleeOf x.p d | throw "no callee"
        (i, k, stack) := (g.entry, k + 1, (i + 1) :: stack)
      else
        let ins ← x.cells i k vars
        let targets := branchTargets i brs
        let size := (x.cert.stmts[i + 1]?.map (·.pc)).getD x.cert.codeSize - pcOfCert x.cert i
        -- An operation without code has one branch and stays where it is.
        let mut found := none
        if size == 0 then found := some (0, k)
        else
          for l in [k + 1:x.rows.size] do
            if x.rows[l]!.fp == x.rows[k]!.fp then
              if let some b := targets.findIdx? fun (t, _) => x.pc t == x.rows[l]!.pc then
                found := some (b, l)
                break
        let some (b, l) := found | throw s!"statement {i}: no branch"
        let some (t, xs) := targets[b]? | throw s!"statement {i}: no branch"
        log := log.push (i, b, ins, ← x.cells t l xs)
        (i, k) := (t, l)
  throw "the run is too long"

/-- The VM leaves a cell of a builtin segment empty if nobody reads it. The builtin fills it in a
proof, and this does the same, so that the record of an invocation is complete. A hash cell comes
from another record with the same inputs, and is zero without one. -/
private def fill (J : Join) (empty : Nat → Bool) (image : Array Felt) (log : List Join.Entry) :
    Array Felt := Id.run do
  let mut out := image
  let mut known : Std.HashMap (Nat × List Felt × Nat) Felt := {}
  let records := log.filterMap fun (i, _, ins, _) => do
    let .builtin K ← J.impl (← J.libAt i) i | none
    let [p] :: more := ins | none
    let (reads, writes) ← match K with
      | .bitwise => some (2, 3)
      | .pedersen => some (2, 1)
      | .poseidon => some (3, 3)
      | _ => none
    return (reads, p.val, more.flatten, writes)
  for (reads, p, xs, writes) in records do
    for k in [0:writes] do
      let a := p + reads + k
      unless empty a do known := known.insert (reads * 10 + writes, xs, k) (image[a]?.getD 0)
  for (reads, p, xs, writes) in records do
    for k in [0:writes] do
      let a := p + reads + k
      if empty a then
        let bits : Option Nat := match reads, writes, xs with
          | 2, 3, [x, y] => some ([x.val &&& y.val, x.val ^^^ y.val, x.val ||| y.val].getD k 0)
          | _, _, _ => none
        let v := match bits with
          | some n => Felt.ofNat' n
          | none => known.getD (reads * 10 + writes, xs, k) 0
        out := out.set! a v
  return out

/-! ## The walk -/

/-- What the hash builtins gave in this run. -/
private def observed (J : Join) (log : List Join.Entry) : Trust.AirFns :=
  let table (generic : String) (xs : Cells) : Cells := (log.findSome? fun (i, _, ins, outs) => do
    let lib ← J.libAt i
    let d ← J.code.libfuncs.lookup lib
    if d.generic == generic && (ins.drop 1).flatten == xs then some (outs.drop 1).flatten else none).getD []
  ⟨table "pedersen", table "hades_permutation", fun _ => []⟩

private def refunded (J : Join) (log : List Join.Entry) (lib : Nat) (vs : List Val) : Nat :=
  (log.findSome? fun (i, b, ins, outs) => do
    let l ← J.libAt i
    let ss ← J.takes l
    let ts ← J.gives l b
    if l == lib && readings ss ins == vs then some (gasIn ts outs - gasIn ss ins) else none).getD 0

/-- Walk the machine of the comparison along the raw run, with the operations of `Join.others`. An
interpreted operation has to compute the cells of the VM. -/
private def walk (J : Join) (R : RunContext) (f : SFunc) (run : Run) : Except String Nat := do
  let F := observed J run.log
  let refund := refunded J run.log
  let o := J.others F R refund
  let price := J.pair.new.tariff.price (Join.pricesOf R)
  let rows := J.pair.new.listing.rows
  let some ss := J.shapesOf (f.params.map (·.2)) | throw "unknown parameter type"
  let some ts := J.shapesOf f.rets | throw "unknown result type"
  unless decide (AllFit ss run.args) do throw "an argument is not of its type"
  let mut s : State Val := ⟨f.entry, .ofList (f.params.map (·.1)) (readings ss run.args), [],
    ⟨gasIn ss run.args, []⟩⟩
  let mut log := run.log
  let mut seen : List Mark := []
  let mut steps := 0
  for _ in [0:run.log.length * 4 + 1000] do
    steps := steps + 1
    match rows[s.pc]? with
    | none => throw "the walk left the program"
    | some (.skip to) =>
      s := { s with pc := to }
      -- The raw run lists silent statements too.
      log := log.drop 1
    | some (.call entry ps args xs) =>
      let some vs := s.env.get args | throw s!"statement {s.pc}: missing operand"
      unless vs.length == ps.length do throw "wrong number of arguments"
      s := ⟨entry, .ofList ps vs, ⟨s.pc + 1, s.env.drop args, xs⟩ :: s.stack, s.wallet⟩
    | some (.ret args) =>
      let some vs := s.env.get args | throw s!"statement {s.pc}: missing result"
      match s.stack with
      | [] =>
        unless log.isEmpty do throw "the walk ended early"
        unless vs == readings ts run.rets do throw "other results"
        unless s.wallet.gas == gasIn ts run.rets do
          throw s!"the wallet has {s.wallet.gas} and the counter {gasIn ts run.rets}"
        unless seen == J.marks R.heap run.log do throw "other marks"
        return steps
      | back :: rest => s := ⟨back.pc, back.saved.setAll back.results vs, rest, s.wallet⟩
    | some (.op lib site args brs) =>
      let at_ := s!"statement {s.pc} ({((J.code.libfuncs.lookup lib).map (·.generic)).getD "?"})"
      let (i, b, ins, outs) :: more := log | throw "the walk is longer than the run"
      unless i == s.pc && site == i do throw s!"{at_}: the raw run is at {i}"
      let some vs := s.env.get args | throw s!"{at_}: missing operand"
      let some ss := J.takes lib | throw s!"{at_}: no signature"
      let some ts := J.gives lib b | throw s!"{at_}: no signature"
      unless readings ss ins == vs do throw s!"{at_}: operands differ"
      unless decide (AllFit ts outs) do throw s!"{at_}: a result is not of its type"
      let want := readings ts outs
      let some d := J.pair.decl lib | throw s!"{at_}: no meaning"
      let some act := model o J.pair.decl lib | throw s!"{at_}: no meaning"
      let mut wallet := s.wallet
      match d with
      | .known _ | .function _ =>
        let some (marks, b', got, w) := act.eval (fun _ _ => ⟨0, .garbled⟩) price site s.wallet vs
          | throw s!"{at_}: stuck"
        unless b' == b && got == want do throw s!"{at_}: another result"
        wallet := w
        seen := seen ++ marks
      | .squash => wallet := { wallet with gas := wallet.gas + refund lib vs }
      | .other => pure ()
      | .syscall _ =>
        -- The host is the one whose reply is in the record.
        let [.ask q r] := J.shown R.heap (i, b, ins, outs) | throw s!"{at_}: no exchange"
        let host := fun _ q' => if q' == q then r else ⟨0, .garbled⟩
        let some (marks, b', got, w) := act.eval host price site s.wallet vs | throw s!"{at_}: stuck"
        unless marks == [.ask q r] && b' == b && got == want do throw s!"{at_}: another reply"
        wallet := w
        seen := seen ++ marks
      -- The gas counter of the raw run is the wallet, wherever it is live.
      if ts.any (· == .gas) then
        unless wallet.gas == gasIn ts outs do throw s!"{at_}: the wallet differs from the counter"
      let some (t, xs) := brs[b]? | throw s!"{at_}: no branch"
      unless want.length == xs.length do throw s!"{at_}: wrong number of results"
      s := ⟨t, (s.env.drop args).setAll xs want, s.stack, wallet⟩
      log := more
  throw "the walk does not end"

/-! ## Types -/

/-- Decides `Ty.Good` where memory is total. -/
private partial def good (R : RunContext) : Ty → Cells → Bool
  | .int lo hi, [c] => lo + (((c.val : Int) - lo) % PRIME) ≤ hi
  | .any n, v => v.length == n
  | .nonzero t, v => good R t v && v.any (· != 0)
  | .prices, v => v == [R.priceTable]
  | .nullable t, [p] => p == 0 || good R t (cells p t.size)
  | .array t, [a, b] =>
    let n := (b - a).val
    if t.size == 0 then n == 0 else n < 2 ^ 32 && n % t.size == 0 &&
      (List.range (n / t.size)).all fun j => good R t (cells (a + Felt.ofNat' (j * t.size)) t.size)
  | .box t, [p] => good R t (cells p t.size)
  | .struct ts, v => all ts v
  | .enum ts, c :: v => (List.range ts.length).any fun k => Shape.selector ts.length k == c &&
      (ts[k]?).any fun t => v.length + 1 == (Ty.enum ts).size && good R t (v.drop (v.length - t.size))
  | .exact w, v => v == w
  | .empty, [a, b] => a == b
  | .variant sel n t, c :: v => c == sel && (v.take n).all (· == 0) && good R t (v.drop n)
  | _, _ => false
where
  cells (p : Felt) (n : Nat) : Cells := (List.range n).filterMap fun k => R.heap (p + Felt.ofNat' k)
  all : List Ty → Cells → Bool
    | [], v => v.isEmpty
    | t :: ts, v => good R t (v.take t.size) && all ts (v.drop t.size)

private abbrev Types := Std.HashMap Nat Ty

/-- A result that `Supplied.results` is about. -/
private def isLeft (J : Join) (D : Types) (banked : Bool) (lib site b k : Nat) : Bool :=
  !J.settled D lib site b k && !(banked && J.counted D lib b k)

/-- Test the premises of `JoinedTyped` on a run: the number of results that no rule covers, and what is wrong. -/
private def typed (J : Join) (D : Types) (R : RunContext) (f : SFunc) (run : Run) : Except String Nat := do
  let banked := J.banked
  unless J.typable D do throw "a type is unknown"
  let some ps := J.tys D (f.params.map (·.2)) | throw "a parameter has no type"
  unless (ps.zip run.args).all fun (t, v) => good R t v do throw "an argument is not of its type"
  let some ss := J.shapesOf (f.params.map (·.2)) | throw "a parameter has no shape"
  unless gasIn ss run.args < 2 ^ 127 do throw "too much gas"
  let mut open_ := 0
  let mut known : Std.HashSet (Nat × Cells) := {}
  let mut settled : Std.HashMap (Nat × Nat × Nat) Bool := {}
  for (i, b, ins, outs) in run.log do
    let some lib := J.libAt i | continue
    let at_ := s!"statement {i} ({((J.code.libfuncs.lookup lib).map (·.generic)).getD "?"})"
    let some us := J.signature[lib]? >>= (·.results[b]?) | throw s!"{at_}: no signature"
    for ((u, v), k) in (us.zip outs).zipIdx do
      let some t := J.ty D u | throw s!"{at_}: a result has no type"
      let mine := match settled[(i, b, k)]? with
        | some x => x
        | none => isLeft J D banked lib i b k
      settled := settled.insert (i, b, k) mine
      if mine then open_ := open_ + 1
      unless known.contains (u, v) do
        unless good R t v do throw s!"{at_}: result {k} is not of its type"
        known := known.insert (u, v)
    if (J.call lib).isSome then
      let some ss := J.takes lib | throw s!"{at_}: no signature"
      let some ts := J.gives lib b | throw s!"{at_}: no signature"
      unless gasIn ts outs ≤ gasIn ss ins do throw s!"{at_}: more gas than before"
  return open_

/-- The statements for which `Supplied` is needed, by operation: results that no rule covers, with their types,
and operands whose types do not imply the precondition. The last entry counts the statements without either. -/
private def left (J : Join) (D : Types) (T : Array (Option Join.Typing)) : List (String × Nat) := Id.run do
  let banked := J.banked
  let rows := J.pair.new.listing.rows
  let name (table : List (Nat × V1.Decl)) (x : Nat) := ((table.lookup x).map (·.generic)).getD "?"
  let mut out : Std.HashMap String Nat := {}
  let mut seen : Std.HashMap (Nat × String) (List String) := {}
  for i in [0:rows.size] do
    if let (some (some _), some (.op lib site _ _)) := (T[i]?, rows[i]?) then
      -- Many statements share a libfunc and its implementation.
      let key := (lib, reprStr (J.impl lib site))
      let found := match seen[key]? with
        | some x => x
        | none => Id.run do
          let generic := name J.code.libfuncs lib
          let mut found : List String := []
          for (us, b) in ((J.signature[lib]?).map (·.results)).getD [] |>.zipIdx do
            for (u, k) in us.zipIdx do
              if isLeft J D banked lib site b k then
                let what := s!"{generic}: {name J.code.types u}"
                unless found.contains what do found := what :: found
          if J.prepared D lib site then found else s!"{generic}: operands" :: found
      seen := seen.insert key found
      for what in if found.isEmpty then ["none"] else found do out := out.insert what (out.getD what 0 + 1)
  return out.toList

/-! ## Forgeries -/

/-- Add `n` to the last cell of the first value that has cells. -/
private def bump (n : Felt) : List Cells → List Cells
  | [] => []
  | v :: vs => match v.reverse with
    | [] => v :: bump n vs
    | c :: cs => (cs.reverse ++ [c + n]) :: vs

/-- Change the last results of the first invocation of a libfunc whose meaning satisfies `which`. -/
private def tamper (J : Join) (which : Improve.Decl → Bool) (run : Run) (n : Felt := 1) : Option Run := do
  let k ← run.log.findIdx? fun (i, _, _, outs) =>
    !outs.isEmpty && (J.libAt i >>= J.pair.decl).any which
  let (i, b, ins, outs) ← run.log[k]?
  return { run with log := run.log.set k (i, b, ins, (bump n outs.reverse).reverse) }

/-- The libfuncs that the run used and the comparison interprets. They come from the Sierra statements,
since a silent move is not an operation of the rows. -/
private def used (J : Join) (run : Run) : List String :=
  (run.log.foldl (init := []) fun out (i, _) => match J.code.stmts[i]? with
    | some (.invoke lib _ _) => match J.pair.decl lib, J.code.libfuncs.lookup lib with
      | some .other, _ | none, _ | _, none => out
      | _, some d => if out.contains d.generic then out else d.generic :: out
    | _ => out).mergeSort

private def isError {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

/-- Each change that applies, and whether it was noticed. -/
private def forge (J : Join) (R : RunContext) (f : SFunc) (run : Run) : List (String × Bool) :=
  let fails (J : Join) (run : Run) := isError (walk J R f run)
  let isOp (ops : List Op) : Improve.Decl → Bool
    | .known op => ops.contains op
    | _ => false
  let changed (name : String) (which : Improve.Decl → Bool) :=
    (tamper J which run).toList.map fun r => (name, fails J r)
  let ran (which : Improve.Decl → Bool) := run.log.any fun (i, _) => (J.libAt i >>= J.pair.decl).any which
  let gas := isOp [.withdraw, .refund]
  let dearer (t : Tariff) : Tariff := { t with amount := fun i => t.amount i + 1 }
  let wrong : Pair := { J.pair with new := { J.pair.new with tariff := dearer J.pair.new.tariff } }
  let refunds (i : Nat) := (J.libAt i >>= J.pair.decl).any (isOp [.refund])
  let paid := J.pair.new.tariff
  let generous : Pair := { J.pair with new := { J.pair.new with tariff := { paid with
    amount := fun i => if refunds i then paid.amount i + 2 ^ 128 else paid.amount i } } }
  let swapped : Std.HashMap Nat Improve.Decl := J.pair.table.fold (init := {}) fun t k d =>
    t.insert k (match d with
      | .known .addOver => .known .subOver
      | .known .subOver => .known .addOver
      | .known .feltAdd => .known .feltMul
      | .known .feltMul => .known .feltAdd
      | d => d)
  let mixed : Join := { J with pair := { J.pair with table := swapped } }
  -- Every result gets the type of the gas counter, or the first function gets two counters.
  let counter := (J.shapes.fold (init := none) fun out t s => if s == .gas then some t else out).getD 0
  let lied : Join := { J with signature := J.signature.map fun _ g =>
    { g with results := g.results.map (·.map fun _ => counter) } }
  let double (p : V1.Sierra) : V1.Sierra := { p with funcs := p.funcs.map fun g =>
    { g with params := g.params ++ [(1000001, counter), (1000002, counter)] } }
  let table := (J.shapes.fold (init := none) fun out t s => if s == .prices then some t else out)
  let handed (p : V1.Sierra) (t : Nat) : V1.Sierra := { p with funcs := p.funcs.map fun g =>
    { g with params := g.params ++ [(1000001, t)] } }
  let foreign (t : Nat) : Join := { J with pair := { J.pair with new := { J.pair.new with
    sierra := handed J.pair.new.sierra t, listing := listed (handed J.pair.new.sierra t) f.entry } } }
  let rows := J.pair.new.listing.rows
  let other : Join := { J with pair := { J.pair with new := { J.pair.new with
    listing := { J.pair.new.listing with rows := rows.set! 0 (.skip 0) } } } }
  let twice : Join := { J with pair := { J.pair with new := { J.pair.new with sierra := double J.pair.new.sierra } } }
  changed "result of a sum or product" (isOp [.addOver, .subOver, .feltAdd, .feltMul]) ++
  changed "result of a division" (isOp [.divRem, .wideDiv]) ++
  changed "record of the bitwise builtin" (isOp [.bits]) ++
  changed "gas counter" gas ++
  (tamper J (isOp [.addOver, .subOver, .divRem, .bits]) run (Felt.ofNat' (2 ^ 128))).toList.map
    (fun r => ("a word outside its type", fails J r)) ++
  [("types of the results, by the check", !lied.ok), ("other rows, by the check", !other.ok)] ++
  (if counter == 0 then [] else [("two gas counters, by the check", !twice.ok)]) ++
  (table.toList.map fun t => ("a foreign price table, by the check", !(foreign t).ok)) ++
  -- A refund of more than any withdrawal took.
  (if J.banked && ran (isOp [.refund]) then [("a larger refund, by the account", !{ J with pair := generous }.banked)]
    else []) ++
  (if ran gas then [("amounts, by the check", !{ J with pair := wrong }.ok),
    ("amounts, by the walk", fails { J with pair := wrong } run)] else []) ++
  (if ran (isOp [.addOver, .subOver, .feltAdd, .feltMul]) then
    [("another operation, by the check", !mixed.ok), ("another operation, by the walk", fails mixed run)]
    else [])

/-! ## System calls -/

/-- A record at address 1000 with spans of three cells, and the reply that `Join` reads there. -/
private def exchange (J : Join) (lib : Nat) (op : Sierra.SystemCall) (b : Nat) (elements : Nat) :
    Except String Unit := do
  let some (_ :: _ :: ss) := J.takes lib | throw "no operands"
  let some (_ :: _ :: ds) := J.gives lib b | throw "no results"
  let spans (first : Nat) (ss : List Shape) : List Cells := ss.zipIdx.map fun (s, n) => match s with
    | .array m | .struct [.array m] => [Felt.ofNat' (first + 100 * n), Felt.ofNat' (first + 100 * n + elements * m)]
    | .box _ => [Felt.ofNat' (first + 100 * n)]
    | s => (List.range s.size).map fun k => Felt.ofNat' (first + 100 * n + k)
  let (args, data) := (spans 2000 ss, spans 5000 ds)
  let start := 1000
  let record : Cells := Felt.ofInt op.selector :: 900 :: args.flatten ++ [700, Felt.ofNat' b] ++ data.flatten
  let H : Heap := fun a => some (if a < start then 0 else (record[a - start]?).getD (Felt.ofNat' (3 * a + 1)))
  let ins : List Cells := [900] :: [Felt.ofNat' start] :: args
  let outs := op.results (Felt.ofNat' start) ⟨700, Felt.ofNat' b, data⟩
  unless outs.length == ds.length + 2 do throw "wrong number of results"
  let some i := (List.range J.code.stmts.size).find? (J.libAt · == some lib) | throw "unused"
  let some allSs := J.takes lib | throw "no operands"
  let some allTs := J.gives lib b | throw "no results"
  let [.ask q r] := J.shown H (i, b, ins, outs) | throw "no exchange"
  unless q.gas == 900 && r.gas == 700 && q.selector == Felt.ofInt op.selector do throw "wrong gas or selector"
  -- The machine asks the host, which gives the answer of the record.
  let some act := model (J.others ⟨id, id, id⟩ ⟨H, 0⟩ fun _ _ => 0) J.pair.decl lib | throw "no meaning"
  let vs := readings allSs ins
  let some (marks, b', got, w) := act.eval (fun _ _ => r) (fun _ => 0) i ⟨900, []⟩ vs | throw "stuck"
  unless marks == [.ask q r] && b' == b && got == readings allTs outs && w.gas == 700 do
    throw "the machine reads another reply"
  -- The contents of spans are the elements and not their addresses.
  for (s, seen, v) in ss.zip (q.args.zip args) do
    match s, v with
    | .array _, [a, z] | .struct [.array _], [a, z] =>
      unless seen == (List.range (z.val - a.val)).map (fun k => Felt.ofNat' (3 * (a.val + k) + 1)) do
        throw "a span is not given by its elements"
    | _, _ => pure ()
  -- A host with another answer is not the one of the record.
  let other : Reply := ⟨700, if b == 0 then .failed [1, 2, 3] else .done [[1, 2, 3]]⟩
  if let some (_, b', got, _) := act.eval (fun _ _ => other) (fun _ => 0) i ⟨900, []⟩ vs then
    if b' == b && got == readings allTs outs then throw "the machine ignores the host"

/-! ## Commands -/

private def verdicts (xs : List (String × Bool)) : Json := .mkObj (xs.map fun (k, v) => (k, .bool v))

private def testRun (name : String) (entry : Array String) : IO Unit := do
  let #[run, sierra, casm, cert, costs, sigs, function] := entry | throw (IO.userError "invalid manifest")
  let digest := Sha256.hexDigest (← IO.FS.readBinFile sierra)
  let (raw, sj, cj, tj, kj, gj) := (← load run, ← load sierra, ← load casm, ← load cert, ← load costs, ← load sigs)
  let result : Except String Json := do
    let p ← V1.Sierra.parse sj
    let c ← V1.Casm.parse cj
    let t ← Cert.parse tj
    let md ← amounts p kj digest
    let r ← readRaw raw
    let k ← V1.check p c t md
    let some f := p.funcs.find? (some ·.id == function.toNat?) | throw "no entry function"
    let J := Join.ofPair (alone p md f.entry) md (← signatures gj)
    let some image := relocate r (places r) | throw "the relocation is inconsistent"
    let bases := places r
    let base := bases[0]! + r.header
    let some first := r.trace.findIdx? (·.pc ≥ r.header) | throw "the program never ran"
    let rows := (r.trace.extract first r.trace.size).map fun s =>
      (⟨bases[0]! + s.pc, bases[1]! + s.ap, bases[1]! + s.fp⟩ : Casm.Registers)
    let holes : Std.HashSet Nat := (List.range r.segments.size).foldl (init := {}) fun out g =>
      (List.range (r.segments[g]!.size + 8)).foldl (init := out) fun out o => match (r.segments[g]![o]?).getD .hole with
        | .hole => out.insert (bases[g]! + o)
        | _ => out
    let memory (image : Array Felt) : Casm.Memory := fun a => some (image[a]?.getD 0)
    let follow (mem : Casm.Memory) := Context.follow ⟨p, t, k.envs, mem, base, rows⟩ f
    let mem := memory (fill J (fun a => holes.contains a) (image ++ Array.replicate 8 0) (← follow (memory (image ++ Array.replicate 8 0))).log)
    let R : RunContext := ⟨mem, base + c.bytecode.size⟩
    let log ← follow mem
    let refusals := J.refusals J.typing
    let D := Improve.tyTable J.code
    let shared := [("ok", Json.bool J.ok), ("refusals", toJson (refusals.map (·.1))),
      ("invocations", toJson log.log.length), ("banked", .bool J.banked),
      ("squashes", .bool (J.code.libfuncs.any (·.2.generic == "felt252_dict_squash"))), ("types", match typed J D R f log with
        | .ok n => toJson n
        | .error why => .str why)]
    match walk J R f log with
    | .error why => return .mkObj (shared ++ [("differs", .str why)])
    | .ok steps => return .mkObj (shared ++ [("steps", toJson steps),
        ("withdrawals", toJson (log.log.filter fun (i, _) =>
          (J.libAt i >>= J.pair.decl).any (· == .known .withdraw)).length),
        ("used", toJson (used J log)),
        ("noticed", if J.ok then verdicts (forge J R f log) else .mkObj [])])
  match result with
  | .ok j => IO.println (Json.mkObj [("name", .str name), ("result", j)]).compress
  | .error why => IO.println (Json.mkObj [("name", .str name), ("result", .mkObj [("error", .str why)])]).compress

private def testCalls (sierra sigs : String) : IO Unit := do
  let (sj, gj) := (← load sierra, ← load sigs)
  let rows : Except String (List (String × String)) := do
    let p ← V1.Sierra.parse sj
    let J := Join.ofPair (alone p {}) {} (← signatures gj)
    let calls := p.libfuncs.filterMap fun (lib, d) => (J.call lib).map (lib, d.generic, ·)
    return calls.map fun (lib, name, op) =>
      let tried := [0, 1].flatMap fun b => [0, 3].map (exchange J lib op b)
      (name, match tried.find? isError with
        | some (.error why) => why
        | _ => "ok")
  IO.println (Json.mkObj ((← IO.ofExcept rows).map fun (k, v) => (k, .str v))).compress

private def kinds (J : Join) (T : Array (Option Join.Typing)) : List (String × Nat) :=
  let rows := J.pair.new.listing.rows
  (List.range rows.size).foldl (init := []) fun out i => match T[i]?, rows[i]? with
    | some (some _), some (HairyCairoSpec.Simulation.Row.op lib site _ _) =>
      let names : List String := (match J.impl lib site with
        | some op => (Provenance.needs op).map fun (K, _) => K.contractId
        | none => []) ++ (match J.pair.decl lib with
        | some (.syscall _) => ["system calls"]
        | some .squash => ["squashes"]
        | some .other => ["uninterpreted"]
        | some (.known .withdraw) | some (.known .refund) => ["gas"]
        | some (.known _) | some (.function _) => ["interpreted"]
        | none => [])
      names.foldl (init := out) fun out n => match out.lookup n with
        | some k => out.map fun x => if x.1 == n then (n, k + 1) else x
        | none => out ++ [(n, 1)]
    | _, _ => out

private def premises (files : List String) : IO Unit := do
  let [old, new, costs, costs', sigs, casm, cert] := files | throw (IO.userError "invalid arguments")
  let digest (path : String) : IO String := return Sha256.hexDigest (← IO.FS.readBinFile path)
  let (d, d') := (← digest old, ← digest new)
  let (oj, nj, kj, kj', gj) := (← load old, ← load new, ← load costs, ← load costs', ← load sigs)
  let clock ← IO.monoMsNow
  let program : Except String (Join × Except String Improve.Summary) := do
    let (p, q) := (← V1.Sierra.parse oj, ← V1.Sierra.parse nj)
    let (k, k') := (← Gas.Costs.parse kj .cairo222, ← Gas.Costs.parse kj' .cairo222)
    let x ← Improve.Pair.read p q k k' d d'
    return (Join.ofPair x (← amounts q kj' d') (← signatures gj), Improve.improves x)
  let (J, improved) ← IO.ofExcept program
  let mut out : List (String × Json) := [("improves", match improved with
    | .ok r => toJson r.entries.length
    | .error why => .str why)]
  let T := J.typing
  let rows := J.pair.new.listing.rows
  let bad := (List.range rows.size).find? fun i => !J.types T i
  out := out ++ [("join", .bool J.ok), ("refusals", toJson (J.refusals T)),
    ("starts", .bool (J.starts T)), ("untyped", toJson bad),
    ("statements", toJson rows.size), ("reached", toJson (T.filter (·.isSome)).size),
    ("sites", .mkObj ((kinds J T).map fun (k, n) => (k, toJson n)))]
  let D := Improve.tyTable J.code
  let entries := J.code.funcs.filter fun f => J.pair.new.listing.funcs.contains (f.entry, f.params.map (·.1))
  let plain (f : SFunc) : Bool := match J.tys D (f.params.map (·.2)), J.shapesOf (f.params.map (·.2)) with
    | some us, some ss => (us.zip ss).all fun (u, s) => Improve.simple u s
    | _, _ => false
  out := out ++ [("typable", .bool (J.typable D)), ("banked", .bool J.banked),
    ("plain entries", .bool (entries.all plain)),
    ("left", .mkObj ((left J D T).map fun (k, n) => (k, toJson n)))]
  let typed ← IO.monoMsNow
  let (cj, tj) := (← load casm, ← load cert)
  let casmed : Except String (List (String × Json)) := do
    let (c, t) := (← V1.Casm.parse cj, ← Cert.parse tj)
    let r ← V1.check J.code c t J.md
    return [("casm", .bool true), ("complete", .bool t.complete), ("range segment", .bool r.rcSegment),
      ("uncertified", toJson r.uncertified.length)]
  out := out ++ (match casmed with
    | .ok xs => xs
    | .error why => [("casm", .str why)])
  let done ← IO.monoMsNow
  IO.println (Json.mkObj (out ++ [("ms", toJson [typed - clock, done - typed])])).compress

def main (args : List String) : IO Unit := do
  match args with
  | ["runs", manifest] =>
    let entries ← IO.ofExcept (Lean.fromJson? (α := Array (Array String)) (← load manifest))
    for entry in entries do
      testRun (entry[0]?.getD "") (entry.extract 1 entry.size)
      (← IO.getStdout).flush
  | ["calls", sierra, sigs] => testCalls sierra sigs
  | "measure" :: files => premises files
  | _ => throw (IO.userError "usage: runs MANIFEST | calls SIERRA SIGNATURES | measure OLD NEW COSTS COSTS' SIGNATURES CASM CERT")
