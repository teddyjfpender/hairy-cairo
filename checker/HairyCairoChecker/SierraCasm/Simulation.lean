import HairyCairoChecker.SierraCasm.Executable
import HairyCairoChecker.SierraCasm.Sierra

/-! # Bounded Sierra test interpreter

Consumes the same Sierra JSON as the complete checker but no CASM, certificate
or trace. Each successful local computation uses `Executable.run_sound`'s
evaluator. The control driver, linear variable environment, write-once
segments and return decoding are executable differential tests, not a whole-program
simulation theorem. Inputs must be independently checked for Sierra typing.
-/

namespace HairyCairoChecker.Simulation

open Lean (Json)
open HairyCairoSpec
open HairyCairoSpec.Sierra (Value)
open HairyCairoChecker.V1

private abbrev Variables := List (Nat × Value)

/-- One executed source statement, in dynamic order, before entering a callee. -/
structure Event where
  /-- Source statement. -/
  index : Nat
  /-- Selected edge, or zero for a return. -/
  branch : Nat
  /-- Cell counts of the consumed values in argument order. -/
  inputs : List Nat
  /-- Cell counts of the results in branch order. -/
  outputs : List Nat

/-- An observable result and branch evidence. The range-check pointer is
reported separately, since the upstream simulator only returns a token. -/
structure Result where
  /-- True for the error variant of PanicResult. -/
  panic : Bool
  /-- Decimal user values or panic data in order. -/
  values : List Felt
  /-- Number of logical range-check cells advanced from zero. -/
  rangeChecks : Nat
  /-- Five cells per bitwise record, counted in VM instances. -/
  bitwise : Nat
  /-- Final implicit gas counter for scalar metered tests. -/
  gas : Option Nat
  /-- Source statement and branch trace. -/
  trace : Array Event

private structure Continuation where
  caller : SFunc
  pc : Nat
  live : Variables
  destinations : List Nat

private def scalarLimit : String → Option Nat
  | "felt252" => some PRIME
  | "bytes31" => some (2 ^ 248)
  | "u8" => some (2 ^ 8)
  | "u16" => some (2 ^ 16)
  | "u32" => some (2 ^ 32)
  | "u64" => some (2 ^ 64)
  | "u128" => some (2 ^ 128)
  | _ => none

-- Canonical field representatives of a scalar type. Signed values occupy
-- two disjoint intervals, and p itself is never an admissible argument.
private def signedBounds (half : Nat) : Option (Nat × Nat) :=
  some (half, PRIME - half)

private def scalarBounds : String → Option (Nat × Nat)
  | "i8" => signedBounds (2 ^ 7)
  | "i16" => signedBounds (2 ^ 15)
  | "i32" => signedBounds (2 ^ 31)
  | "i64" => signedBounds (2 ^ 63)
  | "i128" => signedBounds (2 ^ 127)
  | name => (scalarLimit name).map fun n => (n, PRIME)

private def contains (bounds : Nat × Nat) (n : Nat) : Bool :=
  n < PRIME && (n < bounds.1 || n ≥ bounds.2)

-- A returned struct is flattened in declaration order. Do not treat heap
-- pointers, tokens, or enums as numbers merely because the sizes agree.
private def scalarFields (p : V1.Sierra) : Nat → Decl → Option (List (Nat × Nat))
  | 0, _ => none
  | depth + 1, d => do
    if let some n := scalarBounds d.generic then return [n]
    guard (d.generic == "Struct" && !d.args.isEmpty)
    let groups ← (d.args.drop 1).mapM fun a => do
      let ty ← typeArg a
      let inner ← p.types.lookup ty
      scalarFields p depth inner
    return groups.flatten

private def validFields (cells : Value) (limits : List (Nat × Nat)) : Bool :=
  cells.length == limits.length && (cells.zip limits).all (fun (x, n) => contains n x.val)

private def declArg (p : V1.Sierra) (arg : Json) : Option Decl := do
  p.types.lookup (← typeArg arg)

private def panicLayout (p : V1.Sierra) (err : Json) : Option Unit := do
  let pair ← declArg p err
  let [_, first, second] := pair.args | none
  let marker ← declArg p first
  let data ← declArg p second
  let [element] := data.args | none
  let d ← declArg p element
  guard (pair.generic == "Struct" && marker.generic == "Struct" && marker.args.length == 1 &&
    data.generic == "Array" && d.generic == "felt252" && d.args.isEmpty)

private def put (env : Variables) (keys : List Nat) (values : List Value) :
    Except String Variables := do
  unless keys.length == values.length do throw "result arity mismatch"
  let mut live := env
  for (k, v) in keys.zip values do
    if (live.lookup k).isSome then throw s!"overwriting live variable {k}"
    live := (k, v) :: live
  return live

private def take (env : Variables) (keys : List Nat) : Except String (List Value × Variables) := do
  let mut live := env
  let mut values : List Value := []
  for k in keys do
    let some v := live.lookup k | throw s!"variable {k} not live"
    live := live.filter (·.1 != k)
    values := v :: values
  return (values.reverse, live)

private def sizes (p : V1.Sierra) (ts : List Nat) : Except String (List Nat) :=
  ts.mapM fun t => do
    let some n := p.typeSize t | throw s!"unsized type {t}"
    return n

/-- Only constant gas charges without builtin price vectors. The harness
checks these rows with the independent price table and complete receipt. -/
structure ScalarGas where
  /-- Entry budget after the upstream function charge. -/
  initial : Nat
  /-- Statement indices and their solved amounts. -/
  charges : List (Nat × Nat)

private def entryValues (p : V1.Sierra) (f : SFunc) (inputs : List Nat) (gas : Option ScalarGas) :
    Except String Variables := do
  let mut args := inputs
  let mut values : List Value := []
  let mut implicitRc := false
  let mut implicitBits := false
  let mut pendingGas := gas
  for (_, ty) in f.params do
    let some d := p.types.lookup ty | throw s!"unknown parameter type {ty}"
    if d.generic == "RangeCheck" then
      if implicitRc then throw "multiple range-check tokens"
      implicitRc := true
      values := [0] :: values
    else if d.generic == "Bitwise" then
      if implicitBits then throw "multiple bitwise tokens"
      implicitBits := true
      values := [0] :: values
    else if d.generic == "GasBuiltin" then
      let some state := pendingGas | throw "missing or duplicate gas input"
      unless state.initial < 2 ^ 63 do throw "input beyond scalar gas domain"
      pendingGas := none
      values := [Felt.ofNat' state.initial] :: values
    else
      let some limit := scalarBounds d.generic | throw s!"unsupported input type {d.generic}"
      let a :: tail := args | throw "missing argument"
      unless contains limit a do throw s!"outside {d.generic}"
      values := [Felt.ofNat' a] :: values
      args := tail
  unless args.isEmpty do throw "extra arguments"
  unless pendingGas.isNone do throw "no implicit gas argument"
  put [] (f.params.map Prod.fst) values.reverse

-- Segment zero is reserved for implicit bitwise records. Allocated arrays
-- have an independently tracked end pointer. A span may point into any
-- initialized segment, but only the unique array owner can append.
private def width : Nat := 2 ^ 32

private structure Store where
  cells : Std.HashMap Nat Felt := {}
  ends : Std.HashMap Nat Nat := {}
  serial : Nat := 1

private def Store.heap (s : Store) : HairyCairoSpec.Sierra.Heap := fun i => s.cells[i]?

private def Store.write (s : Store) (a : Nat) (xs : Value) : Except String Store := do
  unless a + xs.length < 2 ^ 64 && a % width + xs.length < width do
    throw "write outside segment"
  let mut cells := s.cells
  for x in xs, i in [a:a + xs.length] do
    if cells.contains i then throw "repeated heap write"
    cells := cells.insert i x
  return {s with cells}

private def Store.array (s : Store) (a b : Felt) : Bool :=
  a.val ≤ b.val && a.val / width == b.val / width && s.ends[b.val / width]? == some b.val

private def reverseRecords (s : Store) (b x : Felt) : Except String Store := do
  unless b.val + 20 < width && b.val % 5 == 0 && x.val < 2^128 do
    throw "invalid byte reversal arguments"
  let mut state := s
  let mut a := b.val
  let mut word := x
  for (n, m, shift) in [(8, HairyCairoSpec.Sierra.Reverse.m8, 0), (16, HairyCairoSpec.Sierra.Reverse.m16, 8),
                        (32, HairyCairoSpec.Sierra.Reverse.m32, 24), (64, HairyCairoSpec.Sierra.Reverse.m64, 56)] do
    let mask := HairyCairoSpec.Sierra.Reverse.immediate m shift
    unless word.val < 2^251 && mask.val < 2^251 do throw "oversized bitwise input"
    let cells := HairyCairoSpec.Sierra.bitwiseOutputs [word, mask]
    state ← state.write a ([word, mask] ++ cells)
    let low :: _ := cells | throw "invalid bitwise outputs"
    word := word + low * Felt.ofNat' (2 ^ (n+n) - 1)
    a := a + 5
  return state

private def prepare (s : Store) (op : Impl) (vs : List Value) : Except String (Store × Felt) := do
  let base := s.serial * width
  match op with
  | .arrayNew =>
    unless base < 2 ^ 64 do throw "no fresh segment"
    return ({s with ends := s.ends.insert s.serial base, serial := s.serial + 1}, Felt.ofNat' base)
  | .arrayAppend =>
    let [[a, e], v] := vs | throw "invalid append"
    unless s.array a e && !v.isEmpty do throw "non-contiguous array append"
    let t ← s.write e.val v
    return ({t with ends := t.ends.insert (e.val / width) (e.val + v.length)}, 0)
  | .intoBox n | .localBox _ n =>
    let [xs] := vs | throw "invalid box input"
    unless xs.length == n do throw "box width mismatch"
    if n == 0 then return (s, 1)
    let t ← s.write base xs
    return ({t with serial := t.serial + 1}, Felt.ofNat' base)
  | .staticBox _ _ cells =>
    let t ← s.write base (cells.map Felt.ofInt)
    return ({t with serial := t.serial + 1}, Felt.ofNat' base)
  | .builtin .bitwise =>
    let [[b], [x], [y]] := vs | throw "invalid bitwise arguments"
    unless b.val < width && b.val % 5 == 0 && x.val < 2^128 && y.val < 2^128 do
      throw "invalid bitwise record"
    let ys := HairyCairoSpec.Sierra.bitwiseOutputs [x, y]
    return (← s.write b.val ([x, y] ++ ys), 0)
  | .byteReverse =>
    let [[b], [x]] := vs | throw "invalid byte reversal input"
    return (← reverseRecords s b x, 0)
  | _ => return (s, 0)

private def decode (p : V1.Sierra) (f : SFunc) (vals : List Value) (heap : Store)
    (trace : Array Event) (metered : Bool) : Except String Result := do
  let mut rc : Option Nat := none
  let mut bits : Option Nat := none
  let mut gas : Option Nat := none
  let mut answer : Option (Decl × Value) := none
  for (ty, xs) in f.rets.zip vals do
    let some d := p.types.lookup ty | throw s!"unknown return type {ty}"
    if d.generic == "RangeCheck" then
      let [x] := xs | throw "range-check result"
      if rc.isSome then throw "multiple range-check results"
      rc := some x.val
    else if d.generic == "Bitwise" then
      let [x] := xs | throw "bitwise result"
      unless bits.isNone && x.val % 5 == 0 do throw "invalid bitwise result"
      bits := some (x.val / 5)
    else if d.generic == "GasBuiltin" then
      let [x] := xs | throw "gas result"
      unless gas.isNone && x.val < 2 ^ 63 do throw "invalid gas result"
      gas := some x.val
    else
      if answer.isSome then throw "multiple explicit results"
      answer := some (d, xs)
  let some (d, xs) := answer | throw "missing explicit result"
  unless metered == gas.isSome do throw "unbalanced gas result"
  if let some limits := scalarFields p 64 d then
    unless validFields xs limits do throw "scalar outside return type"
    return ⟨false, xs, rc.getD 0, bits.getD 0, gas, trace⟩
  unless d.generic == "Enum" do throw s!"unsupported return type {d.generic}"
  let [user, ok, err] := d.args | throw "expected two variants"
  let name ← (← user.getObjVal? "UserType").getObjValAs? String "debug_name"
  unless name.startsWith "core::panics::PanicResult::" && (panicLayout p err).isSome do
    throw "unsupported enum return layout"
  let some limits := declArg p ok >>= scalarFields p 64
    | throw "unsupported panic success type"
  let tag :: payload := xs | throw "empty PanicResult"
  let size := if tag == 0 then limits.length else 2
  let padding := payload.length - size
  unless (payload.take padding).all (· == 0) do throw "nonzero enum padding"
  let data := payload.drop padding
  if tag == 0 then
    unless validFields data limits do throw "invalid success payload"
    return ⟨false, data, rc.getD 0, bits.getD 0, gas, trace⟩
  let [a, b] := data | throw "panic data width"
  let length := b.val - a.val
  unless tag == 1 && heap.array a b && length ≤ heap.cells.size do throw "invalid panic payload"
  let some values := heap.heap.read a length | throw "missing panic payload cells"
  return ⟨true, values, rc.getD 0, bits.getD 0, gas, trace⟩

/-- Evaluate a checked, host-free Sierra program from a chosen entry.
The budget counts all statements across calls, so recursion cannot silently
reset it. No partial run is returned as a successful observation. -/
def run (p : V1.Sierra) (entry : Nat) (args : List Nat) (budget : Nat)
    (gas : Option ScalarGas := none) : Except String Result := do
  let some start := p.funcs.find? (·.id == entry) | throw "unknown entry"
  let mut current := start
  let mut pc := start.entry
  let mut env ← entryValues p start args gas
  let mut stack : List Continuation := []
  let mut trace : Array Event := #[]
  let mut heap : Store := {}
  for _ in [:budget] do
    let some row := p.stmts[pc]? | throw s!"statement {pc} out of bounds"
    match row with
    | .ret names =>
      let (out, rest) ← take env names
      unless rest.isEmpty do throw s!"live variables left at return {pc}"
      let widths := out.map List.length
      unless widths == (← sizes p current.rets) do throw s!"wrong return layout at {pc}"
      trace := trace.push ⟨pc, 0, widths, []⟩
      match stack with
      | [] => return ← decode p current out heap trace gas.isSome
      | k :: ks =>
        current := k.caller
        env ← put k.live k.destinations out
        pc := k.pc
        stack := ks
    | .invoke id names branches =>
      let some d := p.libfuncs.lookup id | throw s!"unknown libfunc {id}"
      let (vs, rest) ← take env names
      let widths := vs.map List.length
      if d.generic == "function_call" then
        let some f := calleeOf p d | throw s!"invalid call at {pc}"
        let [⟨none, dest⟩] := branches | throw s!"call must fall through at {pc}"
        let params := f.params.map Prod.snd
        unless widths == (← sizes p params) do throw s!"wrong input layout at {pc}"
        trace := trace.push ⟨pc, 0, widths, ← sizes p f.rets⟩
        stack := ⟨current, pc+1, rest, dest⟩ :: stack
        current := f
        pc := f.entry
        env ← put [] (f.params.map Prod.fst) vs
      else
        let charge := gas.bind fun x => x.charges.lookup pc
        let some op := p.implFor d {align := 0, outs := [], code := fun _ => [], gas := charge}
          | throw s!"unsupported specialization at {pc}: {d.generic}"
        let (updated, fresh) ← prepare heap op vs
        let some (b, out) := Executable.run ⟨updated.heap, 0⟩ fresh op vs
          | throw s!"unsupported step or failed precondition at {pc}: {d.generic}"
        let some next := branches[b]? | throw s!"missing branch {b} at {pc}"
        heap := updated
        trace := trace.push ⟨pc, b, widths, out.map List.length⟩
        env ← put rest next.results out
        pc := next.target.getD (pc+1)
  throw "statement budget exhausted"

end HairyCairoChecker.Simulation
