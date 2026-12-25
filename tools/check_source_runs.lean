import HairyCairoChecker.SierraCasm.VmRecording
import HairyCairoChecker.SourceSierra.Whole
import HairyCairoChecker.Sha256
import HairyCairoChecker.Target.Replay

/-! # Runs of the Cairo VM against the source

`EveryRun` (SourceSierra/Whole.lean) speaks about every accepted run at every placement of memory. This program
tests its definitions on real runs. For each entry of a manifest it

1. decides the claim from the source bytes to the CASM, as `hc-check source-casm` does;
2. relocates a run of `main` that `hc-oracle vm-run` recorded. It puts the segments one after the other, in the
   order of the VM, in the opposite order and with the second half first;
3. decides with `acceptAt`, which returns the proof, that this memory is an accepted run (`Accepts`), and reads the
   outcome with `spoken`, the reader of the claim;
4. runs the source semantics on the same call, and requires the same outcome;
5. changes single cells that the prover chooses. The memory must be refused, or show the same outcome.

No placement here is honest: `Layout.Honest` asks for gaps of 2^60 cells, and the VM leaves none. So the claims
about honest placements alone say nothing about these runs.

  cd checker && lake env lean --run ../tools/check_source_runs.lean MANIFEST

MANIFEST is `[[name, source, sierra, casm, cert, costs, run], ...]`. Prints one JSON line for each entry.
tools/check_source_sierra.py makes the runs. This is a test. The proofs are the theorems of `EveryRun`.
-/

open Lean (Json)
open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Target
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.V1.Target HairyCairoChecker.V1.VmRecording
open HairyCairoChecker.V1.SourceSierra

/-- The outcome of `main` in the source semantics, without a limit on the gas. -/
def expected (src : ByteArray) (entry : Nat) : Except String EndToEnd.Outcome := do
  let .ok P := Cairo.read src | throw "the reader refuses the file"
  let some d := P[entry]? | throw "no such function"
  let call : Cairo.Invocation := ⟨entry, [], [], 0⟩
  unless P.admits .unmetered call do throw "`main` takes arguments"
  match (Cairo.exec P none 100000 call).ending? with
  | some (some e) => return shown d ⟨e, 0⟩
  | _ => throw "the source semantics gives no result"

/-- The segments one after the other from address 1, in the given order. -/
def inOrder (r : Raw) (order : List Nat) : Array Nat :=
  (order.foldl (init := (Array.replicate r.segments.size 0, 1)) fun (out, at_) g =>
    (out.set! g at_, at_ + r.segments[g]!.size)).1

/-- The conditions of `Layout.Honest` on the distances. -/
def apart (l : Layout) (code args rc : Nat) : Bool :=
  decide ((l.base + code + args + 2 < l.fp ∨ l.fp + room ≤ l.base) ∧
    (l.base + code < rc ∨ rc + room ≤ l.base) ∧ (l.fp + room ≤ rc ∨ rc + room + args + 2 ≤ l.fp))

example {l : Layout} {code args rc : Nat} (h : l.Honest code args rc) : apart l code args rc = true :=
  decide_eq_true ⟨h.codeStack, h.codeChecks, h.stackChecks⟩

/-- One entry. -/
def one (name : String) (src : ByteArray) (s c t k run : String) : Except String Json := do
  let sierra ← Json.parse s
  let p ← V1.Sierra.parse sierra
  let casm ← V1.Casm.parse (← Json.parse c)
  let cert ← V1.Cert.parse (← Json.parse t)
  let costs ← Gas.Costs.parse (← Json.parse k) cert.upstream
  let (table, roles) ← suggested src sierra
  let w ← acceptEvery src p costs casm cert (Sha256.hexDigest s.toUTF8) table roles
  let read := spoken p w.mode
  unless w.mode = .deterministic ∨ appendsPlaced p w.A.md w.A.report.envs = true do throw "words are not compared"
  let names ← (← sierra.getObjValAs? (Array Json) "funcs").mapM fun f => do
    return ((← f.getObjVal? "id").getObjValAs? String "debug_name").toOption.getD ""
  let some index := names.findIdx? (·.endsWith "::main") | throw "no `main`"
  let some (entry, _) := table.find? (·.2 == index) | throw "`main` is not in the table"
  let some f := p.funcs[index]? | throw "no function"
  let o ← expected src entry
  let r ← readRaw (← Json.parse run)
  let some first := r.trace.findIdx? (·.pc ≥ r.header) | throw "the program never ran"
  let start := r.trace[first]!
  let all := List.range r.segments.size
  let half := r.segments.size / 2
  let size := casm.bytecode.size
  let mut steps := 0
  let mut accepted := 0
  let mut refused := 0
  for order in [all, all.reverse, all.drop half ++ all.take half] do
    let bases := inOrder r order
    let some image := relocate r bases | throw "the relocation gives one cell two values"
    let (base, fp) := (bases[0]! + r.header, bases[1]! + start.fp)
    let n := f.params.length
    let args := (List.range n).map fun k => [image[fp - 2 - n + k]?.getD 0]
    let rc := ((f.params.zip args).find? fun x => isRc p x.1.2).elim 0 fun x => (x.2.headD 0).val
    let some i := Input.make p f args rc | throw "not a call of `main`"
    let look := fun (image : Array Felt) => (acceptAt p w.A i base fp image 100000).map fun x =>
      let (l, _, n, z) := x.val
      let m := Automatic.memoryAt image
      (l, n, read i m (result (abi p) i m z))
    let some (l, n, seen) := look image | throw s!"a run of the VM is refused, order {order}"
    unless seen == o do throw s!"the run and the source differ, order {order}"
    if apart l size args.length rc then throw "the placement is honest"
    steps := n
    -- Cells outside the code, spread over the arguments, the stack and the other segments.
    let data := ((List.range image.size).filter fun a => a < base || base + size ≤ a).toArray
    for x in ((List.range 24).filterMap fun j => data[j * (data.size - 1) / 23]?).eraseDups do
      for d in [1, Felt.ofNat' (2 ^ 128)] do
        match look (image.modify x (· + d)) with
        | none => refused := refused + 1
        | some (_, _, seen) =>
          unless seen == o do throw s!"cell {x} changes the outcome, order {order}"
          accepted := accepted + 1
  return Json.mkObj [("name", .str name), ("steps", .num steps), ("placements", .num 3),
    ("panics", .bool (o.ending matches .panicked _)), ("changes_accepted", .num accepted),
    ("changes_refused", .num refused)]

def main (args : List String) : IO Unit := do
  let [manifest] := args | throw (IO.userError "expected a manifest")
  let rows ← IO.ofExcept (Lean.fromJson? (α := Array (Array String)) (← IO.ofExcept (Json.parse (← IO.FS.readFile manifest))))
  for row in rows do
    let #[name, src, s, c, t, k, run] := row | throw (IO.userError "invalid manifest")
    match one name (← IO.FS.readBinFile src) (← IO.FS.readFile s) (← IO.FS.readFile c) (← IO.FS.readFile t)
        (← IO.FS.readFile k) (← IO.FS.readFile run) with
    | .ok line => IO.println line.compress
    | .error why => throw (IO.userError s!"{name}: {why}")
    (← IO.getStdout).flush
