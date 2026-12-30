import HairyCairoSpec.Trust.OsTasks
import HairyCairoChecker.Starknet.OsWitness
import HairyCairoChecker.Starknet.OsDispatchAbi
import HairyCairoChecker.Contract.OpenZeppelin
import HairyCairoSpec.Contract.Rewrite
import HairyCairoChecker.Gas.Solve
import Lean.Data.Json

/-! Run `HairyCairoChecker.V1.Starknet.certify` and `answered` on the jobs of
`tools/check_contract_class.py`. One JSON line is printed for each job.

A job names the files of a class. `hc-check contract-class` gives the answers entry point by entry point. With `run`
a job also has a finished run of one entry point. Then
`answered` must accept the memory and show the recorded calls and result. After that cells are changed
in turn. A run with another system call record must be refused or show other calls. A run with another
builtin record or price must be refused.

With `source` a job also has the Cairo files of the contract. If they agree with the class and run a summary, then `Keeps.shown` finds
all premises of `Contract.OpenZeppelin.summarized` for the run, and the answer has the call with that summary.

With `chain` a job has several calls of one class in one run. `chain` must accept the memory for all conditions on
the operating system, and `inChain` gives all premises of `Certified.sound_in_chain` for each call. The program that
makes the calls is `bench/host/runner/src/chain.rs`. It is not the operating system of Starknet.
Run with `--pointer-controls` to test just the hand-built two-call memory, without the compiled class. -/

open HairyCairoSpec HairyCairoSpec.EndToEnd HairyCairoSpec.Starknet
open HairyCairoSpec.Trust (Ports OsCall OsRange OsSegment)
open HairyCairoChecker HairyCairoChecker.V1
open HairyCairoChecker.V1.Starknet hiding point
open Lean (Json)

private abbrev cap : Nat := 65536

private def need (ok : Bool) (why : String) : Except String Unit := unless ok do throw why

private def nat (j : Json) : Except String Nat := do
  let some n := (← j.getStr?).toNat? | throw "expected a decimal string"
  return n

private def felt (j : Json) : Except String Felt := do
  let n ← nat j
  need (n < PRIME) "word outside the field"
  return Felt.ofNat' n

private def list {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM f

private def key {α : Type} (f : Json → Except String α) (j : Json) (k : String) : Except String α := do
  f (← j.getObjVal? k)

private def bounded (n : Nat) (j : Json) : Except String (Fin n) := do
  let v ← nat j
  if h : v < n then return ⟨v, h⟩ else throw "number out of range"

private def point (j : Json) : Except String Point := do
  match ← j.getArr? with
  | #[s, k, e] => return (← felt s, ← k.getNat?, ← e.getNat?)
  | _ => throw "expected selector, function and offset"

/-- The files of a class. -/
private structure Files where
  sierra : V1.Sierra
  casm : Casm
  cert : Cert
  costs : Gas.Costs
  /-- The name of the contract and its Cairo files with their modules. -/
  source : Option (String × List (List String × ByteArray))

private def load (j : Json) : IO Files := do
  let read := fun k => do
    IO.ofExcept (Json.parse (← IO.FS.readFile (← IO.ofExcept (j.getObjValAs? String k))))
  let cert ← IO.ofExcept (Cert.parse (← read "cert"))
  let source ← (j.getObjVal? "source").toOption.mapM fun x => do
    let files ← (← IO.ofExcept (key (list (list Json.getStr?)) x "files")).mapM fun
      | [m, file] => return (m.splitOn "::", ← IO.FS.readBinFile file)
      | _ => throw (IO.userError "expected a module and a file")
    return (← IO.ofExcept (x.getObjValAs? String "contract"), files)
  return ⟨← IO.ofExcept (V1.Sierra.parse (← read "sierra")), ← IO.ofExcept (Casm.parse (← read "casm")), cert,
    ← IO.ofExcept (Gas.Costs.parse (← read "costs") cert.upstream), source⟩

/-- The frame of a run on the testing host, whose transaction is empty. -/
private def frame (j : Json) : Except String (Frame cap) := do
  let none' : Span cap := ⟨[], Nat.zero_le _⟩
  let zero : Hash := ⟨0, by decide⟩
  let tx : Tx cap := {
    block := 0, time := 0, sequencer := zero, version := 0, account := zero, maxFee := 0,
    signature := none', hash := 0, chain := 0, nonce := 0, bounds := ⟨[], Nat.zero_le _⟩, tip := 0,
    paymaster := none', nonceMode := 0, feeMode := 0, deployment := none', facts := none' }
  let data ← key (list felt) j "calldata"
  let kind := if (← j.getObjValAs? String "kind") == "constructor" then .constructor else .external
  if h : data.length ≤ cap then
    return ⟨tx, kind, zero, ← key (bounded _) j "caller", ← key (bounded _) j "address", 0, ⟨data, h⟩,
      ← key (bounded _) j "gas"⟩
  else throw "calldata too long"

/-- One recorded call, in the words of the host. -/
private def call (j : Json) : Except String (Event Request Reply) := do
  match (← j.getArr?).toList with
  | [s, g, args, after, flag, data] =>
    let answer ← match ← flag.getStr? with
      | "done" => pure (.done (← list (list felt) data))
      | "failed" => pure (.failed (← list felt data))
      | _ => throw "unknown reply"
    return ⟨⟨text (← s.getStr?), ← nat g, ← list (list felt) args⟩, ⟨← nat after, answer⟩⟩
  | _ => throw "bad call"

/-- Find where the loader put the code and the frame. `accepted` checks the guess. -/
private def seat (casm : Casm) (i : Frame cap) (cells : Array Felt) : Option Seat := do
  let code := casm.bytecode.map Felt.ofInt
  let base ← (List.range 200).find? fun b =>
    (List.range code.size).all fun k => cells.getD (b + k) 0 == code.getD k 0
  let at_ := fun (a : Nat) => (cells.getD a 0).val
  let fp ← (List.range (cells.size - code.size)).findSome? fun d =>
    let fp := base + code.size + d
    if 0 < at_ (fp - 1) && at_ (fp - 1) < base && at_ (fp - 6) + entryCost == i.gas.val &&
      at_ (fp - 3) == at_ (fp - 4) + i.calldata.val.length then some fp else none
  return ⟨⟨base, fp, at_ (fp - 1), at_ (fp - 2)⟩, ⟨[], 0, 0⟩⟩

/-- A hash function known at the points of a table. It has no value elsewhere, so a record with other
inputs is refused. -/
private def known (inputs : Nat) (rows : List (List Felt)) (xs : List Felt) : List Felt :=
  ((rows.find? (·.take inputs == xs)).map (·.drop inputs)).getD []

private def hashes (j : Json) : Except String Trust.AirFns := do
  return ⟨known 2 (← key (list (list felt)) j "pedersen"), known 3 (← key (list (list felt)) j "poseidon"), fun _ => []⟩

private abbrev Go := Array Felt → Except String (Trace Request Reply × Outcome)

private def tamper (go : Go) (cells : Array Felt) (system : Felt) (shown : Trace Request Reply × Outcome) :
    Except String (Nat × Nat) := do
  let mut p := system
  for _ in shown.1 do
    let some (_, q) := recordAt (solid cells) p | throw "no record"
    p := q
  let mut (refused, other) := (0, 0)
  for d in List.range (p.val - system.val) do
    let a := system.val + d
    for w in [cells.getD a 0 + 1, cells.getD a 0 + 2] do
      match go (cells.set! a w) with
      | .error why =>
        -- The setup is that of the clean run, so only the run itself or its replies can be at fault.
        need (["HOST-RUN: the run does not arrive", "HOST-RUN: a reply breaks the host contract",
          "HOST-RUN: a bad range-check segment", "HOST-RUN: a bad builtin segment"].contains why) s!"cell {d}: {why}"
        refused := refused + 1
      | .ok x =>
        need (x.1 != shown.1) s!"cell {d} of the records is not seen"
        other := other + 1
  return (refused, other)

/-- Change each cell of the builtin records and prices of a run. All must be refused. -/
private def poison (go : Go) (cells : Array Felt) (at_ : List Nat) : Except String Nat := do
  for a in at_ do
    if let .ok _ := go (cells.set! a (cells.getD a 0 + 1)) then throw s!"accepted another word at {a}"
  return at_.length

/-- Lie about one hash and change every copy of it. Then the code runs to its end, and only the rule for
the segment can refuse. Counts the lies that got that far. -/
private def lies (go : Go) (cells : Array Felt) (results : List Nat) : Except String Nat := do
  let mut n := 0
  for a in results do
    let h := cells.getD a 0
    match go (cells.map fun x => if x == h then h + 1 else x) with
    | .ok _ => throw s!"accepted another hash at {a}"
    | .error why => if why == "HOST-RUN: a bad builtin segment" then n := n + 1
  return n

/-- First cells of the records of each segment that a run used. -/
private def recordsOf (f : Files) (fn : SFunc) (s : Seat) (back : List Felt) :
    List (Trust.Kind × Nat) :=
  Trust.Kind.all.flatMap fun K => match slot f.sierra K (fn.params.map Prod.snd), slot f.sierra K fn.rets with
    | some i, some o => match s.pointers.builtins[i]?, back[o]? with
      | some P, some Q => (List.range ((Q - P).val / K.width)).map fun j => (K, P.val + j * K.width)
      | _, _ => []
    | _, _ => []

/-- The testing host calls a first frame with selector 0. The code never reads the selector, so memory with
the real one in the execution information is a run of the real entry point. -/
private def withSelector (cells : Array Felt) (system : Felt) (count : Nat) (selector : Felt) : Array Felt := Id.run do
  let mut (p, out) := (system, cells)
  for _ in List.range count do
    if cells.getD p.val 0 == text "GetExecutionInfo" && cells.getD (p.val + 3) 0 == 0 then
      out := out.set! ((cells.getD (p.val + 4) 0).val + 4) selector
    match recordAt (solid cells) p with
    | some (_, q) => p := q
    | none => return out
  return out

private def replay (f : Files) (external constructor : List Point) (j : Json) : Except String Json := do
  let i ← frame j
  let own ← key felt j "selector"
  let (k, e) := (← key Json.getNat? j "function", ← key Json.getNat? j "offset")
  -- The testing host gives selector 0 to a first frame, so the entry point is listed under 0 here.
  let (calls, make) := if i.kind matches .constructor then ([], [(0, k, e)]) else ([(0, k, e)], [])
  let ⟨A, whole, _⟩ ← certifyCode f.sierra f.casm f.cert f.costs
  let kinds := used f.sierra A.md
  let ⟨h⟩ ← certifyEntries whole calls make kinds
  let cells := (← key (list fun c => if c.isNull then pure 0 else felt c) j "memory").toArray
  let F ← key hashes j "hashes"
  let some s := seat f.casm i cells | throw "no frame in memory"
  let some fn := f.sierra.funcs[k]? | throw "no such function"
  let n := fn.params.length - 3
  let fp := s.layout.fp
  let s : Seat := ⟨s.layout, ⟨(List.range n).map fun b => cells.getD (fp - 6 - n + b) 0,
    cells.getD (fp - 5) 0, (cells.getD (fp - 4) 0).val⟩⟩
  let go : Go := fun cells => (answered F h i s cells 100000).map fun x => (x.val.1, x.val.2.1)
  let shown ← go cells
  let data ← key (list felt) j "data"
  let ending := if (← j.getObjValAs? String "ending") == "returned" then .returned data else .panicked data
  unless shown.1 == (← key (list call) j "calls") do throw "other calls"
  unless shown.2 == ⟨ending, ← key nat j "left"⟩ do throw s!"other result {repr shown.2}"
  -- The claim about the class itself, with all its entry points under their own selectors.
  let named := (·.map fun (x : Point) => (own, x.2))
  let ⟨h'⟩ ← certifyEntries whole (named calls) (named make) kinds
  let ⟨y, _⟩ ← claimed F h' ⟨f.costs, inSierra external, inSierra constructor⟩
    ⟨A, inCasm external, inCasm constructor⟩ ⟨rfl, rfl⟩ { i with selector := own } s
    (withSelector cells s.pointers.system shown.1.length own) 100000
  need (y.2.1 == shown.2 && y.1.map (·.request) == shown.1.map (·.request)) "another run under the real selector"
  -- The property of the source, for the same run.
  let call ← f.source.mapM fun (contract, files) => do
    let k ← (Contract.readSource Keccak.starknet (some contract) files).mapError fun _ => "the source is not read"
    let some e := k.entries.find? fun e => e.selector == own && e.make == (i.kind matches .constructor) | throw "not in the source"
    let l ← V1.Contract.link (survey whole external constructor) k.program e
    if listed : l.gap = none then
      match is : e.act with
      | .error _ => throw "the entry point is not read"
      | .ok a =>
        let some known := V1.Contract.OpenZeppelin.summaryOf a | throw "no summary"
        let ⟨call, _⟩ ← (V1.Contract.OpenZeppelin.summarized l listed is known).shown F { i with selector := own } s
          (withSelector cells s.pointers.system shown.1.length own) 100000
        return Json.mkObj [("summary", known.name.toString), ("exchanges", call.exchanges.length),
          ("returned", call.ending matches .returned _)]
    else throw s!"the entry point is not accepted: {l.gap.getD ""}"
  -- A frame that is turned away is no evidence that the entry point runs.
  let poor : Frame cap := { i with gas := ⟨entryCost - 1, by decide⟩ }
  let away : Except String Unit := (answered F h poor s cells 100000).map fun _ => ()
  need (away matches .error "HOST-RUN: the frame is turned away") "a frame without gas counts as a run"
  let (refused, other) ← tamper go cells s.pointers.system shown
  let back := match arrive (solid cells) s.layout.fin 100000 (s.layout.start e) with
    | some ⟨(_, z), _⟩ => ((HairyCairoSpec.Refine.stackRef (Target.widths f.sierra fn).sum).eval (solid cells) z).getD []
    | none => []
  let used := recordsOf f fn s back
  let limit := s.layout.base + f.casm.bytecode.size
  let table := (cells.getD (limit + 1) 0).val
  let priced := if charged f.sierra A.md then (List.range prices.length).map (table + ·) else []
  let poisoned ← poison go cells (priced ++ used.flatMap fun (K, a) => (List.range K.width).map (a + ·))
  let lied ← lies go cells (used.filterMap fun (K, a) => if K == .pedersen then some (a + 2) else none)
  let count := fun (K : Trust.Kind) => (used.filter (·.1 == K)).length
  return Json.mkObj <| (call.toList.map (("call", ·)) : List (String × Json)) ++ [("ok", (true : Json)), ("calls", shown.1.length), ("refused", refused), ("other", other),
    ("poisoned", poisoned), ("prices", priced.length), ("lies", lied), ("pedersen", count .pedersen),
    ("poseidon", count .poseidon), ("bitwise", count .bitwise)]

/-- One call of a chain, before any check. -/
private structure Made where
  frame : Frame cap
  seat : Seat
  visit : Visit
  outcome : Outcome

private def made (f : Files) (A : Target.Artifact) (cells : Array Felt) (base : Nat) (j : Json) : Except String Made := do
  let i ← frame j
  let some fn := f.sierra.funcs[← key Json.getNat? j "function"]? | throw "no such function"
  let fp ← key Json.getNat? j "fp"
  let at_ := fun (d : Nat) => cells.getD (fp - d) 0
  let n := fn.params.length - 3
  let s : Seat := ⟨⟨base, fp, (at_ 1).val, (at_ 2).val⟩, ⟨(List.range n).map fun b => at_ (6 + n - b), at_ 5, (at_ 4).val⟩⟩
  let start := s.layout.start (← key Json.getNat? j "offset")
  need ((home f.sierra A (← key Json.getNat? j "offset")).any (· == fn)) "another function at this offset"
  let some ⟨(_, z), _⟩ := arrive (solid cells) s.layout.fin 100000 start | throw "the call does not return"
  let data ← key (list felt) j "data"
  let ending := if (← j.getObjValAs? String "ending") == "returned" then .returned data else .panicked data
  return ⟨{ i with selector := ← key felt j "selector" }, s, ⟨fn, start, z⟩, ⟨ending, ← key nat j "left"⟩⟩

/-- The pointers before and after each call, and the last one. A call without the builtin moves nothing. -/
private def pointers (m : Casm.Memory) (calls : List OsCall) (port : OsCall → Option Ports) : Except String (List Felt × List Felt) := do
  let ends ← calls.mapM fun c => match port c with
    | none => pure none
    | some q => match q.given.read m c.start, q.back.read m c.stop with
      | some P, some Q => pure (some (P, Q))
      | _, _ => throw "no pointer"
  let first := (ends.findSome? id).elim 0 (·.1)
  let after := (ends.foldl (fun (now, out) e => let q := e.elim now (·.2); (q, out ++ [q])) (first, [])).2
  -- Only the first pointer and the returned ones: the conditions compare them with what each call got.
  return (first :: after, after)

/-! ## A two-task check of the simple loader arithmetic

Use the same hand-built memory, starting at 11 instead of 10. The first cell
is now a count of one, not the combined length of three. OS O6 would fail.
The loader's bit check still places both tasks inside the outer segment. -/
section
open OsControls HairyCairoSpec.Trust HairyCairoSpec.Refine

private def loaderRange : OsRange := { blockRange with received := 11, base := 11 }

private theorem zeroBits (n : Nat) : BitSteps n 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ⟨0, by decide, ih⟩

private theorem loaderChecks : TaskChecks blockMemory 2 loaderRange := by
  refine ⟨⟨by decide, by decide, ?_⟩, ⟨12, by decide, by decide⟩, ?_,
    block_chain.O4_first, block_chain.O4_next, block_chain.O4_last, ?_, by decide⟩
  · intro a lo hi v cell
    exact block_chain.whole_values a (Nat.le_trans (by decide : blockRange.base.val ≤ loaderRange.received.val) lo) hi v cell
  · exact ⟨1, by decide, 0, by decide, zeroBits 62⟩
  · intro i lt
    exact ⟨Nat.le_add_right 11 i, (block_chain.O5_cells i lt).2, block_chain.O3_checked i lt⟩

example : blockMemory loaderRange.received.val ≠ some (loaderRange.returned - loaderRange.split) := by decide +kernel

example : RcSegment blockMemory 23 24 := loaderChecks.task_range (i := 0) (by decide)
example : RcSegment blockMemory 24 26 := loaderChecks.task_range (i := 1) (by decide)

-- The loader uses one Pedersen instance before the first task and one after the second.
example : AirContract someFns .pedersen blockMemory (blockSpot .pedersen 2) 2 := by
  have s := block_segments (K := .pedersen) (by decide)
  have outer : OsSegmentChain someFns .pedersen blockMemory 2 blockCall loaderRange (blockSegment .pedersen) :=
    { s with O5_cells := fun i hi => ⟨Nat.le_trans (by decide : loaderRange.received.val ≤ 13)
        (Nat.le_add_right 13 i), (s.O5_cells i hi).2⟩ }
  exact (loaderChecks.task_builtin outer (by decide) (i := 1) (by decide)).2 2 (by decide)

-- A backward additional pointer cannot supply the loader's 64-bit equations.
example : ¬BitSteps 64 ((22 : Felt) - 23) := fun h =>
  (by decide : ¬((22 : Felt) - 23).val < 2 ^ 64) (h.small (by decide))
end

/-- Freeze the clean witness. For O1 move one claimed boundary in by one instance, without
changing the endpoints of the calling program. For O2 change one actual stack word at a time.
Require the intended rule alone to fail in that segment, then check that the chain refuses it.
The boundaries are synthetic, not a verifier's public input. -/
private def pointerControls (F : Trust.AirFns) (p : V1.Sierra) (cells : Array Felt) (l : List Visit)
    (r : OsRange) (seg : Trust.Kind → OsSegment) (order : List (Option Trust.Kind)) :
    Except String (List String × List (List String)) := do
  let call := visits p l
  let check := fun (words : Array Felt) (range : OsRange) (other : Trust.Kind → OsSegment)
      (k : Option Trust.Kind) (rc : OsControls.RangeRule) (builtin : OsControls.SegmentRule) => do
    let m := solid words
    match k with
    | none =>
      let failed := OsControls.RangeRule.all.filter fun x => !OsControls.rangeB m l.length call range x
      need (failed == [rc]) s!"range check: expected {repr rc}, got {repr failed}"
    | some K =>
      let failed := OsControls.SegmentRule.all.filter fun x => !OsControls.segmentB F K m l.length call range (other K) x
      need (failed == [builtin]) s!"{K.typeName}: expected {repr builtin}, got {repr failed}"
    if let .ok _ := chain F p words l range other then throw s!"chain accepted a broken {repr rc}"
  need (r.base.val < r.stop.val) "empty range-check segment"
  check cells { r with base := r.base + 1 } seg none .o1Received .o1Received
  check cells { r with stop := r.stop - 1 } seg none .o1Returned .o1Returned
  let mut endpoints := ["air.range_check"]
  for K in OsControls.plain do
    let s := seg K
    if s.base != s.stop then
      need (s.base.val + K.width ≤ s.stop.val) s!"no whole {K.typeName} instance"
      let replace := fun (x : OsSegment) (key : Trust.Kind) => if key = K then x else seg key
      let w := Felt.ofNat' K.width
      check cells r (replace { s with base := s.base + w }) (some K) .o1Received .o1Received
      check cells r (replace { s with stop := s.stop - w }) (some K) .o1Returned .o1Returned
      endpoints := K.contractId :: endpoints
  let slots ← (List.range l.length).mapM fun i => do
    let c := call i
    let ports := order.filterMap fun k => (k.elim c.range c.segment).map fun port => (k, port)
    -- Frame layout of chain.rs, independently of rcAbi and kindPorts.
    ports.zipIdx.mapM fun ((k, port), j) => do
      let name := k.elim "air.range_check" Trust.Kind.contractId
      let some a := port.given.addr c.start | throw s!"no {name} argument at call {i}"
      let some b := port.back.addr c.stop | throw s!"no {name} result at call {i}"
      need (a + ports.length + 6 == c.start.fp + j && b + ports.length + 5 == c.stop.ap + j && a != b)
        s!"wrong {name} slots at call {i}"
      for addr in [a, b] do
        let some value := cells[addr]? | throw s!"missing {name} pointer at {addr}"
        check (cells.set! addr (value + 1)) r seg k .o2Cells .o2Cells
      return name
  return (endpoints, slots)

/-- `SEGMENTS` in chain.rs. The ordinary range check is separate from `Trust.Kind`. -/
private def segmentOrder : List (Option Trust.Kind) := [some .pedersen, none, some .bitwise, some .ecOp, some .poseidon, some .rc96]

/-- Exercise all six nonempty segments, including EC-op and RangeCheck96, with the hand-built
memory. These two frames have no contract code or runs. -/
private def allPointers : Except String Unit := do
  let cells := ((List.range 1500).map fun a => (OsControls.blockMemory a).getD 0).toArray
  let l := (List.range 2).map fun i => (⟨OsControls.blockEntry, OsControls.blockStart i, OsControls.blockStop i⟩ : Visit)
  let ⟨_⟩ ← chain OsControls.someFns OsControls.blockTypes cells l OsControls.blockRange OsControls.blockSegment
  let (ends, slots) ← pointerControls OsControls.someFns OsControls.blockTypes cells l
    OsControls.blockRange OsControls.blockSegment segmentOrder
  need (ends.length == 6 && slots.map List.length == [6, 6]) "missing controls in the two-call memory"

/-- Exercise the signature comparison on actual host registers and the
ordered label words exported by the upstream class compiler. No OS
instruction or return PC is inferred from this host fixture. -/
private def signatureControls (p : V1.Sierra) (b : Class Target.Artifact)
    (c : Made) (names : List Felt) : Except String Nat := do
  let test := fun cls start (labels : List Felt) =>
    OsDispatchAbi.signature (fun i => labels[i]?) p cls c.frame c.seat start c.visit.stop 0 labels.length
  let start := c.visit.start
  need (test b start names) "entry signature differs from the compiled builtin list"
  need (!test { b with external := [], constructor := [] } start names) "accepted a missing entry"
  need (!test b { start with pc := start.pc+1 } names) "accepted another entry PC"
  for j in [:names.length] do
    need (!test b start (names.set j 0)) s!"accepted a changed builtin label at {j}"
  return 2 + names.length

private def chained (f : Files) (external constructor : List Point) (j : Json) : Except String Json := do
  allPointers
  let ⟨A, whole, _⟩ ← certifyCode f.sierra f.casm f.cert f.costs
  let ⟨h⟩ ← certifyEntries whole external constructor
  let raw := (← key (list fun c => if c.isNull then pure 0 else felt c) j "memory").toArray
  let F ← key hashes j "hashes"
  let base ← key Json.getNat? j "base"
  let own ← key Json.getNat? j "own"
  let some code := (← key (list pure) j "chain") |> fun l => if l.length < 2 then none else some l | throw "no chain"
  let made ← code.mapM (made f A raw base)
  let points := fun (ps : List Point) => ps.map fun x => (x.1, x.2.2)
  let cls : Class Target.Artifact := ⟨A,points external,points constructor⟩
  let mut refused := 0
  for (c,row) in made.zip code do
    let labels ← key (list felt) row "builtin_names"
    refused := refused + (← signatureControls f.sierra cls c labels)
  -- The testing host gives selector 0 to every frame. The code never reads it.
  let mut (cells, seen) := (raw, ([] : Trace Request Reply))
  for c in made do
    let system := c.seat.pointers.system
    let back := ((HairyCairoSpec.Refine.stackRef (Target.widths f.sierra c.visit.entry).sum).eval (solid raw) c.visit.stop).getD []
    let some z := systemOf back | throw "no System pointer"
    let own := (records (solid raw) z (z - system).val system).1
    seen := seen ++ own
    cells := withSelector cells system own.length c.frame.selector
  need (seen == (← key (list call) j "calls")) "other system calls"
  let l := made.map (·.visit)
  let n := l.length
  let calls := (List.range n).map (visits f.sierra l)
  let (before, after) ← pointers (solid cells) calls (·.range)
  let split := before.headD 0
  let start := split - Felt.ofNat' own
  let cell := fun (K : Option Trust.Kind) (i : Nat) => start.val + 1 + segmentOrder.length * i + segmentOrder.idxOf K
  let last := before.getLastD 0
  let r : OsRange := ⟨start, last, start, last, split, OsControls.nth before, OsControls.nth after, cell none⟩
  let rows ← Trust.Kind.all.mapM fun K => do
    let (before, after) ← pointers (solid cells) calls (·.segment K)
    let (first, last) := (before.headD 0, before.getLastD 0)
    return (K, (⟨first, last, first, last, OsControls.nth before, OsControls.nth after, cell (some K), fun _ => 0⟩ : OsSegment))
  let seg := fun K => (rows.lookup K).getD ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
  let ⟨ok⟩ ← chain F f.sierra cells l r seg
  let mut events : Trace Request Reply := []
  for (c, k) in made.zipIdx do
    let ⟨x, premises⟩ ← inChain F f.sierra _ cells l r seg ok k c.frame c.seat 100000
    -- The class theorem for this call.
    have _ := premises.sound h
    need (x.2.1 == c.outcome) s!"call {k}: another result {repr x.2.1}"
    events := events ++ x.1
  need (events.map (·.request) == seen.map (·.request)) "other system calls under the real selectors"
  let (endpoints, slots) ← pointerControls F f.sierra cells l r seg segmentOrder
  -- One wrong cell at a time. The conditions must fail, whatever the runs are.
  let go := fun (a : Nat) (w : Felt) => match chain F f.sierra (cells.set! a w) l r seg with
    | .ok _ => throw s!"accepted another word at {a}"
    | .error _ => pure ()
  let checks := (List.range own).map (start.val + ·)
  for a in checks do go a (cells.getD a 0 + 1)
  let used := OsControls.plain.map fun K => (K, ((seg K).stop.val - (seg K).base.val) / K.width)
  let records := used.flatMap fun (K, c) => (List.range (c * K.width)).map ((seg K).base.val + ·)
  for a in records do go a (cells.getD a 0 + 1)
  let words := (List.range (last.val - split.val)).map (split.val + ·)
  for a in words do go a (Felt.ofNat' (2 ^ 128))
  let count := fun K => (used.lookup K).getD 0
  return Json.mkObj [("ok", true), ("chain", n), ("abi_refusals", refused), ("calls", events.length), ("checks", checks.length), ("records", records.length),
    ("endpoints", Lean.toJson endpoints), ("slots", Lean.toJson slots),
    ("words", words.length), ("moved", (calls.zipIdx.filter fun (_, k) => before.getD k 0 != after.getD k 0).length), ("pedersen", count .pedersen),
    ("poseidon", count .poseidon), ("bitwise", count .bitwise)]

private def job (f : Files) (j : Json) : Except String Json := do
  let (external, constructor) := (← key (list point) j "external", ← key (list point) j "constructor")
  if let .ok r := j.getObjVal? "chain" then return ← chained f external constructor r
  match j.getObjVal? "run" with
  | .ok r => replay f external constructor r
  | .error _ =>
    let ⟨pair, _⟩ ← certify f.sierra f.casm f.cert f.costs external constructor
    return Json.mkObj [("ok", true), ("statements", f.sierra.stmts.size),
      ("entries", pair.target.external.length + pair.target.constructor.length)]

/-- Check each supplied class job and print its result in input order. -/
def main (args : List String) : IO Unit := do
  if args == ["--pointer-controls"] then
    IO.ofExcept allPointers
    IO.println "Two hand-built frames, six builtins. Refused 12 changed boundaries (O1) and 24 changed pointers (O2)."
    return
  let [path] := args | throw (IO.userError "expected one path")
  let jobs ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  for j in ← IO.ofExcept jobs.getArr? do
    let line ← try
        match job (← load j) j with
        | .ok r => pure r
        | .error why => pure (Json.mkObj [("ok", false), ("reason", why)])
      catch e => pure (Json.mkObj [("ok", false), ("reason", toString e)])
    IO.println line.compress
    (← IO.getStdout).flush
