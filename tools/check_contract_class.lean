import HairyCairoChecker.Starknet.OsWitness
import HairyCairoChecker.Starknet.Concrete
import HairyCairoChecker.Contract.OpenZeppelin
import HairyCairoChecker.Contract.ByteWitness
import HairyCairoChecker.Contract.ByteCoverage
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

With `metadata` each call is replayed from memory under its actual selector. The host connects
the calls by their committed worlds. The test compares the final watched cells and notices too.
The driver checks the code with `certifyCode` and every machine execution and receipt with
`ByteWitness.verify`, requiring explicit public words, CPU reads, records and output data.
Each frame must agree with the three methods lowered from the supplied
source and yield a Sierra execution under the checked dispatch table, actual memory and gas.
The same files and image must pass all sixteen ordinary source comparisons down to CASM.
Getters also pass `Verified.fromChain` with the gas-independent table. A rejected case
or accepted control is an error.

With `chain` a job has several calls of one class in one run. `chain` must accept the memory for all conditions on
the operating system, and `inChain` gives all premises of `Certified.sound_in_chain` for each call. The program that
makes the calls is `bench/host/runner/src/chain.rs`. It is not the operating system of Starknet. -/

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

/-- Build both views together. Missing cells read as zero for the CASM machine,
but cannot prove a modular header, a gate descriptor or even a zero limb. -/
private def imageOf (j : Json) : Except String (Array Felt × (Nat → Bool)) := do
  let words ← (← j.getObjVal? "memory").getArr?
  let cells ← words.mapM fun c => if c.isNull then pure 0 else felt c
  return (cells, fun i => words[i]?.any fun c => !c.isNull)

/-- Check concrete gate references in addition to the metered execution.
Each interior split must still admit both calls when checked together.
Removing *any* referenced cell must make the check fail. -/
private def inspectMod (k : Modular.Family) (image : Array Felt) (written : Nat → Bool)
    (a z : Felt) : Except String Json := do
  let H := visible image written
  let fits := fun (view : HairyCairoSpec.Sierra.Heap) => Modular.check k view image.size a.val z.val
  need (fits H && a.val < z.val) "missing or invalid modular batch"
  let n := (z.val - a.val) / 7
  for j in List.range (n - 1) do
    let mid := Felt.ofNat' (a.val + 7 * (j + 1))
    need (Modular.checkCalls k H image.size a.val z.val [(a, mid), (mid, z)]) "lost split batch"
    need (!Modular.checkCalls k H image.size a.val z.val [(a, mid), (a, z)]) "overlap accepted"
  let mut used := []
  for j in List.range n do
    let at_ := a.val + 7 * j
    let some (_, v, o, count) := Trust.readHeader H at_ | throw "no header"
    if count.val > 1 then
      need (!Modular.check k H image.size a.val (at_ + 7)) "truncated batch accepted"
    used := ((List.range 7).map (at_ + ·)) ++ used
    for i in List.range 3 do
      let some offset := H (o.val + i) | throw "no offset"
      used := (o.val + i) :: (((List.range 4).map (v.val + offset.val + ·)) ++ used)
      if i == 2 then
        let loc := v.val + offset.val
        need (!fits (visible (image.set! loc (image.getD loc 0 + 1)) written)) "changed output accepted"
  for loc in used.eraseDups do
    need (!fits (visible image fun x => x != loc && written x)) "missing cell accepted"
  return Json.mkObj [("rows", n), ("splits", Json.num (n - 1 : Nat)), ("missing", used.eraseDups.length)]

/-- The pinned circuit fixture has one entry, no calls, and nonempty segments of
both modular families. No universal entry claim is exported from this check. -/
private def circuit (f : Files) (external constructor : List Point) (j : Json) : Except String Json := do
  let [(selector, k, e)] := external | throw "expected one external selector"
  need constructor.isEmpty "unexpected constructor"
  need (selector == (← key felt j "selector")) "different circuit selector"
  need ((← j.getObjValAs? String "kind") == "external" && k == (← key Json.getNat? j "function") &&
    e == (← key Json.getNat? j "offset")) "different circuit entry"
  let i := { (← frame j) with selector }
  let (cells, written) ← imageOf j
  let F ← key hashes j "hashes"
  let some s := seat f.casm i cells | throw "no circuit frame"
  let some fn := f.sierra.funcs[k]? | throw "no circuit entry"
  let n := fn.params.length - 3
  let fp := s.layout.fp
  let pointers := (List.range n).map fun b => cells.getD (fp - 6 - n + b) 0
  let s : Seat := ⟨s.layout, ⟨pointers, cells.getD (fp - 5) 0, (cells.getD (fp - 4) 0).val⟩⟩
  let ⟨A, codeProof, priceProof, _⟩ ← Concrete.code f.sierra f.casm f.cert f.costs
  let a : Class Gas.Costs := ⟨f.costs, inSierra external, []⟩
  let b : Class Target.Artifact := ⟨A, inCasm external, []⟩
  let ⟨x, _⟩ ← Concrete.observe F f.sierra a b codeProof priceProof i s cells written 100000
  need (x.1 == [] && (← key (list call) j "calls").isEmpty) "unexpected circuit requests"
  need ((← j.getObjValAs? String "ending") == "returned") "unexpected circuit ending"
  need (x.2.1 == ⟨.returned (← key (list felt) j "data"), ← key nat j "left"⟩) "circuit result or gas differs"
  let some ⟨(_, z), _⟩ := arrive (solid cells) s.layout.fin 100000 (s.layout.start e) | throw "no circuit return"
  let some back := (HairyCairoSpec.Refine.stackRef (Target.widths f.sierra fn).sum).eval (solid cells) z
    | throw "missing circuit return words"
  let inspect := fun (family : Modular.Family) => do
    let some input := slot f.sierra family.kind (fn.params.map Prod.snd) | throw "missing input slot"
    let some output := slot f.sierra family.kind fn.rets | throw "missing output slot"
    let some first := pointers[input]? | throw "missing input pointer"
    let some last := back[output]? | throw "missing output pointer"
    -- A zero limb that was actually written must not be reconstructed from
    -- a hole in the input, even though the total memory maps both to zero.
    let some limb := (List.range 4).find? fun j => cells.getD (first.val + j) 0 == 0
      | throw "expected a zero modulus limb"
    let missing := fun j => j != first.val + limb && written j
    let bad := Concrete.observe F f.sierra a b codeProof priceProof i s cells missing 100000
    need (bad matches .error "HOST-RUN: a bad builtin segment") "accepted missing modulus limb"
    inspectMod family cells written first last
  return Json.mkObj [("ok", true), ("steps", x.2.2), ("add", ← inspect .add), ("mul", ← inspect .mul)]

private def replay (f : Files) (external constructor : List Point) (j : Json) : Except String Json := do
  let i ← frame j
  let own ← key felt j "selector"
  let (k, e) := (← key Json.getNat? j "function", ← key Json.getNat? j "offset")
  -- The testing host gives selector 0 to a first frame, so the entry point is listed under 0 here.
  let (calls, make) := if i.kind matches .constructor then ([], [(0, k, e)]) else ([(0, k, e)], [])
  let ⟨A, whole, _⟩ ← certifyCode f.sierra f.casm f.cert f.costs
  let kinds := used f.sierra A.md
  let ⟨h⟩ ← certifyEntries whole calls make kinds
  let (cells, written) ← imageOf j
  let F ← key hashes j "hashes"
  let some s := seat f.casm i cells | throw "no frame in memory"
  let some fn := f.sierra.funcs[k]? | throw "no such function"
  let n := fn.params.length - 3
  let fp := s.layout.fp
  let s : Seat := ⟨s.layout, ⟨(List.range n).map fun b => cells.getD (fp - 6 - n + b) 0,
    cells.getD (fp - 5) 0, (cells.getD (fp - 4) 0).val⟩⟩
  let go : Go := fun cells => (answered F h i s cells 100000 written).map fun x => (x.val.1, x.val.2.1)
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
    (withSelector cells s.pointers.system shown.1.length own) 100000 written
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
  let away : Except String Unit := (answered F h poor s cells 100000 written).map fun _ => ()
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

private def chained (f : Files) (external constructor : List Point) (j : Json) : Except String Json := do
  let ⟨A, whole, _⟩ ← certifyCode f.sierra f.casm f.cert f.costs
  let ⟨h⟩ ← certifyEntries whole external constructor
  let (raw, written) ← imageOf j
  let F ← key hashes j "hashes"
  let base ← key Json.getNat? j "base"
  let own ← key Json.getNat? j "own"
  let some code := (← key (list pure) j "chain") |> fun l => if l.length < 2 then none else some l | throw "no chain"
  let made ← code.mapM (made f A raw base)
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
  -- `SEGMENTS` in chain.rs.
  let order : List (Option Trust.Kind) := [some .pedersen, none, some .bitwise, some .ecOp, some .poseidon, some .rc96]
  let cell := fun (K : Option Trust.Kind) (i : Nat) => start.val + 1 + order.length * i + order.idxOf K
  let last := before.getLastD 0
  let r : OsRange := ⟨start, last, start, last, split, OsControls.nth before, OsControls.nth after, cell none⟩
  let rows ← Trust.Kind.all.mapM fun K => do
    let (before, after) ← pointers (solid cells) calls (·.segment K)
    let (first, last) := (before.headD 0, before.getLastD 0)
    return (K, (⟨first, last, first, last, OsControls.nth before, OsControls.nth after, cell (some K), fun _ => 0⟩ : OsSegment))
  let seg := fun K => (rows.lookup K).getD ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
  let ⟨ok⟩ ← chain F f.sierra cells l r seg written
  let mut events : Trace Request Reply := []
  for (c, k) in made.zipIdx do
    let ⟨x, premises⟩ ← inChain F f.sierra _ cells l r seg ok k c.frame c.seat 100000
    -- The class theorem for this call.
    have _ := premises.sound h
    need (x.2.1 == c.outcome) s!"call {k}: another result {repr x.2.1}"
    events := events ++ x.1
  need (events.map (·.request) == seen.map (·.request)) "other system calls under the real selectors"
  -- One wrong cell at a time. The conditions must fail, whatever the runs are.
  let go := fun (a : Nat) (w : Felt) => match chain F f.sierra (cells.set! a w) l r seg written with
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
  return Json.mkObj [("ok", true), ("chain", n), ("calls", events.length), ("checks", checks.length), ("records", records.length),
    ("words", words.length), ("moved", (calls.zipIdx.filter fun (_, k) => before.getD k 0 != after.getD k 0).length), ("pedersen", count .pedersen),
    ("poseidon", count .poseidon), ("bitwise", count .bitwise)]

/-- Run the pinned circuit twice in the same VM. The eight-pointer caller is
a test program. Its range-check cells record each advance of each segment.
The modular memory checks use the same sparse input for both frames. -/
private def circuitChain (f : Files) (external constructor : List Point) (j : Json) : Except String Json := do
  let [(selector, k, e)] := external | throw "expected one external selector"
  need constructor.isEmpty "unexpected constructor"
  let ⟨A, compiled, price, _⟩ ← Concrete.code f.sierra f.casm f.cert f.costs
  let a : Class Gas.Costs := ⟨f.costs, inSierra external, []⟩
  let b : Class Target.Artifact := ⟨A, inCasm external, []⟩
  let (cells, written) ← imageOf j
  let F ← key hashes j "hashes"
  let base ← key Json.getNat? j "base"
  let own ← key Json.getNat? j "own"
  let code ← key (list pure) j "chain"
  let order : List (Option Trust.Kind) :=
    [some .pedersen, none, some .bitwise, some .ecOp, some .poseidon, some .rc96, some .addMod, some .mulMod]
  need (code.length == 2 && own == 1 + code.length * order.length) "wrong circuit chain size"
  need ((← key (list call) j "calls").isEmpty) "unexpected circuit requests"
  for row in code do
    need ((← row.getObjValAs? String "kind") == "external" && (← key felt row "selector") == selector &&
      (← key Json.getNat? row "function") == k && (← key Json.getNat? row "offset") == e &&
      (← row.getObjValAs? String "ending") == "returned") "wrong circuit call"
  let frames ← code.mapM (made f A cells base)
  let l := frames.map (·.visit)
  let n := l.length
  let calls := (List.range n).map (visits f.sierra l)
  let (before, after) ← pointers (solid cells) calls (·.range)
  let split := before.headD 0
  let start := split - Felt.ofNat' own
  let cell := fun (K : Option Trust.Kind) (i : Nat) => start.val + 1 + order.length * i + order.idxOf K
  let last := before.getLastD 0
  need (start.val + own == split.val && last.val ≤ cells.size) "invalid range segment"
  let r : OsRange := ⟨start, last, start, last, split, OsControls.nth before, OsControls.nth after, cell none⟩
  let rows ← Trust.Kind.all.mapM fun K => do
    let (before, after) ← pointers (solid cells) calls (·.segment K)
    let (first, last) := (before.headD 0, before.getLastD 0)
    need (first.val ≤ last.val && last.val ≤ cells.size) "invalid segment extent"
    return (K, (⟨first, last, first, last, OsControls.nth before, OsControls.nth after, cell (some K), fun _ => 0⟩ : OsSegment))
  let seg := fun K => (rows.lookup K).getD ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
  let ⟨ok⟩ ← chain F f.sierra cells l r seg written
  let mut total := 0
  for (c, index) in frames.zipIdx do
    let ⟨x, _⟩ ← inChain F f.sierra b cells l r seg ok index c.frame c.seat 100000
    let ⟨y, _⟩ ← Concrete.observe F f.sierra a b compiled price c.frame c.seat cells written 100000
    need (x == y && x.1 == [] && x.2.1 == c.outcome && x.2.2 == 104) "another circuit result"
    total := total + x.2.2
  for i in List.range own do
    let loc := start.val + i
    let altered := cells.set! loc (cells.getD loc 0 + 1)
    if let .ok _ := chain F f.sierra altered l r seg written then throw "accepted another range-check word"
  let inspect := fun (family : Modular.Family) => do
    let s := seg family.kind
    let parts := (List.range frames.length).map fun i => (s.before i, s.after i)
    let h := visible cells written
    need (Modular.checkCalls family h cells.size s.base.val s.stop.val parts) "bad split"
    need (!Modular.checkCalls family h cells.size s.base.val s.stop.val parts.reverse) "reversed calls"
    for (p, q) in parts do
      need (p.val < q.val) "empty circuit call"
      let missing := fun j => j != p.val + 1 && written j
      if let .ok _ := chain F f.sierra cells l r seg missing then throw "missing header in chain"
    inspectMod family cells written s.base s.stop
  return Json.mkObj [("ok", true), ("steps", total), ("checks", own), ("add", ← inspect .add), ("mul", ← inspect .mul)]

/-! ## ERC20 metadata. Every frame uses the full entry table and its real
selector. No execution-information syscall is needed on these paths. -/

private def byteGas : Felt := Felt.ofNat' 100000000

private def byteNet : Net := ⟨[], [], fun _ _ _ _ => ⟨0, by decide⟩⟩

private def byteRun (f : Files) (pair : Pair) (h : Whole f.sierra pair.source.code pair.target.code)
    (ctx : ReplyChain.Context f.sierra pair.target.code.md)
    {files : V1.Contract.ByteSource.Files}
    (proof : V1.Contract.ByteSource.Coverage files f.sierra pair.source pair.target byteGas)
    (F : Trust.AirFns)
    (w : World) (j : Json) : Except String (World × Nat) := do
  let kind ← j.getObjValAs? String "kind"
  need (kind == "constructor" || kind == "external") "metadata call kind"
  let i := { (← frame j) with selector := ← key felt j "selector" }
  need (i.gas.val - entryCost ≤ byteGas.val) "above metadata gas ceiling"
  let some k := pair.source.find i | throw "metadata selector absent from class"
  let some fn := f.sierra.funcs[k]? | throw "metadata function absent"
  let (cells, written) ← imageOf j
  let some s := seat f.casm i cells | throw "no metadata frame in memory"
  let n := fn.params.length - 3
  let fp := s.layout.fp
  let s : Seat := ⟨s.layout, ⟨(List.range n).map fun b => cells.getD (fp - 6 - n + b) 0,
    cells.getD (fp - 5) 0, (cells.getD (fp - 4) 0).val⟩⟩
  let ⟨r, v, _, stable⟩ ← V1.Contract.ByteWitness.verify F pair.source pair.target h byteNet i s cells 100000 w written
  let ⟨_⟩ ← v.fromSession proof.certificate.session
  let ⟨_⟩ ← proof.replay v stable
  if kind == "external" then
    let ⟨_⟩ ← v.fromChain ctx
    pure ()
  let data ← key (list felt) j "data"
  let ending ← match ← j.getObjValAs? String "ending" with
    | "returned" => pure (Ending.returned data)
    | "panicked" => pure (Ending.panicked data)
    | _ => throw "unrecognized metadata ending"
  need (r.trace == (← key (list call) j "calls")) "metadata calls differ from memory"
  need (r.outcome == ⟨ending, ← key nat j "left"⟩) "metadata result differs from memory"
  return (r.post, r.steps)

private def byteCase (f : Files) (pair : Pair) (h : Whole f.sierra pair.source.code pair.target.code)
    (ctx : ReplyChain.Context f.sierra pair.target.code.md)
    {files : V1.Contract.ByteSource.Files}
    (proof : V1.Contract.ByteSource.Coverage files f.sierra pair.source pair.target byteGas)
    (F : Trust.AirFns) (j : Json) : Except String Json := do
  let address ← key (bounded _) j "address"
  let mut w : World := {}
  for seed in ← key (list (list felt)) j "seed" do
    let [k, v] := seed | throw "invalid metadata prestate"
    w := w.write address k v
  let mut steps := 0
  let frames ← (← j.getObjVal? "frames").getArr?
  need (!frames.isEmpty) "no frames"
  for frame in frames do
    need ((← key (bounded _) frame "address") == address) "different contract address"
    let (post, n) ← byteRun f pair h ctx proof F w frame
    w := post
    steps := steps + n
  let cells ← key (list (list felt)) j "cells"
  for row in cells do
    let [k, v] := row | throw "invalid metadata poststate"
    need (w.read address k == v) "metadata poststate differs"
  need (w.cells.all fun x => x.1.1 == address && cells.any (fun row => row.head? == some x.1.2))
    "an affected cell was not watched"
  let events ← w.notices.mapM fun notice => do
    let (a, .event keys data) := notice | throw "unexpected L1 message"
    need (a == address) "event from another contract"
    return Felt.ofNat' keys.length :: (keys ++ Felt.ofNat' data.length :: data)
  need (events == (← key (list (list felt)) j "events")) "metadata events differ"
  return Json.mkObj [("ok", true), ("frames", frames.size), ("sierra", frames.size), ("steps", steps)]

private def byteSourceControls (files : V1.Contract.ByteSource.Files) (j : Json) : Except String Nat := do
  let controls ← key (list (list Json.getStr?)) j "sourceControls"
  let .ok (project, _) := HairyCairoSpec.Contract.readFiles files | throw "unreadable metadata project"
  for row in controls do
    let [path, text] := row | throw "invalid source control"
    let path := path.splitOn "::"
    need ((files.map Prod.fst).contains path) "unknown source control module"
    let .ok (replacement, _) := HairyCairoSpec.Contract.readFile text.toUTF8
      | throw "source mutation does not parse"
    let changed := project.map fun (m, body) => (m, if m = path then replacement else body)
    need (!HairyCairoSpec.Contract.Metadata.Source.accepts changed) "metadata source mutation accepted"
  return controls.length

/-- Isolate the result decoder from the CPU checks. Every cell of these
small System records is required, including zero-valued data behind pointers.
The third case exercises all five variable spans of execution info. -/
private def byteReaderControls : Except String Nat := do
  let event : Array Felt := #[text "EmitEvent", 90, 8, 9, 9, 10, 80, 0, 0, 0, 0]
  let failure : Array Felt := #[text "StorageRead", 90, 0, 0, 80, 1, 8, 9, 0, 0]
  let info : Array Felt := #[
    text "GetExecutionInfo", 90, 80, 0, 5,
    10, 13, 0, 0, 0,
    0, 0, 0,
    0, 0, 0, 32, 33, 0, 0, 0, 33, 34, 0, 34, 35, 0, 0, 35, 36, 36, 37,
    0, 0, 0, 0, 0, 0]
  let cases : List (Array Felt × List Felt × Ending) :=
    [(event, [70, 8, 0, 10, 11], .returned [0]),
     (failure, [70, 8, 1, 9, 10], .panicked [0]),
     (info, [70, 5, 0, 37, 38], .returned [0])]
  let mut checked := 0
  for (image, result, ending) in cases do
    let shown := readRun (visible image (fun _ => true)) 0 result
    need (shown.1.length == 1 && shown.2 == ⟨ending, 70⟩) "invalid sparse reader control"
    for a in List.range image.size do
      let sparse := visible image (fun k => k != a)
      need ((readRun sparse 0 result).2 == unreadable) s!"sparse reader accepted missing word {a}"
      checked := checked + 1
  return checked

private def byteCases (f : Files) (external constructor handlers : List Point) (j : Json) : Except String Json := do
  for rows in [external, constructor] do
    need (rows.map Prod.fst).Nodup "duplicate metadata selector"
  let ⟨code, h, _⟩ ← certifyCode f.sierra f.casm f.cert f.costs
  let pair : Pair := ⟨⟨f.costs, inSierra external, inSierra constructor⟩, ⟨code, inCasm external, inCasm constructor⟩⟩
  let some (name, files) := f.source | throw "metadata requires the source files"
  need (name == "ERC20Upgradeable") "unknown metadata contract"
  let proof ← V1.Contract.ByteSource.certify files f.sierra f.costs code h byteGas external constructor handlers
  let answers := survey h external constructor
  let complete ← V1.Contract.ByteSource.cover proof answers
  let linked := complete.source.entries.filter fun e => !V1.Contract.ByteSource.names.contains (e.make, e.name)
  match V1.Contract.ByteSource.cover proof { answers with answers := [] } with
  | .error why => need (why.endsWith "class: no answer about this entry point") "unexpected empty survey result"
  | .ok _ => throw "metadata coverage accepted without any ordinary CASM evidence"
  let sourceControls ← byteSourceControls files j
  let readerControls ← byteReaderControls
  let ctx ← ReplyChain.prepare f.sierra code.md (external.filterMap fun x => f.sierra.funcs[x.2.1]?)
  let F ← key hashes j "hashes"
  let cases ← (← j.getObjVal? "cases").getArr?
  need (!cases.isEmpty) "no metadata cases"
  let mut results := #[]
  for c in cases do
    match byteCase f pair h ctx complete F c with
    | .ok result => results := results.push result
    | .error why => throw s!"metadata case {results.size}: {why}"
  let mut rejected := #[]
  for c in ← (← j.getObjVal? "controls").getArr? do
    match byteCase f pair h ctx complete F c with
    | .ok _ => throw s!"metadata control {rejected.size} was accepted"
    | .error why => rejected := rejected.push (Json.str why)
  return Json.mkObj [("ok", true), ("cases", Json.arr results), ("rejected", Json.arr rejected),
    ("entries", external.length + constructor.length), ("gasCeiling", byteGas.val),
    ("sourceControls", sourceControls), ("readerControls", readerControls), ("ordinary", Lean.toJson (linked.map (·.name)))]

private def job (f : Files) (j : Json) : Except String Json := do
  let (external, constructor) := (← key (list point) j "external", ← key (list point) j "constructor")
  if let .ok r := j.getObjVal? "circuitChain" then return ← circuitChain f external constructor r
  if let .ok r := j.getObjVal? "circuit" then return ← circuit f external constructor r
  if let .ok r := j.getObjVal? "metadata" then
    return ← byteCases f external constructor (← key (list point) j "l1_handler") r
  if let .ok r := j.getObjVal? "chain" then return ← chained f external constructor r
  match j.getObjVal? "run" with
  | .ok r => replay f external constructor r
  | .error _ =>
    let ⟨pair, _⟩ ← certify f.sierra f.casm f.cert f.costs external constructor
    return Json.mkObj [("ok", true), ("statements", f.sierra.stmts.size),
      ("entries", pair.target.external.length + pair.target.constructor.length)]

def main (args : List String) : IO Unit := do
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
