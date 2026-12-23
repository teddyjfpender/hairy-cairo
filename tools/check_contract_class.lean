import HairyCairoChecker.Starknet.Witness
import HairyCairoChecker.Gas.Solve
import Lean.Data.Json

/-! Run `HairyCairoChecker.V1.Starknet.certify` and `answered` on the jobs of
`tools/check_contract_class.py`. One JSON line is printed for each job.

A job names the files of a class. With `each` every entry point is checked alone, and then all that
were accepted are checked together. With `run` a job also has a finished run of one entry point. Then
`answered` must accept the memory and show the recorded calls and result. After that cells are changed
in turn. A run with another system call record must be refused or show other calls. A run with another
builtin record or price must be refused. -/

open HairyCairoSpec HairyCairoSpec.EndToEnd HairyCairoSpec.Starknet
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.V1.Starknet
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

private def load (j : Json) : IO Files := do
  let read := fun k => do
    IO.ofExcept (Json.parse (← IO.FS.readFile (← IO.ofExcept (j.getObjValAs? String k))))
  let cert ← IO.ofExcept (Cert.parse (← read "cert"))
  return ⟨← IO.ofExcept (V1.Sierra.parse (← read "sierra")), ← IO.ofExcept (Casm.parse (← read "casm")), cert,
    ← IO.ofExcept (Gas.Costs.parse (← read "costs") cert.upstream)⟩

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
  return Json.mkObj [("ok", true), ("calls", shown.1.length), ("refused", refused), ("other", other),
    ("poisoned", poisoned), ("prices", priced.length), ("lies", lied), ("pedersen", count .pedersen),
    ("poseidon", count .poseidon), ("bitwise", count .bitwise)]

/-- Premises that every entry point has. -/
private def always : List String :=
  ["field addresses", "starknet_os.program_tail", "a trace below 2^64", "replies keep the host contract"]

/-- The premises that depend on the entry point. The price table is that of the class, and exact: this is
more than the named contract `runtime.builtin_costs`. -/
private def premises (p : V1.Sierra) (md : Meta) (kinds : List Trust.Kind) (k : Nat) : List String :=
  match p.funcs[k]? with
  | none => []
  | some f =>
    (if (rcAbi p f).isSome then ["air.range_check"] else []) ++
    (kinds.filter fun K => (slot p K (f.params.map Prod.snd)).isSome).map (s!"air.{air ·}") ++
    (if charged p md then ["the exact builtin prices of the 2.22.0 runner"] else [])
where
  air : Trust.Kind → String
    | .pedersen => "pedersen" | .poseidon => "poseidon" | .bitwise => "bitwise" | .ecOp => "ec_op"
    | .rc96 => "range_check96" | .addMod => "add_mod" | .mulMod => "mul_mod"

/-- Check every entry point alone, and all accepted ones together. -/
private def survey (f : Files) (external constructor : List Point) : Except String Json := do
  let ⟨A, whole, _⟩ ← certifyCode f.sierra f.casm f.cert f.costs
  let kinds := used f.sierra A.md
  let one := fun (make : Bool) (x : Point) =>
    match certifyEntries whole (if make then [] else [x]) (if make then [x] else []) kinds with
    | .ok _ => (x, "")
    | .error why => (x, why)
  let calls := external.map (one false)
  let make := constructor.map (one true)
  let good := fun (xs : List (Point × String)) => (xs.filter (·.2 == "")).map (·.1)
  let together := match certifyEntries whole (good calls) (good make) kinds with
    | .ok _ => ""
    | .error why => why
  let row := fun (kind : String) (x : Point × String) =>
    Json.mkObj [("selector", toString x.1.1.val), ("kind", kind), ("reason", x.2),
      ("premises", Lean.toJson (premises f.sierra A.md kinds.val x.1.2.1))]
  return Json.mkObj [("ok", true), ("statements", f.sierra.stmts.size), ("together", together),
    ("charged", charged f.sierra A.md), ("always", Lean.toJson always),
    ("segments", Lean.toJson (kinds.val.map (·.typeName))),
    ("entries", Json.arr ((calls.map (row "external") ++ make.map (row "constructor")).toArray))]

private def job (f : Files) (j : Json) : Except String Json := do
  let (external, constructor) := (← key (list point) j "external", ← key (list point) j "constructor")
  match j.getObjVal? "run" with
  | .ok r => replay f external constructor r
  | .error _ =>
    if (j.getObjVal? "each").isOk then return ← survey f external constructor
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
