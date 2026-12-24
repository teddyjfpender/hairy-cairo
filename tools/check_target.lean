import HairyCairoChecker.Target.Metered
import HairyCairoChecker.Target.Pass
import HairyCairoChecker.Target.Realize
import HairyCairoChecker.Target.Replay
import HairyCairoChecker.Target.Words
import HairyCairoChecker.Math.Redeposit
import HairyCairoChecker.Sha256

/-! # The target classes and views on one corpus program

1. Which class proves that every accepted run is sound (`Covered.reflect`, `Metered.reflect`)? The
   answer comes from `enroll` and `enrollMetered`, which return the proof.
2. A change to each part of the class check must be refused.
3. The view gives back the outcome of the entry and reads altered cells as something else. The
   values are compared with the pinned 2.22.0 run.
4. Given memory images, `shown` decides which of them are accepted runs. Each accepted one, also
   after a change to a cell or a hint, must show the outcome that the Sierra evaluator computes.

5. For a covered artifact, does the reference prover complete on every input (`Covered.whole`)? If
   not, the libfuncs without advice are listed. Changes to the plan must be refused.
6. Given calls that the 2.22.0 runner executed, the reference prover itself is run on each. It must
   return the same values or the same panic words, and use as many range checks.
7. A program that can panic is refused if a panic result has another name, identifier, module or
   order of variants, no name, or a second declaration. Another type argument in the name is accepted.
8. Which end-to-end claim holds (`segment`), with the panic words where `voice` proves them, and the bound on the steps that `paces` computes. The
   runs of point 6 must stay below it, and `returned` must read the values that the runner reports.
   With the bound of any one instruction set to zero, `paceOk` must refuse the table. A bound that is
   smaller by one is not tried.
9. An artifact with other gas amounts, changed alike in the code, the certificate and the proposed
   metadata, passes the typing gate but not the class, which computes the amounts.
10. For a program with panic words, CASM with a wrong, missing, additional or exchanged word must be
   refused, and so must an accepted memory in which a word or the end of the list is changed.

  cd checker && lake env lean --run ../tools/check_target.lean SIERRA CASM CERT COSTS RUN [TESTS]

Prints one JSON line. tools/check_target.py makes the tests and runs the corpus. This is a test of
the definitions. The proofs are the theorems named above.
-/

open Lean (Json)
open HairyCairoSpec HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.Charged
open HairyCairoSpec.Math.Charged (Admits)
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.V1.Target

/-- The outcome of a call. -/
def call (p : V1.Sierra) (md : Meta) (mode : Semantic.Mode) (f : SFunc) (args : List Sierra.Value) :
    Except String Outcome :=
  match mode with
  | .deterministic => (Automatic.evaluate p md f args).map .success
  | .family => AutomaticOutcome.evaluate p md f args true

/-- The function that the runner called. Names are used here only, to find its declaration. -/
def entry (p : V1.Sierra) (sierra run : Json) : Except String SFunc := do
  let name ← run.getObjValAs? String "entry"
  for f in ← sierra.getObjValAs? (List Json) "funcs" do
    let id ← f.getObjVal? "id"
    if (id.getObjValAs? String "debug_name").toOption == some name then
      let n ← id.getObjValAs? Nat "id"
      let some f := p.funcs.find? (·.id == n) | throw "entry"
      return f
  throw "no entry"

/-- Cells that must not be read as `o`. -/
def alterations (o : Outcome) (cells : List Felt) : List (List Felt) :=
  let last := cells.length - 1
  let change := fun k => cells.modify k (· + 1)
  let longer := [cells ++ [0], cells.dropLast]
  match o with
  | .success _ => longer ++ (List.range cells.length).map change
  | _ => change last :: change (last - 1) :: longer

/-- Compare one call with the recorded run. -/
def compare (p : V1.Sierra) (md : Meta) (mode : Semantic.Mode) (f : SFunc) (run : Json) :
    Except String String := do
  -- The recorded entry takes at most a range-check pointer.
  unless f.params.all fun x => isRc p x.2 do return "not-compared"
  let o ← call p md mode f (f.params.map fun _ => [Felt.ofNat' 1000])
  for x in [0, 1, 77, Felt.ofInt (-1)] do
    let cells := (o.render x).flatten
    unless decode p mode f (some cells) == .outcome o do throw "outcome not read back"
    unless (alterations o cells).filter (· != cells) |>.all
        (fun c => decode p mode f (some c) != .outcome o) do throw "altered cells read as the outcome"
  unless decode p mode f none == .absent do throw "absent cells were read"
  let status ← run.getObjValAs? String "status"
  let values ← (← run.getObjValAs? (List String) "values").mapM fun v =>
    match v.toNat? with
    | some n => pure (Felt.ofNat' n)
    | none => throw s!"value {v}"
  match o with
  | .success vs =>
    unless status == "success" do throw s!"runner reports {status}"
    unless values.isSuffixOf vs.flatten do throw "the runner returned other values"
    return "agrees"
  | _ =>
    if status == "success" then throw "the runner returned normally"
    return "panics"

/-- Changes to an enrolled artifact, one for each part of the class. All must be refused. -/
def refusals (p : V1.Sierra) (A : Artifact) : List (String × Bool) :=
  let t := tableOf p A
  let ws := A.casm.bytecode.toList
  let size := pcOfCert A.cert p.stmts.size
  -- Words of statements, spread over the code. Constant segments are data.
  let words := ((List.range 13).map fun k => k * (size - 1) / 12).eraseDups
  let top := ((List.range t.size).filterMap fun o => (t.at o).bind fun x => growth x.1).foldl max 0
  let calls := (List.range t.size).any fun o => match t.at o with
    | some (⟨.call _ _, _⟩, _) => true
    | _ => false
  let last := (List.range t.size).foldl (fun a o => if t.start o then o else a) 0
  let changed := fun k => { A.casm with bytecode := A.casm.bytecode.modify k (· + 1) }
  -- A changed call can still enter some instruction. Then the kernel refuses it.
  let escapes := fun k => !contained p { A with casm := changed k }
  [("word", words.any escapes && words.all fun k =>
      escapes k || !(V1.check p (changed k) A.cert A.md).isOk),
   ("entry", !contained p { A with cert := { A.cert with entries := [some ws.length] } }),
   ("growth", top == 0 || (Target.growthOk t top && !Target.growthOk t (top - 1))),
   ("tail", !calls || !noTail [] t),
   ("inside", !insideOk t last),
   ("range", !contained p { A with report := { A.report with rcSegmentCheck := Thunk.pure false } }),
   ("runtime-return", !contained p { A with report := A.report.record 0 .runtime_return })]

/-- The libfuncs at which `siteOk` fails for lack of advice, or `call` where the weights fail. -/
def missing (p : V1.Sierra) (A : Artifact) : List String :=
  let Q := script p A
  ((List.range p.stmts.size).filterMap fun i =>
    if siteOk p A Q i then none else
      match implAt p A i, p.stmts[i]? with
      | some (impl, _, _), some (.invoke lf _ _) =>
        let name := ((p.libfuncs.lookup lf).map (·.generic)).getD "?"
        if silent impl || (duty impl).isSome then some s!"{name} (bookkeeping)" else some name
      | _, _ => some "call").eraseDups

/-- Plans with one part removed. `siteOk` must refuse each at some statement that needs the part. -/
def planRefusals (p : V1.Sierra) (A : Artifact) : List (String × Bool) :=
  let Q := script p A
  let sites := List.range p.stmts.size
  let refused := fun (Q : HairyCairoSpec.Target.Script) => sites.any fun i => !siteOk p A Q i
  let uses := fun (f : Impl → Bool) => sites.any fun i => (implAt p A i).any (f ·.1)
  [("weight", refused { Q with weight := fun _ => 0 }),
   ("token", !uses (fun | .verifyMul => true | _ => false) || refused { Q with claims := fun _ => [] }),
   ("array", !uses (fun | .arrayAppend => true | _ => false) || refused { Q with opens := fun _ => none })]

/-- A call and the memory that some prover supplies. `honest` marks a memory without changes. -/
structure Image where
  index : Nat
  rc : Nat
  honest : Bool
  args : List (List Nat)
  cells : List (Nat × Nat)
  deriving Lean.FromJson

/-- A call as the 2.22.0 runner reports it. The runner strips implicit arguments and results. -/
structure Call where
  index : Nat
  rc : Nat
  args : List (List Nat)
  panics : Bool
  values : List Nat
  checks : Nat
  deriving Lean.FromJson

/-- What check_target.py supplies. -/
structure Tests where
  images : List Image := []
  calls : List Call := []
  deriving Lean.FromJson

/-- `prover` with its tables computed once. -/
example (p : V1.Sierra) (A : Artifact) (base : Nat) :
    prover p A base = HairyCairoSpec.Target.plan (annotA p A) (script p A) base := rfl

/-- The exact claim for a program that can panic. The tool reports it only with this proof. -/
example {p : V1.Sierra} {table : Gas.Costs} {A : Artifact} {mode : Semantic.Mode} {ns : Array Nat}
    (h : Passes p table A mode ns) (v : Voiced p A) (H : HairyCairoSpec.EndToEnd.Interface (Input p) Empty Empty) :
    HairyCairoSpec.EndToEnd.EndToEnd H HairyCairoSpec.Target.atMost HairyCairoSpec.EndToEnd.Outcome.Settled
      (HairyCairoSpec.EndToEnd.tariff
        (HairyCairoSpec.Target.sierraWith (meaning p) (sayings p) (spoken p mode)) fun i _ => price p A ns i)
      (HairyCairoSpec.Target.platformWith (abi p) (spoken p mode) (abi p).honestly) table A := h.exactWords v H

/-- Execute the reference prover on each call and compare it with the runner. For a program with
known panic words the reader of the theorem and the computed word must also give the runner's words.
Returns the number of calls, and of panics to which `Contained.arrayWords` applies. -/
def rehearse (p : V1.Sierra) (mode : Semantic.Mode) (A : Artifact) (calls : List Call) :
    Except String (Nat × Nat) := do
  let ns := paces p A
  let ann := annotA p A
  let Q := script p A
  let voiced := (voice p A).isOk
  let lists := ArrayContents.verify p A.casm A.cert A.md A.report.envs
  let F := ArrayContents.propose p A.casm A.cert A.md A.report.envs
  let mut arrays := 0
  for x in calls do
    let fail := fun {α : Type} (why : String) =>
      (throw s!"function {x.index} at {x.args}: {why}" : Except String α)
    let some f := p.funcs[x.index]? | fail "unknown"
    let some i := Input.make p f (x.args.map (·.map Felt.ofNat')) x.rc | fail "not an input"
    let some ⟨e, _⟩ := Automatic.entryOf p A.cert f | fail "no entry"
    -- An honest placement: code, stack and range checks in this order, far apart.
    let l : HairyCairoSpec.Target.Layout := ⟨1, 2 ^ 61, 2 ^ 63, 2 ^ 63 + 1⟩
    unless x.rc == 2 ^ 62 do fail "range-check base"
    let some ⟨(n, τ), _⟩ := follow (HairyCairoSpec.Target.plan ann Q l.base) l.fin 20000 ((abi p).begin A i l e)
      | fail "the reference prover does not complete"
    unless !paced p A ns || n ≤ stepBound p A ns f do fail s!"{n} steps"
    let some cells := HairyCairoSpec.Target.result (abi p) i τ.mem τ.reg | fail "no result"
    let values ← match decode p mode f (some cells) with
      | .outcome (.success vs) =>
        if x.panics then fail "only the runner panics" else pure ((returned p mode f vs).map (·.val))
      | .outcome _ => do
        unless x.panics do fail "only the reference prover panics"
        let [lo, hi] := cells.drop (cells.length - 2) | fail "no payload"
        let some words := (List.range (hi.val - lo.val)).mapM fun k => τ.mem (lo.val + k)
          | fail "unset payload"
        if voiced then
          unless spoken p mode i τ.mem (some cells) == ⟨.panicked words, 0⟩ do fail "spoken differs"
          unless words == [wordOf p A.md i] do fail "another word was computed"
        if let .ok o := call p A.md mode f i.args then
          if lists && returnsArray (F.ret f.entry) (o.render (address cells)) then arrays := arrays + 1
        pure (words.map (·.val))
      | _ => fail "unreadable result"
    unless values == x.values do fail s!"values {values}, runner {x.values}"
    let used := ((abi p).slot i).bind fun q => (cells[cells.length - q]?).map (·.val - x.rc)
    unless used.getD 0 == x.checks do fail s!"range checks {used}, runner {x.checks}"
  return (calls.length, arrays)

/-- The soundness claim that `segment` names for a program without advice for the prover. -/
example {p : V1.Sierra} {table : Gas.Costs} {A : Artifact} {mode : Semantic.Mode} {ns : Array Nat}
    (h : Covered p table A mode) (v : Voiced p A) (pace : paced p A ns = true)
    (H : HairyCairoSpec.EndToEnd.Interface (Input p) Empty Empty) :
    HairyCairoSpec.Target.SoundOnly H HairyCairoSpec.Target.atMost HairyCairoSpec.EndToEnd.Outcome.Settled
      (HairyCairoSpec.EndToEnd.tariff
        (HairyCairoSpec.Target.sierra (meaning p) (toldView p A.md mode)) fun i _ => price p A ns i)
      (HairyCairoSpec.Target.platformWith (abi p) (spoken p mode) HairyCairoSpec.Target.anywhere)
      (fun _ => True) table A := h.wordsSoundOnly v (h.contained.bounded pace) H

/-- **CASM with other panic words.** Sierra and certificate stay. Each change must be refused.

1. Every message constant (a code word above the instruction range), changed by one.
2. Every two different ones, exchanged.
3. Every code word of the helpers that build the payload, changed by one up and down. These include
   the distance between the two returned pointers, so a missing and an additional word.

Returns the number of changes of each kind. -/
def misspoken (p : V1.Sierra) (table : Gas.Costs) (c : V1.Casm) (t : Cert) : Except String (List Nat) := do
  let accepted := fun (ws : Array Int) => (enroll p { c with bytecode := ws } t table).isOk
  let ws := c.bytecode
  let size := min ws.size (pcOfCert t p.stmts.size)
  let constants := (List.range size).filter fun k => (ws[k]?.getD 0).natAbs > 2 ^ 64
  for k in constants do
    if accepted (ws.modify k (· + 1)) then throw s!"another word accepted at {k}"
  let mut swaps := 0
  for k in constants do
    for j in constants do
      if k < j && ws[k]? != ws[j]? then
        swaps := swaps + 1
        if accepted ((ws.setIfInBounds k (ws[j]?.getD 0)).setIfInBounds j (ws[k]?.getD 0)) then
          throw s!"exchanged words accepted at {k} and {j}"
  let mut helpers := 0
  for f in p.funcs do
    unless (Typing.declaredPost p f matches some .payload | some (.panicking _ none)) do continue
    let some last := (List.range p.stmts.size).find? fun k => k ≥ f.entry && (p.stmts[k]? matches some (.ret _))
      | throw "a helper does not return"
    for k in (List.range (pcOfCert t (last + 1))).drop (pcOfCert t f.entry) do
      for d in [1, -1] do
        helpers := helpers + 1
        if accepted (ws.modify k (· + d)) then throw s!"changed helper accepted at {k}"
  if helpers == 0 then throw "no helper builds a panic payload"
  return [constants.length, swaps, helpers]

/-- The same environment with an offset in every array and buffer pointer. -/
def shifted (E : Env) : Env := E.map fun (x, es) => (x, es.map fun
  | .deref c => .binOp .add c (.imm 1)
  | e => e)

/-- The strongest end-to-end claim for a covered artifact, and the bounds for its functions. -/
def segment (p : V1.Sierra) (A : Artifact) (mode : Semantic.Mode) (table : Gas.Costs)
    (h : Covered p table A mode) : Except String (List (String × Json)) := do
  let ns := paces p A
  let bounded := paced p A ns
  -- Set the bound of one instruction at a time to zero.
  let starts := (List.range ns.size).filter (tableOf p A).start
  if bounded then
    for o in starts do
      if paceOk (tableOf p A) (fun x => if x == o then 0 else ns[x]?.getD 0) then
        throw s!"no steps needed at {o}"
  let voiced := (voice p A).isOk
  if voiced && mode = .family then
    -- With an offset in any end pointer the check must fail.
    for k in (List.range p.stmts.size).filter fun k => appendsAt p k && (envAt A.report.envs k).isSome do
      if fixedAppends p (A.report.envs.modify k (·.map shifted)) then throw s!"offset accepted at {k}"
  let name ← match h.passes, mode with
    | .ok _, .deterministic => pure "exact"
    | .ok _, .family => match voice p A with
      | .ok _ => pure "exact with panic words"
      | .error e => pure s!"up to panic data: {e}"
    | .error e, .deterministic => pure s!"sound only: {e}"
    | .error e, .family =>
      pure s!"sound only {if voiced && bounded then "with panic words" else "up to panic data"}: {e}"
  return [("segment", .str name), ("bounded", .bool bounded),
    ("bounds", Lean.toJson (if bounded then p.funcs.map (stepBound p A ns) else []))]

/-- Replace a decimal string everywhere. -/
partial def rewrite (old new : String) : Json → Json
  | .str s => .str (if s == old then new else s)
  | .arr xs => .arr (xs.map (rewrite old new))
  | .obj fields => .mkObj (fields.toList.map fun (k, v) => (k, rewrite old new v))
  | x => x

/-- **An artifact that proposes its own gas amounts.** Code, certificate and metadata agree on the
wrong constants. The typing gate alone accepts this, so the class must not take the amounts from
the artifact. Returns whether the gate did accept. -/
def repriced (p : V1.Sierra) (c t : Json) (table : Gas.Costs) (md : Meta) : Except String Bool := do
  let mut fooled := false
  for (at_, k) in md.gas do
    let forged := rewrite (toString k) (toString (k + 7))
    let c ← V1.Casm.parse (forged c)
    let t ← V1.Cert.parse (forged t)
    let md' : Meta := { md with gas := md.gas.map fun x => if x.1 == at_ then (at_, k + 7) else x }
    if (enroll p c t table).isOk then throw "an artifact chose its gas amounts"
    if (Typing.check p c t md').isOk then fooled := true
  return fooled

/-- **Panic results with another declaration.** The typing gate reads the result types from the
declarations, so each of these must be refused, for every panic result of the program. The refusal must
come from the declarations: `declaredPost` reads no code and gives nothing for a function that returns
the changed type. In the first two the kernel still accepts the program.

1. The result type of another module, with the identifier that belongs to that name.
2. A second declaration of the same type.
3. Another module under the old identifier, another identifier, and a type without its name.
4. The variants in the other order.

The last change must be accepted: the type argument inside the name is not compared with the declared
type. The meaning of a result comes from the declared type alone. Returns the number of refusals. -/
def redeclared (p : V1.Sierra) (c : V1.Casm) (t : Cert) (md : Meta) : Except String Nat := do
  let family := "core::panics::PanicResult::<"
  let mut count := 0
  for (id, d) in p.types do
    let some name := (do
      let u ← ((← d.args.head?).getObjVal? "UserType").toOption
      (u.getObjValAs? String "debug_name").toOption) | continue
    unless name.startsWith family do continue
    let put := fun (e : Decl) => { p with types := p.types.map fun x => if x.1 == id then (id, e) else x }
    let tagged := fun (name : Option String) (key : List Nat) =>
      let label := (name.map fun n => ("debug_name", Json.str n)).toList
      let tag := Json.mkObj [("UserType", Json.mkObj (("id", Lean.toJson key) :: label))]
      put { d with args := tag :: d.args.drop 1 }
    unless p.funcs.any (·.rets.contains id) do throw s!"{name}: no function returns it"
    let own := Keccak.userId name
    unless Automatic.userId d == some own do throw s!"{name}: unexpected identifier"
    let away := name.replace "core::panics::" "other::panics::"
    let fresh := (p.types.map (·.1)).foldl max 0 + 1
    let twin := { p with
      types := p.types ++ [(fresh, d)]
      sizes := p.sizes ++ ((p.sizes.lookup id).map (fresh, ·)).toList
      declared := p.declared ++ ((p.declared.lookup id).map (fresh, ·)).toList }
    for (what, q) in [("other module", tagged (some away) (Keccak.userId away)), ("duplicate alias", twin)] do
      unless (V1.check q c t md).isOk do throw s!"{name}: {what}: refused by the kernel"
    let changes := [("other module", tagged (some away) (Keccak.userId away)), ("duplicate alias", twin),
      ("false name", tagged (some away) own), ("false identifier", tagged (some name) (Keccak.userId away)),
      ("no name", tagged none own),
      ("swapped variants", put { d with args := d.args.take 1 ++ (d.args.drop 1).reverse })]
    for (what, q) in changes do
      if (Typing.check q c t md).isOk then throw s!"{name}: {what} was accepted"
      if q.funcs.any fun f => f.rets.contains id && (Typing.declaredPost q f).isSome then
        throw s!"{name}: {what}: the declarations still give a result type"
      count := count + 1
    let label := family ++ "(another::Type,)>"
    unless (Typing.check (tagged (some label) (Keccak.userId label)) c t md).isOk do
      throw s!"{name}: the type argument of the name was compared"
  if count == 0 then throw "a program that can panic has no panic result"
  return count

/-- Counts of memories: honest, with one wrong hint, with one changed cell, and at inputs outside the
domain of the class. -/
structure Tally where
  honest : Nat := 0
  liesAccepted : Nat := 0
  liesRefused : Nat := 0
  changesAccepted : Nat := 0
  changesRefused : Nat := 0
  /-- Changes to the words of an accepted panic, and to the end of their list. -/
  wordsRefused : Nat := 0
  outside : Nat := 0
  deriving Lean.ToJson

/-- In an accepted memory of a panic, `spoken` must read the computed word. Another word in its cell must
be refused. Every cell that holds the end pointer is changed too: the memory is refused or shows the
same words, never fewer or more. Returns the number of refused changes. -/
def reworded (p : V1.Sierra) (A : Artifact) (mode : Semantic.Mode) (i : Input p) (image : Array Felt)
    (cells : List Felt) : Except String Nat := do
  let read := fun (m : Array Felt) cells => spoken p mode i (Automatic.memoryAt m) (some cells)
  let out := read image cells
  let .panicked words := out.ending | return 0
  unless words == [wordOf p A.md i] do throw "an accepted memory shows another word"
  let start := (address cells).val
  let mut count := 0
  for d in [1, Felt.ofInt (-1)] do
    if (shown p A i (image.modify start (· + d)) 6000).isSome then throw "another word in memory is accepted"
    count := count + 1
    let last := cells.getLast?.getD 0
    if read image (cells.dropLast ++ [last + d]) == out then throw "the reader ignores the length"
    for k in (List.range image.size).drop A.casm.bytecode.size do
      if image[k]? == some last then
        let other := image.modify k (· + d)
        match shown p A i other 6000 with
        | none => count := count + 1
        | some cells => unless read other cells == out do throw s!"cell {k} changes the words"
  return count

/-- Replay the images and changes to single cells. -/
def replay (p : V1.Sierra) (A : Artifact) (voiced : Option Semantic.Mode) (images : List Image)
    (answer : SFunc → List Sierra.Value → Option (Felt → List Sierra.Value)) :
    Except String Tally := do
  let mut tally : Tally := {}
  for x in images do
    let some f := p.funcs[x.index]? | throw "image of an unknown function"
    let args := x.args.map (·.map Felt.ofNat')
    let some i := Input.make p f args x.rc | throw s!"function {x.index}: not an input"
    let some render := answer f args | tally := { tally with outside := tally.outside + 1 }; continue
    let size := (x.cells.map (·.1 + 1)).foldl max 0
    let image := x.cells.foldl (fun m c => m.setIfInBounds c.1 (Felt.ofNat' c.2))
      (Array.replicate size (0 : Felt))
    let good := fun (cells : List Felt) => (render (address cells)).flatten == cells
    match shown p A i image 6000 with
    | none =>
      if x.honest then throw s!"function {x.index}: honest image refused"
      tally := { tally with liesRefused := tally.liesRefused + 1 }
      continue
    | some cells =>
      unless good cells do throw s!"function {x.index}: accepted image shows {cells.map (·.val)}"
      if x.honest then tally := { tally with honest := tally.honest + 1 }
      else tally := { tally with liesAccepted := tally.liesAccepted + 1 }
    unless x.honest do continue
    if let some mode := voiced then
      let some cells := shown p A i image 6000 | continue
      tally := { tally with wordsRefused := tally.wordsRefused + (← reworded p A mode i image cells) }
    -- Cells that the run set, spread over the arguments, the stack and the range checks.
    let data := ((x.cells.map (·.1)).filter (A.casm.bytecode.size < ·)).toArray
    for k in ((List.range 24).filterMap fun k => data[k * (data.size - 1) / 23]?).eraseDups do
      for d in [1, Felt.ofNat' (2 ^ 128)] do
        match shown p A i (image.modify k (· + d)) 6000 with
        | none => tally := { tally with changesRefused := tally.changesRefused + 1 }
        | some cells =>
          unless good cells do throw s!"function {x.index}: cell {k} changes the result"
          tally := { tally with changesAccepted := tally.changesAccepted + 1 }
  return tally

/-- All checks for one program on one route. -/
def one (s c t k r : String) (tests : Option String) : Except String Json := do
  let (casm, cert) := (← Json.parse c, ← Json.parse t)
  let p ← V1.Sierra.parse (← Json.parse s)
  let c ← V1.Casm.parse casm
  let t ← V1.Cert.parse cert
  let table ← Gas.Costs.parse (← Json.parse k) t.upstream
  let ⟨md, paid⟩ ← Math.Redeposit.price p table (Sha256.hexDigest s.toUTF8)
  let tests ← match tests with
    | none => pure {}
    | some x => Lean.fromJson? (α := Tests) (← Json.parse x)
  let row := fun (kind : String) (fields : List (String × Json)) =>
    Json.mkObj (("class", .str kind) :: fields)
  let finish := fun (kind : String) (A : Artifact) (view : String) (voiced : Option Semantic.Mode) answer => do
    if let some bad := (refusals p A).find? (!·.2) then throw s!"change accepted: {bad.1}"
    let whole := Target.planned p A
    if whole then
      if let some bad := (planRefusals p A).find? (!·.2) then throw s!"plan accepted: {bad.1}"
    let plan := if kind.startsWith "metered" then [] else
      [("planned", Json.bool whole), ("missing", Lean.toJson (if whole then [] else missing p A))]
    return row kind <| plan ++ [("view", .str view), ("images", Lean.toJson (← replay p A voiced tests.images answer))]
  let plain := Typing.check p c t md
  -- The view is defined for every program of the typing gate.
  let view ← match plain with
    | .error _ => pure "none"
    | .ok ⟨(mode, _), _⟩ =>
      unless signaturesOk p mode do throw "signatures"
      let run ← Json.parse r
      compare p md mode (← entry p (← Json.parse s) run) run
  -- The gates with a premise on the counter. They also run on programs of the stronger classes.
  let metered : Except String (Except String Json) := do
    let rates ← Funded.fixed paid
    let ⟨(k, r), _⟩ ← enrollMetered p c t md rates
    let A : Artifact := ⟨c, t, md, r⟩
    let name := match k with | .netRefund => "metered-loop" | .entryReserve => "metered-network"
    return (·.setObjVal! "segment" (.str "sound only, with headroom")) <$> finish name A view none fun f args =>
      if Admits (headroom (A := A) rates k f) (counter args) then
        match k with
        | .netRefund => (Charged.evaluate rates f args).toOption.map (·.render)
        | .entryReserve => (Charged.Network.evaluate rates f args).toOption.map (·.render)
      else none
  match enroll p c t table with
  | .ok ⟨(mode, A), _, covered⟩ =>
    let claim ← segment p A mode table covered
    let forged ← if mode = Semantic.Mode.family then redeclared p c t md else pure 0
    let voiced := if mode = Semantic.Mode.family && (voice p A).isOk then some mode else none
    let misspoken ← if voiced.isSome then misspoken p table c t else pure []
    let row ← finish (if mode = Semantic.Mode.deterministic then "deterministic" else "family") A view voiced
      fun f args => (call p md mode f args).toOption.map fun o x => o.render x
    let row := claim.foldl (fun r x => r.setObjVal! x.1 x.2) row
    let row ← match metered with
      | .ok result => pure <| row.setObjVal! "metered" (← (← result).getObjVal? "class")
      | .error _ => pure row
    let (calls, arrays) ← rehearse p mode A tests.calls
    let row := row.setObjVal! "misspoken" (Lean.toJson misspoken)
    return (((row.setObjVal! "calls" (.num calls)).setObjVal! "arrays" (.num arrays)).setObjVal!
      "repriced" (.bool (← repriced p casm cert table md))).setObjVal! "redeclared" (.num forged)
  | .error typing =>
    match metered with
    | .ok result => result
    | .error _ =>
      let r ← V1.check p c t md
      let inside := if t.complete then (outside p ⟨c, t, md, r⟩).getD "contained" else "incomplete"
      return row "refused" [("view", .str view), ("typing", .str (typing.take 300).toString),
        ("control", .str inside)]

/-- Print one line. -/
def main (args : List String) : IO Unit := do
  let (files, tests) ← match args with
    | [s, c, t, k, r] => pure ([s, c, t, k, r], none)
    | [s, c, t, k, r, x] => pure ([s, c, t, k, r], some (← IO.FS.readFile x))
    | _ => throw (IO.userError "expected SIERRA CASM CERT COSTS RUN [TESTS]")
  let [s, c, t, k, r] ← files.mapM fun (f : String) => IO.FS.readFile f | return
  match one s c t k r tests with
  | .ok line => IO.println line.compress
  | .error e => throw (IO.userError s!"FAILED {e.take 300}")
