import HairyCairoChecker.Sha256
import HairyCairoChecker.Target.ContentsCheck

/-! # The sound half of exact contents on compiled programs

For each program, given as NAME SIERRA CASM CERT COSTS RUN, one JSON line with:

1. `class`: why the artifact is outside the class for accepted runs, or `null`.
2. `rules`: the operations, types or limits without which the entry has no checked
   address-free program. An empty list means that `soundContents` needs only the class.
3. `sound`: whether `soundContents` returned its proof for the entry.
4. `values`: whether the result it computed equals the values that the pinned runner reported.
5. `controls`: changes that `soundContents` must refuse, and did not. It has to be empty.
6. `uses`: the operations of the entry and its callees.

The input is the least value of each parameter type, and the gas counter of the recorded run.

The proof is in the value that `soundContents` returns. This file only prints. The runner's
values test the statement, because a wrong meaning could still have a proof.

  cd checker && lake env lean --run ../tools/check_exact_contents.lean NAME SIERRA CASM CERT COSTS RUN ...
-/

open Lean (Json)
open HairyCairoSpec HairyCairoSpec.Refine.Contents
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.V1.Target

/-- Every start, no premise on memory, and segments of fewer than `2^64` cells. -/
def setting (p : V1.Sierra) : Setting p := ⟨2 ^ 64, by decide, fun _ _ => True, fun _ => true⟩

/-- The function that the runner called, found by its name. -/
def entry (p : V1.Sierra) (sierra run : Json) : Except String SFunc := do
  let name ← run.getObjValAs? String "entry"
  for f in ← sierra.getObjValAs? (List Json) "funcs" do
    let id ← f.getObjVal? "id"
    if (id.getObjValAs? String "debug_name").toOption == some name then
      let n ← id.getObjValAs? Nat "id"
      let some f := p.funcs.find? (·.id == n) | throw "entry"
      return f
  throw "no entry"

mutual
/-- The numbers in a value, in the order of the runner's report. Its selectors are cells. -/
partial def numbers (p : V1.Sierra) (t : Nat) : AVal → Option (List Felt)
  | .num x => some [Felt.ofInt x]
  | .struct xs => match (Declared.decls p).node t with
    | some ⟨_, .struct ts⟩ => fields p ts xs
    | _ => none
  | .variant k x => match (Declared.decls p).node t with
    | some ⟨_, .enum ts _⟩ => do
      let u ← ts[k]?
      let cells ← numbers p u x
      let D := Declared.decls p
      return Felt.ofInt (selector ts.length k) :: List.replicate (D.size t - 1 - D.size u) 0 ++ cells
    | _ => none
  | .arr xs => match (Declared.decls p).node t with
    | some ⟨_, .arr u⟩ => (xs.mapM (numbers p u)).map List.flatten
    | _ => none
  | _ => none

/-- The same for a list of values. -/
partial def fields (p : V1.Sierra) : List Nat → List AVal → Option (List Felt)
  | [], [] => some []
  | t :: ts, x :: xs => return (← numbers p t x) ++ (← fields p ts xs)
  | _, _ => none
end

/-- Does the result agree with the runner? It reports a normal result, or the panic words. -/
def agrees (p : V1.Sierra) (rs : List TVal) (run : Json) : Except String Json := do
  let status ← run.getObjValAs? String "status"
  let values ← (← run.getObjValAs? (List String) "values").mapM fun v =>
    match v.toNat? with
    | some n => pure (Felt.ofNat' n)
    | none => throw s!"value {v}"
  let some (t, x) := rs.getLast? | return .str "nothing returned"
  let some cells := numbers p t x | return .str "not a number"
  let ok := if status == "success" then values.isSuffixOf cells else values == cells || values.isSuffixOf cells
  return .str (if ok then "agree" else s!"differ: {cells.map (·.val)}, runner {status} {values.map (·.val)}")

/-- The generic names used below the entry. -/
def uses (p : V1.Sierra) (md : Meta) (F : SFunc) : List String := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut todo := [F.entry]
  let mut names : List String := []
  while !todo.isEmpty do
    let i := todo.headD 0
    todo := todo.tail
    if seen.contains i then continue
    seen := seen.insert i
    match p.stmts[i]? with
    | some (.invoke _ _ brs) =>
      names := nameAt p i :: names
      match directCallAt p md i with
      | some (f, _, _) => todo := f.entry :: todo
      | none => pure ()
      todo := (branchTargets i brs).map Prod.fst ++ todo
    | _ => pure ()
  return names.eraseDups

/-- What an accepted entry must lose its proof for: a changed code word, a changed price, another
result type, another parameter type, and terms that permit no start. -/
def accepted (p : V1.Sierra) (table : Gas.Costs) (c : V1.Casm) (t : Cert) (F : SFunc) (gas : Int) : List String :=
  let S := setting p
  let try_ := fun (p : V1.Sierra) (table : Gas.Costs) (c : V1.Casm) (S : Setting p) (F : SFunc) =>
    match classify p table c t with
    | .error _ => false
    | .ok A => (soundContents S A F gas).isOk
  let other := fun (t : Nat) => p.types.findSome? fun (u, _) =>
    if (Declared.decls p).node u != (Declared.decls p).node t then some u else none
  let swap := fun (ts : List Nat) => match ts with
    | [] => []
    | t :: ts => (other t).getD t :: ts
  let retyped := { F with rets := swap F.rets }
  let reread := { F with params := (F.params.map Prod.fst).zip (swap (F.params.map Prod.snd)) }
  let priced := (gasOf p table).toOption.any fun md => !md.gas.isEmpty
  let dearer := { table with libfuncs := table.libfuncs.map fun (i, g, cs) => (i, g, cs.map (· + 1)) }
  [("word", try_ p table { c with bytecode := c.bytecode.modify 0 (· + 1) } S F),
   ("price", priced && try_ p dearer c S F),
   ("result type", !F.rets.isEmpty && try_ p table c S retyped),
   ("parameter type", !F.params.isEmpty && try_ p table c S reread),
   ("no start", try_ p table c { S with fits := fun _ => false } F)].filterMap fun x => if x.2 then some x.1 else none

def names (xs : List String) : Json := .arr (xs.map Json.str).toArray

def program (name sierra casm cert costs run : String) : IO Unit := do
  let get := fun {α} (x : Except String α) => IO.ofExcept x
  let text ← IO.FS.readFile sierra
  let js ← get (Json.parse text)
  let load := fun (f : String) => do get (Json.parse (← IO.FS.readFile f))
  let p ← get (V1.Sierra.parse js)
  let runs ← load run
  let F ← get (entry p js runs)
  let S := setting p
  let gas := (((runs.getObjValAs? String "entry_gas").toOption.bind (·.toInt?))).getD (2 ^ 40)
  let c ← get (V1.Casm.parse (← load casm))
  let t ← get (V1.Cert.parse (← load cert))
  let table ← get (Gas.Costs.parse (← load costs) t.upstream)
  unless table.sierraSha256 == Sha256.hexDigest text.toUTF8 do throw (.userError "prices of another program")
  let md ← get (gasOf p table)
  let inClass := classify p table c t
  let rules := match sheet p md S.cap S.small F with
    | .error e => e
    | .ok s => match witness S table F s gas (10 ^ 6) with
      | .error e => e
      | .ok _ => if (Declared.signature p F).isSome then [] else ["signature"]
  let (sound, values) ← match inClass with
    | .error _ => pure (false, Json.null)
    | .ok A => match soundContents S A F gas with
      | .error _ => pure (false, Json.null)
      | .ok a => pure (true, ← get (agrees p a.output runs))
  let reason := match inClass with
    | .ok _ => Json.null
    | .error e => .str e
  IO.println (Json.mkObj [("name", .str name), ("class", reason), ("rules", names rules),
    ("sound", .bool sound), ("values", values),
    ("controls", names (if sound then accepted p table c t F gas else [])), ("uses", names (uses p md F))]).compress

partial def programs : List String → IO Unit
  | name :: sierra :: casm :: cert :: costs :: run :: rest => do
    try program name sierra casm cert costs run
    catch e => IO.println (Json.mkObj [("name", .str name), ("error", .str (toString e))]).compress
    (← IO.getStdout).flush
    programs rest
  | [] => pure ()
  | _ => throw (.userError "usage: NAME SIERRA CASM CERT COSTS RUN ...")

def main : List String → IO Unit := programs
