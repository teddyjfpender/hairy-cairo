import HairyCairoChecker.Source.Pairing
import HairyCairoChecker.SourceSierra.Check
import HairyCairoChecker.Target.Artifact

/-!
# The report of `hc-check source-sierra`

Pairs each source function with the Sierra function of its full name (`Source.Pairing`), runs `check`, and
describes the result. `Validated` holds for the printed table. That the table fits the names is a check of its
own, and the theorem does not contain it. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec
open Lean (Json)

/-- The last part of a path, for a function outside the corelib. -/
def shortName (path : String) : Option String :=
  match path.splitOn "::" with
  | "core" :: _ => none
  | parts => parts.getLast?

/-- What the debug name of a Sierra function says. The compiler names a loop `f::{loop#0}`, and a
copy with some arguments built in `f{15, }`. -/
def roleOf (names : List String) (debug : String) : Option Role :=
  match debug.splitOn "{" with
  | [] => none
  | path :: parts => if path.startsWith "core::" then none else
    let special := parts.dropWhile (·.startsWith "loop#")
    if special.length < parts.length then some .loop
    else match shortName path with
      | none => none
      | some x => match names.zipIdx.filter (·.1 == x) with
        | [(_, e)] => some (.fn e !special.isEmpty)
        | _ => none

/-- The roles of all Sierra functions. -/
def rolesOf (names debug : List String) : List (Nat × Role) :=
  debug.zipIdx.filterMap fun (d, k) => (roleOf names d).map (k, ·)

/-- An accepted program with everything that its claim names. -/
structure Accepted (src : ByteArray) where
  /-- The Sierra program. -/
  p : V1.Sierra
  /-- Gas amounts. They are zero without a gas counter. -/
  md : Meta
  /-- How results are read. -/
  mode : Semantic.Mode
  /-- Source and Sierra positions of the functions. -/
  table : List (Nat × Nat)
  /-- The claim. -/
  valid : Validated p md mode src table

/-- Which runs the claim covers. Without loops and recursion in the source it says that every Sierra
run stops (`Stops`). Otherwise it speaks only about those that end. -/
def coverage (src : ByteArray) : Json :=
  .str (if (Cairo.read src).toOption.any (·.halts .unmetered) then "every run stops"
    else "only runs that end")

/-- The table of the paired functions, and the roles that the names suggest. -/
def suggested (src : ByteArray) (sierra : Json) :
    Except String (List (Nat × Nat) × List (Nat × Role)) := do
  let (names, _) ← match Cairo.readFile src with
    | .ok r => .ok r
    | .error e => .error s!"the source reader refuses the file: {repr e}"
  let t ← (Source.Pairing.pair src sierra).mapError (Source.Pairing.refusal ++ ·)
  unless names == t.declared.functions do
    throw s!"{Source.Pairing.refusal}two readers of the source found other functions"
  return (t.positions.zipIdx.map fun (k, e) => (e, k), rolesOf names t.debug)

/-- The program has a gas counter. A program that is compiled with gas has none if nothing in it can withdraw
gas. Then its functions take and return no counter, and no run can stop with `Out of gas`. -/
def counted (p : V1.Sierra) : Bool := p.types.any (·.2.generic == "GasBuiltin")

/-- Checks a file against a Sierra program without a gas counter, at given amounts. The exact policy is the
stronger one and has no panics. If a function returns a panic result, the other policy comes first: a program
that can panic then needs no second search. -/
def acceptAt (src : ByteArray) (sierra : Json) (p : V1.Sierra) (md : Meta) : Except String (Accepted src) := do
  let (table, roles) ← suggested src sierra
  let run := fun mode => (check p md mode src table roles).map fun ⟨b, v⟩ =>
    ((⟨p, md, mode, table, v⟩ : Accepted src), b)
  let first := if p.funcs.any fun f => f.rets.any (panics p) then some (run .family) else none
  if let some (.ok (a, true)) := first then return a
  match run .deterministic with
  | .ok a => .ok a.1
  | .error exact => match (match first with | some r => r | none => run .family) with
    | .ok a => .ok a.1
    | .error e =>
      -- The exact policy has no panics, so its own reason would mislead for an unknown panic result.
      let unread := (e.splitOn unreadable).length > 1
      .error (if unread then s!"{exact} (other policy: {e})" else s!"{e} (other policy: {exact})")

/-- Checks a file against a Sierra program that is compiled without gas. -/
def accept (src : ByteArray) (sierra : Json) : Except String (Accepted src) := do
  let p ← V1.Sierra.parse sierra
  acceptAt src sierra p { gas := ← Gas.amountRows p (fun _ => pure 0) }

/-- The report. -/
def Accepted.json {src : ByteArray} (a : Accepted src) : Json :=
  Json.mkObj [("result", .str "accepted"),
    ("claim", .str "HairyCairoChecker.V1.SourceSierra.Validated"),
    ("policy", .str (match a.mode with | .deterministic => "exact" | .family => "panic-results")),
    ("runs", coverage src),
    ("table", .arr (a.table.map fun (e, k) => Json.arr #[.num e, .num k]).toArray)]

/-- Checks a file against a Sierra program that is compiled with gas, and the costs of that program. The
digest is the one of the Sierra file. Without a gas counter the claim is the one for a program without gas,
which has no case for a run out of gas. -/
def acceptMetered (src : ByteArray) (sierra : Json) (costs : Gas.Costs) (digest : String) :
    Except String Json := do
  let p ← V1.Sierra.parse sierra
  unless costs.sierraSha256 == digest do throw "the costs belong to another Sierra file"
  let md ← (Target.gasOf p costs).mapError fun e => s!"{e}"
  unless counted p do return (← acceptAt src sierra p md).json
  let (table, roles) ← suggested src sierra
  let ⟨_⟩ ← checkMetered p md src table roles
  return Json.mkObj [("result", .str "accepted"),
    ("claim", .str "HairyCairoChecker.V1.SourceSierra.ValidatedMetered"),
    ("policy", .str "sound-only"), ("gas_per_site", .num (priceOf p md)), ("runs", coverage src),
    ("table", .arr (table.map fun (e, k) => Json.arr #[.num e, .num k]).toArray)]

end HairyCairoChecker.V1.SourceSierra
