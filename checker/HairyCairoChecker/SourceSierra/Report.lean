import HairyCairoChecker.SourceSierra.Check
import HairyCairoChecker.Target.Artifact

/-!
# The report of `hc-check source-sierra`

Finds the Sierra function of each source function by its debug name, runs `check`, and describes the
result. The names only suggest a table. `Validated` holds for the printed table, so a reader
compares the names there. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec
open Lean (Json)

/-- The debug names of the declared functions, in the order of `Sierra.funcs`. -/
def debugNames (j : Json) : Except String (List String) := do
  let fs ← j.getObjVal? "funcs"
  let fs ← fs.getArr?
  fs.toList.mapM fun f => do
    return ((← f.getObjVal? "id").getObjVal? "debug_name" >>= (·.getStr?)).toOption.getD ""

/-- The last part of a path, for a function outside the corelib. -/
def shortName (path : String) : Option String :=
  match path.splitOn "::" with
  | "core" :: _ => none
  | parts => parts.getLast?

/-- The Sierra function of each source function: the only one with its name. -/
def tableOf (names debug : List String) : List (Nat × Nat) :=
  names.zipIdx.filterMap fun (x, e) =>
    match debug.zipIdx.filter fun d => shortName d.1 == some x with
    | [(_, k)] => some (e, k)
    | _ => none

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

/-- The table and the roles that the names suggest. -/
def suggested (src : ByteArray) (sierra : Json) :
    Except String (List (Nat × Nat) × List (Nat × Role)) := do
  let (names, _) ← match Cairo.readFile src with
    | .ok r => .ok r
    | .error e => .error s!"the source reader refuses the file: {repr e}"
  let debug ← debugNames sierra
  return (tableOf names debug, rolesOf names debug)

/-- Checks a file against an unmetered Sierra program. The exact policy is tried first. A program
that can panic needs the one for panic results. -/
def accept (src : ByteArray) (sierra : Json) : Except String (Accepted src) := do
  let p ← V1.Sierra.parse sierra
  let md : Meta := { gas := ← Gas.amountRows p (fun _ => pure 0) }
  let (table, roles) ← suggested src sierra
  let run := fun mode => (check p md mode src table roles).map fun ⟨v⟩ =>
    (⟨p, md, mode, table, v⟩ : Accepted src)
  match run .deterministic with
  | .ok a => .ok a
  | .error exact => match run .family with
    | .ok a => .ok a
    | .error e =>
      -- The exact policy has no panics, so its own reason would mislead for an unknown panic result.
      let unread := (e.splitOn unreadable).length > 1
      .error (if unread then s!"{exact} (other policy: {e})" else s!"{e} (other policy: {exact})")

/-- Checks a file against a Sierra program with a gas counter and the costs of that program. The
digest is the one of the Sierra file. -/
def acceptMetered (src : ByteArray) (sierra : Json) (costs : Gas.Costs) (digest : String) :
    Except String Json := do
  let p ← V1.Sierra.parse sierra
  unless costs.sierraSha256 == digest do throw "the costs belong to another Sierra file"
  let md ← (Target.gasOf p costs).mapError fun e => s!"{e}"
  let (table, roles) ← suggested src sierra
  let ⟨_⟩ ← checkMetered p md src table roles
  return Json.mkObj [("result", .str "accepted"),
    ("claim", .str "HairyCairoChecker.V1.SourceSierra.ValidatedMetered"),
    ("policy", .str "sound-only"), ("runs", coverage src),
    ("table", .arr (table.map fun (e, k) => Json.arr #[.num e, .num k]).toArray)]

/-- The report. -/
def Accepted.json {src : ByteArray} (a : Accepted src) : Json :=
  Json.mkObj [("result", .str "accepted"),
    ("claim", .str "HairyCairoChecker.V1.SourceSierra.Validated"),
    ("policy", .str (match a.mode with | .deterministic => "exact" | .family => "panic-results")),
    ("runs", coverage src),
    ("table", .arr (a.table.map fun (e, k) => Json.arr #[.num e, .num k]).toArray)]

end HairyCairoChecker.V1.SourceSierra
