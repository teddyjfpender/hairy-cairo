import HairyCairoChecker.Improve.JoinTyped

/-! # The CASM of an optimized program against the original Sierra

`accept` runs every check that `joined_typed` asks for on one pair of programs, and `accept_sound` says what an
accepted pair means. `hc-check optimized-casm` prints the result as a receipt.

Three of the checks are about the inputs, and `Optimized.Valid` states two of them. The rows that were compared are
those of the original program. Entry point `j` of both sides is the function with the same id. And the two cost
tables give every libfunc of the original program the same cost, so a table that makes only one side
dearer is refused. No theorem uses the last one.
-/

namespace HairyCairoChecker.Improve

open Lean (Json)
open HairyCairoChecker.V1 (Sierra Casm Cert)
open HairyCairoSpec.Improve (Ty)

/-! ## What is left to premises -/

/-- A result that `Join.Supplied.results` is about. `banked` is `J.banked`. -/
def Join.unsettled (J : Join) (D : Std.HashMap Nat Ty) (banked : Bool) (lib site b k : Nat) : Bool :=
  !J.settled D lib site b k && !(banked && J.counted D lib b k)

/-- The statements for which `Join.Supplied.results` or `Join.Supplied.operands` says something, in order, and what
it is about: the types of the results that no rule covers, and `operands` if the types do not imply the precondition.
Also the number of the other statements that apply an operation. -/
def Join.openSites (J : Join) (D : Std.HashMap Nat Ty) : Array (Nat × String) × Nat := Id.run do
  let banked := J.banked
  let typing := J.typing
  let rows := J.pair.new.listing.rows
  let name (table : List (Nat × V1.Decl)) (x : Nat) := ((table.lookup x).map (·.generic)).getD "?"
  let mut out : Array (Nat × String) := #[]
  let mut others := 0
  -- Many statements share a libfunc and its implementation.
  let mut seen : Std.HashMap (Nat × String) (List String) := {}
  for i in [0:rows.size] do
    if let (some (some _), some (.op lib site _ _)) := (typing[i]?, rows[i]?) then
      let key := (lib, reprStr (J.impl lib site))
      let found := match seen[key]? with
        | some x => x
        | none => Id.run do
          let generic := name J.code.libfuncs lib
          let mut found : List String := []
          for (us, b) in ((J.signature[lib]?).map (·.results)).getD [] |>.zipIdx do
            for (u, k) in us.zipIdx do
              if J.unsettled D banked lib site b k then
                let what := s!"{generic}: {name J.code.types u}"
                unless found.contains what do found := what :: found
          if J.prepared D lib site then found else s!"{generic}: operands" :: found
      seen := seen.insert key found
      if found.isEmpty then others := others + 1
      out := found.foldl (fun out what => out.push (i, what)) out
  return (out, others)

/-- The places counted by what they are about. -/
def openCounts (sites : Array (Nat × String)) : List (String × Nat) :=
  (sites.foldl (fun out (_, what) => out.insert what (out.getD what 0 + 1)) (∅ : Std.HashMap String Nat)).toList

/-- `Join.openSites` counted by operation. The key `none` counts the other statements. -/
def Join.left (J : Join) (D : Std.HashMap Nat Ty) : List (String × Nat) :=
  let (sites, others) := J.openSites D
  (if others == 0 then [] else [("none", others)]) ++ openCounts sites

/-! ## The check -/

/-- The table of `hc-oracle signatures`. -/
def Signature.table (j : Json) : Except String (Std.HashMap Nat Signature) := do
  unless (← j.getObjValAs? String "upstream") == "2.22.0" do throw "OBL-JOIN: signatures of another release"
  let mut out := {}
  for row in ← j.getObjValAs? (List Json) "signatures" do
    let types (key : String) (j : Json) : Except String (List Nat) := do
      (← j.getObjValAs? (List Json) key).mapM (·.getObjValAs? Nat "type")
    let id ← row.getObjValAs? Nat "id"
    if out.contains id then throw "OBL-JOIN: two signatures of one libfunc"
    out := out.insert id ⟨← types "params" row, ← (← row.getObjValAs? (List Json) "branches").mapM (types "results")⟩
  return out

/-- An accepted pair of programs. -/
structure Optimized where
  /-- Both programs, with the types of the new one. -/
  join : Join
  /-- What the declared types say. -/
  types : Std.HashMap Nat Ty
  /-- The comparison of the two Sierra programs. -/
  summary : Summary
  /-- The check of the new CASM. -/
  report : V1.Report

/-- Entry point `j` of the comparison is the function with the same id in both programs. -/
def Pair.places (x : Pair) (old new : Sierra) : Bool :=
  x.old.listing.funcs.size == x.new.listing.funcs.size && (List.range x.new.listing.funcs.size).all fun j =>
    match x.roots[j]? with
    | some id => match old.funcs.find? (·.id == id), new.funcs.find? (·.id == id) with
      | some f, some g => x.old.listing.funcs[j]? == some (f.entry, f.params.map (·.1)) &&
        x.new.listing.funcs[j]? == some (g.entry, g.params.map (·.1))
      | _, _ => false
    | none => false

/-- **What `accept` has checked.** `old` is the original program, and `new` the one that `c` was compiled from. -/
structure Optimized.Valid (x : Optimized) (old new : Sierra) (c : Casm) (cert : Cert) : Prop where
  /-- The old rows of the comparison are those of the original program. -/
  original : x.join.pair.old.listing.rows = (Matching.listing old).rows
  /-- The program on the new side is the one that was compiled. -/
  optimized : x.join.code = new
  /-- An entry point is the same function on both sides. -/
  places : x.join.pair.places old new = true
  /-- The new Sierra never costs more than the old one. -/
  improved : improves x.join.pair = .ok x.summary
  /-- The declarations of the new program fit the comparison. -/
  ok : x.join.ok = true
  /-- The shapes are those of the declared types. -/
  shapes : x.join.shapes = shapeTable x.join.code
  /-- All types are known. -/
  typable : x.join.typable x.types = true
  /-- The CASM follows from the new Sierra. -/
  checked : V1.check x.join.code c cert x.join.md = .ok x.report
  /-- The certificate covers every statement. -/
  complete : cert.complete = true

/-- **The CASM of an accepted pair does what the original Sierra does, for no more gas**, up to where the original
program runs out of gas, and under the premises that `Join.Replaces` lists. -/
theorem Optimized.Valid.sound {x : Optimized} {old new : Sierra} {c : Casm} {cert : Cert}
    (h : x.Valid old new c cert) : x.join.Replaces x.types c cert x.report :=
  joined_typed x.join x.types x.summary c cert x.report h.improved h.ok h.shapes h.typable h.checked h.complete

/-- The first libfunc of the old table with another cost in the new one. -/
def otherCost (k k' : Gas.Costs) : Option (Nat × String) :=
  let new : Std.HashMap Nat (String × List Int) := .ofList k'.libfuncs
  k.libfuncs.findSome? fun (id, generic, costs) => match new[id]? with
    | some (generic', costs') => if generic == generic' && costs == costs' then none else some (id, generic)
    | none => none

/-- Check a pair of programs. The digests are those of the two Sierra files, to which the cost tables are bound. -/
def accept (old new : Sierra) (k k' : Gas.Costs) (digest digest' : String) (signature : Std.HashMap Nat Signature)
    (c : Casm) (cert : Cert) : Except String { x : Optimized // x.Valid old new c cert } := do
  if let some (id, generic) := otherCost k k' then
    throw s!"OBL-JOIN: the two cost tables differ for libfunc {id} ({generic})"
  let read ← Pair.read old new k k' digest digest'
  let pair : Pair := { read with old := { read.old with sierra := old }, new := { read.new with sierra := new } }
  let md : V1.Meta :=
    { gas := ← Gas.solveMeta new k' digest', usages := k'.usages.filter (·.2.any (· != 0)) }
  let J := Join.ofPair pair md signature
  let D := tyTable new
  if original : pair.old.listing.rows == (Matching.listing old).rows then
  if places : pair.places old new = true then
  if complete : cert.complete = true then
  if ok : J.ok = true then
  if typable : J.typable D = true then
    match improved : improves pair with
    | .error why => throw why
    | .ok summary => match checked : V1.check pair.new.sierra c cert md with
      | .error why => throw why
      | .ok report => return ⟨⟨J, D, summary, report⟩, eq_of_beq original, rfl, places, improved, ok,
          rfl, typable, checked, complete⟩
  else throw "OBL-JOIN: a type of the new program is unknown"
  else throw s!"OBL-JOIN: {", ".intercalate ("the declarations do not fit" :: (J.refusals J.typing).map fun (why, _) => why)}"
  else throw "OBL-COMPLETE: the certificate of the new CASM is not complete"
  else throw "OBL-JOIN: an entry point is another function"
  else throw "OBL-JOIN: the original program differs"

/-! ## The receipt -/

/-- The claim in words. `Optimized.Valid.sound` is the exact form. -/
def Optimized.claim : String :=
  "the CASM does what the original Sierra does and never costs more, up to where the original runs out of gas"

/-- The fields of the receipt that do not name a file. `types` counts the statements whose
types stay a premise, and `places` lists them. -/
def Optimized.toJson (x : Optimized) : Json :=
  let J := x.join
  let sites := (J.openSites x.types).1
  let left := (openCounts sites).mergeSort fun a b => a.1 ≤ b.1
  let uses (p : Impl → Bool) := (List.range J.code.stmts.size).any fun i =>
    ((J.libAt i).bind (J.impl · i)).any p
  .mkObj [("claim", claim), ("semantics", "CASM against value-level Sierra"),
    ("until", "the original program runs out of gas"), ("entries", Lean.toJson x.summary.entries),
    ("theorem", toString ``Optimized.Valid.sound), ("premises", toString ``Join.Supplied),
    ("types", .mkObj (left.map fun (what, n) => (what, Lean.toJson n))),
    ("places", .arr (sites.map fun (i, what) => .arr #[Lean.toJson i, .str what])),
    ("range_segment", .bool x.report.rcSegment),
    ("curve", .bool (uses (· == .ecAddMul))), ("squashes", .bool (uses (· == .dictSquash))),
    ("builtin_use", "not compared")]

end HairyCairoChecker.Improve
