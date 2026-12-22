import HairyCairoChecker.SierraCasm.Semantic
import HairyCairoChecker.LirSierra.Format
import HairyCairoChecker.Gas.Solve
import HairyCairoChecker.Sha256

/-! Controls for the type-driven outcome layout.

The family checker reads a panic result's identity from its declared name and
the Starknet Keccak of that name. Check the hash against fixed vectors, then
confirm that a metered artifact is accepted, and that a changed identifier, a
changed name or a missing name each removes the layout and the acceptance. -/

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoChecker HairyCairoChecker.V1
open Lean (Json)

private def require (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

private def load (path : System.FilePath) : IO (Json × String) := do
  let bytes ← IO.FS.readBinFile path
  let some text := String.fromUTF8? bytes | throw (IO.userError s!"invalid UTF-8 in {path}")
  return (← IO.ofExcept (Json.parse text), Sha256.hexDigest bytes)

private def metered (version : String) (p : V1.Sierra) (c : V1.Casm) (cert : Cert)
    (sj m k : Json) (sh : String) : Except String Meta := do
  certFields sj "Sierra" ["version","type_declarations","libfunc_declarations","statements","funcs"]
  unless (← sj.getObjValAs? Nat "version") == 1 do throw "Sierra version"
  LirSierra.typedShape sj
  certFields m "metadata" ["format","sierra_sha256","upstream","gas"]
  cert.upstream.require m "metadata profile"
  unless c.upstream == some cert.upstream && cert.upstream.marker == "cairo-lang-" ++ version &&
      (← m.getObjValAs? String "format") == "hc-meta/gas/v1" &&
      (← m.getObjValAs? String "sierra_sha256") == sh &&
      (← m.getObjValAs? (Array Json) "gas").isEmpty do throw "metadata, digest or upstream"
  let table ← Gas.Costs.parse k cert.upstream
  let solved ← Gas.solveMeta p table sh
  unless solved.isEmpty && table.usages.isEmpty && table.entries.isEmpty do throw "unexpected gas"
  for (i, amount) in table.apChanges do
    unless (cert.stmts[i]?.map (·.align)) == some amount do throw s!"alignment at {i}"
  return {gas := solved, usages := table.usages}

-- Known vectors: the empty input, two pinned identifiers and a two-block name.
private def vectors : IO Unit := do
  require (Keccak.keccak256 "".toUTF8 ==
    0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470) "empty Keccak-256"
  require (Keccak.userId "core::integer::u256" ==
    [1436093362,3199161217,137809529,1090733744,1992983881,3635953396,3091818690,39726244]) "u256 identifier"
  require (Keccak.userId "core::panics::PanicResult::<(core::integer::u32,)>" ==
    [3312682938,806230876,2089360932,2994379634,832942750,2503675423,3437472202,61571115]) "u32 result identifier"
  require (Keccak.userId (String.ofList (List.replicate 300 'a')) ==
    [3189700646,3121594810,437278530,134726670,393839225,2337215690,2842636968,58592839]) "two-block identifier"

private def refusal (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) : IO String := do
  let .error why := AutomaticOutcome.check p c cert md | throw (IO.userError "accepted outcome")
  require (Automatic.check p c cert md).toOption.isNone "accepted deterministic typing"
  return why

-- Replace the user tag of every panic result in turn.
private def forge (p : V1.Sierra) (change : Json → Json) : List V1.Sierra :=
  p.types.filterMap fun (id,d) => do
    let u ← ((← d.args.head?).getObjVal? "UserType").toOption
    let name ← (u.getObjValAs? String "debug_name").toOption
    guard (name.startsWith "core::panics::PanicResult::<")
    let changed := {d with args := .mkObj [("UserType", change u)] :: d.args.drop 1}
    return {p with types := p.types.map fun (n,e) => if n == id then (n,changed) else (n,e)}

def main (args : List String) : IO UInt32 := do
  let [version, base, work] := args
    | throw (IO.userError "usage: check_outcome_layout VERSION CASE_DIR WORK_DIR")
  vectors
  let (sj,sh) ← load (System.FilePath.mk base / "program.sierra.json")
  let (cj,_) ← load (System.FilePath.mk base / "program.casm.json")
  let (tj,_) ← load (System.FilePath.mk work / "cert.json")
  let (m,_) ← load (System.FilePath.mk work / "meta.json")
  let (k,_) ← load (System.FilePath.mk work / "costs.json")
  let p ← IO.ofExcept (V1.Sierra.parse sj)
  let c ← IO.ofExcept (V1.Casm.parse cj)
  let cert ← IO.ofExcept (Cert.parse tj)
  let md ← IO.ofExcept (metered version p c cert sj m k sh)
  let report ← IO.ofExcept (AutomaticOutcome.check p c cert md)
  require (report.kernel && report.uncertified.isEmpty) "incomplete backend"
  require (Automatic.check p c cert md).toOption.isNone "an allocation entered the deterministic mode"
  -- This artifact is accepted by its declarations alone. Its functions return a
  -- panic result, a payload, ordinary data with a pointer and plain ordinary data.
  let posts := p.funcs.filterMap (AutomaticOutcome.post p)
  require (posts.length == p.funcs.length && posts.any (· == .payload) &&
    posts.any (fun | .result _ _ true => true | _ => false) &&
    posts.any (· == .ordinary [TypedFlow.scalar .field])) "missing return postcondition"
  let ids := forge p fun u => u.setObjVal! "id" (.arr #[.num 0])
  let names := forge p fun u => u.setObjVal! "debug_name" (.str "program::PanicResult::<(core::integer::u256,)>")
  let bare := forge p fun _ => .mkObj [("id", .arr #[.num 0])]
  require (!ids.isEmpty && ids.length == names.length && names.length == bare.length) "missing panic results"
  let mut count := 0
  for q in ids ++ names ++ bare do
    let why ← refusal q c cert md
    require (why.endsWith "unsupported result layout") s!"forged panic result accepted: {why}"
    count := count + 1
  IO.println s!"{version} checked Keccak vectors and {count} forged panic result identities"
  return 0
