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

-- RustCrypto sha3::Keccak256 and keccak::f1600, cross-checked against the previous Lean implementation.
-- Byte i is i modulo 256. Cover shared padding bytes, exact rate multiples and capacity carried across blocks.
private def blockVectors : IO Unit := do
  let cases : List (Nat × Nat) := [
    (1, 0xbc36789e7a1e281436464229828f817d6612f7b477d66591ff96a9e064bcc98a),
    (134, 0x861e165162f806cd361c4421a48f205820ddf4deb02db9f041f48e179ddada97),
    (135, 0xcbdfd9dee5faad3818d6b06f95a219fd290b0e1706f6a82e5a595b9ce9faca62),
    (136, 0x7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e),
    (137, 0xac73d4fae68b8453f764007c1a20ce95994187861f0c3227a3a8e99a73a3b1db),
    (271, 0x7c974895b2a88303ff2dc6b58f438ceb0b298cac91099ac0539cc0f477506191),
    (272, 0xfdf2ec49e749960d3c8521a0219af8d03e30e2b3bf19bd16150ee0eaf133d66e),
    (273, 0x4f707289a9c3ccd0c4a51f2f17339f5dd171d371c04ff7783b735b5b22682eaf),
    (4096, 0x1c85a3e5666494583f321cd54285cc17276acf9aea34b207d43005bfa69d0a86)]
  for (n, digest) in cases do
    let input : ByteArray := ⟨(List.range n).toArray.map UInt8.ofNat⟩
    require (Keccak.keccak256 input == digest) s!"Keccak-256 on {n} bytes"
  require (Keccak.keccak256 "café".toUTF8 ==
    0x9513447e2d376aacd434727887590dd448cda8f2d30c4ace903d31fe209f8ad8) "UTF-8 Keccak-256"
  -- The public permutation is also used directly. Check all 25 lanes, including those outside the digest.
  require (Keccak.permute ((List.range 25).toArray.map UInt64.ofNat) == #[
    0x8374b05252ed8115, 0x1df7a676b6569400, 0xf765194b8a51797d, 0x20477b43d1760545, 0xd15f8ba4f3f6606a,
    0xa1d7144f7c8dd493, 0x30d193965138fd3f, 0x487e9472951be3be, 0x0cf3a858cbda7a5a, 0x2fe54e389bb17f88,
    0x0b7338de0d9f268f, 0x55efdff58b256d7f, 0xc8353e94eb2c3e6a, 0x2e2af6948c901f11, 0xe873de0cca309da6,
    0xf7afc26c944d31e2, 0xa0f5ea808cc415d7, 0x53f531437e3ed8cf, 0x777f1f3b43a4d221, 0xfd0ca63cb499e985,
    0xd4c055c0c5d12330, 0xa72fe58aa6e0a7df, 0x421af5937c9948a3, 0x5e16103071340888, 0xd153f43a297e4a33]) "Keccak-f[1600] on lanes 0 through 24"

-- Known vectors for the empty input, two pinned identifiers and a three-block name.
private def vectors : IO Unit := do
  blockVectors
  require (Keccak.keccak256 "".toUTF8 ==
    0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470) "empty Keccak-256"
  require (Keccak.userId "core::integer::u256" ==
    [1436093362,3199161217,137809529,1090733744,1992983881,3635953396,3091818690,39726244]) "u256 identifier"
  require (Keccak.userId "core::panics::PanicResult::<(core::integer::u32,)>" ==
    [3312682938,806230876,2089360932,2994379634,832942750,2503675423,3437472202,61571115]) "u32 result identifier"
  require (Keccak.userId ((List.replicate 300 'a').foldl String.push "") ==
    [3189700646,3121594810,437278530,134726670,393839225,2337215690,2842636968,58592839]) "three-block identifier"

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
