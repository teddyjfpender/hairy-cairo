import HairyCairoChecker.Source.AddTranslation
import HairyCairoChecker.Sha256

/-! # Replay and mutation controls for exact-source unsigned addition -/

open HairyCairoChecker.Source

namespace AddControls

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoChecker HairyCairoChecker.V1 CompiledAdd

/-- Bind the proof-producing layout check to this artifact and compare the
constructed images with the independently generated finite witnesses. -/
def check (dir : String) (bits : Nat) (p : V1.Sierra) (c : V1.Casm)
    (cert : Cert) (f : SFunc) (r : Report) : IO (Nat × Nat) := do
  let n := 2^bits
  let wide := bits == 128
  let valid := fun c cert n wide => ValidLayout p c cert r f n wide
  let fail := fun msg => IO.userError s!"{dir} {msg}"
  unless valid c cert n wide do throw (fail "original layout rejected")
  let mut rejected := 0
  for i in [:c.bytecode.size] do
    let bad := {c with bytecode := c.bytecode.set! i (c.bytecode[i]! + 1)}
    if valid bad cert n wide then throw (fail s!"altered bytecode at {i} accepted")
    rejected := rejected + 1
  let [lo, hi] := (List.range cert.stmts.size).filter (fun i => cert.stmts[i]!.impl == "return")
    | throw (fail "expected two return sites")
  let moveRet := fun i => {cert with stmts := cert.stmts.set! i {cert.stmts[i]! with pc := 1}}
  for bad in [{cert with entries := []}, {cert with entries := [some 1]},
      {cert with codeSize := cert.codeSize + 1}, moveRet lo, moveRet hi] do
    if valid c bad n wide then throw (fail "wrong entry, code size or return PC accepted")
    rejected := rejected + 1
  let A := annotOf p c cert {} r.envs
  let some add := A.comp 0 | throw (fail "missing addition")
  -- Keep the genuine obligation at the entry and insert a second,
  -- malformed one at branch_align, which can share a PC with other sites.
  for bad in [{add with rcUses := 2}, {add with rcBase := none},
      {add with rcBase := some (⟨.ap,-5⟩,0)}, {add with rcBase := some (⟨.fp,-5⟩,1)}] do
    let altered := {A with comp := fun i => if i == 1 then some bad else A.comp i}
    if ready altered wide then throw (fail "malformed range obligation accepted")
    rejected := rejected + 1
  for (m,w) in [(n,!wide), (n+1,wide), (n-1,wide)] do
    if valid c cert m w then throw (fail "wrong arithmetic domain accepted")
    rejected := rejected + 1
  let mut compared := 0
  for (name,a,b) in [("zero",0,0), ("last",n-1,0), ("carry",n-1,1), ("largest",n-1,n-1)] do
    let x := Felt.ofNat' a
    let y := Felt.ofNat' b
    let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"{dir}/{name}.json"))
    let expected ← IO.ofExcept (j.getObjValAs? (Array String) "memory")
    let count ← IO.ofExcept (j.getObjValAs? Nat "steps")
    let args ← IO.ofExcept (j.getObjValAs? (List (List String)) "args")
    let actual := image c n wide x y
    unless actual.map (fun v => toString v.val) == expected && steps n x y == count &&
        (inputs x y).map (·.map (fun v => toString v.val)) == args do
      throw (fail s!"{name} arguments, image or step count disagree")
    let vs ← IO.ofExcept (Automatic.checkRun p c cert {} f actual count (inputs x y))
    unless vs == answer n x y do throw (fail s!"{name} return disagrees")
    compared := compared + 1
  unless compared == 4 && rejected == (if wide then 35 else 36) do
    throw (fail "unexpected layout control count")
  return (compared, rejected)

end AddControls

namespace AddDriver

open AddTranslation

open HairyCairoSpec HairyCairoSpec.Source HairyCairoSpec.Source.Addition
open HairyCairoChecker HairyCairoChecker.V1

private def reject {α : Type} (reason : String) (got : Except String α) : IO Unit := do
  match got with
  | .ok _ => throw (IO.userError s!"expected refusal {reason}")
  | .error e => unless e.startsWith reason do throw (IO.userError s!"expected {reason}, received {e}")

-- These mutations leave exactly the same machine words. Even a successful
-- typed run must be refused if the source meaning, ABI or profile changes.
private def controls (version : Upstream) (bits : Nat) (bytes : ByteArray)
    (p : V1.Sierra) (c : V1.Casm) (cert : Cert) : IO Nat := do
  let changed := ((String.fromUTF8! bytes).replace "overflowing_add" "overflowing_sub").toUTF8
  reject "source or width" (verify version bits changed p c cert)
  reject "source or width" (verify version bits (bytes.push 0) p c cert)
  reject "source or width" (verify version (bits+1) bytes p c cert)
  reject "entry or ABI" (verify version bits bytes p c {cert with entries := [some 1]})
  let [f] := p.funcs | throw (IO.userError "missing single function")
  reject "entry or ABI" (verify version bits bytes {p with funcs := [{f with rets := f.rets.reverse}]} c cert)
  -- Preserve both the layout and the payload. Only the nominal user id changes.
  for tag in ["Enum", "Struct"] do
    let types := p.types.map fun (id,d) =>
      if d.generic == tag && d.args.length == 3 then
        let fake := Lean.Json.mkObj [("UserType", Lean.Json.mkObj [("id", Lean.toJson [7])])]
        (id, {d with args := fake :: d.args.drop 1})
      else (id,d)
    let q := {p with types}
    let _ ← IO.ofExcept (Automatic.check q c cert {})
    reject "entry or ABI" (verify version bits bytes q c cert)
  return 7

-- An artifact labelled with another release is refused before any translation.
private def relabelled (casm cert : Lean.Json) : IO Nat := do
  reject "unsupported CASM producer"
    (V1.Casm.parse (casm.setObjVal! "producer" (.str "cairo-lang 2.21.0")))
  reject "OBL-CERT-SHAPE: unsupported upstream cairo-lang-2.21.0" (Cert.parse (cert.setObjVal! "upstream" (.str "cairo-lang-2.21.0")))
  return 2

private def read (path : String) : IO (String × Lean.Json) := do
  let bytes ← IO.FS.readBinFile path
  let some txt := String.fromUTF8? bytes | throw (IO.userError s!"invalid UTF-8 in {path}")
  return (Sha256.hexDigest bytes, ← IO.ofExcept (Lean.Json.parse txt))

private def report {version : Upstream} {bits : Nat} {bytes : ByteArray}
    {p : V1.Sierra} {c : V1.Casm} {cert : Cert}
    (v : Verified version bits bytes p c cert) (dir sh ch th : String) (labels : Nat)
    (lirFields : List (String × Lean.Json) := []) : IO Lean.Json := do
  let (n,bad) ← AddControls.check dir bits p c cert v.f v.r
  let tests ← controls version bits bytes p c cert
  return Lean.Json.mkObj ([
    ("format", .str "hc-test/source-add/v1"), ("production", .bool false),
    ("upstream", .str version.marker), ("bits", .num bits), ("function_id", .num v.f.id),
    ("source_sha256", .str (Sha256.hexDigest bytes)), ("sierra_sha256", .str sh),
    ("casm_sha256", .str ch), ("certificate_sha256", .str th),
    ("layouts_refused", .num bad), ("images", .num n), ("translations_refused", .num (tests + labels))
  ] ++ lirFields)

private def exercise (root release : String) (version : Upstream) (bits : Nat) (both : Bool) :
    IO (List Lean.Json) := do
  let dir := s!"{root}/native-{release}-u{bits}"
  let bytes ← IO.FS.readBinFile s!"{dir}/input.cairo"
  let (sh, s) ← read s!"{dir}/program.sierra.json"
  let (ch, casm) ← read s!"{dir}/program.casm.json"
  let (th, cert) ← read s!"{dir}/cert.json"
  let c ← IO.ofExcept (V1.Casm.parse casm)
  let t ← IO.ofExcept (Cert.parse cert)
  let (lh, l) ← read s!"{dir}/lir.json"
  let (wh, w) ← read s!"{dir}/lir-cert.json"
  let ⟨_, a, _⟩ ← IO.ofExcept (native version bits bytes l s w lh sh c t)
  for (x,y) in [(sh,sh),(lh,lh)] do
    reject "LIR: artifact digest mismatch" (native version bits bytes l s w x y c t)
  let row ← report a dir sh ch th (← relabelled casm cert) [
    ("lir_sha256", .str lh), ("lir_certificate_sha256", .str wh), ("lir_refused", .num 2)]
  if !both then return [row]
  let ref := s!"{root}/upstream-{release}-u{bits}"
  unless (← IO.FS.readBinFile s!"{ref}/input.cairo") == bytes do throw (IO.userError "sources differ")
  let (qh, s) ← read s!"{ref}/program.sierra.json"
  let (dh, casm) ← read s!"{ref}/program.casm.json"
  let (kh, cert) ← read s!"{ref}/cert.json"
  let q ← IO.ofExcept (V1.Sierra.parse s)
  let d ← IO.ofExcept (V1.Casm.parse casm)
  let k ← IO.ofExcept (Cert.parse cert)
  let ⟨b,_⟩ ← IO.ofExcept (paired a q d k)
  return [row, ← report b ref qh dh kh (← relabelled casm cert)]

end AddDriver

/-- The caller explicitly selects whether there is also an upstream artifact. -/
def main (args : List String) : IO Unit := do
  let [root, mode] := args | throw (IO.userError "expected root and producer selection")
  let mut rows := #[]
  unless mode == "both" || mode == "native" do throw (IO.userError "expected both or native")
  for bits in [8, 16, 32, 64, 128] do
    rows := rows ++ (← AddDriver.exercise root "2.22.0" .cairo222 bits (mode == "both")).toArray
  IO.println (Lean.Json.arr rows).compress
