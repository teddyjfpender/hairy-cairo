import HairyCairoChecker.SierraCasm.AutomaticOutcome
import HairyCairoChecker.LirSierra
import HairyCairoChecker.Gas.Solve
import HairyCairoChecker.Sha256

/-! Native wide remainder. The caller tests both limbs of its divisor
and can panic. The open arithmetic helper takes a proven nonzero pair. -/

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Refine.TypedFlow
open HairyCairoChecker HairyCairoChecker.V1
open Lean (Json)

private def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def load (path : System.FilePath) : IO (Json × String) := do
  let input ← IO.FS.readBinFile path
  let some text := String.fromUTF8? input | throw (IO.userError s!"invalid UTF-8 in {path}")
  return (← IO.ofExcept (Json.parse text), Sha256.hexDigest input)

private def metered (p : V1.Sierra) (t : Cert) (m k : Json) (sh : String) : Except String Meta := do
  certFields m "metadata" ["format","sierra_sha256","upstream","gas"]
  t.upstream.require m "metadata profile"
  unless (← m.getObjValAs? String "format") == "hc-meta/gas/v1" &&
      (← m.getObjValAs? String "sierra_sha256") == sh &&
      (← m.getObjValAs? (Array Json) "gas").isEmpty do throw "metadata or digest"
  let table ← Gas.Costs.parse k t.upstream
  let solved ← Gas.solveMeta p table sh
  unless solved.isEmpty && table.usages.isEmpty && table.entries.isEmpty do throw "unexpected gas"
  for (i,amount) in table.apChanges do
    unless (t.stmts[i]?.map (·.align)) == some amount do throw s!"alignment at {i}"
  return {gas := solved, usages := table.usages}

private def limbs (n : Nat) : Value := [Felt.ofNat' (n % 2^128),Felt.ofNat' (n / 2^128)]

private def sample (p : V1.Sierra) (md : Meta) (f : SFunc) (args : List Value)
    (expected : Outcome) : IO Unit := do
  let got ← IO.ofExcept (AutomaticOutcome.evaluate p md f args)
  require (decide (got = expected)) s!"unexpected result {(got.render 7).map (·.map Fin.val)}"

private def arithmetic (p : V1.Sierra) (md : Meta) (mul caller : SFunc) : IO Unit := do
  let x := 0x123456789abcdef0123456789abcdef0123
  let y := 0xfedcba9876543210fedcba98765432
  let d := 0xfffffffffffffffffffffffffffffffeffffffffffffffff
  let k := 2^128
  let top := k*k-1
  let rc : Felt := 11
  for (a,b,n) in [(0,0,1),(1,1,k),(x,y,d),(k-1,k+1,k),(k,k+1,3),(top,top,top),(top,top,1),
      (top-1,top,top-2)] do
    let args := [[rc],limbs a,limbs b,limbs n]
    let answer := [[rc+99],limbs ((a*b)%n)]
    sample p md mul args (.success answer)
    require ((← IO.ofExcept (Automatic.evaluate p md mul args)) == answer) "ordinary helper"
  let args := [[rc],[1,2],[3,4],[0,1]]
  let huge := Felt.ofNat' k
  for bad in [args.set 3 [0,0],args.set 3 [1],args.set 3 [1,0,0],args.set 3 [huge,1],
      args.set 3 [0,huge],args.set 1 [huge,0],args.set 2 [1,huge]] do
    let .error why := AutomaticOutcome.evaluate p md mul bad | throw (IO.userError "bad divisor or limb")
    require (why.endsWith "arguments outside semantic domain") why
  -- Exercise both constant limbs, including the zero branch absent from the measured run.
  let zero := Json.mkObj [("Value",.arr #[0,.arr #[]])]
  let change := fun (lo hi : Bool) => {p with types := p.types.map fun (i,t) => (i,
    if t.generic == "Const" && (lo && t.args[1]?.bind valueArg == some (d%k) ||
        hi && t.args[1]?.bind valueArg == some (d/k)) then
      {t with args := t.args.take 1 ++ [zero]} else t)}
  for (q,n) in [(p,d),(change true false,d/k*k),(change false true,d%k)] do
    sample q md caller [[rc]] (.success [[rc+99],0 :: limbs ((x*y)%n)])
  sample (change true true) md caller [[rc]] (.failure (some rc) 0)

private def links (p : V1.Sierra) (md : Meta) (mul : SFunc) : IO Unit := do
  let mut checked := 0
  for i in [:p.stmts.size] do
    let some (op,_,_) := sourceAt p md i | continue
    unless op == .quadDiv || op == .mulWitness do continue
    require (pairedAt p md i) s!"unpaired producer {i}"
    let wide := op == .quadDiv
    for k in [:(if wide then 5 else 1)] do
      let j := i + (if wide then 2 else 1) + k
      let some (.invoke id [rc,_] brs) := p.stmts[j]? | throw (IO.userError "verifier input")
      let q := {p with stmts := p.stmts.set! j (.invoke id [rc,rc] brs)}
      require (!pairedAt q md i && !AutomaticOutcome.entryValid q md mul) s!"unverified token {j}"
      checked := checked + 1
    if wide then
      let some (.invoke a [x,r] as) := p.stmts[i+2]? | throw (IO.userError "first token")
      let some (.invoke b [y,s] bs) := p.stmts[i+3]? | throw (IO.userError "second token")
      let swapped := (p.stmts.set! (i+2) (.invoke a [x,s] as)).set! (i+3) (.invoke b [y,r] bs)
      let q := {p with stmts := swapped}
      require (!pairedAt q md i && !AutomaticOutcome.entryValid q md mul) "reordered division tokens"
  require (checked == 9) "missing product or division verification"

private def controls (p : V1.Sierra) (md : Meta) (mul caller : SFunc) : IO Unit := do
  let some (pair,quad,nz,token) := Automatic.divisionIds p | throw (IO.userError "division ids")
  let test := fun q => Automatic.ruleFor q ⟨"u256_is_zero",[]⟩ .doubleIsZero
  let some rule := test p | throw (IO.userError "missing zero rule")
  require (rule.inputs == [.mk (some pair) [.word 128,.word 128]] &&
    rule.outputs == [[],[.divisor256 nz]]) "zero-test signature"
  require (rule.eval [[0,0]] == (0,[]) && rule.eval [[0,7]] == (1,[[0,7]]) &&
    rule.eval [[7,0]] == (1,[[7,0]])) "zero-test selector or result"
  let typeRef := fun (id : Nat) => Json.mkObj [("Type",Json.mkObj [("id",Lean.toJson id)])]
  for d in [Decl.mk "u128_is_zero" [],⟨"u256_is_zero",[typeRef pair]⟩] do
    require (Automatic.ruleFor p d .doubleIsZero).isNone "noncanonical declaration"
  let fresh := 1 + p.types.foldl (fun n x => max n x.1) 0
  for id in [pair,nz] do
    let some d := p.types.lookup id | throw (IO.userError "missing type")
    let q := {p with types := (fresh,d) :: p.types}
    require ((test q).isNone && (AutomaticOutcome.post q mul).isNone) "duplicate nominal type"
  let changed := (nz,Decl.mk "NonZero" [typeRef quad]) :: p.types.filter (·.1 != nz)
  require (test {p with types := changed}).isNone "divisor over wrong type"
  for ty in [pair,quad,token] do
    let child := {mul with params := mul.params.modify 3 (fun x => (x.1,ty))}
    let q := {p with funcs := p.funcs.set 0 child}
    require (!AutomaticOutcome.entryValid q md caller && !AutomaticOutcome.entryValid q md child)
      "unverified divisor parameter"
  -- `post` reads only the return signature. The body refuses the extra value.
  require (!AutomaticOutcome.entryValid p md {caller with params := caller.params ++ [(1,pair)]})
    "extra caller parameter"
  -- Every statement is reachable in the checker's all-branches analysis.
  for i in [:p.stmts.size] do
    let q := {p with stmts := p.stmts.set! i (.ret [])}
    require (!AutomaticOutcome.entryValid q md caller) s!"omitted native statement {i}"
  let some (.invoke l args [a,b]) := p.stmts[caller.entry+2]? | throw (IO.userError "missing test")
  for arms in [[b,a],[a],[a,a],[b,b],[a,{b with results := []}]] do
    let q := {p with stmts := p.stmts.set! (caller.entry+2) (.invoke l args arms)}
    require (!AutomaticOutcome.entryValid q md caller) "wrong zero or nonzero branch"

/-- Take the release and the native artifact directory for u512_divmod. -/
def main (args : List String) : IO Unit := do
  let [version,root] := args | throw (IO.userError "expected release and native artifact directory")
  let dir := System.FilePath.mk root
  let (sj,sh) ← load (dir / "program.sierra.json")
  let (lj,lh) ← load (dir / "lir.json")
  let (wj,_) ← load (dir / "lir-cert.json")
  let (cj,_) ← load (dir / "program.casm.json")
  let (tj,_) ← load (dir / "cert.json")
  let (m,_) ← load (dir / "meta.json")
  let (k,_) ← load (dir / "costs.json")
  let tr ← IO.ofExcept (LirSierra.check lj sj wj lh sh)
  let p := tr.target
  let c ← IO.ofExcept (V1.Casm.parse cj)
  let t ← IO.ofExcept (Cert.parse tj)
  require (tr.source.metered && tr.source.upstream == t.upstream && c.upstream.isNone &&
    t.upstream.marker == "cairo-lang-" ++ version) "native profile"
  let md ← IO.ofExcept (metered p t m k sh)
  let [mul,caller,wrapper,helper] := p.funcs | throw (IO.userError "native wide entries")
  let report ← IO.ofExcept (AutomaticOutcome.check p c t md)
  require (report.kernel && report.uncertified.isEmpty && p.stmts.size == 133) "backend or size"
  let .error why := Automatic.check p c t md | throw (IO.userError "accepted deterministic panic helper")
  require (why.endsWith "callee return type") why
  sample p md wrapper [] .payload
  for x in [0,1,Felt.ofNat' (PRIME-1)] do sample p md helper [[x]] .payload
  arithmetic p md mul caller
  links p md mul
  controls p md mul caller
  IO.println s!"{version} checked native remainder, both branches and all 133 statements"
