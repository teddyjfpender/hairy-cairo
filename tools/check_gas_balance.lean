import HairyCairoChecker.Source.GasBalance
import ProgramRunner

/-! # All-input gas proof and controls on the two metered translations -/

open HairyCairoSpec HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.Source
open HairyCairoChecker.Source.GasBalance
open Lean (Json)

private def require (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError s!"[OBL-SRC-TRANSLATION] gas_balance: {why}")

private def reject (counter : IO.Ref Nat) (rejected : Bool) (why : String) : IO Unit := do
  require rejected why
  counter.modify (·+1)

private def runs (counter : IO.Ref Nat) {v raw p c t m} (b : Bound v raw p c t m) : IO Nat := do
  let f := b.layout.main
  require (b.report.uses == [(1,.gas_metadata)] && b.report.scopes == [("gas_metadata",1)])
    "external gas obligation"
  let solution := b.pricing.settlement.solution
  require (m.gas == [(1,300)] && m.usages.isEmpty && solution.reserve 1 == 300 &&
    solution.amount 1 == 300 && solution.wallet == #[300,300,300,300,200,0]) "checked wallet"
  let samples := ([0,1,299,300,301,2^40-300,2^64-301,2^64-300,2^64-1] :
      List HairyCairoSpec.Source.GasBalance.Input)
  for g in samples do
    let x := Felt.ofNat' g.val
    let input := [[x]]
    let expected := [[x],[x,Felt.ofNat' (g.val + 300)]]
    let image := CompiledGas.image c g
    let run := fun a n => Automatic.checkRun p c t m f a n input
    let observed ← IO.ofExcept (run image 3)
    require (args g == input && observed == expected && answer g == expected) "observation or stack order"
    require ((observed.flatten.map Fin.val) == [g.val,g.val,g.val+300]) "u128 observation was reduced"
    for i in [1:12] do
      reject counter (!(run (image.modify i (·+1)) 3).isOk) s!"accepted modified word, frame or result {i}"
    for n in [0,1,2,4] do
      reject counter (!(run image n).isOk) s!"wrong number of steps {n}"
  for bad in [[],[[]],[[0,1]],[[1],[1]],[[Felt.ofNat' (2^64)]],[[Felt.ofNat' (PRIME-1)]]] do
    reject counter (!(Automatic.evaluate p m f bad).isOk) "out-of-domain counter"
  return samples.length

private def prices (counter : IO.Ref Nat) (v : Upstream) (p : V1.Sierra) (t : Cert) (s m k : Json) (digest : String) :
    IO Unit := do
  let rejected := fun a b c d => !(GasBalance.price v p t a b c d).isOk
  reject counter (rejected s m k (digest ++ "x")) "stale Sierra digest"
  reject counter (rejected (s.setObjVal! "version" (.num 0)) m k digest) "Sierra version"
  for j in ["upstream","format","sierra_sha256","new_field"] do
    reject counter (rejected s (m.setObjVal! j .null) k digest) s!"metadata {j}"
    reject counter (rejected s m (k.setObjVal! j .null) digest) s!"cost table {j}"
  let a ← IO.ofExcept (m.getObjValAs? (Array Json) "gas")
  let some gas := a[0]? | throw (IO.userError "empty gas rows")
  for rows in [#[],a.push gas,#[gas.setObjVal! "statement" (.num 0)],
      #[gas.setObjVal! "amount" (.num 299)],#[gas.setObjVal! "amount" (.num 301)],
      #[gas.setObjVal! "delta" (.num 300)]] do
    reject counter (rejected s (m.setObjVal! "gas" (.arr rows)) k digest) "gas row"
  let u ← IO.ofExcept (k.getObjValAs? (Array Json) "token_usages")
  let some row := u[0]? | throw (IO.userError "empty token rows")
  for rows in [#[],u.push row,#[row.setObjVal! "statement" (.num 0)],
      #[row.setObjVal! "usages" (Lean.toJson [1,0,0,0,0,0,0])],
      #[row.setObjVal! "usages" (Lean.toJson [0,0,0,0,0,0])]] do
    reject counter (rejected s m (k.setObjVal! "token_usages" (.arr rows)) digest) "resource usage"
  let l ← IO.ofExcept (k.getObjValAs? (Array Json) "libfuncs")
  let adjust := fun (cost : Nat) (d : Json) => d.setObjVal! "branches" (Lean.toJson [cost])
  for rows in [l.pop,l.modify 0 (adjust 1),l.modify 2 (adjust 99),
      (l.modify 2 (adjust 101)).modify 3 (adjust 199),
      (l.modify 2 (adjust 200)).modify 3 (adjust 100)] do
    reject counter (rejected s m (k.setObjVal! "libfuncs" (.arr rows)) digest) "modified tariffs"

private def controls (counter : IO.Ref Nat) {v bytes} {p : V1.Sierra} {c : V1.Casm} {t : Cert} {s m k digest} (receipt : GasBalance.Receipt v bytes p c t s m k digest) :
    IO Unit := do
  let b := receipt.checked
  let f := b.layout.main
  let md := receipt.metadata
  prices counter v p t s m k digest
  reject counter (!(GasBalance.validate v (bytes.push 32) p c t md b.profile.2 b.pricing).isOk) "source suffix"
  let [(x,g)] := f.params | throw (IO.userError "implicit argument")
  let [_,pair] := f.rets | throw (IO.userError "result types")
  for bad in [{f with params := [(x,pair)]},{f with params := [(x+1,g)]},
      {f with rets := f.rets.reverse},{f with rets := [g,g]}] do
    reject counter (!abi p bad) "signature"
  let some (SStmt.invoke ctor _ bs) := p.stmts[2]? | throw (IO.userError "missing constructor")
  let some (SStmt.invoke op _ _) := p.stmts[1]? | throw (IO.userError "missing unspent read")
  for bad in [{p with declared := []},
      {p with declared := (g,[true,true,true,false])::p.declared},
      {p with types := p.types ++ p.types},
      {p with types := p.types.map fun (i,d) => (i,if i == g then ⟨"u128",[]⟩ else d)},
      {p with types := p.types.map fun (i,d) => (i,if i == pair then ⟨"Struct",d.args.tail⟩ else d)},
      {p with stmts := p.stmts.set! 1 (.invoke op [0] [⟨none,[3,4]⟩])},
      {p with stmts := p.stmts.set! 1 (.invoke op [1] [⟨none,[4,3]⟩])},
      {p with stmts := p.stmts.set! 2 (.invoke ctor [4,2] bs)},
      {p with stmts := p.stmts.set! 5 (.ret [5,3])}] do
    reject counter (!abi bad f) "nominal type or dataflow"
  for bad in [{p with funcs := []},{p with funcs := [f,f]},{p with funcs := [{f with entry := 1}]}] do
    reject counter (!(CompiledGas.layout bad c t md b.report).isOk) "entry coverage"
  for bad in [{t with complete := false},{t with codeSize := 4},
      {t with entries := [some 1]},{t with stmts := t.stmts.modify 1 (fun r => {r with pc := 1})},
      {t with stmts := t.stmts.modify 1 (fun r => {r with branches := []})}] do
    reject counter (!(GasBalance.validate v bytes p c bad md b.profile.2 b.pricing).isOk) "invalid certificate"
  reject counter (!(CompiledGas.layout p {c with hints := [(0,["gas"])]} t md b.report).isOk) "hints"
  for i in [:c.bytecode.size] do
    for n in [1,Int.ofNat PRIME] do
      let bad := {c with bytecode := c.bytecode.modify i (·+n)}
      reject counter (!(CompiledGas.layout p bad t md b.report).isOk) s!"modified code at {i}"

private def inspect {v bytes p c t s m k digest}
    (receipt : GasBalance.Receipt v bytes p c t s m k digest)
    (obs : Json) : IO ProgramRunner.Counts := do
  let b := receipt.checked
  let _ := b.composed
  let status ← IO.ofExcept (obs.getObjValAs? String "status")
  let values ← IO.ofExcept (obs.getObjValAs? (List String) "values")
  let resources ← IO.ofExcept (obs.getObjVal? "resources")
  let steps ← IO.ofExcept (resources.getObjValAs? Nat "steps")
  let length ← IO.ofExcept (resources.getObjValAs? Nat "bytecode_len")
  let g : HairyCairoSpec.Source.GasBalance.Input := 2^40-300
  require (status == "success" && steps == 4 && length == c.bytecode.size &&
    values == (answer g).tail.flatten.map (fun x => toString x.val)) "pinned main result"
  let counter ← IO.mkRef 0
  let count ← runs counter b
  controls counter receipt
  return ⟨count,← counter.get,none⟩

private def check : ProgramRunner.Check := fun ref native vm => do
  require vm.isNone "unexpected external VM evidence"
  if pin : ref.code.upstream = some ref.version then
    let x ← IO.ofExcept (GasBalance.check ref.version ref.bytes ref.program ref.code ref.cert
      ref.sierra ref.metadata ref.costs ref.sh ref.parsed (.pinned pin))
    let first ← inspect x ref.observation
    let some n := native | return (first, none)
    if h : n.tr.source.upstream = ref.version ∧ n.tr.source.metered = true ∧ n.code.upstream = none then
      let y ← IO.ofExcept (GasBalance.check ref.version ref.bytes n.tr.target n.code n.cert
        n.sierra n.metadata n.costs n.sh (LirSierra.target_parsed n.replay)
        (.placed n.replay rfl h.1 h.2.1 h.2.2))
      let _ := y.checked.lowered n.replay
      let _ := x.checked.preserves.parallel y.checked.preserves
      return (first,some (← inspect y ref.observation))
    else throw (IO.userError "wrong native profile")
  else throw (IO.userError "missing upstream profile")

/-- Require the original metadata and successful solver even for the control runner. -/
def main (args : List String) : IO Unit :=
  ProgramRunner.run args "hc-test/source-gas-balance/v1" check GasBalance.metered
