import HairyCairoChecker.SierraCasm.CallCounted
import HairyCairoChecker.Math.Redeposit
import HairyCairoChecker.Sha256

/-! Resolve the evidence for every `function_call` of one accepted artifact, and replay the calls of
finite executions. Every printed call satisfies all premises of `CallSites.Evidence.returned`. -/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoChecker HairyCairoChecker.V1
open Lean (Json)

private def require (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError s!"call sites: {what}")

private def load (path : System.FilePath) : IO (Json × String) := do
  let bytes ← IO.FS.readBinFile path
  let some text := String.fromUTF8? bytes | throw (IO.userError s!"invalid UTF-8 in {path}")
  return (← IO.ofExcept (Json.parse text), Sha256.hexDigest bytes)

/-- One recorded call: the statement, the callee's steps and the registers at the `call`. -/
private structure Site where
  site : Nat
  steps : Nat
  pc : Nat
  ap : Nat
  fp : Nat
  deriving Lean.FromJson

private structure Trial where
  cells : List (Nat × Nat)
  calls : List Site
  deriving Lean.FromJson

/-- The range-check segment of the proposer in outcome_image.py. -/
private def rangeStart : Nat := 4096

private def refused (p : V1.Sierra) (c : V1.Casm) (t : Cert) (md : Meta) : Bool :=
  !(V1.check p c t md).isOk

/-- Wrong target word, result reference or `ap` change in the artifact. The checker must refuse each. -/
private def forgeries (p : V1.Sierra) (c : V1.Casm) (t : Cert) (md : Meta) (i : Nat) : IO Unit := do
  let pc := pcOfCert t i
  require (refused p {c with bytecode := c.bytecode.modify (pc+1) (· + 1)} t md) s!"changed target at {i}"
  let edit := fun (g : CBranch → CBranch) =>
    {t with stmts := t.stmts.modify i fun row => {row with branches := row.branches.map g}}
  require (refused p c (edit fun b => {b with refsOut := b.refsOut.map (RefExpr.shift 1)}) md)
    s!"moved result at {i}"
  require (refused p c (edit fun b => {b with apChange := some (b.apChange.elim 5 (· + 1))}) md)
    s!"changed ap at {i}"

def main (argv : List String) : IO Unit := do
  let sierra :: casm :: cert :: gas :: costs :: runs := argv
    | throw (IO.userError "expected sierra, casm, cert, meta, costs and optional executions")
  let (sj,sh) ← load sierra
  let p ← IO.ofExcept (V1.Sierra.parse sj)
  let c ← IO.ofExcept (V1.Casm.parse (← load casm).1)
  let t ← IO.ofExcept (Cert.parse (← load cert).1)
  let table ← IO.ofExcept (Gas.Costs.parse (← load costs).1 t.upstream)
  let ⟨md,_⟩ ← IO.ofExcept (Math.Redeposit.price p table sh)
  let supplied ← IO.ofExcept ((← load gas).1.getObjValAs? String "sierra_sha256")
  require (supplied == sh) "metadata for another program"
  match ok : V1.check p c t md with
  | .error e => throw (IO.userError s!"refused artifact {e}")
  | .ok r =>
  if full : t.complete = true then
    let sites := (List.range p.stmts.size).filter (CallReceipt.direct p)
    let found := (List.range p.stmts.size).filter fun i => (CallSites.resolve (r := r) ⟨ok,full⟩ i).isSome
    IO.println s!"{CallSites.version} {found.length} of {sites.length} function_call statements"
    require (found == sites) s!"evidence differs from the calls {found} {sites}"
    -- The calls that may count are proved to return, or none is.
    match CallCounted.counted (CallReceipt.collect ⟨ok,full⟩) with
    | none => IO.println s!"{CallCounted.version} open"
    | some ⟨mode,xs⟩ =>
      IO.println s!"{CallCounted.version} {xs.length} of {sites.length} proved to return"
      for x in xs do
        let _proof := x.evidence.sound
        -- A receipt with another result count for this callee has no evidence.
        require (CallCounted.width p x.site.callee mode == some x.site.results.length) "result count"
        let longer := {x.site.callee with rets := x.site.callee.rets ++ x.site.callee.params.map (·.2) ++ [0]}
        require (CallCounted.width p longer mode != some x.site.results.length) "changed result count"
    let [run] := runs | return
    if let some i := sites.find? fun i => ((t.stmts[i]?.bind (·.branches.head?)).any fun b => !b.refsOut.flatten.isEmpty) then
      forgeries p c t md i
    let trials : List Trial ← IO.ofExcept (Lean.fromJson? (← load run).1)
    for trial in trials do
      let mut image := Array.replicate 6144 (0 : Felt)
      for (a,x) in trial.cells do
        require (0 < a && a < image.size && x < PRIME) "invalid cell"
        image := image.setIfInBounds a (Felt.ofNat' x)
      for s in trial.calls do
        let some ⟨(f,args,xs),ev⟩ := CallSites.resolve (r := r) ⟨ok,full⟩ s.site
          | throw (IO.userError s!"no evidence at {s.site}")
        let u : Registers := ⟨s.pc,s.ap,s.fp⟩
        let look := fun (img : Array Felt) (n : Nat) (u : Registers) =>
          CallSites.observe p c t md r s.site f img rangeStart n u
        let some ⟨(a,w,v,vals),seen⟩ := look image s.steps u
          | throw (IO.userError s!"unverified call at {s.site}")
        let _proof := ev.seen seen
        let sizes ← IO.ofExcept (p.sizesOf f.rets)
        let some cells := (stackRef sizes.sum).eval (Automatic.memoryAt image) v
          | throw (IO.userError "missing result")
        let rets := CallSites.groups cells sizes
        let nested := (trial.calls.filter fun x => u.ap < x.ap && x.ap ≤ w.ap && x.steps < s.steps).length
        IO.println s!"call {s.site} function {p.funcs.findIdx (·.id == f.id)} steps {s.steps} nested {nested} {vals.map (·.map Fin.val)} → {rets.map (·.map Fin.val)}"
        if s.steps < 40 then
          require (args.length == vals.length && xs.length == rets.length) "arity"
          require ((look image (s.steps+1) u).isNone && (s.steps == 0 || (look image (s.steps-1) u).isNone)) "step count"
          require ((look image s.steps {u with fp := u.fp+1}).isNone && (look image s.steps {u with ap := u.ap+1}).isNone &&
            (look image s.steps {u with pc := u.pc+2}).isNone) "registers"
          for j in [u.ap, u.ap+1, a.pc, w.pc] do
            require ((look (image.modify j (· + 1)) s.steps u).isNone) s!"changed cell {j}"
  else throw (IO.userError "incomplete certificate")
