import HairyCairoChecker.TokenDecimals
import HairyCairoChecker.TokenFamily

open HairyCairoChecker.TokenTrace HairyCairoSpec.Host.Token

private structure Batch where
  keys : Keys
  answers : List (List Nat)
  base : Program
  opt : Program
  families : List (String × Pair)
  pairs : List Pair
  deriving Lean.FromJson

private def require (ok : Bool) (msg : String) : Except String Unit := do
  unless ok do throw msg

private def checkDecimals (layout : Decimals.Layout) (p : Program) : Except String Nat := do
  if h : Decimals.accepts layout p then
    have _proof := Decimals.preservation h
    let some e := p.entries.find? (·.name == "decimals") | throw "missing decimals"
    let others := p.entries.filter (·.name != "decimals")
    for bad in [{e with offset := e.offset+1},{e with selector := e.selector+1},
                {e with builtins := []},{e with name := "other"}] do
      require (!Decimals.accepts layout {p with entries := bad :: others}) "decimals dispatch"
    require (!Decimals.accepts layout {p with entries := e :: p.entries}) "duplicate selector"
    let mut rejected := 0
    -- Include immediates, the alternative gas arm and the return word.
    for i in [e.offset:e.offset + 42] do
      let words := p.words.modify i (·+1)
      if !Decimals.accepts layout {p with words} then rejected := rejected+1
    require (rejected == (match layout with | .stock => 29 | .optimized => 25)) s!"word scope {rejected}"
    return rejected+5
  else throw "decimals theorem does not apply"

private def check (b : Batch) : Except String Nat := do
  require (b.pairs.length == 47 && b.base.words.size == 8604 && b.opt.words.size == 8234) "scope"
  for p in [b.base,b.opt] do
    require (p.entries.length == 19 && (p.entries.map (·.name)).eraseDups.length == 19 &&
      (p.entries.map (·.selector)).eraseDups.length == 19 &&
      p.entries.all (fun e => b.pairs.any (fun x => x.request.c.name == e.name))) "selector coverage"
  let mut covered := []
  for (kind,q) in b.families do
    let c := q.request.c
    let a : Family.Scenario ← match kind,c.name,c.args with
      | "base","balance_of",[x] => pure (.balance x)
      | "base","transfer",[_,0,1] => pure .insufficient
      | "base","transfer",[x,_,_] => pure (.sweep x)
      | "high","transfer",[x,_,_] => pure (.send x)
      | "low","transfer",[x,_,_] => pure (.sendLow x)
      | _,_,_ => throw "scenario"
    covered := (c.t,a) :: covered
    for (p,w) in [(b.base,q.ref),(b.opt,q.opt)] do
      let ⟨_family⟩ ← Family.check b.answers p b.keys c.t a w
      for bad in [{w with steps := w.steps-1}, {w with tail := w.tail.setIfInBounds 2 0},
          {w with tail := w.tail.setIfInBounds (2048+3*q.request.ped) (2^128)}] do
        require (Family.check b.answers p b.keys c.t a bad).toOption.isNone "symbolic forgery"
  for a in [(12345,Family.Scenario.balance 11),(12345,.balance 22),(12346,.balance 22),
            (12345,.sweep 11),(12345,.sweep 22),(12345,.sendLow 11),(12345,.sendLow 22),
            (12345,.send 11),(12345,.send 22),(12345,.insufficient)] do
    require (covered.contains a) "missing symbolic scenario"
  let baseTests ← checkDecimals .stock b.base
  let optTests ← checkDecimals .optimized b.opt
  require (baseTests + optTests == 64) "missing open-input checks"
  let ⟨out,_cpu,sync⟩ ← checkedHistory b.keys b.answers b.base b.opt ERC20.empty b.pairs
  have _allCells := sync.committed
  have _owner := sync.modelCell (t := 12345) (p := b.keys.owner) (by decide) (by simp [locations])
  require (out.2.events.length == 22) "event rollback"
  for keys in [{b.keys with pending := b.keys.owner},{b.keys with supply := 2^251-1}] do
    let .error "overlapping or invalid token layout" :=
      checkedHistory keys b.answers b.base b.opt ERC20.empty b.pairs
      | throw "invalid layout accepted"
  let mut tests := 0
  for x in b.pairs do
    for (p,w) in [(b.base,x.ref),(b.opt,x.opt)] do
      let r := x.request
      let some e := p.entries.find? (fun z => z.name == r.c.name) | throw "missing entry"
      let wrongEntry := {p with entries := [{e with offset := p.words.size}]}
      let wrongWord := {p with words := p.words.setIfInBounds e.offset (2^64-1)}
      let badRange := {w with tail := w.tail.setIfInBounds (2048+3*r.ped) (2^128)}
      let badGas := {w with tail := w.tail.setIfInBounds e.builtins.length 1}
      for (program,req,data) in [(wrongEntry,r,w), (wrongWord,r,w), (p,r,badRange), (p,r,badGas),
          (p,r,{w with steps := w.steps-1}), (p,r,{w with steps := w.steps+1}),
          (p,{r with gas := r.gas+1},w), (p,{r with c := {r.c with ok := !r.c.ok}},w),
          (p,{r with c := {r.c with output := r.c.output ++ [1]}},w)] do
        require (verify b.answers program req data).isNone s!"{r.c.name} accepted mutation {tests}"
        tests := tests + 1
      if r.ped + r.pose > 0 then
        require (verify [] p r w).isNone "missing builtin answer"
        tests := tests + 1
      if !r.before.isEmpty then
        require (verify b.answers p {r with before := r.before.modify 0 (·+1)} w).isNone "wrong syscall gas"
        tests := tests + 1
  return tests

def main (args : List String) : IO Unit := do
  let path :: extra := args | throw (IO.userError "expected machine batch")
  let b : Batch ← IO.ofExcept (Lean.fromJson? (← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))))
  let n ← IO.ofExcept (check b)
  IO.println "ERC20 decimals, both layouts checked, 64 rejected dispatch and word mutations"
  IO.println s!"ERC20 symbolic CPU constructions {2*b.families.length}, rejected {6*b.families.length} mutations"
  match extra with
  | [] => pure ()
  | [preset,component] =>
    let root ← IO.FS.readFile preset
    let token ← IO.FS.readFile component
    for (layout,p) in [(Decimals.Layout.stock,b.base),(.optimized,b.opt)] do
      if h : Decimals.bound root token layout p then
        have _theorem := Decimals.getter h
        for (r,t) in [(root ++ " ",token), (root,token.replace "u8 = 18;" "u8 = 19;"),
            (root,token.replace "ERC20Metadata::decimals(self)" "0"),
            (root.replace "DefaultConfig" "OtherConfig",token)] do
          if Decimals.bound r t layout p then throw (IO.userError "altered Cairo getter accepted")
      else throw (IO.userError "getter source or class mismatch")
    IO.println "Pinned Cairo getter checked against both images, eight source mutations rejected"
  | _ => throw (IO.userError "expected both preset and component")
  let left := (b.pairs.map (·.ref.steps)).sum
  let right := (b.pairs.map (·.opt.steps)).sum
  IO.println s!"ERC20 class replay, 47 paired calls through RET, {left} and {right} steps, {n} rejected mutations"
