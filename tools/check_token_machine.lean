import HairyCairoChecker.TokenMachine

open HairyCairoChecker.TokenTrace HairyCairoSpec.Host.Token

private structure Batch where
  keys : Keys
  answers : List (List Nat)
  base : Program
  opt : Program
  pairs : List Pair
  deriving Lean.FromJson

private def require (ok : Bool) (msg : String) : Except String Unit := do
  unless ok do throw msg

private def check (b : Batch) : Except String Nat := do
  require (b.pairs.length == 47 && b.base.words.size == 8604 && b.opt.words.size == 8234) "scope"
  for p in [b.base,b.opt] do
    require (p.entries.length == 19 && (p.entries.map (·.name)).eraseDups.length == 19 &&
      (p.entries.map (·.selector)).eraseDups.length == 19 &&
      p.entries.all (fun e => b.pairs.any (fun x => x.request.c.name == e.name))) "selector coverage"
  let ⟨_,_proof⟩ ← history b.keys b.answers b.base b.opt ERC20.empty b.pairs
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
  let [path] := args | throw (IO.userError "expected machine batch")
  let b : Batch ← IO.ofExcept (Lean.fromJson? (← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))))
  let n ← IO.ofExcept (check b)
  let left := (b.pairs.map (·.ref.steps)).sum
  let right := (b.pairs.map (·.opt.steps)).sum
  IO.println s!"ERC20 class replay, 47 paired calls through RET, {left} and {right} steps, {n} rejected mutations"
