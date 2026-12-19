import HairyCairoChecker.Math.Coverage
import HairyCairoChecker.SierraCasm.AutomaticRun

/-! Check the signed code words, control links and full CPU effects. -/

open HairyCairoChecker HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Math.Jump
open HairyCairoSpec.Refine HairyCairoSpec.Refine.MathJump
open HairyCairoChecker.Math.Jump

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError s!"[OBL-LF-REFINE] jump: {msg}")

private def empty : V1.Sierra := {types := [], libfuncs := [], stmts := #[], funcs := [], sizes := []}

private def context (words : List Int) : V1.ImplCtx :=
  {align := 0, outs := [[]], code := fun _ => words}

private def dJump : V1.Decl := ⟨"jump",[]⟩

private def execute (pc target : Nat) : IO Unit := do
  let pos : Edge := ⟨pc,pc+2,target⟩
  let some c := Impl.jump.build pos.displacement [] | throw (IO.userError "jump builder refused")
  let ws := wordsOf c.code
  let ctx := context (ws ++ [97])
  let start : Registers := ⟨pc,12,10⟩
  let expected : Registers := ⟨target,12,10⟩
  let claim := check version dJump ctx pos [] answer start
  let classified := fun d q path =>
    (HairyCairoChecker.Math.Coverage.classify empty d q (some path)).map Subtype.val
  require (empty.implFor dJump ctx == some .jump && classified dJump ctx pos == some version &&
    claim expected 1 && !claim expected 0 && !claim expected 2) "claim, placement or step count"
  require ((HairyCairoChecker.Math.Coverage.classify empty dJump ctx).isNone) "missing placement"
  require (Executable.run ⟨fun _ => none, 0⟩ 0 .jump [] == some (0, [])) "evaluator"
  require (c.size == 2 && ws.length == 2 && ws[1]? == some ((target : Int)-pc) &&
    c.rcBase.isNone && c.rcUses == 0 && Impl.jump.build pos.displacement [[]] == none) "unexpected layout"
  let mem : Memory := fun a =>
    if pc ≤ a && a < pc + ws.length then ws[a-pc]?.map Felt.ofInt else some 0
  let some t := V1.Automatic.hop mem start | throw (IO.userError "actual VM instruction refused")
  require (t.val == expected) "wrong PC, AP or FP"
  for j in [:ws.length] do
    for delta in [(1 : Int), PRIME, -PRIME] do
      let wrong := ws.set j (ws[j]!+delta)
      require ((classified dJump (context wrong) pos).isNone) "changed instruction word"
  require ((classified dJump (context (ws.take 1)) pos).isNone) "missing immediate"
  require ((classified dJump {ctx with outs := []} pos).isNone &&
    (classified dJump ctx {pos with next := pos.next + 1}).isNone &&
    (classified dJump ctx {pos with pc := PRIME}).isNone) "bad placement or missing branch"
  for bad in [{expected with pc := expected.pc+1}, {expected with ap := expected.ap+1},
      {expected with fp := 9}] do require (!claim bad 1) "bad registers"
  require (!check "hc-math/jump/v0" dJump ctx pos [] answer start expected 1 &&
    !check version dJump ctx pos [[]] answer start expected 1 &&
    !check version dJump ctx pos [] ⟨1,[]⟩ start expected 1 &&
    !check version dJump ctx pos [] ⟨0,[[]]⟩ start expected 1) "inputs, output or version"
  for bad in [{dJump with args := [.null]}, ⟨"finalize_locals",[]⟩, ⟨"jump_rel",[]⟩] do
    require ((classified bad ctx pos).isNone) "bad declaration"

private def physical : IO Unit := do
  for (pc,target) in [(0,2),(0,1000),(5,0),(7,6),(10,3),(109,9999),(99,0),
      (2^64-2,0),(0,2^64-1)] do execute pc target
  for (pc,target) in [(0,0),(0,1),(13,13),(13,14),(0,2^64),(2^64-1,0)] do
    let pos : Edge := ⟨pc,pc+2,target⟩
    let ctx := context (wordsOf (fragment pos.displacement).code)
    require (!decide (Located dJump ctx pos)) "jump into its own instruction or outside address space"

private def rows : IO Unit := do
  let d := dJump
  let k := 0
  let dest := some 2
  let some c := Impl.jump.build 3 [] | throw (IO.userError "row builder refused")
  let code := (wordsOf c.code ++ [85,86,87,88]).toArray
  let br : V1.SBranch := ⟨dest,[]⟩
  let first : V1.CStmt := ⟨0,Impl.jump.certName,k,[⟨some k,[]⟩],[]⟩
  let after : V1.CStmt := ⟨c.size,"return",0,[],[]⟩
  let last := {after with pc := 3}
  let cert : V1.Cert := ⟨.cairo222,true,code.size,[],[],#[first,after,last]⟩
  let result := fun (args : List Nat) (bs : List V1.SBranch) (t : V1.Cert) (words : Array Int) =>
    let p := {empty with libfuncs := [(1,d)], stmts := #[.invoke 1 args bs,.ret [],.ret []]}
    match HairyCairoChecker.Math.Coverage.rows p ⟨none,words,[]⟩ t {} with
    | [.invoked 1 name (some v),.returned,.returned] => name == d.generic && v == version
    | _ => false
  require (result [] [br] cert code) "valid invocation row refused"
  for bs in [[], [br,br], [{br with results := [1]}], [⟨some 3,[]⟩],
      [⟨none, []⟩]] do
    require (!result [] bs cert code) "bad branch"
  require (!result [1] [br] cert code) "bad inputs"
  for changed in [{first with impl := "uncertified"}, {first with branches := []},
      {first with branches := [⟨some (k+1),[]⟩]}, {first with branches := [⟨none,[]⟩]},
      {first with hints := [(0,"changed")]}, {first with branches := [⟨some k,[[]]⟩]}] do
    require (!result [] [br] {cert with stmts := #[changed,after,last]} code) "bad metadata"
  for t in [{cert with stmts := #[]}, {cert with codeSize := 0},
      {cert with stmts := #[first,{after with pc := c.size+1},last]}] do
    require (!result [] [br] t code) "bad positions"
  require (!result [] [br] {cert with stmts := #[first,after,{last with pc := 4}]} code)
    "stale displacement"
  require (!result [] [br] cert (code.set! 1 18)) "changed immediate"

private def profile (folder : String) (jumps alignments : Nat) : IO Unit := do
  let mut count := (0,0)
  for entry in ← System.FilePath.readDir folder do
    let file := entry.path / "program.sierra.json"
    unless ← file.pathExists do continue
    let p ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file) >>= V1.Sierra.parse)
    for stmt in p.stmts do
      let .invoke lf args brs := stmt | continue
      let some d := p.libfuncs.lookup lf | throw (IO.userError "missing declaration")
      unless d.generic == "jump" || d.generic == "branch_align" do continue
      let [br] := brs | throw (IO.userError "control arity")
      require (d.args.isEmpty && args.isEmpty && br.results.isEmpty &&
        br.target.isSome == (d.generic == "jump") && br.target.all (· < p.stmts.size))
        "invalid control declaration or continuation"
      count := if br.target.isSome then (count.1+1,count.2) else (count.1,count.2+1)
  require (count == (jumps,alignments)) "changed pinned invocation counts"
  IO.println s!"{version} checked {count.1} jump declarations at their uses and distinguished {count.2} fallthrough alignments in {folder}."

/-- Exercise agreement with the VM instruction decoder, including backwards branches. -/
def main (args : List String) : IO Unit := do
  require (args.isEmpty || args == ["--require-latest"]) "expected --require-latest or no option"
  physical
  rows
  profile "../conformance/corpus" 439 2470
  let latest := "../build/targets/2.22.0/corpus"
  if args == ["--require-latest"] || (← System.FilePath.pathExists latest) then
    profile latest 414 2420
