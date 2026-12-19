import HairyCairoChecker.Math.Coverage

/-! Cursor materialization at an actual instruction, with a checked
receipt on both producer routes and both supported releases. -/

open HairyCairoChecker HairyCairoChecker.Math HairyCairoChecker.Math.StoreCursor
open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.Math.StoreCursor MathStoreCursor

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError s!"[OBL-LF-REFINE] store_temp cursor: {msg}")

private def arg (n : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson n)])]

private def push (ty : Nat) : V1.Decl := ⟨"store_temp",[arg ty]⟩

private def out (y : Nat) : List V1.SBranch := [⟨none,[y]⟩]

-- The second store shifts the first result's reference. A second cursor
-- of the same width makes a nominal substitution physically plausible.
private def fixture (kind : String) : V1.Sierra :=
  { types := [(1,⟨kind,[]⟩), (2,⟨if kind == "Poseidon" then "System" else "Poseidon",[]⟩)],
    sizes := [(1,⟨1,true⟩), (2,⟨1,true⟩)],
    declared := [(1,[true,false,false,false]), (2,[true,false,false,false])],
    funcs := [⟨0,0,[(6,1),(7,2)],[1,2]⟩],
    libfuncs := [(3,push 1), (4,push 2)],
    stmts := #[.invoke 3 [6] (out 8), .invoke 4 [7] (out 7), .ret [8,7]] }

private def cert (target : V1.Upstream) : V1.Cert :=
  ⟨target, true, 3, [[[.deref ⟨.fp,-4⟩], [.deref ⟨.fp,-3⟩]]], [some 0], #[
    ⟨0,"store_temp",0,[⟨some 1,[stackRef 1]⟩],[]⟩,
    ⟨1,"store_temp",0,[⟨some 1,[stackRef 1]⟩],[]⟩,
    ⟨2,"return",0,[],[]⟩]⟩

private def casm (upstream : Option V1.Upstream) : V1.Casm :=
  ⟨upstream, #[5191102242953854976, 5191102247248822272, 2345108766317314046], []⟩

private def covered (rows : List Coverage.Row) (i : Nat) : Bool :=
  match rows[i]? with
  | some (.invoked _ "store_temp" (some v)) => v == "hc-math/store/v1"
  | _ => false

private def declaration (p : V1.Sierra) (q : Instance) : IO Unit := do
  let d := push 1
  for bad in [push 2, ⟨"rename", [arg 1]⟩, ⟨"store_temp", []⟩, ⟨"store_temp",[arg 1,arg 2]⟩,
      ⟨"store_temp", [Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", .num 1)]), ("Value",.num 0)]]⟩] do
    require (!decide (Declared p bad q)) "malformed or swapped type argument"
  for bad in [{p with types := (3,⟨q.kind,[]⟩) :: p.types},
      {p with types := (1,⟨"Bitwise",[]⟩) :: p.types},
      {p with types := [(1,⟨q.kind,[arg 2]⟩)]},
      {p with declared := []}, {p with declared := p.declared ++ p.declared},
      {p with sizes := [(1,⟨2,true⟩)]}, {p with sizes := [(1,⟨1,false⟩)]},
      {p with libfuncs := (5,push 1) :: p.libfuncs}] do
    require (!decide (Declared bad d q)) "aliased or inconsistent specialization"
  for bad in [[false,false,false,false],[true,true,false,false],[true,false,true,false],
      [true,false,false,true]] do
    require (!decide (Declared {p with declared := [(1,bad)]} d q)) "changed permissions"

private def endpoint (p : V1.Sierra) (s : Site) (r : V1.Report) (q : Instance) : IO Unit := do
  let change := fun i st => {p with stmts := p.stmts.set! i st}
  for bad in [change 0 (.invoke 4 [6] (out 8)), change 0 (.invoke 3 [7] (out 8)),
      change 0 (.invoke 3 [6] (out 10)), change 1 (.invoke 4 [8] (out 7)),
      change 1 (.invoke 4 [7] (out 8)), change 1 (.invoke 4 [7] [⟨some 0,[7]⟩]),
      change 1 (.invoke 4 [7] [⟨none,[7]⟩,⟨some 2,[7]⟩]),
      change 2 (.ret [7,8]), change 2 (.ret [8,8]), change 2 (.ret [7]),
      {p with funcs := [⟨0,0,[(6,1),(7,2)],[2,1]⟩]}] do
    require (!decide (Live bad s r q)) "skipped, replaced, duplicated or mistyped use"
  for bad in [r.envs.set! 0 (some [(6,[.deref ⟨.fp,-3⟩])]),
      r.envs.set! 1 (some [(8,stackRef 1),(6,stackRef 1)]),
      r.envs.set! 2 (some [(8,stackRef 1)]),r.envs.set! 2 none] do
    require (!decide (Live p s {r with envs := bad} q)) "stale reference or duplicate"
  let call := V1.Decl.mk "function_call"
    [Lean.Json.mkObj [("UserFunc", Lean.Json.mkObj [("id", .num 9)])]]
  let application := fun id => {p with
    stmts := p.stmts.set! 2 (.invoke 5 [8] (out 11)),
    libfuncs := (5,call) :: p.libfuncs, funcs := p.funcs ++ [⟨9,3,[(10,id)],[1]⟩]}
  require (decide (Live (application 1) s r q) && !decide (Live (application 2) s r q))
    "callee parameter substitution"

private def physical (p : V1.Sierra) (ctx : V1.ImplCtx) (s : Site) (r : V1.Report)
    (q : Instance) : IO Unit := do
  let c := s.image
  let t := s.cert
  let d := push 1
  for a in [Access.cell (.stack (-4)), .cell (.frame (-3)), .literal (.frame (-4)) 0,
      .indexed (-4) (-1)] do
    require (!decide (Placed p d ctx s r {q with access := a})) "altered source"
  for diff in [(1 : Int), -1, PRIME, -PRIME] do
    let bad := {c with bytecode := c.bytecode.set! 0 (c.bytecode[0]! + diff)}
    require (!decide (Placed p d ctx {s with image := bad} r q)) "altered signed instruction"
  let hint := {c with hints := [(0,["extra"])]}
  require (!decide (Placed p d ctx {s with image := hint} r q)) "instruction hint"
  for bad in [{t with complete := false}, {t with entries := [none]},
      {t with stmts := t.stmts.set! 1 {t.stmts[1]! with pc := 2}},
      {t with stmts := t.stmts.set! 0 {t.stmts[0]! with branches := [⟨some 0,[stackRef 1]⟩]}},
      {t with stmts := t.stmts.set! 0 {t.stmts[0]! with branches := [⟨some 1,[stackRef 2]⟩]}}] do
    require ((LocalStore.verify p c bad {}).toOption.isNone) "incorrect certificate"

private def machine : IO Unit := do
  let max := 2^64-1
  let ver := "hc-math/store/v1"
  for (a,b,delta) in [(Access.cell (.frame (-32768)), max,0), (.cell (.stack (-1)),0,0),
      (.literal (.frame 32767) max,0,max), (.literal (.stack (-32768)) 71,max-71,71),
      (.indexed 32767 (-32768),max,0), (.indexed (-3) (-17),42,1)] do
    let q : Instance := ⟨3,1,"System",6,8,a⟩
    let x := Felt.ofNat' (b+delta)
    let xs := [(1,[x])]
    let e := MathStore.answer 1 [x]
    let ok := check ver q b delta xs
    require (ok e start (finish a) 1 && image a b delta start.ap == some x) "legal materialization"
    for bad in [{e with branch := 1}, {e with outputs := [(2,[x])]}, {e with outputs := xs ++ xs},
        {e with writes := []}, {e with advance := 0}, {e with steps := width a+1}] do
      require (!ok bad start (finish a) 1) "wrong branch, packet, write, growth or cost"
    require (!ok e start {(finish a) with pc := 0} 1 && !ok e start {(finish a) with ap := start.ap} 1 &&
      !ok e start {(finish a) with fp := 0} 1 && !ok e start (finish a) 0) "wrong machine exit"
    require (!check ver q b delta [(2,[x])] e start (finish a) 1 &&
      !check "other" q b delta xs e start (finish a) 1) "nominal input or version"
    require (!check ver q (2^64-delta) delta [(1,[Felt.ofNat' (2^64)])]
      (MathStore.answer 1 [Felt.ofNat' (2^64)]) start (finish a) 1) "address wrap"
  for bad in [Access.cell (.stack 0), .cell (.frame (-1)), .cell (.frame (-2)),
      .cell (.frame 32768), .literal (.stack (-32769)) 0, .literal (.stack (-5)) (2^64),
      .indexed (-3) 0] do
    require (!decide (Fits bad)) "invalid displacement or alias"
  require (!decide (Admitted (.literal (.frame 1) 2) 0 1) &&
    !decide (Admitted (.cell (.stack (-1))) 0 1)) "incorrect displacement"

private def synthetic (target : V1.Upstream) (upstream : Option V1.Upstream) (kind : String) :
    IO Unit := do
  let c := casm upstream
  let t := cert target
  let p := fixture kind
  let checked ← IO.ofExcept (LocalStore.verify p c t {})
  let rows := Coverage.rows p c t {} (some checked)
  let unchecked := Coverage.rows p c t {}
  require (covered rows 0 && covered rows 1 && !covered unchecked 0 && !covered unchecked 1)
    "complete proof or unchecked fallback"
  let s : Site := ⟨c,t,0,[6],out 8⟩
  let receipt : LocalStore.Bound p (some s) := ⟨s,rfl,{},checked⟩
  let ctx := V1.implCtx {} c t 0
  let some selected := resolve p (push 1) ctx receipt | throw (IO.userError "no cursor proof")
  let q := selected.val
  require (q == ⟨3,1,kind,6,8,.cell (.frame (-4))⟩) "selected wrong operation or access"
  let changed := {p with stmts := p.stmts.set! 0 (.invoke 4 [6] (out 8))}
  let stillPhysical ← IO.ofExcept (LocalStore.verify changed c t {})
  require (!covered (Coverage.rows changed c t {} (some stillPhysical)) 0) "same-width nominal swap"
  declaration p q
  endpoint p s checked.val q
  physical p ctx s checked.val q

/-- Independent list prevents type drops or additions on either route. -/
def main : IO Unit := do
  let kinds := ["System", "SegmentArena", "Poseidon", "Pedersen", "Bitwise", "RangeCheck96",
    "AddMod", "MulMod", "EcOp"]
  require (names == kinds) "cursor inventory"
  for bad in ["RangeCheck","BuiltinCosts","GasBuiltin","U96Guarantee","EcPoint","felt252"] do
    require (!applies (fixture bad) (push 1)) "unrelated type admitted"
  machine
  for target in [V1.Upstream.cairo219, .cairo222] do
    for upstream in [some target, none] do
      for kind in kinds do synthetic target upstream kind
  IO.println "store_temp cursor checks passed on 9 builtin kinds, 2 releases and 2 producer routes"
