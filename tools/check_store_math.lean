import HairyCairoChecker.Math.Coverage
import HairyCairoChecker.SierraCasm.AutomaticRun

/-! Shape, declaration and concrete memory controls on the pinned store operations. -/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Math.Store HairyCairoSpec.Refine
open HairyCairoChecker HairyCairoChecker.Math.Store
open HairyCairoSpec.Refine.TypedFlow

private def failure (message : String) : IO.Error :=
  IO.userError s!"[OBL-LF-REFINE] store_temp: {message}"

private def require (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (failure label)

private def ctx : V1.ImplCtx := { align := 0, outs := [], code := fun _ => [] }

private def typeId (i : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson i)])]

private def decl (id : Nat) : V1.Decl := ⟨"store_temp", [typeId id]⟩

private def sample : Cell → Felt
  | .positive lo _ _ _ | .nonpositive lo _ _ _ => Felt.ofInt lo
  | .bit | .zero => 0
  | _ => 1

private def program (ts : List (Nat × V1.Decl)) : V1.Sierra :=
  { types := ts, libfuncs := [], stmts := #[], funcs := []
    sizes := Sierra.typeSizes (ts.map fun (i,t) => ⟨i, t.generic, t.args.map V1.typeArgOf⟩) }

private def tag (id : Nat) := Lean.Json.mkObj [
  ("UserType", Lean.Json.mkObj [("id", Lean.toJson [id])])]

private def layout : List (Nat × V1.Decl) :=
  [(21, ⟨"RangeCheck", []⟩), (33, ⟨"GasBuiltin", []⟩), (44, ⟨"u8", []⟩),
   (50, ⟨"Struct", [tag 18, typeId 21, typeId 44]⟩), (70, ⟨"Struct", [tag 19]⟩),
   (71, ⟨"NonZero", [typeId 44]⟩), (72, ⟨"Struct", [tag 20, typeId 50, typeId 71]⟩),
   (73, ⟨"BoundedIntGuarantee", []⟩), (74, ⟨"U128MulGuarantee", []⟩)]

private def positive (p : V1.Sierra) (id : Nat) (xs : List Felt) : IO Unit := do
  let e : Effect Felt := ⟨0, [(id,xs)], xs, xs.length, xs.length⟩
  let d := decl id
  let args := [(id,xs)]
  let some k := resolve p d | throw (failure s!"missing specialization {id}")
  require "wrong nominal type or width" (k.id == id && k.ty.cells.length == xs.length)
  require "wrong accepted result" (check version p d args e)
  let some r := V1.Automatic.ruleFor p d .storeTemp | throw (failure "missing rule")
  require "automatic correspondence" (r.eval [xs] == (0,[xs]))
  require "executable correspondence"
    (Executable.run ⟨fun _ => none, 100⟩ 7 .storeTemp [xs] == some (0, [xs]))
  require "wrong rules version" (!check "hc-math/store/v0" p d args e)
  let badEffects := [{e with branch := 1}, {e with outputs := []}, {e with outputs := args ++ args},
      {e with outputs := [(id+1,xs)]}, {e with writes := xs ++ [0]}, {e with advance := e.advance+1},
      {e with steps := e.steps+1}]
  for bad in badEffects do require "accepted changed effect" (!check version p d args bad)
  for bad in [[], args ++ args, [(id+1,xs)], [(id,xs ++ [0])]] do
    require "accepted changed input" ((predict p d bad).isNone)
  if xs.length > 1 then
    require "swapped stack cells" (!check version p d args {e with writes := xs.reverse})
    require "swapped output" (!check version p d args {e with outputs := [(id, xs.reverse)]})

private def controls : IO Unit := do
  let p := program layout
  for (id,xs) in [(21,[93]), (33,[2^64 - 1]), (44,[255]), (50,[83, 255]), (70,[]), (71,[1]),
                        (72,[75,2,1])] do positive p id xs
  for (id,xs) in [(33,[2^64]), (44,[256]), (71,[0]), (50,[17,256]), (72,[2,3,0])] do
    require "out-of-domain value" ((predict p (decl id) [(id,xs)]).isNone)
  for t in [0, 73, 74, 2^64] do require "unsupported type" (resolve p (decl t)).isNone
  for d in [V1.Decl.mk "rename" [typeId 21], ⟨"store_temp", []⟩,
      ⟨"store_temp", [typeId 21,typeId 44]⟩, ⟨"store_temp", [.null]⟩,
      ⟨"store_temp", [(typeId 44).setObjVal! "UserType" .null]⟩] do
    require "malformed store" (resolve p d).isNone
  let wrong := [true,true,true,false]
  let linear := [true,false,false,false]
  for bad in [{p with types := (44, ⟨"i8",[]⟩) :: layout}, {p with types := layout.drop 1},
      {p with declared := [(72, wrong)]}, {p with declared := [(21, wrong)]},
      {p with declared := [(72, linear), (72, wrong)]}, {p with declared := [(44, linear)]},
      {p with declared := [(72,[false,false,false,false])]}, {p with declared := [(72,[true,false,false,true])]},
      {p with sizes := (72, ⟨4,true⟩) :: p.sizes}, {p with sizes := p.sizes.map fun (i,s) =>
        (i, if i == 72 || i == 44 then {s with storable := false} else s)},
      program (layout ++ [(8, ⟨"u8",[]⟩)]),
      program (layout ++ [(8, ⟨"Struct",[tag 18, typeId 21, typeId 44]⟩)])] do
    require "type identity, permission or size changed" (resolve bad (decl 72)).isNone
  positive {p with declared := [(21,linear), (50,linear), (72,linear)]} 72 [150,11,2]
  let shape : Shape := ⟨44,1,true,false⟩
  for bad in [{shape with storable := false}, {shape with zeroSized := true}] do
    require "independent storage predicate" ((run bad [(44,[1])]).isNone)

private def frames : IO Unit := do
  require "signed offset boundary" ((MathStore.instruction 32768).valid && !(MathStore.instruction 32769).valid)
  for n in [0,1,2,3,4,5,6,7,14,32,64,129] do
    let xs := (List.range n).map fun (i : Nat) => Felt.ofInt (17 * (i : Int) - 129)
    let rs := [stackRef n]
    let some c := Impl.storeTemp.build 1000 rs | throw (failure "missing built fragment")
    let mem := MathStore.image xs
    let start := MathStore.state n 0
    require "builder and arguments" (c == MathStore.fragment n && c.size == n &&
      evalRefs mem start rs == some [xs] && c.rcUses == 0 && c.rcBase.isNone)
    let mut regs := start
    for j in List.range n do
      require "write location" (mem regs.ap == xs[j]?)
      let wrong := fun i => if i == regs.ap then (mem i).map (· + 1) else mem i
      require "wrong destination admitted" (V1.Automatic.hop wrong regs).isNone
      let some step := V1.Automatic.hop mem regs | throw (failure "VM step refused")
      regs := step.val
      require "register update" (regs == MathStore.state n (j+1))
    require "exit and result" (regs.pc == n && regs.ap == start.ap + n && regs.fp == start.fp &&
      evalRefs mem regs rs == some [xs])

private def profile (folder : String) (expectedDecls expectedSites expectedCovered successes cursorSites : Nat) : IO Unit := do
  let mut programs := 0
  let mut decls := 0
  let mut covered := 0
  let mut resultDecls := 0
  let mut cursorDecls := 0
  let mut cursorCalls := 0
  let mut resultCalls := 0
  let mut calls := 0
  let mut ok := 0
  let mut widths := []
  for f in ← System.FilePath.readDir folder do
    let path := f.path / "program.sierra.json"
    if !(← path.pathExists) then continue
    programs := programs + 1
    let p ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path) >>= V1.Sierra.parse)
    for (id,d) in p.libfuncs do
      if d.generic != "store_temp" then continue
      let sites := p.stmts.foldl (fun a st => match st with
        | .invoke lf _ _ => if lf == id then a + 1 else a
        | _ => a) 0
      decls := decls + 1
      calls := calls + sites
      let rule := (HairyCairoChecker.Math.Coverage.classify p d ctx).map Subtype.val
      let special := HairyCairoChecker.Math.StoreResult.resolve p d
      let some k := resolve p d | do
        let some r := special | do
          require "no fallback when the concrete specialization is missing" rule.isNone
          continue
        require "physical result store" (rule == some version && p.implFor d ctx == some .storeTemp)
        resultDecls := resultDecls + 1
        resultCalls := resultCalls + sites
        for xs in [[0,0,42],[0,17,42],[1,8,9]] do
          require "physical result missing an arm" (HairyCairoChecker.Math.StoreResult.check
            version p d [(r.id,xs)] (MathStore.answer r.id xs))
        continue
      require "result entered ordinary store" special.isNone
      -- Typed cursor pointers resolve as opaque handles, but the classifier must
      -- keep them on the receipt-bound cursor rule and never award this one.
      if HairyCairoChecker.Math.StoreCursor.applies p d then
        require "cursor store without its receipt" rule.isNone
        cursorDecls := cursorDecls + 1
        cursorCalls := cursorCalls + sites
      else
        require "wrong concrete rule version" (rule == some version)
        covered := covered + 1
        ok := ok + sites
      unless widths.contains k.ty.cells.length do widths := k.ty.cells.length :: widths
      let xs ← match k.ty with
        | .variant _ bits => do
          require "unreviewed variant width" (bits == 32)
          let valid : List (List Felt) := [[5,0,0], [5,0,2^32-1], [3,0,1], [3,2^32-1,0], [1,0,0]]
          for value in valid do
            require "valid enum store" (check version p d [(k.id,value)] (MathStore.answer k.id value))
          for value in [[0,0,0],[5,1,0],[5,0,2^32],[3,2^32,1],[1,0,1],[1,1,0]] do
            require "invalid enum selector, padding or width" ((predict p d [(k.id,value)]).isNone)
          pure [5,0,42]
        | _ => pure (k.ty.cells.map sample)
      require s!"{path} mismatched store selection" (p.implFor d ctx == some .storeTemp)
      require s!"{path} failed positive input at {id}" (check version p d [(k.id,xs)] (MathStore.answer k.id xs))
      require s!"{path} accepted a different input type at {id}"
        (!(check version p d [(k.id+1,xs)] (MathStore.answer k.id xs)))
  require "corpus count" (programs == 100 && decls == expectedDecls && calls == expectedSites)
  require s!"resolution count {covered} declarations, {ok} sites" (covered == expectedCovered && ok == successes)
  require s!"cursor pointer count {cursorDecls} declarations, {cursorCalls} sites"
    (cursorDecls == 52 && cursorCalls == cursorSites)
  require "physical result count" (resultDecls == 21 && resultCalls == 146)
  IO.println s!"{version} single-field result in {folder}: {resultDecls} declarations, {resultCalls} invocations"
  IO.println s!"{version} ordinary in {folder}: {programs} programs, {covered}/{decls} declarations, {ok}/{calls} invocations, widths {widths}"

/-- Check both profiles if the second corpus is available or required. -/
def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--require-latest"] do throw (failure "invalid arguments")
  controls
  frames
  profile "../conformance/corpus" 1017 7931 557 5587 693
  let latest := "../build/targets/2.22.0/corpus"
  if args == ["--require-latest"] || (← System.FilePath.pathExists latest) then profile latest 1011 7870 556 5583 671
