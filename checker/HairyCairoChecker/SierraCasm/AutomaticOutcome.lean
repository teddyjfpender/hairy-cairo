import HairyCairoChecker.SierraCasm.Automatic
import HairyCairoChecker.SierraCasm.Keccak
import HairyCairoChecker.SierraCasm.Recorded
import HairyCairoSpec.Refine.AutomaticOutcomeMatch

/-! # Certified arithmetic outcomes

This policy checks the one-element panic helper as a terminal allocation.
A caller can forward the result, wrap a panic tuple, or match a nested
result with an exact failure continuation. No array type enters the
ordinary type environment.
-/

namespace HairyCairoChecker.V1.AutomaticOutcome

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow

private def reject {α : Type} (i : Nat) (reason : String) : Except String α :=
  .error s!"OBL-AUTO-OUTCOME: statement {i}: {reason}"

-- Concrete UserType ids of core::panics::PanicResult<(T,)> in both pinned
-- releases. Check the success tuple against the very same T.
private def resultTag (p : Sierra) (t : Nat) : Option (List Nat) := do
  if plainType p t "u32" then
    return [3312682938,806230876,2089360932,2994379634,832942750,2503675423,3437472202,61571115]
  if plainType p t "u64" then
    return [3969743382,3544830239,2759806925,1208203740,1135699262,1974466481,3934784731,32392991]
  if plainType p t "u128" then
    return [938926249,2720819133,2261374497,1894482614,431649072,1096303158,3428861517,49427478]
  guard (Automatic.pairId p == some t)
  return [30477868,3404106661,975814687,1335476931,1169069601,2874068884,3942277235,47072082]

private structure Nested where
  params : List Nat
  tags : List (Nat × List Nat)
  arguments : List (Nat × List Nat) := []
  ordinary : Option (List Nat × Nat × Ty) := none
  cleanup : List (Nat × Ty) := []
  auxiliary : Option (Nat × Nat) := none

-- Shared return ids alone do not make calls terminal. The next match must
-- check both continuations, including a saved value on failure.
private def signedByteTag :=
  [2707024559,3658554673,2099796793,399263506,3515728602,3283997067,1208552017,28853909]

private def signedWideTag :=
  [1141989965,1454152849,814693967,97690612,2097875893,3591655960,3366428408,21697172]

private def tupleTag :=
  [1380714691,777545161,640624565,3564344830,2506258596,2515665124,462026948,49159723]

-- The exact user tag and ordered members determine a unique nominal type.
private def nominal (p : Sierra) (kind : String) (tag members : List Nat) (width : Nat) :
    Option Nat := do
  let [(id, _)] := p.types.filter fun (_, d) =>
    Automatic.userId d == some tag && Automatic.members d kind == some members | none
  guard (p.typeSize id == some width && (Automatic.domain p id).isSome)
  return id

private def coreBool (p : Sierra) : Option Nat := do
  let unit ← nominal p "Struct" tupleTag [] 0
  nominal p "Enum"
    [813480306,3301943960,3129481326,2959812592,2420049613,1538456759,1268401617,52989273] [unit,unit] 1

-- The wide profile includes a unary polynomial and a binary signed
-- product. Its guarantee is linear and never a saved cleanup value.
private def sharedSigned (p : Sierra) (id : Nat) : Option Nested := do
  let tag ← Automatic.userId (← p.types.lookup id)
  let wide := tag == signedWideTag
  guard (wide || tag == signedByteTag)
  let word ← Automatic.uniqueType p (if wide then "i128" else "i8") typeArg []
  let rc ← Automatic.uniqueType p "RangeCheck" typeArg []
  let entries := p.funcs.filter fun f => f.rets.contains id
  guard (entries.all fun f => f.rets == [rc,id])
  let args := entries.map fun f => f.params.map Prod.snd
  -- Signed 128-bit multiplication may be a separate entry or fully
  -- inlined. The unary function and closed entry must still be present.
  let required := if wide then [[rc],[rc,word]] else [[rc],[rc,word,word]]
  let permitted := if wide then [rc,word,word] :: required else required
  guard (required.all args.contains && args.all permitted.contains && args.eraseDups.length == args.length)
  if !wide then return { params := [word], tags := [(word,tag)] }
  let tuple ← nominal p "Struct" tupleTag [word] 1
  discard <| coreBool p
  let token ← Automatic.productToken p
  guard (Automatic.propertiesMatch p token && Automatic.domain p token == none)
  return {
    params := [word]
    tags := [(word,tag)]
    cleanup := [(word,scalar (.signed 128)),(tuple,.mk (some tuple) [.signed 128])] }

-- Three calls with a common panic result. Both the tuple retained after
-- the first call and the scalar retained after addition are droppable.
private def sharedVariant (p : Sierra) (id : Nat) : Option Nested := do
  let shape ← Automatic.variantLayout p
  let word ← Automatic.uniqueType p "u32" typeArg []
  let tuple ← nominal p "Struct" tupleTag [word] 1
  let rc ← Automatic.uniqueType p "RangeCheck" typeArg []
  let tag ← resultTag p word
  guard (Automatic.userId (← p.types.lookup id) == some tag)
  let entries := p.funcs.filter (·.rets.contains id)
  let params := entries.map fun f => f.params.map Prod.snd
  guard (entries.all (·.rets == [rc,id]) && params.length == 2 &&
    params.contains [rc,shape.id] && params.contains [rc])
  return {
    params := [shape.id]
    tags := [(word,tag)]
    cleanup := [(word,scalar (.word 32)),(tuple,.mk (some tuple) [.word 32])] }

private def point64 (p : Sierra) (i : Nat) : Option Nat :=
  nominal p "Struct"
    [3938268555,299611535,1433963054,2165797102,3867172315,4000178244,1763542939,18287334] [i,i] 2

-- The option result and the caller's scalar come from one nominal u64.
-- A saved scalar has no aggregate tag. Keep its exact declaration id.
private def optionPoint (p : Sierra) : Option Nested := do
  let i ← Automatic.uniqueType p "i64" typeArg []
  let word ← Automatic.uniqueType p "u64" typeArg []
  let point ← point64 p i
  let unit ← nominal p "Struct" tupleTag [] 0
  let opt ← nominal p "Enum"
    [3467799374,3536687140,1362216670,4153269392,2260195085,3660381787,2628346272,22460082] [word,unit] 2
  let tag ← resultTag p word
  guard (Automatic.domain p word == some (scalar (.word 64)))
  return {
    params := [point]
    tags := [(opt,[3922105812,2666741396,2280637611,906465662,397727006,3123704854,4147057208,41647890]),
      (word,tag)]
    arguments := [(opt,[point]),(word,[])]
    cleanup := [(word,scalar (.word 64))] }

-- This profile has one result carrying a signed distance and a Boolean
-- and another carrying only the distance. The input struct is distinct
-- from both the result tuple and an arbitrary two-cell representation.
private def signedPair (p : Sierra) : Option Nested := do
  let i ← Automatic.uniqueType p "i64" typeArg []
  let bit ← coreBool p
  let point ← point64 p i
  let pair ← nominal p "Struct" tupleTag [i,bit] 2
  return { params := [point], tags :=
    [(i,[1963985463,2442172986,3134595461,1790534812,3838439396,3421348132,2927347749,9542678]),
     (pair,[3535004839,4177983595,3377046517,342621280,2449018509,769692155,3067600228,59705035])] }

-- The second nested shape carries either one unsigned word or a pair.
private def wordPair (p : Sierra) : Option Nested := do
  let byte ← Automatic.uniqueType p "u8" typeArg []
  let word ← Automatic.uniqueType p "u16" typeArg []
  let pair ← nominal p "Struct" tupleTag [word,word] 2
  return { params := [word,byte], tags :=
    [(word,[3686656575,3643592678,807990005,3513708948,3079529315,1381774004,1636521170,40250752]),
     (pair,[3239188621,2472248893,1781751261,1297145360,263706656,2041472384,4869298,22100730])] }

-- Only the four-byte child and its panic helpers are ordinary entries.
-- The outer caller has a linear Bitwise pointer and its own heap theorem.
private def byteTuple (p : Sierra) : Option Nested := do
  let word ← Automatic.uniqueType p "u8" typeArg []
  let bitwise ← Automatic.uniqueType p "Bitwise" typeArg []
  guard ((p.declared.lookup bitwise).all (· == [true,false,false,false]))
  let tuple ← nominal p "Struct" tupleTag [word,word,word,word] 4
  return {
    params := [word,bitwise]
    tags := [
      (tuple,[3123982444,3060331144,571821481,1174165712,1167364484,3727969688,2392359213,23204556]),
      (word,[3635801519,1850586937,653370455,3144541880,3306962886,2076640759,3638432800,37093510])]
    arguments := [(tuple,[word,word])]
    auxiliary := some (word,bitwise) }

-- Three-cell option and five-cell tuple results. Resolve the same nominal
-- u256 in the option payload, divisor, caller tuple and helper signature.
private def widePair (p : Sierra) : Option Nested := do
  let (pair,quad,divisor,_) ← Automatic.divisionIds p
  let unit ← nominal p "Struct" tupleTag [] 0
  let bit ← coreBool p
  let opt ← nominal p "Enum"
    [1911921842,2204618947,992835946,1767695291,3942749108,1559361241,3499919434,19425260] [pair,unit] 3
  let tuple ← nominal p "Struct" tupleTag [pair,pair,bit] 5
  let data ← Automatic.domain p quad
  guard (data == .mk (some quad) (List.replicate 4 (.word 128)))
  guard (Automatic.domain p divisor == some (.divisor256 divisor))
  return {
    params := [pair,divisor,bit]
    tags := [
      (opt,[3699711714,1141010124,825727644,3962874031,988819568,932750049,994194580,50639945]),
      (tuple,[3006904666,1170528082,3602309560,1431992872,2642083035,3810484670,1199201869,23721641])]
    arguments := [(opt,[pair,pair,divisor,bit]),(tuple,[])]
    ordinary := some ([pair,pair],quad,data)
    cleanup := ← [unit,pair,bit].mapM fun id => do return (id, ← Automatic.domain p id) }

-- A checked wide remainder helper returns a plain u256. Its caller wraps
-- that same nominal pair in the panic result, with no extra arguments.
private def wideRemainder (p : Sierra) : Option Nested := do
  let (pair,_,divisor,_) ← Automatic.divisionIds p
  let rc ← Automatic.uniqueType p "RangeCheck" typeArg []
  let params := [pair,pair,divisor]
  let [helper] := p.funcs.filter (·.rets == [rc,pair]) | none
  guard (helper.params.map Prod.snd == rc :: params)
  guard (Automatic.domain p divisor == some (.divisor256 divisor))
  let data ← Automatic.domain p pair
  guard (data == .mk (some pair) [.word 128,.word 128])
  return {
    params := [pair,divisor]
    tags := [(pair,← resultTag p pair)]
    arguments := [(pair,[])]
    ordinary := some (params,pair,data) }

-- The checked storage roundtrip has one field input and one closed caller.
-- Bind the exact PanicResult<(felt252,)> rather than accepting arbitrary enums.
private def storageResult (p : Sierra) (id : Nat) : Option Nested := do
  let field ← Automatic.uniqueType p "felt252" typeArg []
  let rc ← Automatic.uniqueType p "RangeCheck" typeArg []
  discard <| Automatic.storageId p
  let tag := [3781419609,1294779531,2850182087,4225787322,3600103873,2077540448,3810641450,1056827]
  guard (Automatic.userId (← p.types.lookup id) == some tag)
  let entries := p.funcs.filter (·.rets.contains id)
  let params := entries.map fun f => f.params.map Prod.snd
  guard (entries.all (·.rets == [rc,id]) && params.length == 2 &&
    params.contains [rc,field] && params.contains [rc])
  return { params := [field], tags := [(field,tag)] }

-- The ordinary helper is useful only alongside the corresponding u256
-- result. Require the nominal pair, Boolean and tuple in that exact order.
private def pairProduct (p : Sierra) (results : List (Nat × Ty)) :
    Option (List Nat × Nat × Ty) := do
  let [(id,ok)] := results | none
  let pair ← Automatic.pairId p
  let okDecl ← p.types.lookup (← ok.tag)
  guard (Automatic.members okDecl "Struct" == some [pair])
  let decl ← p.types.lookup id
  guard (Automatic.userId decl == resultTag p pair)
  let bit ← coreBool p
  let product ← nominal p "Struct" tupleTag [pair,bit] 3
  let data ← Automatic.domain p product
  guard (data == .mk (some product) [.word 128,.word 128,.bit])
  return ([pair,pair],product,data)

private structure Layout where
  results : List (Nat × Ty)
  tuple : Nat
  marker : Nat
  field : Nat
  rc : Nat
  helper : Nat
  ordinary : Option (List Nat × Nat × Ty)
  arguments : List (Nat × List Nat)
  cleanup : List (Nat × Ty)
  shared : Option Nat
  /-- Type-driven layout: any decodable panic result, ordinary helper and
  saved value, rather than one of the named nested policies. -/
  generic : Bool := false
  /-- Ordinary `[RangeCheck, T]` helper results of the type-driven layout. -/
  ordinaries : List (Nat × Ty) := []

private def legacyLayout (p : Sierra) : Option Layout := do
  let entries := p.types.filter (fun (id,_) => (Automatic.successLayout p id).isSome)
  let shared := match entries with
    | [(id,d)] => if (Automatic.userId d).any [signedByteTag,signedWideTag].contains ||
        (sharedVariant p id).isSome then some id else none
    | _ => none
  let nested ← match entries with
    | [(id,_)] => match shared with
      | some i => some <$> (sharedSigned p i <|> sharedVariant p i)
      | none => some (wideRemainder p <|> storageResult p id)
    | [_,_] => some <$> (signedPair p <|> wordPair p <|> widePair p <|> byteTuple p <|> optionPoint p)
    | _ => none
  let field ← Automatic.uniqueType p "felt252" typeArg []
  let rc ← Automatic.uniqueType p "RangeCheck" typeArg []
  let array ← Automatic.uniqueType p "Array" typeArg [field] 2
  let mut results := []
  let mut failures := []
  let mut arguments := []
  for (id,d) in entries do
    let (data,tuple,arr) ← Automatic.successLayout p id
    let [ok,_] ← Automatic.members d "Enum" | none
    let good ← p.types.lookup ok
    let bad ← p.types.lookup tuple
    let [t] ← Automatic.members good "Struct" | none
    let [marker,_] ← Automatic.members bad "Struct" | none
    let tag ← match nested with
      | none => resultTag p t
      | some policy => policy.tags.lookup t
    guard (arr == array && Automatic.userId d == some tag && Automatic.userId good == Automatic.userId bad)
    -- Neither the result nor its components can have a second nominal alias.
    for n in [id,ok,tuple,marker,t] do
      let decl ← p.types.lookup n
      let aliases := p.types.filter fun (_,other) =>
        other.generic == decl.generic && Automatic.userId other == Automatic.userId decl &&
          (decl.generic != "Struct" || Automatic.members other "Struct" == Automatic.members decl "Struct")
      guard (aliases.length == 1)
    match nested.bind (·.auxiliary) with
    | some (word,bitwise) =>
      if t == word then
        guard (p.funcs.any fun f => f.rets == [rc,bitwise,id] && f.params.map Prod.snd == [rc,bitwise])
      else guard (p.funcs.any fun f => f.rets == [rc,id] && f.params.map Prod.snd == [rc,word,word])
    | none => guard (p.funcs.any fun f => f.rets == [id] || f.rets == [rc,id])
    if let some expected := nested.bind (fun policy => policy.arguments.lookup t) then
      arguments := (id,rc :: expected) :: arguments
    results := (id,data) :: results
    failures := (tuple,marker) :: failures
  let [(tuple,marker)] := failures.eraseDups | none
  let [helper] := p.funcs.filter fun f => f.rets == [tuple] && f.params.map Prod.snd == [field]
    | none
  let some (.invoke lf _ _) := p.stmts[helper.entry]? | none
  guard ((p.libfuncs.lookup lf).any fun op => op.generic == "array_new")
  for name in ["u32","u64","u128"] do
    guard ((p.types.filter fun (_,op) => op.generic == name).length ≤ 1)
  guard (p.funcs.all fun f =>
    f.params.all fun (_,n) => n == field || n == rc || match nested with
      | none => (resultTag p n).isSome
      | some policy => policy.params.contains n)
  let ordinary := nested.bind (·.ordinary) <|> pairProduct p results
  return ⟨results,tuple,marker,field,rc,helper.entry,ordinary,arguments,(nested.map (·.cleanup)).getD [],shared,
    false,[]⟩

-- A corelib panic result. Its declared name hashes to its identifier and
-- lies in core::panics, which no other crate can extend. The value
-- relations never read this name: it only labels the structural result.
private def corePanicResult (d : Decl) : Bool := Option.isSome (do
  let u ← ((← d.args.head?).getObjVal? "UserType").toOption
  let name ← (u.getObjValAs? String "debug_name").toOption
  guard (name.startsWith "core::panics::PanicResult::<" && Automatic.userId d == some (Keccak.userId name))
  : Option Unit)

-- Every nominal identifier is the Starknet Keccak of its declared name.
-- A relabelled core type, such as a forged Boolean or u256, has no layout.
private def namedId (d : Decl) : Bool :=
  match Automatic.userId d with
  | none => true
  | some id => Option.isSome (do
      let u ← ((← d.args.head?).getObjVal? "UserType").toOption
      let name ← (u.getObjValAs? String "debug_name").toOption
      guard (Keccak.userId name == id)
      : Option Unit)

/-- The type-driven layout: every `PanicResult<(T,)>` whose success tuple
decodes, one shared payload tuple and one checked panic helper. Parameter
types are left to `Automatic.inputDomains`. -/
private def genericLayout (p : Sierra) : Option Layout := do
  let entries := p.types.filter (fun (id,_) => (Automatic.successLayout p id).isSome)
  guard !entries.isEmpty
  -- No declaration may have a second, identical nominal alias. Ordinary
  -- helper results and parameters are as exact as the panic results.
  let key := fun (d : Decl) => (d.generic, (Automatic.userId d).getD [],
    (Automatic.userId d).isSome, d.args.drop (if (Automatic.userId d).isSome then 1 else 0))
  guard (p.types.all fun (_,d) => (p.types.filter fun (_,e) => key e == key d).length == 1)
  guard (p.types.all fun (_,d) => namedId d)
  let field ← Automatic.uniqueType p "felt252" typeArg []
  let rc ← Automatic.uniqueType p "RangeCheck" typeArg []
  let array ← Automatic.uniqueType p "Array" typeArg [field] 2
  let mut results := []
  let mut failures := []
  for (id,d) in entries do
    let (data,tuple,arr) ← Automatic.successLayout p id
    let [ok,_] ← Automatic.members d "Enum" | none
    let good ← p.types.lookup ok
    let bad ← p.types.lookup tuple
    let [t] ← Automatic.members good "Struct" | none
    let [marker,_] ← Automatic.members bad "Struct" | none
    guard (arr == array && corePanicResult d && Automatic.userId good == some tupleTag &&
      Automatic.userId bad == some tupleTag)
    for n in [id,ok,tuple,marker,t] do
      let decl ← p.types.lookup n
      let aliases := p.types.filter fun (_,other) =>
        other.generic == decl.generic && Automatic.userId other == Automatic.userId decl &&
          (decl.generic != "Struct" || Automatic.members other "Struct" == Automatic.members decl "Struct")
      guard (aliases.length == 1)
    results := (id,data) :: results
    failures := (tuple,marker) :: failures
  let [(tuple,marker)] := failures.eraseDups | none
  let [helper] := p.funcs.filter fun f => f.rets == [tuple] && f.params.map Prod.snd == [field]
    | none
  let some (.invoke lf _ _) := p.stmts[helper.entry]? | none
  guard ((p.libfuncs.lookup lf).any fun op => op.generic == "array_new")
  for name in ["u32","u64","u128"] do
    guard ((p.types.filter fun (_,op) => op.generic == name).length ≤ 1)
  let ordinaries := p.funcs.filterMap fun f => do
    let [r,out] := f.rets | none
    guard (r == rc && (results.lookup out).isNone && out != tuple)
    return (out, ← Automatic.domain p out)
  return ⟨results,tuple,marker,field,rc,helper.entry,none,[],[],none,true,ordinaries⟩

private def signature (l : Layout) (f : SFunc) : Option Post := do
  let ins := f.params.map Prod.snd
  if f.rets == [l.tuple] then
    guard (if f.entry == l.helper then ins == [l.field] else ins.isEmpty)
    return .payload
  if let some (params,output,data) := l.ordinary then
    if f.rets == [l.rc,output] then
      guard (ins == l.rc :: params)
      return .ordinary data
  if let [r,output] := f.rets then
    if let some data := l.ordinaries.lookup output then
      guard (r == l.rc && ins.head? == some l.rc && !ins.tail.contains l.rc)
      return .ordinary data
  let id ← f.rets.getLast?
  let data ← l.results.lookup id
  if let some expected := l.arguments.lookup id then guard (ins == expected)
  if f.rets == [id] && ins.isEmpty then return .result id data false
  guard (f.rets == [l.rc,id] && ins.head? == some l.rc && !ins.tail.contains l.rc)
  return .result id data true

private def matchesDecl (d : Decl) (name : String) (ty : Nat) : Bool :=
  d.generic == name &&
  if name == "enum_init" then
    match d.args with
    | [a,b] => typeArg a == some ty && valueArg b == some 1
    | _ => false
  else d.args.mapM typeArg == some [ty]

/-- Prove the strict fallthrough binding of a named single-result invocation. -/
def bindAt (p : Sierra) (md : Meta) (i : Nat) (op : Impl) (name : String)
    (ty : Nat) (args : List Nat) :
    Except String {x // strictMeaning p md i = some (.invoke op.sem args [(i+1,[x])])} := do
  let some (.invoke lf _ _) := p.stmts[i]? | reject i s!"missing {name}"
  let some d := p.libfuncs.lookup lf | reject i "missing declaration"
  unless matchesDecl d name ty do reject i s!"expected {name} on {ty}"
  match src : sourceAt p md i with
  | some (actual, vs, [⟨none,[x]⟩]) =>
    if eq : actual = op ∧ vs = args ∧ deferredAt p md i = none ∧ actual ≠ .inverse then
      return ⟨x, by
        obtain ⟨rfl,rfl,hd,hi⟩ := eq
        exact Automatic.ordinary src hd hi⟩
    else reject i s!"wrong {name} invocation"
  | _ => reject i s!"expected a single {name} fallthrough"

/-- Require an in-place store of the complete declared payload. -/
def saveAt (p : Sierra) (md : Meta) (i ty x : Nat) :
    Except String (PLift (Bind (strictMeaning p md) i Sierra.identity [x] x)) := do
  let ⟨y,h⟩ ← bindAt p md i .storeTemp "store_temp" ty [x]
  if eq : y = x then return ⟨eq ▸ h⟩
  else reject i "unexpected store result"

/-- Verify the final return bindings in declaration order. -/
def retAt (p : Sierra) (md : Meta) (i : Nat) (args : List Nat) :
    Except String (PLift (strictMeaning p md i = some (.ret args))) := do
  match src : p.stmts[i]? with
  | some (.ret actual) =>
    if h : actual = args then return ⟨h ▸ strictRet src⟩
    else reject i "wrong final bindings"
  | _ => reject i "expected terminal return"

private def helper (p : Sierra) (md : Meta) (l : Layout) (i : Nat) (T : Refine.Env Ty) :
    Except String (TypedFlow.Flow (strictMeaning p md) i T .payload) := do
  unless i == l.helper do reject i "allocation outside the helper"
  let [(a,_)] := T | reject i "unexpected live bindings at allocation"
  let ⟨b, alloc⟩ ← bindAt p md i .arrayNew "array_new" l.field []
  let ⟨c, append⟩ ← bindAt p md (i+1) .arrayAppend "array_append" l.field [b,a]
  let ⟨d, marker⟩ ← bindAt p md (i+2) .structConstruct "struct_construct" l.marker []
  let ⟨e, pack⟩ ← bindAt p md (i+3) .structConstruct "struct_construct" l.tuple [d,c]
  let ⟨store⟩ ← saveAt p md (i+4) l.tuple e
  let ⟨ret⟩ ← retAt p md (i+5) [e]
  if h : (a ≠ b ∧ c ≠ d) ∧ T.find? a = some (scalar .field) then
    return .helper (b := b) (c := c) (d := d) (e := e) ⟨h.1,alloc,append,marker,pack,store,ret⟩ h.2
  else reject i "wrong field or overlapping payload bindings"


private def wrapAt (p : Sierra) (md : Meta) (l : Layout) (result i x pad : Nat) (r : Option Nat) :
    Except String {y // Wrap (strictMeaning p md) i x y pad r} := do
  let ⟨y,init⟩ ← bindAt p md i (.enumInit 1 pad) "enum_init" result [x]
  match hr : r with
  | none =>
    let ⟨store⟩ ← saveAt p md (i+1) result y
    let ⟨ret⟩ ← retAt p md (i+2) [y]
    return ⟨y, hr.symm ▸ Wrap.plain init store ret⟩
  | some k =>
    let ⟨rc⟩ ← saveAt p md (i+1) l.rc k
    let ⟨store⟩ ← saveAt p md (i+2) result y
    let ⟨ret⟩ ← retAt p md (i+3) [k,y]
    if h : k ≠ x ∧ k ≠ y then return ⟨y, hr.symm ▸ Wrap.checked h.1 h.2 init rc store ret⟩
    else reject i "shadowed range pointer"

private def finishCall {p : Sierra} {md : Meta} (l : Layout) {i : Nat} {T : Refine.Env Ty}
    (goal : Post) {entry : Nat} {ps args xs : List Nat} {ins : List Ty} {target : Post}
    (hp : strictMeaning p md i = some (.call entry ps args xs)) (ht : T.get args = some ins)
    (callee : TypedFlow.Flow (strictMeaning p md) entry (Refine.Env.ofList ps ins) target) :
    Except String (TypedFlow.Flow (strictMeaning p md) i T goal) := do
  if eq : target = goal ∧ target.arity = xs.length ∧ xs.Nodup ∧ T.drop args = [] then
    let ⟨ret⟩ ← retAt p md (i+1) xs
    return eq.1 ▸ TypedFlow.Flow.forward hp ht callee eq.2.1 eq.2.2.1 ret
  let .result id t _ := goal | reject i "bad payload forwarding"
  let [x] := xs | reject i "expected one payload"
  let r := (T.drop args).head?.map Prod.fst
  if ok : target = .payload ∧ xs = [x] ∧ goal = .result id t r.isSome ∧
      T.drop args = resources r then
    let ⟨_,w⟩ ← wrapAt p md l id (i+1) x (t.cells.length-2) r
    return (by
      obtain ⟨htgt,hx,hg,rest⟩ := ok
      rw [hg]
      rw [htgt] at callee
      rw [hx] at hp
      exact .wrap hp ht callee rest w)
  else reject i "only a terminal error wrap or a direct return is allowed"

-- Each cached entry carries the checked interpreter, indexed by the same
-- strict semantics, statement, full typing environment and exact postcondition.
-- A value computed for one particular input is never a cached proof.
private structure Subtree (P : Nat → Option PStmt) where
  index : Nat
  types : Refine.Env Ty
  post : Post
  height : Nat
  flow : TypedFlow.Flow P index types post

-- One completed proof per statement. The cache is empty at function entry.
-- A collision or a different continuation can only cause reanalysis.
private structure Work (P : Nat → Option PStmt) where
  left : Nat
  remaining : Nat
  cache : Array (Option (Subtree P))

private def Work.spend {P : Nat → Option PStmt} (w : Work P) : Work P :=
  { w with left := w.left - 1 }

private abbrev Visit (P : Nat → Option PStmt) :=
  (i : Nat) → (T : Refine.Env Ty) → (goal : Post) →
    Except String (TypedFlow.Flow P i T goal × Work P)

-- Both encodings are unboxed and resolve the exact same two ordered arms.
/-- Recover the two concrete result destinations and their exact semantic step. -/
def matchAt (p : Sierra) (md : Meta) (i id x w : Nat) :
    Except String {a : Nat × Nat × Nat //
      ResultMatch (strictMeaning p md) i x a.1 a.2.1 a.2.2 w} := do
  let some (.invoke lf _ _) := p.stmts[i]? | reject i "missing result match"
  let some d := p.libfuncs.lookup lf | reject i "unknown result match"
  unless d.args.mapM typeArg == some [id] do reject i "mismatched result type"
  match src : sourceAt p md i with
  | some (op, args, [⟨none,[good]⟩,⟨some j,[bad]⟩]) =>
    if h : args = [x] ∧ deferredAt p md i = none ∧
        ((d.generic = "enum_match" ∧ op = .enumMatch (max w 2) w 2) ∨
          (d.generic = "enum_match_v2" ∧ op = .enumV2 false [w,2] #[])) then
      return ⟨(good,j,bad), by
        rcases h with ⟨rfl, hd, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact Automatic.ordinary src hd (by simp)⟩
    else reject i "incorrect enumerated result, argument or dispatch"
  | _ => reject i "expected success fallthrough and one failure target"

/-- Check a branch alignment with no input or result variables. -/
def alignAt (p : Sierra) (md : Meta) (i : Nat) :
    Except String (PLift (strictMeaning p md i =
      some (.invoke (fun _ => nothing) [] [(i+1,[])]))) := do
  let some (.invoke lf _ _) := p.stmts[i]? | reject i "missing branch alignment"
  let some d := p.libfuncs.lookup lf | reject i "unknown branch alignment"
  unless d.generic == "branch_align" && d.args.isEmpty do reject i "branch alignment declaration"
  match src : sourceAt p md i with
  | some (.branchAlign _, [], [⟨none,[]⟩]) =>
    if hd : deferredAt p md i = none then return ⟨Automatic.ordinary src hd (by simp)⟩
    else reject i "deferred alignment"
  | _ => reject i "branch alignment shape"

private def dropAt (p : Sierra) (md : Meta) (i z id : Nat) (data : Ty) :
    Except String (PLift (strictMeaning p md i =
      some (.invoke (fun _ => dropValue) [z] [(i+1,[])]))) := do
  unless data.tag.all (· == id) do reject i "mismatched saved type ID"
  let some (.invoke lf _ _) := p.stmts[i]? | reject i "expected saved value drop"
  let some d := p.libfuncs.lookup lf | reject i "missing saved value drop"
  unless matchesDecl d "drop" id && Automatic.domain p id == some data &&
      Automatic.properties p id == some [true,true,true,data.cells.isEmpty] &&
      (Automatic.ruleFor p d .drop).any (fun r => r.inputs == [data] && r.outputs == [[]]) do
    reject i "missing nominal saved value or drop permission"
  unless Automatic.propertiesMatch p id do
    reject i s!"inconsistent or unsupported properties for saved value at {id}"
  match src : sourceAt p md i with
  | some (.drop, [x], [⟨none,[]⟩]) =>
    if h : x = z ∧ deferredAt p md i = none then
      return ⟨by obtain ⟨rfl,hd⟩ := h; exact Automatic.ordinary src hd (by simp)⟩
    else reject i "wrong saved value"
  | _ => reject i "invalid drop on nested failure"

-- Each cleanup statement must consume an actual saved binding whose
-- declared type is approved for this layout. The pointer and error payload
-- stay live and distinct throughout. No other statement may intervene.
private def cleanup (p : Sierra) (md : Meta) (l : Layout) (parent r bad pad : Nat)
    (pick : Nat → Ty → Option Nat) : Nat → (i : Nat) → (live : Refine.Env Ty) →
    Except String (PLift (FailurePath (strictMeaning p md) i live r bad pad))
  | 0, i, live => do
    if clean : live = resources (some r) then
      let ⟨_,wrap⟩ ← wrapAt p md l parent i bad pad (some r)
      return ⟨clean.symm ▸ FailurePath.wrap wrap⟩
    else reject i "leftover bindings on failure"
  | n+1, i, live => do
    let some (.invoke _ [z] _) := p.stmts[i]? | reject i "expected one saved value"
    match found : live.find? z with
    | none => reject i "unknown saved value"
    | some t =>
      let some id := pick i t | reject i "unsupported cleanup type"
      if valid : r ≠ z ∧ bad ≠ z then
        let ⟨saved⟩ ← dropAt p md i z id t
        let ⟨tail⟩ ← cleanup p md l parent r bad pad pick n (i+1) (live.drop [z])
        return ⟨FailurePath.dropSaved saved found valid.1 valid.2 tail⟩
      else reject i "dropped range pointer or error payload"

private def propagate (p : Sierra) (md : Meta) (l : Layout) (j parent r bad pad : Nat)
    (data : Ty) (live : Refine.Env Ty) : Except String (PLift (FailurePath (strictMeaning p md) j live r bad pad)) := do
  let ⟨align⟩ ← alignAt p md j
  let count := live.length - 1
  let allowed := if l.cleanup.isEmpty then (data.tag.map (·,data)).toList else l.cleanup
  let limit := if l.generic then count
    else if l.ordinary.isSome && l.cleanup.length == 3 then 4 else 1
  unless count ≤ limit do reject j "unexpected failure cleanup length"
  -- The type-driven layout reads the dropped type from the drop itself.
  -- dropAt still requires its exact domain, declaration and permission.
  let pick := fun (i : Nat) (t : Ty) =>
    if l.generic then do
      let .invoke lf _ _ ← p.stmts[i]? | none
      let d ← p.libfuncs.lookup lf
      let [n] ← d.args.mapM typeArg | none
      guard (d.generic == "drop" && Automatic.domain p n == some t)
      return n
    else (allowed.find? (·.2 == t)).map (·.1)
  let ⟨next⟩ ← cleanup p md l parent r bad pad pick count (j+1) live
  return ⟨FailurePath.align align next⟩

private def nestedCall {p : Sierra} {md : Meta} (l : Layout) {i : Nat} {T : Refine.Env Ty}
    (go : Work (strictMeaning p md) → Visit (strictMeaning p md)) (budget : Work (strictMeaning p md))
    (goal : Post) {entry : Nat} {ps args xs : List Nat} {ins : List Ty} {target : Post}
    (hp : strictMeaning p md i = some (.call entry ps args xs)) (ht : T.get args = some ins)
    (callee : TypedFlow.Flow (strictMeaning p md) entry (Refine.Env.ofList ps ins) target) :
    Except String (TypedFlow.Flow (strictMeaning p md) i T goal × Work (strictMeaning p md)) := do
  let .result parent result true := goal | reject i "expected enclosing range-checked result"
  let .result child data true := target | reject i "expected nested range-checked result"
  let [r,x] := xs | reject i "expected a range pointer and a result"
  let allowed := l.generic ||
    if child == parent then l.shared == some child else l.results.length == 2
  unless budget.left > 1 && allowed do reject i "nested layout or budget"
  let ⟨(good,j,bad),test⟩ ← matchAt p md (i+1) child x data.cells.length
  discard <| alignAt p md (i+2)
  let live := afterMatch T args r x (scalar .rc)
  unless Automatic.fresh live [good] && Automatic.fresh live [bad] do reject i "shadowed match binding"
  if valid : goal = .result parent result true ∧ target = .result child data true ∧
      xs = [r,x] ∧ r ≠ x ∧ data.flat then
    let ⟨failure⟩ ← propagate p md l j parent r bad (result.cells.length-2) data live
    let (success,rest) ← go budget.spend (i+2) (live.set good data) goal
    return (by
      obtain ⟨rfl,rfl,rfl,diff,flat⟩ := valid
      exact .matchResult hp ht callee diff flat test success failure, rest)
  else reject i "malformed result continuation"

private def branches {P : Nat → Option PStmt} (go : Work P → Visit P) (i : Nat) (T : Refine.Env Ty)
    (goal : Post) (budget : Work P) : (brs : List (Nat × List Nat)) → (sigs : List (List Ty)) →
    Except String (Arms P T goal brs sigs × Work P)
  | [], [] => .ok (.nil, budget)
  | (t,xs) :: brs, ts :: sigs => do
    unless Automatic.fresh T xs do reject i "conflicting branch bindings"
    if h : ts.length = xs.length then
      let (head,left) ← go budget t (T.setAll xs ts) goal
      let (tail,rest) ← branches go i T goal left brs sigs
      return (.cons h head tail,rest)
    else reject i "branch result count"
  | _, _ => reject i "branch count"

private def expand (p : Sierra) (md : Meta) (l : Layout)
    (go : Work (strictMeaning p md) → Visit (strictMeaning p md))
    (budget : Work (strictMeaning p md)) : Visit (strictMeaning p md) := fun i T goal => do
  match hs : p.stmts[i]? with
  | none => reject i "missing statement"
  | some (.ret args) =>
    unless decide args.Nodup && (T.drop args).isEmpty do reject i "unused or repeated return binding"
    match hg : goal with
    | .payload => reject i "unexpected raw tuple"
    | .ordinary data =>
      if ht : T.get args = some [scalar .rc, data] then
        return (hg.symm ▸ TypedFlow.Flow.retOrdinary (strictRet (md := md) hs) ht, budget.spend)
      else reject i "incorrect ordinary helper return"
    | .result id data rc =>
      if ht : T.get args = some (successPost id data rc) then
        return (hg.symm ▸ TypedFlow.Flow.ret (strictRet (md := md) hs) ht, budget.spend)
      else reject i "incorrect success return"
  | some (.invoke lf args _) =>
    unless args.Nodup do reject i "reused argument"
    match src : sourceAt p md i with
    | some (op, actual, targets) =>
      if h : op = .arrayNew ∧ goal = .payload then
        let body ← helper p md l i T
        return (h.2.symm ▸ body, budget.spend)
      let some d := p.libfuncs.lookup lf | reject i "missing declaration"
      Automatic.applyRule d src fun rule step => do
        if ht : T.get actual = some rule.inputs then
          let (tail,rest) ← branches go i
            (T.drop actual) goal budget (branchTargets i targets) rule.outputs
          return (.invoke step rule ht tail,rest)
        else reject i s!"incorrect inputs for {d.generic}"
    | none =>
      match call : directCallAt p md i with
      | none => reject i "unresolved invocation"
      | some (f,actual,xs) =>
        let some ins := Automatic.inputDomains p f | reject i "parameter type"
        let some target := signature l f | reject i "callee result type"
        let ps := f.params.map Prod.fst
        unless Automatic.fresh (T.drop actual) xs && decide ps.Nodup do reject i "call binding conflict"
        if ht : T.get actual = some ins then
          let (callee,rest) ← go budget f.entry (Refine.Env.ofList ps ins) target
          if let .ordinary data := target then
            if valid : target = .ordinary data ∧ 2 = xs.length then
              let (tail,left) ← go rest (i+1)
                ((T.drop actual).setAll xs [scalar .rc, data]) goal
              return (.callOrdinary (Automatic.direct src call) ht (valid.1 ▸ callee) valid.2 tail, left)
            else reject i "ordinary helper result count"
          let continued := match target,p.stmts[i+1]? with
            | .result id _ true, some (.invoke ..) => l.generic || l.shared == some id
            | _,_ => false
          if (target != goal && target != .payload) || continued then
            return ← nestedCall l go rest goal (Automatic.direct src call) ht callee
          return (← finishCall l goal (Automatic.direct src call) ht callee, rest)
        else reject i "call arguments"

-- Charge a shared suffix as one leaf, while retaining its full path depth.
-- Only finished subtrees can be reused. A back edge to an unfinished entry
-- must still be analysed and consumes the depth allowance.
private def visit (p : Sierra) (md : Meta) (l : Layout) :
    Nat → Work (strictMeaning p md) → Visit (strictMeaning p md)
  | 0, _, i, _, _ => reject i "path depth exhausted"
  | depth + 1, budget, i, T, goal => do
    unless budget.left > 0 do reject i "branch or call budget exhausted"
    if let some (some done) := budget.cache[i]? then
      if h : done.index = i ∧ done.types = T ∧ done.post = goal then
        unless done.height ≤ depth+1 do reject i "path depth exhausted"
        let checked : TypedFlow.Flow (strictMeaning p md) i T goal := by
          rw [← h.1, ← h.2.1, ← h.2.2]
          exact done.flow
        return (checked, { budget.spend with remaining := min budget.remaining (depth+1-done.height) })
    let (tree,w) ← expand p md l (visit p md l depth) { budget with remaining := depth } i T goal
    let done := Subtree.mk i T goal (depth+1-w.remaining) tree
    return (tree, { w with
      remaining := min budget.remaining w.remaining
      cache := w.cache.setIfInBounds i (some done) })

-- One function checked against a candidate layout.
private structure Checked (p : Sierra) (md : Meta) (l : Layout) (f : SFunc) where
  ins : List Ty
  goal : Post
  params : Automatic.inputDomains p f = some ins
  rets : signature l f = some goal
  sizes : p.sizesOf (f.params.map Prod.snd) = .ok (ins.map (·.cells.length))
  flow : TypedFlow.Flow (strictMeaning p md) f.entry (Refine.Env.ofList (f.params.map Prod.fst) ins) goal

private def analyseIn (p : Sierra) (md : Meta) (l : Layout) (f : SFunc) :
    Except String (Checked p md l f) := do
  let ps := f.params.map Prod.fst
  unless ps.Nodup do reject f.entry "duplicate parameter"
  match hi : Automatic.inputDomains p f with
  | none => reject f.entry "unsupported parameter type"
  | some ins =>
    match ho : signature l f, hs : p.sizesOf (f.params.map Prod.snd) with
    | some goal, .ok sizes =>
      if h : sizes = ins.map (·.cells.length) then
        let (flow,_) ← visit p md l 1024 ⟨4096,1024,Array.replicate p.stmts.size none⟩ f.entry (Refine.Env.ofList ps ins) goal
        return ⟨ins,goal,hi,ho,h ▸ hs,flow⟩
      else reject f.entry "parameter layout mismatch"
    | _, _ => reject f.entry "unsupported signature"

-- The first function the candidate layout does not type, if any.
private def firstFailure (p : Sierra) (md : Meta) (l : Layout) : Option String :=
  p.funcs.findSome? fun f => match analyseIn p md l f with
    | .error e => some e
    | .ok _ => none

-- Only the named nested policies define the public outcome contract.
private def layout (p : Sierra) : Option Layout := legacyLayout p

/-- The observable postcondition for a declared signature, never an input domain. -/
def post (p : Sierra) (f : SFunc) : Option Post := do
  signature (← layout p) f

private structure Analysis (p : Sierra) (md : Meta) (f : SFunc) where
  ins : List Ty
  goal : Post
  params : Automatic.inputDomains p f = some ins
  rets : post p f = some goal
  sizes : p.sizesOf (f.params.map Prod.snd) = .ok (ins.map (·.cells.length))
  flow : TypedFlow.Flow (strictMeaning p md) f.entry (Refine.Env.ofList (f.params.map Prod.fst) ins) goal

private def analyse (p : Sierra) (md : Meta) (f : SFunc) : Except String (Analysis p md f) := do
  match hl : layout p with
  | some l =>
    let a ← analyseIn p md l f
    return ⟨a.ins,a.goal,a.params,by simp [post,hl,a.rets],a.sizes,a.flow⟩
  | none => reject f.entry "unsupported result layout"

/-- Evaluate without instantiating any of the address choices. -/
def evaluate (p : Sierra) (md : Meta) (f : SFunc) (args : List Sierra.Value) : Except String Outcome :=
  match analyse p md f with
  | .ok a =>
    if Typed a.ins args then .ok (a.flow.run (Refine.Env.ofList (f.params.map Prod.fst) args))
    else reject f.entry "arguments outside semantic domain"
  | .error e => .error e

/-- Analyse once for a batch of input vectors. The cached evaluator is
extensionally identical to the checked entry, including all rejections. -/
def prepare (p : Sierra) (md : Meta) (f : SFunc) :
    Except String { run : List Sierra.Value → Except String Outcome //
      ∀ args, run args = evaluate p md f args } :=
  match h : analyse p md f with
  | .error e => .error e
  | .ok a => .ok ⟨fun args =>
      if Typed a.ins args then .ok (a.flow.run (Refine.Env.ofList (f.params.map Prod.fst) args))
      else reject f.entry "arguments outside semantic domain",
      by intro args; simp [evaluate,h]⟩

variable {p : Sierra} {md : Meta} {f : SFunc} {args : List Sierra.Value} {o : Outcome}

theorem evaluate_sound (h : evaluate p md f args = .ok o) (H : RunContext) :
    Automatic.Admissible p f args ∧ (∃ goal, post p f = some goal ∧ goal.Admit o) ∧
    TypedFlow.Family (strictMeaning p md) H f.entry (Refine.Env.ofList (f.params.map Prod.fst) args) o := by
  unfold evaluate at h
  split at h
  · rename_i a _
    split at h
    · rename_i ht
      cases h
      obtain ⟨allowed,runs⟩ := a.flow.valid _ (ht.env _)
      exact ⟨⟨_,a.params,ht⟩, ⟨_,a.rets,allowed⟩, runs H⟩
    · cases h
  · cases h

/-- Local semantic analysis, without a claim about other entries or the backend. -/
def entryValid (p : Sierra) (md : Meta) (f : SFunc) : Bool :=
  (analyse p md f).toOption.isSome

theorem entry_progress (h : entryValid p md f) :
    (∃ xs, Automatic.Admissible p f xs) ∧ ∀ xs, Automatic.Admissible p f xs →
      p.sizesOf (f.params.map Prod.snd) = .ok (xs.map List.length) ∧
      ∃ o, evaluate p md f xs = .ok o := by
  cases ok : analyse p md f with
  | error e => simp [entryValid,ok,Except.toOption] at h
  | ok a =>
    obtain ⟨values,typed⟩ := Typed.inhabited a.ins
    refine ⟨⟨values,a.ins,a.params,typed⟩, ?_⟩
    rintro xs ⟨ins,hi,ht⟩
    rw [a.params] at hi
    cases hi
    exact ⟨by rw [ht.sizes]; exact a.sizes, a.flow.run (Refine.Env.ofList (f.params.map Prod.fst) xs),
      by simp [evaluate,ok,ht]⟩

/-- All entries are checked against the same complete certificate and declarations.
This is separate from Automatic.check, which requires unique raw values. -/
def check (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) : Except String Report :=
  (Automatic.validateWith p c cert md (analyse p md)).map (·.val)

variable {c : Casm} {cert : Cert} {r : Report}

private theorem accepted (h : check p c cert md = .ok r) :
    Automatic.Acceptance p c cert md (analyse p md) r :=
  Automatic.evidence (Automatic.validateWith p c cert md (analyse p md)) h

theorem complete (h : check p c cert md = .ok r) : checkComplete p c cert md = .ok r :=
  (accepted h).complete

theorem declared_properties (h : check p c cert md = .ok r) {n : Nat} {d : Decl}
    (hd : (n,d) ∈ p.types) : Automatic.propertiesMatch p n :=
  (accepted h).consistent _ hd

theorem nonvacuous (h : check p c cert md = .ok r) :
    p.funcs ≠ [] ∧ ∀ g ∈ p.funcs, ∃ xs, Automatic.Admissible p g xs := by
  refine ⟨(accepted h).nonempty, fun g hg => ?_⟩
  obtain ⟨a,_⟩ := (accepted h).entries g hg
  obtain ⟨xs,hx⟩ := Typed.inhabited a.ins
  exact ⟨xs, a.ins, a.params, hx⟩

/-- For each legal input, cover all choices in all contexts, including error paths.
Every choice actually realizes a Sierra return. -/
theorem progress (h : check p c cert md = .ok r) (hf : f ∈ p.funcs)
    (ha : Automatic.Admissible p f args) (H : RunContext) :
    let P := strictMeaning p md
    let V := Refine.Env.ofList (f.params.map Prod.fst) args
    p.sizesOf (f.params.map Prod.snd) = .ok (args.map List.length) ∧ ¬ IllTyped P H f.entry V ∧
    ∃ o, evaluate p md f args = .ok o ∧ (∃ goal, post p f = some goal ∧ goal.Admit o) ∧
      (∀ ptr, Returns P H f.entry V (o.render ptr)) ∧
      ∀ ys, Returns P H f.entry V ys → ∃ ptr, ys = o.render ptr := by
  obtain ⟨a,ok⟩ := (accepted h).entries f hf
  obtain ⟨ins,hi,ht⟩ := ha
  rw [a.params] at hi
  cases hi
  obtain ⟨allowed,runs⟩ := a.flow.valid _ (ht.env _)
  have family := runs H
  exact ⟨by rw [ht.sizes]; exact a.sizes, family.safe, _, by simp [evaluate,ok,ht],
    ⟨_,a.rets,allowed⟩, fun ptr => (family.exact _).mpr ⟨ptr,rfl⟩, fun ys => (family.exact ys).mp⟩

/-- Conditional only on the same machine run as the deterministic checker.
A real machine trace selects one of the raw returns. It need not realize
every address permitted by the Sierra relation. -/
theorem check_sound {mem : Memory} {base : Nat} {s₀ t : Registers}
    (h : check p c cert md = .ok r) (ha : Automatic.Admissible p f args)
    (run : Automatic.Run p c cert md r f args mem base s₀ t) :
    ∃ o ptr, evaluate p md f args = .ok o ∧
      Returns (strictMeaning p md) ⟨mem,base+c.bytecode.toList.length⟩ f.entry
        (Refine.Env.ofList (f.params.map Prod.fst) args) (o.render ptr) ∧
      (stackRef (o.render ptr).flatten.length).eval mem t = some (o.render ptr).flatten ∧
      t.fp = s₀.fp := by
  obtain ⟨e,hfe,pc⟩ := run.entry
  obtain ⟨enabled,N,hr,ap,rc⟩ := run.trace
  obtain ⟨size,safe,o,eval,_,_,covers⟩ :=
    progress h (List.of_mem_zip hfe).1 ha ⟨mem,base+c.bytecode.toList.length⟩
  obtain ⟨vs,ret,stack,fp⟩ :=
    check_sound_typed p c cert md r (complete h) f e hfe args size mem base s₀ t N
      run.loaded run.bound run.total pc run.frame run.params enabled hr run.ret run.fp ap rc
      (safeTyping _ _) safe
  obtain ⟨ptr,rfl⟩ := covers vs ret
  exact ⟨o,ptr,eval,ret,stack,fp⟩

/-! ## Type-driven entry point

The same proof-carrying interpreter under the type-driven layout. The layout
is adopted only when it types every declared function, so a signature is
never read apart from the body it describes. `Semantic.check` uses it only to
report the next refusal. The whole-program theorems of `Target` accept
through it (`Target/Typing`). -/

private def typedLayout (p : Sierra) (md : Meta) : Option Layout :=
  (genericLayout p).filter fun l => (firstFailure p md l).isNone

/-- The type-driven postcondition of a declared function. -/
def genericPost (p : Sierra) (md : Meta) (f : SFunc) : Option Post := do
  signature (← typedLayout p md) f

/-- The same postcondition from the declarations alone, without the gas amounts. It says nothing
about a body. `genericPost_declared` relates it to an accepted one. -/
def declaredPost (p : Sierra) (f : SFunc) : Option Post := do
  signature (← genericLayout p) f

theorem genericPost_declared {goal : Post} (h : genericPost p md f = some goal) :
    declaredPost p f = some goal := by
  obtain ⟨l, found, own⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨l, (Option.filter_eq_some_iff.mp found).1, own⟩

private structure GenericAnalysis (p : Sierra) (md : Meta) (f : SFunc) where
  ins : List Ty
  goal : Post
  params : Automatic.inputDomains p f = some ins
  rets : genericPost p md f = some goal
  sizes : p.sizesOf (f.params.map Prod.snd) = .ok (ins.map (·.cells.length))
  flow : TypedFlow.Flow (strictMeaning p md) f.entry (Refine.Env.ofList (f.params.map Prod.fst) ins) goal

private def analyseGeneric (p : Sierra) (md : Meta) (f : SFunc) :
    Except String (GenericAnalysis p md f) :=
  match hl : typedLayout p md with
  | some l => do
    let a ← analyseIn p md l f
    return ⟨a.ins,a.goal,a.params,by simp [genericPost,hl,a.rets],a.sizes,a.flow⟩
  | none =>
    -- Report the first function the type-driven layout does not type.
    match (genericLayout p).bind (firstFailure p md) with
    | some e => .error e
    | none => reject f.entry "unsupported result layout"

/-- Evaluate under the type-driven layout, without choosing an address. -/
def evaluateGeneric (p : Sierra) (md : Meta) (f : SFunc) (args : List Sierra.Value) :
    Except String Outcome :=
  match analyseGeneric p md f with
  | .ok a =>
    if Typed a.ins args then .ok (a.flow.run (Refine.Env.ofList (f.params.map Prod.fst) args))
    else reject f.entry "arguments outside semantic domain"
  | .error e => .error e

theorem evaluateGeneric_sound (h : evaluateGeneric p md f args = .ok o) (H : RunContext) :
    Automatic.Admissible p f args ∧ (∃ goal, genericPost p md f = some goal ∧ goal.Admit o) ∧
    TypedFlow.Family (strictMeaning p md) H f.entry (Refine.Env.ofList (f.params.map Prod.fst) args) o := by
  unfold evaluateGeneric at h
  split at h
  · rename_i a _
    split at h
    · rename_i ht
      cases h
      obtain ⟨allowed,runs⟩ := a.flow.valid _ (ht.env _)
      exact ⟨⟨_,a.params,ht⟩, ⟨_,a.rets,allowed⟩, runs H⟩
    · cases h
  · cases h

/-- The word of the panic, if the outcome is one. The appends that write it must be declared as
`array_append`, since only those are recorded (`placedStrict`). -/
def panicWord (p : Sierra) (md : Meta) (f : SFunc) (args : List Sierra.Value) : Option Felt :=
  match analyseGeneric p md f with
  | .ok a => if a.flow.sites.all (appendsAt p) then
      some (a.flow.says (Refine.Env.ofList (f.params.map Prod.fst) args)) else none
  | .error _ => none

/-- Every function the analysis types has its panic words. -/
def wordsKnown (p : Sierra) (md : Meta) : Bool :=
  p.funcs.all fun f => match analyseGeneric p md f with
    | .ok a => a.flow.sites.all (appendsAt p)
    | .error _ => true

theorem wordsKnown_some (known : wordsKnown p md = true) (hf : f ∈ p.funcs)
    (ok : evaluateGeneric p md f args = .ok o) : ∃ w, panicWord p md f args = some w := by
  have row := List.all_eq_true.mp known f hf
  unfold evaluateGeneric at ok
  unfold panicWord
  cases h : analyseGeneric p md f with
  | error e => rw [h] at ok; cases ok
  | ok a =>
    rw [h] at row
    exact ⟨_, ite_eq_left row⟩

/-- **The word is in the memory of every recorded execution**, at the pointer it returns. -/
theorem panicWord_told {w : Felt} {H : RunContext} {vs : List Sierra.Value}
    (ok : evaluateGeneric p md f args = .ok o) (word : panicWord p md f args = some w)
    (run : Returns (placedStrict p md) H f.entry (Refine.Env.ofList (f.params.map Prod.fst) args) vs) :
    o.Speaks H.heap vs w := by
  unfold evaluateGeneric at ok
  unfold panicWord at word
  split at ok
  · next a h =>
    rw [h] at word
    dsimp only at word
    split at word
    · next on =>
      cases word
      split at ok
      · next typed =>
        cases ok
        exact a.flow.told (typed.env _) (List.all_eq_true.mp on) run
      · cases ok
    · cases word
  · cases ok

/-- All entries and declarations under the type-driven layout. -/
def checkGeneric (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) : Except String Report :=
  (Automatic.validateWith p c cert md (analyseGeneric p md)).map (·.val)

private theorem acceptedGeneric (h : checkGeneric p c cert md = .ok r) :
    Automatic.Acceptance p c cert md (analyseGeneric p md) r :=
  Automatic.evidence (Automatic.validateWith p c cert md (analyseGeneric p md)) h

theorem checkGeneric_complete (h : checkGeneric p c cert md = .ok r) :
    checkComplete p c cert md = .ok r :=
  (acceptedGeneric h).complete

theorem checkGeneric_nonvacuous (h : checkGeneric p c cert md = .ok r) :
    p.funcs ≠ [] ∧ ∀ g ∈ p.funcs, ∃ xs, Automatic.Admissible p g xs := by
  refine ⟨(acceptedGeneric h).nonempty, fun g hg => ?_⟩
  obtain ⟨a,_⟩ := (acceptedGeneric h).entries g hg
  obtain ⟨xs,hx⟩ := Typed.inhabited a.ins
  exact ⟨xs, a.ins, a.params, hx⟩

/-- Every accepted entry has, for each legal input, one outcome with an exact family in every context. -/
theorem checkGeneric_progress (h : checkGeneric p c cert md = .ok r) (hf : f ∈ p.funcs)
    (ha : Automatic.Admissible p f args) :
    p.sizesOf (f.params.map Prod.snd) = .ok (args.map List.length) ∧
    ∃ o, evaluateGeneric p md f args = .ok o ∧ (∃ goal, genericPost p md f = some goal ∧ goal.Admit o) ∧
      ∀ H, TypedFlow.Family (strictMeaning p md) H f.entry
        (Refine.Env.ofList (f.params.map Prod.fst) args) o := by
  obtain ⟨a,ok⟩ := (acceptedGeneric h).entries f hf
  obtain ⟨ins,hi,ht⟩ := ha
  rw [a.params] at hi
  cases hi
  obtain ⟨allowed,runs⟩ := a.flow.valid _ (ht.env _)
  exact ⟨by rw [ht.sizes]; exact a.sizes, _, by simp [evaluateGeneric,ok,ht], ⟨_,a.rets,allowed⟩, runs⟩

end HairyCairoChecker.V1.AutomaticOutcome
