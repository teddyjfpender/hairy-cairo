import HairyCairoChecker.SierraCasm.OutcomeSteps
import HairyCairoChecker.Gas.Solve
import HairyCairoSpec.Refine.ChargedCalls

/-! # A separate charged-loop profile

A single self-tail-recursive loop has one charged entry, an open caller,
a closed caller and a finite set of panic helpers. The unguarded checker
is deliberately unchanged. All gas prices are supplied by the funded solver.
-/

namespace HairyCairoChecker.V1.Charged

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.Charged
open HairyCairoSpec.Refine.TypedFlow.OutcomeSteps (Payload)
open AutomaticOutcome (bindAt saveAt retAt)

/-- A closed supported input/result pairing. -/
structure Shape where
  /-- Open argument type. -/
  input : Nat
  /-- Returned scalar. -/
  word : Nat
  /-- Loop parameter ids after both resources. -/
  args : List Nat
  /-- Ordered success fields of the loop, before the final unit. -/
  fields : List Nat
  /-- User type of the outer panic result. -/
  outer : List Nat
  /-- User type of the loop panic result. -/
  inner : List Nat
  /-- Immediate panic wrappers required by this profile. -/
  codes : List Int

private def shapeAt (p : Sierra) (id : Nat) : Option Shape := do
  let missing := 29721761890975875353235833581453094220424382983267374
  let empty := 375233589013918064796019
  if plainType p id "felt252" then
    return ⟨id,id,[id,id,id],[id,id],
      [3781419609,1294779531,2850182087,4225787322,3600103873,2077540448,3810641450,1056827],
      [1501908758,2458820057,730242581,1788829316,3208649453,4010477048,2201927095,7104226],
      [missing,empty]⟩
  if plainType p id "u16" then
    guard (Automatic.uniqueType p "u16" typeArg [] == some id)
    return ⟨id,id,[id,id],[id,id],
      [3686656575,3643592678,807990005,3513708948,3079529315,1381774004,1636521170,40250752],
      [886994392,1915385029,3513196406,1426798412,1893937450,929559477,1309746091,4530581],
      [155775200859838811096160292336445452151,155775200863573220731881744814274539383,empty]⟩
  guard (Automatic.pairId p == some id)
  let word ← Automatic.uniqueType p "u32" typeArg []
  let nonzero ← Automatic.uniqueType p "NonZero" typeArg [id] 2
  guard (Automatic.domain p nonzero == some (.divisor256 nonzero))
  return ⟨id,word,[id,nonzero,word],[word,id],
    [3312682938,806230876,2089360932,2994379634,832942750,2503675423,3437472202,61571115],
    [108420518,3906655492,4270884093,1796825255,3264899808,3055199559,938153544,3042151],
    [155785504323917466144735657540098748279,missing,empty]⟩

private def tuple (p : Sierra) (fields : List Nat) : Option Nat := do
  let tag := [1380714691,777545161,640624565,3564344830,2506258596,2515665124,462026948,49159723]
  let [(n,_)] := p.types.filter fun (_,t) => Automatic.userId t == some tag &&
    Automatic.members t "Struct" == some fields | none
  return n

private def result (p : Sierra) (tag fields : List Nat) : Option (Nat × Ty × Nat) := do
  let [(id,d)] := p.types.filter fun (_,t) => t.generic == "Enum" && Automatic.userId t == some tag | none
  let (data,err,_) ← Automatic.successLayout p id
  let inner ← tuple p fields
  guard (Automatic.members d "Enum" == some [inner,err] && data.tag == some inner && data.flat)
  return (id,data,err)

/-- Exact declared identities in this program. -/
structure Layout where
  /-- RangeCheck. -/
  rc : Nat
  /-- GasBuiltin. -/
  gas : Nat
  /-- felt252. -/
  field : Nat
  /-- Panic marker. -/
  marker : Nat
  /-- Payload tuple. -/
  error : Nat
  /-- Open caller. -/
  caller : SFunc
  /-- Closed caller. -/
  main : SFunc
  /-- The single loop. -/
  loop : SFunc
  /-- Exact declaration and literal of each error. -/
  wrappers : List (SFunc × Int)
  /-- Unique terminal maker. -/
  maker : SFunc
  /-- The derived net credit bound. -/
  room : Nat

/-- Non-runtime costs, after the solver has checked every branch. -/
structure Pricing (p : Sierra) (md : Meta) where
  /-- External cost table. -/
  table : HairyCairoChecker.Gas.Costs
  /-- Digest to which the cost table is bound. -/
  digest : String
  /-- Actual wallet and funded graph. -/
  settlement : HairyCairoChecker.Gas.Settlement p table
  /-- The funded solver selected these rows. -/
  solved : HairyCairoChecker.Gas.settle p table digest = .ok settlement
  /-- Constant charges and refunds in exact statement order. -/
  amounts : settlement.rows = md.gas
  /-- No cost-table token schedule. -/
  plain : md.usages = [] ∧ table.usages = md.gas.map (fun t => (t.1,List.replicate 7 0))

/-- Reject unpriced, runtime-token or detached metadata. -/
def price (p : Sierra) (md : Meta) (table : HairyCairoChecker.Gas.Costs) (digest : String) :
    Except String (Pricing p md) := do
  let ⟨settlement,solved⟩ ← Automatic.attach (HairyCairoChecker.Gas.settle p table digest)
  if tied : settlement.rows = md.gas ∧ md.usages = [] ∧
      table.usages = md.gas.map (fun t => (t.1,List.replicate 7 0)) then
    return ⟨table,digest,settlement,solved,tied.1,tied.2⟩
  else throw "OBL-CHARGED: detached metadata or nonconstant charges"

/-- Check nominal signatures, exact helper extents and every gas site.
The traversal separately checks cumulative credit on each reachable path. -/
def layout (p : Sierra) (md : Meta) : Option Layout := do
  let caller :: main :: loop :: tail := p.funcs | none
  let maker ← tail.getLast?
  let wrappers := tail.dropLast
  let gas ← Automatic.gasId p
  let rc ← Automatic.uniqueType p "RangeCheck" typeArg []
  let field ← Automatic.uniqueType p "felt252" typeArg []
  let [_,_,(_,input)] := caller.params | none
  let a ← shapeAt p input
  let unit ← tuple p []
  let (out,_,error) ← result p a.outer [a.word]
  let (inner,_,err) ← result p a.inner (a.fields ++ [unit])
  let [marker,array] ← Automatic.members (← p.types.lookup error) "Struct" | none
  guard (err == error && tuple p [marker,array] == some error &&
    Automatic.uniqueType p "Array" typeArg [field] 2 == some array)
  let same := p.types.filter fun (_,d) => d.generic == "Struct" &&
    Automatic.userId d == (p.types.lookup marker).bind Automatic.userId
  guard (same.length == 1 && (p.types.filter (fun (_,d) => d.generic == "Enum")).length == 2)
  let entry := fun (f : SFunc) (args : List Nat) (id : Nat) =>
    f.params.map Prod.fst == List.range (2 + args.length) && f.params.map Prod.snd == rc::gas::args &&
    f.rets == [rc,gas,id]
  guard (caller.entry == 0 && main.entry > 0 && main.entry < loop.entry &&
    entry caller [a.input] out && entry main [] out && entry loop a.args inner)
  guard (maker.params == [(0,field)] && maker.rets == [error] && maker.entry+6 == p.stmts.size)
  let first ← wrappers.head?
  guard (loop.entry + 1 < first.entry && wrappers.length == a.codes.length)
  for (f,j) in wrappers.zipIdx do
    guard (f.params.isEmpty && f.rets == [error] && f.entry == first.entry+4*j)
  guard (maker.entry == first.entry + 4*wrappers.length)
  guard (p.types.all fun (n,_) => (p.declared.lookup n).isSome && Automatic.propertiesMatch p n)
  let charge ← md.gas.lookup (loop.entry+1)
  guard (0 < charge && charge < 2^64 && md.usages.isEmpty)
  let mut refund := 0
  for (i,k) in md.gas do
    let (op,_,_) ← sourceAt p md i
    if i == loop.entry+1 then guard (op == .withdrawGas charge)
    else
      guard (op == .redepositGas k && i < first.entry && (k == 0 || loop.entry+1 < i))
      refund := max refund k
  let room := Math.Charged.margin charge refund
  guard (refund < 2^64)
  return ⟨rc,gas,field,marker,error,caller,main,loop,wrappers.zip a.codes,maker,room⟩

/-- A charged signature retains the full ordinary parameter types. -/
def signature (p : Sierra) (l : Layout) (f : SFunc) : Option Signature := do
  let [rc,gas,id] := f.rets | none
  guard (rc == l.rc && gas == l.gas)
  let (t,_,_) ← Automatic.successLayout p id
  return ⟨f.entry,f.params.map Prod.fst,← Automatic.inputDomains p f,id,t,l.room⟩

/-- Actual payload helper, with all nominal declarations checked. -/
def makerAt (p : Sierra) (md : Meta) (l : Layout) :
    Except String (PLift (MakePayload (strictMeaning p md) l.maker.entry 0 1 2 3 4)) := do
  let i := l.maker.entry
  let ⟨b,alloc⟩ ← bindAt p md i .arrayNew "array_new" l.field []
  let ⟨c,append⟩ ← bindAt p md (i+1) .arrayAppend "array_append" l.field [b,0]
  let ⟨d,marker⟩ ← bindAt p md (i+2) .structConstruct "struct_construct" l.marker []
  let ⟨e,pack⟩ ← bindAt p md (i+3) .structConstruct "struct_construct" l.error [d,c]
  let ⟨store⟩ ← saveAt p md (i+4) l.error e
  let ⟨ret⟩ ← retAt p md (i+5) [e]
  if h : b = 1 ∧ c = 2 ∧ d = 3 ∧ e = 4 then
    return ⟨by obtain ⟨rfl,rfl,rfl,rfl⟩ := h; exact ⟨by decide,alloc,append,marker,pack,store,ret⟩⟩
  else throw "OBL-CHARGED: altered panic helper"

/-- An exact declared panic literal, copied and forwarded once. -/
def payloadAt (p : Sierra) (md : Meta) (l : Layout) (f : SFunc) (word : Int) :
    Except String (PLift (Payload (strictMeaning p md) f.entry l.maker.entry word)) := do
  let i := f.entry
  let some (.invoke lf _ _) := p.stmts[i]? | throw "OBL-CHARGED: missing constant"
  let some decl := p.libfuncs.lookup lf | throw "OBL-CHARGED: missing literal declaration"
  unless (Automatic.ruleFor p decl (.const word)).any (fun rule =>
      rule.inputs.isEmpty && rule.outputs == [[scalar .field]]) do
    throw "OBL-CHARGED: expected canonical field literal"
  let ⟨literal⟩ ← OutcomeSteps.literal p md i 0 word
  let ⟨copy⟩ ← saveAt p md (i+1) l.field 0
  let ⟨call⟩ ← OutcomeSteps.direct p md (i+2) l.maker.entry [0] [0] [1]
  let ⟨ret⟩ ← retAt p md (i+3) [1]
  let ⟨maker⟩ ← makerAt p md l
  return ⟨literal,copy,call,ret,maker⟩

/-- All transfer prices come from a graph with a checked funded wallet. -/
theorem Pricing.funded {p : Sierra} {md : Meta} (rates : Pricing p md) :
    HairyCairoSpec.Gas.funded rates.settlement.graph rates.settlement.solution.reserve
      rates.settlement.solution.amount :=
  HairyCairoChecker.Gas.solve_funded rates.settlement.solved

end HairyCairoChecker.V1.Charged
