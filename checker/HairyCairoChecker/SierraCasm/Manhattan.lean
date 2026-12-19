import HairyCairoChecker.SierraCasm.OutcomeSteps
import HairyCairoSpec.Refine.Manhattan

/-! # Bind the universal Manhattan law to a checked Sierra Point function

All inputs, branch targets and live bindings come from the parsed function.
Unreachable arms remain checked source and retain the ordinary typed entry
and backend obligations. No fixture value appears in the equivalence.
-/

namespace HairyCairoChecker.V1.Manhattan

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.TypedFlow.Manhattan
open HairyCairoSpec.Math.Manhattan
open HairyCairoChecker.V1.OutcomeSteps
open AutomaticOutcome (alignAt retAt)

private def reject {α : Type} (why : String) : Except String α :=
  .error s!"OBL-MANHATTAN: {why}"

private def move (p : Sierra) (md : Meta) (i x y : Nat) :=
  step p md i "store_temp" .storeTemp [x] [y]

private def jumpAt (p : Sierra) (md : Meta) (i j : Nat) :=
  invoke p md i "jump" .jump [] [(j,[])]

private def wordAt (p : Sierra) (md : Meta) (i r x s y j t : Nat) :=
  invoke p md i "downcast" (.downcastNonnegative (2^64)) [r,x] [(i+1,[s,y]),(j,[t])]

private def firstAt (p : Sierra) (md : Meta) :
    Except String (PLift (First (strictMeaning p md))) := do
  let ⟨unpack⟩ ← step p md 0 "struct_deconstruct" (.structDeconstruct [1,1]) [1] [2,3]
  let ⟨zero⟩ ← literal p md 1 4 0
  let ⟨dup⟩ ← step p md 2 "dup" .dup [2] [2,5]
  let ⟨copy⟩ ← step p md 3 "dup" .dup [4] [4,6]
  let ⟨store⟩ ← save p md 4 6
  let ⟨cmp⟩ ← invoke p md 5 "i64_diff" (.intDiff (2^64)) [0,5,6] [(6,[7,8]),(18,[9,10])]
  let ⟨pos⟩ ← alignAt p md 6
  let ⟨dp⟩ ← step p md 7 "drop" .drop [8] []
  let ⟨up⟩ ← wordAt p md 8 7 2 11 12 13 13
  let ⟨pass⟩ ← alignAt p md 9
  let ⟨rp⟩ ← move p md 10 11 14
  let ⟨wp⟩ ← move p md 11 12 15
  let ⟨go⟩ ← jumpAt p md 12 35
  let ⟨neg⟩ ← alignAt p md 18
  let ⟨dn⟩ ← step p md 19 "drop" .drop [10] []
  let ⟨trim⟩ ← invoke p md 20 "bounded_int_trim_min" (.trim (-(2^63))) [2] [(21,[]),(26,[17])]
  let ⟨bad⟩ ← alignAt p md 21
  let ⟨dz⟩ ← step p md 22 "drop" .drop [4] []
  let ⟨dy⟩ ← step p md 23 "drop" .drop [3] []
  let ⟨sr⟩ ← move p md 24 9 18
  let ⟨fail⟩ ← jumpAt p md 25 55
  let ⟨ok⟩ ← alignAt p md 26
  let ⟨one⟩ ← literal p md 27 19 (-1)
  let ⟨mul⟩ ← step p md 28 "bounded_int_mul" (.feltBinOp .mul) [17,19] [20]
  let ⟨cast⟩ ← step p md 29 "upcast" .passthrough [20] [21]
  let ⟨st⟩ ← save p md 30 21
  let ⟨un⟩ ← wordAt p md 31 9 21 22 23 88 24
  let ⟨good⟩ ← alignAt p md 32
  let ⟨rn⟩ ← move p md 33 22 14
  let ⟨wn⟩ ← move p md 34 23 15
  return ⟨unpack,zero,dup,copy,store,cmp,pos,dp,up,pass,rp,wp,go,neg,dn,trim,bad,
    dz,dy,sr,fail,ok,one,mul,cast,st,un,good,rn,wn⟩

private def sumAt (p : Sierra) (md : Meta) :
    Except String (PLift (TypedFlow.Manhattan.Sum (strictMeaning p md))) := do
  let ⟨add⟩ ← invoke p md 69 "u64_overflowing_add" (.smallAdd (2^64)) [33,15,34]
    [(70,[44,45]),(77,[46,47])]
  let ⟨entry⟩ ← alignAt p md 70
  let ⟨inner⟩ ← step p md 71 "enum_init" (.enumInit 0 0) [45] [48]
  let ⟨pack⟩ ← step p md 72 "struct_construct" .structConstruct [48] [49]
  let ⟨outer⟩ ← step p md 73 "enum_init" (.enumInit 0 0) [49] [50]
  let ⟨sr⟩ ← save p md 74 44
  let ⟨sv⟩ ← save p md 75 50
  let ⟨ret⟩ ← retAt p md 76 [44,50]
  return ⟨add,entry,inner,pack,outer,sr,sv,ret⟩

private def secondAt (p : Sierra) (md : Meta) :
    Except String (PLift (Second (strictMeaning p md))) := do
  let ⟨dup⟩ ← step p md 35 "dup" .dup [3] [3,25]
  let ⟨store⟩ ← save p md 36 4
  let ⟨cmp⟩ ← invoke p md 37 "i64_diff" (.intDiff (2^64)) [14,25,4] [(38,[26,27]),(49,[28,29])]
  let ⟨pos⟩ ← alignAt p md 38
  let ⟨dp⟩ ← step p md 39 "drop" .drop [27] []
  let ⟨up⟩ ← wordAt p md 40 26 3 30 31 45 32
  let ⟨pass⟩ ← alignAt p md 41
  let ⟨rp⟩ ← move p md 42 30 33
  let ⟨wp⟩ ← move p md 43 31 34
  let ⟨go⟩ ← jumpAt p md 44 69
  let ⟨neg⟩ ← alignAt p md 49
  let ⟨dn⟩ ← step p md 50 "drop" .drop [29] []
  let ⟨trim⟩ ← invoke p md 51 "bounded_int_trim_min" (.trim (-(2^63))) [3] [(52,[]),(60,[35])]
  let ⟨bad⟩ ← alignAt p md 52
  let ⟨drop⟩ ← step p md 53 "drop" .drop [15] []
  let ⟨sr⟩ ← move p md 54 28 18
  let ⟨ok⟩ ← alignAt p md 60
  let ⟨one⟩ ← literal p md 61 38 (-1)
  let ⟨mul⟩ ← step p md 62 "bounded_int_mul" (.feltBinOp .mul) [35,38] [39]
  let ⟨cast⟩ ← step p md 63 "upcast" .passthrough [39] [40]
  let ⟨st⟩ ← save p md 64 40
  let ⟨un⟩ ← wordAt p md 65 28 40 41 42 84 43
  let ⟨good⟩ ← alignAt p md 66
  let ⟨rn⟩ ← move p md 67 41 33
  let ⟨wn⟩ ← move p md 68 42 34
  let ⟨sum⟩ ← sumAt p md
  return ⟨dup,store,cmp,pos,dp,up,pass,rp,wp,go,neg,dn,trim,bad,drop,sr,ok,
    one,mul,cast,st,un,good,rn,wn,sum⟩

private def unreachableAt (p : Sierra) (md : Meta) :
    Except String (PLift (Unreachable (strictMeaning p md))) := do
  let ⟨a⟩ ← alignAt p md 13
  let ⟨a0⟩ ← step p md 14 "drop" .drop [4] []
  let ⟨ay⟩ ← step p md 15 "drop" .drop [3] []
  let ⟨ar⟩ ← move p md 16 13 16
  let ⟨aj⟩ ← jumpAt p md 17 92
  let ⟨b⟩ ← alignAt p md 45
  let ⟨bx⟩ ← step p md 46 "drop" .drop [15] []
  let ⟨br⟩ ← move p md 47 32 16
  let ⟨bj⟩ ← jumpAt p md 48 92
  let ⟨ov⟩ ← alignAt p md 77
  let ⟨forget⟩ ← step p md 78 "drop" .drop [47] []
  let ⟨call⟩ ← direct p md 79 161 [] [] [51]
  let ⟨err,wrap⟩ ← failureAt p md 79 46 51 52 161 165 155801121779312277930962096923588980599
  let ⟨c⟩ ← alignAt p md 84
  let ⟨cx⟩ ← step p md 85 "drop" .drop [15] []
  let ⟨cr⟩ ← move p md 86 43 16
  let ⟨cj⟩ ← jumpAt p md 87 92
  let ⟨d⟩ ← alignAt p md 88
  let ⟨d0⟩ ← step p md 89 "drop" .drop [4] []
  let ⟨dy⟩ ← step p md 90 "drop" .drop [3] []
  let ⟨dr⟩ ← move p md 91 24 16
  let ⟨unit⟩ ← step p md 92 "struct_construct" .structConstruct [] [53]
  let ⟨empty⟩ ← step p md 93 "enum_init" (.enumInit 1 1) [53] [54]
  let ⟨tuple⟩ ← step p md 94 "struct_construct" .structConstruct [54] [55]
  let ⟨outer⟩ ← step p md 95 "enum_init" (.enumInit 0 0) [55] [56]
  let ⟨store⟩ ← save p md 96 56
  let ⟨ret⟩ ← retAt p md 97 [16,56]
  return ⟨a,a0,ay,ar,aj,b,bx,br,bj,ov,forget,call,err,wrap,c,cx,cr,cj,d,d0,dy,dr,
    unit,empty,tuple,outer,store,ret⟩

private def bodyAt (p : Sierra) (md : Meta) :
    Except String (PLift (Body (strictMeaning p md))) := do
  let ⟨first⟩ ← firstAt p md
  let ⟨second⟩ ← secondAt p md
  let ⟨call⟩ ← direct p md 55 157 [] [] [36]
  let ⟨code,wrap⟩ ← failureAt p md 55 18 36 37 157 165 35801698773482960813348621808902645510007
  let ⟨other⟩ ← unreachableAt p md
  return ⟨first,second,⟨call,code,wrap⟩,other⟩

/-- The independently recognized Point function in the parsed program. -/
structure Source (p : Sierra) (md : Meta) (f : SFunc) : Prop where
  /-- The actual first declaration, without using any debug name. -/
  first : p.funcs[0]? = some f
  /-- Exact control-flow entry point. -/
  entry : f.entry = 0
  /-- Actual formal parameters in declaration order. -/
  params : f.params.map Prod.fst = [0,1]
  /-- The entire numerical domain. -/
  arguments : ∃ point, Automatic.inputDomains p f = some (domain point)
  /-- A two-way nominal unsigned option with a range pointer. -/
  output : ∃ id tuple, AutomaticOutcome.post p f = some (goal id tuple)
  /-- Every required statement is a fact about the actual strict meaning. -/
  body : Body (strictMeaning p md)
  /-- Sierra-only typed entry analysis, including the unreachable continuation. -/
  ready : AutomaticOutcome.entryValid p md f

/-- Recognize the mathematical specification without assuming a successful
translation, accepting a machine witness or inspecting reference outputs. -/
def inspect (p : Sierra) (md : Meta) : Except String {f // Source p md f} := do
  unless decide (p.funcs.map SFunc.id).Nodup && decide (p.funcs.map SFunc.entry).Nodup &&
      decide (p.types.map Prod.fst).Nodup && decide (p.libfuncs.map Prod.fst).Nodup do
    reject "duplicate declaration or overlapping entry"
  let some rc := Automatic.uniqueType p "RangeCheck" typeArg [] | reject "range pointer"
  let some word := Automatic.uniqueType p "i64" typeArg [] | reject "signed coordinate"
  match hf : p.funcs[0]? with
  | none => reject "missing first function"
  | some f =>
    let [_,id] := f.rets | reject "expected range and panic result"
    let some (data,_,_) := Automatic.successLayout p id | reject "panic result layout"
    let some tuple := data.tag | reject "nominal tuple"
    let [_,(_,point)] := f.params | reject "point parameter"
    let some decl := p.types.lookup point | reject "missing point"
    unless Automatic.members decl "Struct" == some [word,word] &&
        f.params.map Prod.snd == [rc,point] && f.rets == [rc,id] do
      reject "nominal input or result signature"
    if h : f.entry = 0 ∧ f.params.map Prod.fst = [0,1] ∧
        Automatic.inputDomains p f = some (domain point) ∧ AutomaticOutcome.post p f = some (goal id tuple) then
      let ⟨body⟩ ← bodyAt p md
      if ready : AutomaticOutcome.entryValid p md f then
        return ⟨f,hf,h.1,h.2.1,⟨point,h.2.2.1⟩,⟨id,tuple,h.2.2.2⟩,body,ready⟩
      else reject "entry failed semantic analysis"
    else reject "incorrect entry, parameters or result"

/-- A joint check retains the unmodified requirement for every declaration,
every path at every entry, and every lowering obligation. -/
def check (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) :
    Except String {d : SFunc × Report //
      Source p md d.1 ∧ AutomaticOutcome.check p c cert md = .ok d.2} := do
  let ⟨f,source⟩ ← inspect p md
  let ⟨r,h⟩ ← Automatic.attach (AutomaticOutcome.check p c cert md)
  return ⟨(f,r),source,h⟩

variable {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {f : SFunc} {r : Report}
  {args : List Sierra.Value} {rc : Felt} {a b : Int}

theorem Source.admissible (v : Source p md f) :
    Automatic.Admissible p f args ↔ ∃ q x y, Coordinate x ∧ Coordinate y ∧ args = inputs q x y := by
  obtain ⟨point,d⟩ := v.arguments
  rw [← domain_exact (point := point)]
  constructor
  · rintro ⟨ins,h,ht⟩
    rw [d] at h
    cases h
    exact ht
  · exact fun ok => ⟨_,d,ok⟩

/-- Direct numerical specification for all strict Sierra reductions. -/
theorem Source.family (v : Source p md f) (ha : Coordinate a) (hb : Coordinate b) (H : RunContext) :
    TypedFlow.Family (strictMeaning p md) H f.entry (Refine.Env.ofList (f.params.map Prod.fst)
      (inputs rc a b)) (result rc a b) := by
  rw [v.entry,v.params]
  exact v.body.family ha hb

/-- The generic evaluator must coincide with the independently derived
integer answer. A common Sierra return suffices for typed-family uniqueness.
No CASM translation, accepted certificate or machine image is assumed. -/
theorem Source.agreement (v : Source p md f) (ha : Coordinate a) (hb : Coordinate b) :
    AutomaticOutcome.evaluate p md f (inputs rc a b) = .ok (result rc a b) := by
  obtain ⟨id,tuple,hg⟩ := v.output
  exact agreement_of_family v.ready (v.admissible.mpr ⟨rc,a,b,ha,hb,rfl⟩) hg
    (result_admitted id tuple rc ha hb) (v.family ha hb)

/-- Exact evaluator graph over the full signed Point domain. Malformed
vectors, unsigned aliases and all unrelated results are excluded. -/
theorem Source.evaluation_iff {o : Outcome} (v : Source p md f) :
    AutomaticOutcome.evaluate p md f args = .ok o ↔
      ∃ q x y, Coordinate x ∧ Coordinate y ∧ args = inputs q x y ∧ o = result q x y := by
  constructor
  · intro ev
    have ok := (AutomaticOutcome.evaluate_sound ev ⟨fun _ => none,0⟩).1
    obtain ⟨q,x,y,hx,hy,rfl⟩ := v.admissible.mp ok
    rw [v.agreement hx hy] at ev
    cases ev
    exact ⟨q,x,y,hx,hy,rfl,rfl⟩
  · rintro ⟨q,x,y,hx,hy,rfl,rfl⟩
    exact v.agreement hx hy

/-- A selector-one inner Option is impossible, including with arbitrary padding. -/
theorem Source.never_none (v : Source p md f) (ha : Coordinate a) (hb : Coordinate b)
    (H : RunContext) (r z : Felt) :
    ¬ Returns (strictMeaning p md) H f.entry
      (Refine.Env.ofList (f.params.map Prod.fst) (inputs rc a b)) [[r],[0,1,z]] :=
  no_empty (v.family ha hb H) r z

/-- A returning machine run must place exactly the predicted four words on
the stack, modulo the free panic address. Existence is a separate premise. -/
theorem Source.machine {mem : Memory} {base : Nat} {s t : Registers}
    (v : Source p md f) (h : AutomaticOutcome.check p c cert md = .ok r)
    (ha : Coordinate a) (hb : Coordinate b)
    (run : Automatic.Run p c cert md r f (inputs rc a b) mem base s t) :
    ∃ ptr, (stackRef 4).eval mem t = some ((result rc a b).render ptr).flatten ∧ t.fp = s.fp := by
  obtain ⟨o,ptr,ev,_,stack,fp⟩ :=
    AutomaticOutcome.check_sound h (v.admissible.mpr ⟨rc,a,b,ha,hb,rfl⟩) run
  rw [v.agreement ha hb] at ev
  cases ev
  rw [rendered_size] at stack
  exact ⟨ptr,stack,fp⟩

/-- For an actual supplied witness, bind the exact chosen panic address,
heap word and CPU execution to the independent integer result. -/
theorem Source.realized {image : Array Felt} {steps e : Nat} {ptr : Felt}
    {word : Option Felt} {o : Outcome} {t : Registers}
    (v : Source p md f) (ha : Coordinate a) (hb : Coordinate b)
    (run : AutomaticOutcome.Realized p c cert md f image steps (inputs rc a b) r ptr word o e t) :
    o = result rc a b ∧
    Casm.Run (Automatic.memoryAt image) (steps+1)
      (Automatic.start c e (inputs rc a b)) (Automatic.exit t) ∧
    AutomaticOutcome.payload image t ptr (result rc a b) word ∧
    (stackRef 4).eval (Automatic.memoryAt image) t = some ((result rc a b).render ptr).flatten := by
  obtain ⟨_,_,machine,data,stack,_⟩ := run.total
  have ev := run.evaluated
  rw [v.agreement ha hb] at ev
  cases ev
  rw [rendered_size] at stack
  exact ⟨rfl,machine,data,stack⟩

end HairyCairoChecker.V1.Manhattan
