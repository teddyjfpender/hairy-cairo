import HairyCairoChecker.SierraCasm.OutcomeSteps
import HairyCairoSpec.Refine.SignedMix

/-! # Universal signed-byte result for a checked Sierra function

Construct evidence for every statement in the arithmetic body and its panic
helpers. The integer theorem is independent of lowering, metadata and VM
execution. Compose it with the ordinary all-entry outcome check for agreement
with the evaluator and with each admitted returning machine execution.
-/

namespace HairyCairoChecker.V1.SignedMix

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.TypedFlow.SignedMix
open HairyCairoSpec.Math.SignedMix
open HairyCairoChecker.V1.OutcomeSteps

private def reject {α : Type} (i : Nat) (why : String) : Except String α :=
  .error s!"OBL-SIGNED-MIX: statement {i}: {why}"

private def panicAt (p : Sierra) (md : Meta) (i r x y : Nat) (fault : Fault) :
    Except String (PLift (Panic (strictMeaning p md) i r x y fault)) := do
  let ⟨call⟩ ← direct p md i fault.entry [] [] [x]
  let ⟨payload,wrap⟩ ← failureAt p md i r x y fault.entry 159 fault.code
  return ⟨call,payload,wrap⟩

private def finishAt (p : Sierra) (md : Meta) (i r v x y : Nat) :
    Except String (PLift (Finish (strictMeaning p md) i r v x y)) := do
  let ⟨pack⟩ ← step p md i "struct_construct" .structConstruct [v] [x]
  let ⟨init⟩ ← step p md (i+1) "enum_init" (.enumInit 0 1) [x] [y]
  let ⟨sr⟩ ← save p md (i+2) r
  let ⟨sy⟩ ← save p md (i+3) y
  let ⟨ret⟩ ← AutomaticOutcome.retAt p md (i+4) [r,y]
  if h : r ≠ v ∧ r ≠ x ∧ r ≠ y then
    return ⟨h.1,h.2.1,h.2.2,pack,init,sr,sy,ret⟩
  else reject i "overlapping range binding"

private def doubleAt (p : Sierra) (md : Meta) :
    Except String (PLift (Double (strictMeaning p md))) := do
  let ⟨entry⟩ ← AutomaticOutcome.alignAt p md 6
  let ⟨forget⟩ ← step p md 7 "drop" .drop [12] []
  let ⟨two⟩ ← literal p md 8 15 2
  let ⟨mul⟩ ← step p md 9 "i8_wide_mul" .intWideMul [4,15] [16]
  let ⟨store⟩ ← save p md 10 16
  let ⟨cast⟩ ← invoke p md 11 "downcast" (.downcastBoth (-128) 128) [11,16]
    [(12,[17,18]),(18,[19])]
  let ⟨ok⟩ ← AutomaticOutcome.alignAt p md 12
  let ⟨ret⟩ ← finishAt p md 13 17 18 20 21
  let ⟨bad⟩ ← AutomaticOutcome.alignAt p md 18
  let ⟨err⟩ ← panicAt p md 19 19 22 23 .multiplication
  return ⟨entry,forget,two,mul,store,cast,ok,ret,bad,err⟩

private def halveAt (p : Sierra) (md : Meta) :
    Except String (PLift (Halve (strictMeaning p md))) := do
  let ⟨entry⟩ ← AutomaticOutcome.alignAt p md 58
  let ⟨forget⟩ ← step p md 59 "drop" .drop [27] []
  let ⟨two⟩ ← literal p md 60 48 2
  let ⟨store⟩ ← save p md 61 48
  let ⟨div⟩ ← step p md 62 "bounded_int_div_rem" (.boundedDiv 128 128) [33,34,48] [49,50,51]
  let ⟨cq⟩ ← step p md 63 "upcast" .passthrough [50] [52]
  let ⟨cr⟩ ← step p md 64 "upcast" .passthrough [51] [53]
  let ⟨drop⟩ ← step p md 65 "drop" .drop [53] []
  let ⟨ret⟩ ← finishAt p md 66 49 52 54 55
  return ⟨entry,forget,two,store,div,cq,cr,drop,ret⟩

private def negateAt (p : Sierra) (md : Meta) :
    Except String (PLift (Negate (strictMeaning p md))) := do
  let ⟨entry⟩ ← AutomaticOutcome.alignAt p md 24
  let ⟨forget⟩ ← step p md 25 "drop" .drop [14] []
  let ⟨trim⟩ ← invoke p md 26 "bounded_int_trim_min" (.trim (-128)) [4] [(27,[]),(33,[24])]
  let ⟨bad⟩ ← AutomaticOutcome.alignAt p md 27
  let ⟨err⟩ ← panicAt p md 28 13 25 26 .negation
  let ⟨ok⟩ ← AutomaticOutcome.alignAt p md 33
  let ⟨one⟩ ← literal p md 34 27 (-1)
  let ⟨dup⟩ ← step p md 35 "dup" .dup [27] [27,28]
  let ⟨mul⟩ ← step p md 36 "bounded_int_mul" (.feltBinOp .mul) [24,28] [29]
  let ⟨cast⟩ ← step p md 37 "upcast" .passthrough [29] [30]
  let ⟨store⟩ ← save p md 38 30
  let ⟨sign⟩ ← invoke p md 39 "bounded_int_constrain" (.constrainInt 0) [13,30] [(40,[31,32]),(58,[33,34])]
  let ⟨halve⟩ ← halveAt p md
  return ⟨entry,forget,trim,bad,err,ok,one,dup,mul,cast,store,sign,halve⟩

private def alternateAt (p : Sierra) (md : Meta) :
    Except String (PLift (NegativeQuotient (strictMeaning p md))) := do
  let ⟨entry⟩ ← AutomaticOutcome.alignAt p md 40
  let ⟨d1⟩ ← step p md 41 "dup" .dup [27] [27,35]
  let ⟨m1⟩ ← step p md 42 "bounded_int_mul" (.feltBinOp .mul) [32,35] [36]
  let ⟨two⟩ ← literal p md 43 37 2
  let ⟨sx⟩ ← save p md 44 36
  let ⟨sy⟩ ← save p md 45 37
  let ⟨div⟩ ← step p md 46 "bounded_int_div_rem" (.boundedDiv 129 128) [31,36,37] [38,39,40]
  let ⟨d2⟩ ← step p md 47 "dup" .dup [27] [27,41]
  let ⟨mq⟩ ← step p md 48 "bounded_int_mul" (.feltBinOp .mul) [39,41] [42]
  let ⟨cq⟩ ← step p md 49 "upcast" .passthrough [42] [43]
  let ⟨mr⟩ ← step p md 50 "bounded_int_mul" (.feltBinOp .mul) [40,27] [44]
  let ⟨cr⟩ ← step p md 51 "upcast" .passthrough [44] [45]
  let ⟨drop⟩ ← step p md 52 "drop" .drop [45] []
  let ⟨ret⟩ ← finishAt p md 53 38 43 46 47
  return ⟨entry,d1,m1,two,sx,sy,div,d2,mq,cq,mr,cr,drop,ret⟩

private def bodyAt (p : Sierra) (md : Meta) :
    Except String (PLift (Body (strictMeaning p md))) := do
  let some (.signedOverflow _ _ target,_,_) := sourceAt p md 0 | reject 0 "missing subtraction"
  let ⟨sub⟩ ← invoke p md 0 "i8_overflowing_sub_impl" (.signedOverflow true 128 target)
    [0,1,2] [(1,[3,4]),(71,[5,6]),(78,[7,8])]
  let ⟨entry⟩ ← AutomaticOutcome.alignAt p md 1
  let ⟨zero⟩ ← literal p md 2 9 0
  let ⟨dup⟩ ← step p md 3 "dup" .dup [4] [4,10]
  let ⟨store⟩ ← save p md 4 9
  let ⟨cmp⟩ ← invoke p md 5 "i8_diff" (.intDiff 256) [3,10,9] [(6,[11,12]),(24,[13,14])]
  let ⟨dbl⟩ ← doubleAt p md
  let ⟨neg⟩ ← negateAt p md
  let ⟨alt⟩ ← alternateAt p md
  let ⟨low⟩ ← AutomaticOutcome.alignAt p md 71
  let ⟨dropLow⟩ ← step p md 72 "drop" .drop [6] []
  let ⟨under⟩ ← panicAt p md 73 5 56 57 .underflow
  let ⟨high⟩ ← AutomaticOutcome.alignAt p md 78
  let ⟨dropHigh⟩ ← step p md 79 "drop" .drop [8] []
  let ⟨over⟩ ← panicAt p md 80 7 58 59 .overflow
  return ⟨sub,⟨entry,zero,dup,store,cmp,dbl,neg⟩,alt,low,dropLow,under,high,dropHigh,over⟩

/-- The independently recognized arithmetic function in the parsed program. -/
structure Source (p : Sierra) (md : Meta) (f : SFunc) : Prop where
  /-- The actual first declaration, without using any debug name. -/
  first : p.funcs[0]? = some f
  /-- Exact control-flow entry point. -/
  entry : f.entry = 0
  /-- Actual formal parameters in declaration order. -/
  params : f.params.map Prod.fst = [0,1,2]
  /-- The entire numerical domain. -/
  arguments : Automatic.inputDomains p f = some domain
  /-- A two-way nominal signed-byte result with a range pointer. -/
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
    reject 0 "duplicate declaration or overlapping entry"
  let some rc := Automatic.uniqueType p "RangeCheck" typeArg [] | reject 0 "range pointer"
  let some word := Automatic.uniqueType p "i8" typeArg [] | reject 0 "signed byte"
  match hf : p.funcs[0]? with
  | none => reject 0 "missing first function"
  | some f =>
    let [_,id] := f.rets | reject 0 "expected range and panic result"
    let some (data,_,_) := Automatic.successLayout p id | reject 0 "panic result layout"
    let some tuple := data.tag | reject 0 "nominal tuple"
    unless f.params.map Prod.snd == [rc,word,word] && f.rets == [rc,id] do
      reject 0 "nominal input or result signature"
    if h : f.entry = 0 ∧ f.params.map Prod.fst = [0,1,2] ∧
        Automatic.inputDomains p f = some domain ∧ AutomaticOutcome.post p f = some (goal id tuple) then
      let ⟨body⟩ ← bodyAt p md
      if ready : AutomaticOutcome.entryValid p md f then
        return ⟨f,hf,h.1,h.2.1,h.2.2.1,⟨id,tuple,h.2.2.2⟩,body,ready⟩
      else reject 0 "entry failed semantic analysis"
    else reject 0 "incorrect entry, parameters or result"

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
    Automatic.Admissible p f args ↔ ∃ q x y, Byte x ∧ Byte y ∧ args = inputs q x y := by
  rw [← domain_exact]
  constructor
  · rintro ⟨ins,h,ht⟩
    rw [v.arguments] at h
    cases h
    exact ht
  · exact fun ok => ⟨_,v.arguments,ok⟩

/-- Direct numerical specification for all strict Sierra reductions. -/
theorem Source.family (v : Source p md f) (ha : Byte a) (hb : Byte b) (H : RunContext) :
    TypedFlow.Family (strictMeaning p md) H f.entry (Refine.Env.ofList (f.params.map Prod.fst)
      (inputs rc a b)) (result rc a b) := by
  rw [v.entry,v.params]
  exact v.body.family ha hb

/-- The generic evaluator must coincide with the independently derived
integer answer. A common Sierra return suffices for typed-family uniqueness.
No CASM translation, accepted certificate or machine image is assumed. -/
theorem Source.agreement (v : Source p md f) (ha : Byte a) (hb : Byte b) :
    AutomaticOutcome.evaluate p md f (inputs rc a b) = .ok (result rc a b) := by
  obtain ⟨id,tuple,hg⟩ := v.output
  exact agreement_of_family v.ready (v.admissible.mpr ⟨rc,a,b,ha,hb,rfl⟩) hg
    (result_admitted id tuple rc a b) (v.family ha hb)

/-- Exact evaluator graph including rejection outside the signed-byte domain.
The two independent indices cover all 65,536 pairs at every range base. -/
theorem Source.evaluation_iff {o : Outcome} (v : Source p md f) :
    AutomaticOutcome.evaluate p md f args = .ok o ↔
      ∃ q i j, args = inputs q (operand i) (operand j) ∧ o = result q (operand i) (operand j) := by
  constructor
  · intro ev
    have ok := (AutomaticOutcome.evaluate_sound ev ⟨fun _ => none,0⟩).1
    obtain ⟨q,i,j,rfl⟩ := domain_enumeration.mp (domain_exact.mpr (v.admissible.mp ok))
    rw [v.agreement (operand_range i) (operand_range j)] at ev
    cases ev
    exact ⟨q,i,j,rfl,rfl⟩
  · rintro ⟨q,i,j,rfl,rfl⟩
    exact v.agreement (operand_range i) (operand_range j)

/-- A returning machine run must place exactly the predicted four words on
the stack, modulo the free panic address. Existence is a separate premise. -/
theorem Source.machine {mem : Memory} {base : Nat} {s t : Registers}
    (v : Source p md f) (h : AutomaticOutcome.check p c cert md = .ok r)
    (ha : Byte a) (hb : Byte b)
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
    (v : Source p md f) (ha : Byte a) (hb : Byte b)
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

end HairyCairoChecker.V1.SignedMix
