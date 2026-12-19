import HairyCairoChecker.SierraCasm.OutcomeSteps
import HairyCairoChecker.SierraCasm.EntryRuns
import HairyCairoSpec.Refine.Area

/-! # Bind the independent area law to the checked Sierra entry

Both supported enum encodings must select the same ordered source arms.
The independent proof does not rely on sample executions, pinned outputs
or the machine code realizing the source program.
-/

namespace HairyCairoChecker.V1.Area

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.TypedFlow.Area
open HairyCairoSpec.Math.Area
open HairyCairoChecker.V1.OutcomeSteps
open AutomaticOutcome (alignAt retAt)

private def reject {α : Type} (why : String) : Except String α :=
  .error s!"OBL-AREA: {why}"

private def dispatchAt (p : Sierra) (md : Meta) :
    Except String (PLift (Dispatch (strictMeaning p md))) := do
  let arms := [(1,[2]),(15,[3]),(33,[4])]
  match sourceAt p md 0 with
  | some (.enumMatchN ..,_,_) =>
    let ⟨h⟩ ← invoke p md 0 "enum_match" (.enumMatchN 2 [1,2,0] [0,0]) [1] arms
    return ⟨h⟩
  | some (.enumV2 ..,_,_) =>
    let ⟨h⟩ ← invoke p md 0 "enum_match_v2" (.enumV2 false [1,2,0] #[]) [1] arms
    return ⟨h⟩
  | _ => reject "expected an unboxed three-way match"

private def successAt (p : Sierra) (md : Meta) (i r x y z : Nat) :
    Except String (PLift (Success (strictMeaning p md) i r x y z)) := do
  let ⟨pack⟩ ← step p md i "struct_construct" .structConstruct [x] [y]
  let ⟨init⟩ ← step p md (i+1) "enum_init" (.enumInit 0 1) [y] [z]
  let ⟨sr⟩ ← save p md (i+2) r
  let ⟨sv⟩ ← save p md (i+3) z
  let ⟨ret⟩ ← retAt p md (i+4) [r,z]
  return ⟨pack,init,sr,sv,ret⟩

private def productAt (p : Sierra) (md : Meta) (i a b c r x t y z : Nat) :
    Except String (PLift (Product (strictMeaning p md) i a b c r x t y z)) := do
  let ⟨mul⟩ ← step p md i "u32_wide_mul" (.wideMul (2^32)) [a,b] [c]
  let ⟨store⟩ ← save p md (i+1) c
  let ⟨cast⟩ ← invoke p md (i+2) "downcast" (.downcast (2^64) (2^32)) [0,c]
    [(i+3,[r,x]),(i+9,[t])]
  let ⟨ok⟩ ← alignAt p md (i+3)
  let ⟨done⟩ ← successAt p md (i+4) r x y z
  let ⟨bad⟩ ← alignAt p md (i+9)
  let ⟨move⟩ ← step p md (i+10) "store_temp" .storeTemp [t] [12]
  return ⟨mul,store,cast,ok,done,bad,move⟩

private def bodyAt (p : Sierra) (md : Meta) :
    Except String (PLift (Body (strictMeaning p md))) := do
  let ⟨dispatch⟩ ← dispatchAt p md
  let ⟨square⟩ ← alignAt p md 1
  let ⟨dup⟩ ← step p md 2 "dup" .dup [2] [2,5]
  let ⟨sq⟩ ← productAt p md 3 5 2 6 7 8 9 10 11
  let ⟨go⟩ ← invoke p md 14 "jump" .jump [] [(28,[])]
  let ⟨rect⟩ ← alignAt p md 15
  let ⟨unpack⟩ ← step p md 16 "struct_deconstruct" (.structDeconstruct [1,1]) [3] [13,14]
  let ⟨product⟩ ← productAt p md 17 13 14 15 16 17 18 19 20
  let ⟨call⟩ ← direct p md 28 105 [] [] [21]
  let ⟨panic,wrap⟩ ← failureAt p md 28 12 21 22 105 113 155785504327651875780457110017927835511
  let ⟨empty⟩ ← alignAt p md 33
  let ⟨drop⟩ ← step p md 34 "drop" .drop [4] []
  let ⟨zero⟩ ← literal p md 35 23 0
  let ⟨ok⟩ ← successAt p md 36 0 23 24 25
  return ⟨dispatch,square,dup,sq,go,rect,unpack,product,⟨call,panic,wrap⟩,empty,drop,zero,ok⟩

/-- Exact parsed entry together with the independent body and ordinary
Sierra-only analysis, without assuming a machine witness exists. -/
structure Source (p : Sierra) (md : Meta) (f : SFunc) : Prop where
  /-- Actual first declaration. -/
  first : p.funcs[0]? = some f
  /-- Entry of the checked dispatch. -/
  entry : f.entry = 0
  /-- Variable identifiers in declaration order. -/
  params : f.params.map Prod.fst = [0,1]
  /-- The entire relational input domain. -/
  arguments : ∃ shape, Automatic.inputDomains p f = some (domain shape)
  /-- One u32 success tuple or a panic payload. -/
  output : ∃ id tuple, AutomaticOutcome.post p f = some (goal id tuple)
  /-- All three arms and the shared failure continuation. -/
  body : Body (strictMeaning p md)
  /-- Ordinary entry analysis. -/
  ready : AutomaticOutcome.entryValid p md f

/-- Inspect the declaration, names, types, every statement and both
outcomes before deriving a source theorem. -/
def inspect (p : Sierra) (md : Meta) : Except String {f // Source p md f} := do
  unless decide (p.funcs.map SFunc.id).Nodup && decide (p.funcs.map SFunc.entry).Nodup &&
      decide (p.types.map Prod.fst).Nodup && decide (p.libfuncs.map Prod.fst).Nodup do
    reject "duplicate declaration or overlapping entry"
  let some rc := Automatic.uniqueType p "RangeCheck" typeArg [] | reject "range pointer"
  let some shape := Automatic.variantLayout p | reject "nominal three-way enum"
  match hf : p.funcs[0]? with
  | none => reject "missing first function"
  | some f =>
    let [_,id] := f.rets | reject "expected range and panic result"
    let some (data,_,_) := Automatic.successLayout p id | reject "panic result layout"
    let some tuple := data.tag | reject "nominal tuple"
    unless f.params.map Prod.snd == [rc,shape.id] && f.rets == [rc,id] do
      reject "nominal input or result signature"
    if h : f.entry = 0 ∧ f.params.map Prod.fst = [0,1] ∧
        Automatic.inputDomains p f = some (domain shape.id) ∧
        AutomaticOutcome.post p f = some (goal id tuple) then
      let ⟨body⟩ ← bodyAt p md
      if ready : AutomaticOutcome.entryValid p md f then
        return ⟨f,hf,h.1,h.2.1,⟨shape.id,h.2.2.1⟩,⟨id,tuple,h.2.2.2⟩,body,ready⟩
      else reject "entry failed semantic analysis"
    else reject "incorrect entry, parameters or result"

/-- Joint check preserving every ordinary all-entry backend obligation. -/
def check (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) :
    Except String {d : SFunc × Report //
      Source p md d.1 ∧ AutomaticOutcome.check p c cert md = .ok d.2} := do
  let ⟨f,source⟩ ← inspect p md
  let ⟨r,h⟩ ← Automatic.attach (AutomaticOutcome.check p c cert md)
  return ⟨(f,r),source,h⟩

variable {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {f : SFunc} {r : Report}
  {args : List Sierra.Value} {rc : Felt} {s : Shape}

theorem Source.admissible (v : Source p md f) :
    Automatic.Admissible p f args ↔ ∃ q shape, args = inputs q shape := by
  obtain ⟨id,d⟩ := v.arguments
  rw [← domain_exact (id := id)]
  constructor
  · rintro ⟨ins,h,ht⟩
    rw [d] at h
    cases h
    exact ht
  · exact fun ok => ⟨_,d,ok⟩

/-- The strict source relation for every heap, range pointer and shape. -/
theorem Source.family (v : Source p md f) (H : RunContext) :
    TypedFlow.Family (strictMeaning p md) H f.entry
      (Refine.Env.ofList (f.params.map Prod.fst) (inputs rc s)) (result rc s) := by
  rw [v.entry,v.params]
  exact v.body.family s

/-- The typed evaluator computes the independently defined area. -/
theorem Source.agreement (v : Source p md f) :
    AutomaticOutcome.evaluate p md f (inputs rc s) = .ok (result rc s) := by
  obtain ⟨id,tuple,hg⟩ := v.output
  exact agreement_of_family v.ready (v.admissible.mpr ⟨rc,s,rfl⟩) hg
    (result_admitted id tuple rc s) (fun _ => v.family _)

/-- Exact graph, excluding every malformed selector, padding or payload. -/
theorem Source.evaluation_iff {o : Outcome} (v : Source p md f) :
    AutomaticOutcome.evaluate p md f args = .ok o ↔
      ∃ q shape, args = inputs q shape ∧ o = result q shape := by
  constructor
  · intro ev
    have ok := (AutomaticOutcome.evaluate_sound ev ⟨fun _ => none,0⟩).1
    obtain ⟨q,shape,rfl⟩ := v.admissible.mp ok
    rw [v.agreement] at ev
    cases ev
    exact ⟨q,shape,rfl,rfl⟩
  · rintro ⟨q,shape,rfl,rfl⟩
    exact v.agreement

/-- A returning machine run places exactly the predicted words on the stack,
up to the unconstrained panic address. Existence remains a separate premise. -/
theorem Source.machine {mem : Memory} {base : Nat} {start stop : Registers}
    (v : Source p md f) (h : AutomaticOutcome.check p c cert md = .ok r)
    (run : Automatic.Run p c cert md r f (inputs rc s) mem base start stop) :
    ∃ ptr, (stackRef 4).eval mem stop = some ((result rc s).render ptr).flatten ∧ stop.fp = start.fp := by
  obtain ⟨o,ptr,ev,_,stack,fp⟩ := AutomaticOutcome.check_sound h (v.admissible.mpr ⟨rc,s,rfl⟩) run
  rw [v.agreement] at ev
  cases ev
  rw [rendered_size] at stack
  exact ⟨ptr,stack,fp⟩

/-- Supplied complete execution, exact area, chosen panic address and
contents of the concrete allocation all refer to the same memory. -/
theorem Source.realized {image : Array Felt} {steps e : Nat} {ptr : Felt}
    {word : Option Felt} {o : Outcome} {t : Registers} (v : Source p md f)
    (run : AutomaticOutcome.Realized p c cert md f image steps (inputs rc s) r ptr word o e t) :
    o = result rc s ∧
    Casm.Run (Automatic.memoryAt image) (steps+1)
      (Automatic.start c e (inputs rc s)) (Automatic.exit t) ∧
    AutomaticOutcome.payload image t ptr (result rc s) word ∧
    (stackRef 4).eval (Automatic.memoryAt image) t = some ((result rc s).render ptr).flatten := by
  obtain ⟨_,_,machine,data,stack,_⟩ := run.total
  have ev := run.evaluated
  rw [v.agreement] at ev
  cases ev
  rw [rendered_size] at stack
  exact ⟨rfl,machine,data,stack⟩

/-- Decode the actual supplied words, then apply the numerical theorem.
Neither the shape constructor nor a successful narrowing is a premise. -/
theorem Source.execution {image : Array Felt} {steps e : Nat} {ptr : Felt}
    {word : Option Felt} {o : Outcome} {t : Registers} (v : Source p md f)
    (run : AutomaticOutcome.Realized p c cert md f image steps args r ptr word o e t) :
    ∃ q shape, args = inputs q shape ∧ o = result q shape ∧
      Casm.Run (Automatic.memoryAt image) (steps+1)
        (Automatic.start c e args) (Automatic.exit t) ∧
      AutomaticOutcome.payload image t ptr (result q shape) word ∧
      (stackRef 4).eval (Automatic.memoryAt image) t = some ((result q shape).render ptr).flatten := by
  obtain ⟨q,shape,rfl,_⟩ := v.evaluation_iff.mp run.evaluated
  exact ⟨q,shape,rfl,v.realized run⟩

/-- Every area row of the installed execution gate has the same explicit
area law, return pointer, payload and complete post-RET stack. -/
theorem Source.installed {rows : List EntryRuns.Claim} {w : EntryRuns.Claim}
    (v : Source p md f) (batch : EntryRuns.Batch p c cert md r .family rows)
    (member : w ∈ rows) (first : w.index = 0) :
    ∃ q shape, w.args = inputs q shape ∧ w.results = (result q shape).render w.pointer ∧
      Casm.Run (Automatic.memoryAt w.image) (w.steps+1)
        (Automatic.start c w.entry w.args) (Automatic.exit w.stop) ∧
      AutomaticOutcome.payload w.image w.stop w.pointer (result q shape) w.word ∧
      (stackRef 4).eval (Automatic.memoryAt w.image) (Automatic.exit w.stop) =
        some ((result q shape).render w.pointer).flatten := by
  obtain ⟨g,row⟩ := batch.every w member
  have selected := row.selected
  rw [first,v.first] at selected
  cases selected
  obtain ⟨legal,_,_,cpu,_,stack,o,ptr,_,exactness,_,actual⟩ := row.live
  obtain ⟨q,shape,encoding⟩ := v.admissible.mp legal
  let H : RunContext := ⟨fun _ => none,0⟩
  have ret := ((exactness H).2 w.results).mpr ⟨ptr,actual⟩
  rw [encoding] at ret
  obtain ⟨_,render⟩ := ((v.family H).exact _).mp ret
  obtain ⟨id,tuple,post⟩ := v.output
  obtain ⟨reported,allowed,same,data⟩ := row.data
  have owner : Semantic.Allowed p f (result q shape) .family :=
    ⟨_,post,result_admitted id tuple q shape⟩
  cases allowed.unique owner (same.symm.trans render)
  rw [same,rendered_size] at stack
  exact ⟨q,shape,encoding,same,cpu,data,stack⟩

end HairyCairoChecker.V1.Area
