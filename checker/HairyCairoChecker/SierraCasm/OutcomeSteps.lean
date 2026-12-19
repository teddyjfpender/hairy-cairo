import HairyCairoChecker.SierraCasm.OutcomeRun
import HairyCairoSpec.Refine.OutcomeSteps

/-! # Read exact Sierra statements and identify a typed numerical result -/

namespace HairyCairoChecker.V1.OutcomeSteps

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow
open HairyCairoSpec.Refine.TypedFlow.OutcomeSteps (Payload)

private def reject {α : Type} (i : Nat) (why : String) : Except String α :=
  .error s!"OBL-OUTCOME-STEP: statement {i}: {why}"

/-- Require the actual source operation, arguments and ordered branch results.
Branches after the first and unconditional jumps use explicit targets. -/
def invoke (p : Sierra) (md : Meta) (i : Nat) (name : String) (op : Impl)
    (args : List Nat) (brs : List (Nat × List Nat)) :
    Except String (PLift (strictMeaning p md i = some (.invoke op.sem args brs))) := do
  let some (.invoke lf _ _) := p.stmts[i]? | reject i "expected invocation"
  let some d := p.libfuncs.lookup lf | reject i "missing declaration"
  unless d.generic == name do reject i s!"expected {name}"
  match src : sourceAt p md i with
  | some (actual,vs,branches) =>
    let targets := if op == .jump then brs.map (some ·.1) else none :: brs.tail.map (some ·.1)
    unless branches.map (·.target) == targets do
      reject i "incorrect raw branches"
    if h : actual = op ∧ vs = args ∧ branchTargets i branches = brs ∧
        deferredAt p md i = none ∧ actual ≠ .inverse then
      return ⟨by
        obtain ⟨rfl,rfl,rfl,hd,hi⟩ := h
        exact Automatic.ordinary src hd hi⟩
    else reject i "operator, arguments or branch results"
  | _ => reject i "unresolved operation"

/-- One fallthrough with the prescribed output bindings. -/
def step (p : Sierra) (md : Meta) (i : Nat) (name : String) (op : Impl)
    (args xs : List Nat) :=
  invoke p md i name op args [(i+1,xs)]

/-- A single store preserving the variable name. -/
def save (p : Sierra) (md : Meta) (i x : Nat) :=
  step p md i "store_temp" .storeTemp [x] [x]

/-- An actual integer immediate, before any arithmetic. -/
def literal (p : Sierra) (md : Meta) (i x : Nat) (k : Int) :=
  step p md i "const_as_immediate" (.const k) [] [x]

/-- A direct call with exact formal and actual arguments. -/
def direct (p : Sierra) (md : Meta) (i entry : Nat) (ps args xs : List Nat) :
    Except String (PLift (strictMeaning p md i = some (.call entry ps args xs))) := do
  match src : sourceAt p md i, call : directCallAt p md i with
  | none, some (f,vs,ys) =>
    if h : f.entry = entry ∧ f.params.map Prod.fst = ps ∧ vs = args ∧ ys = xs then
      return ⟨by rw [Automatic.direct src call,h.1,h.2.1,h.2.2.1,h.2.2.2]⟩
    else reject i "wrong panic helper or bindings"
  | _, _ => reject i "expected direct call"

private def makerAt (p : Sierra) (md : Meta) (base : Nat) :
    Except String (PLift (MakePayload (strictMeaning p md) base 0 1 2 3 4)) := do
  let ⟨alloc⟩ ← step p md base "array_new" .arrayNew [] [1]
  let ⟨append⟩ ← step p md (base+1) "array_append" .arrayAppend [1,0] [2]
  let ⟨marker⟩ ← step p md (base+2) "struct_construct" .structConstruct [] [3]
  let ⟨pack⟩ ← step p md (base+3) "struct_construct" .structConstruct [3,2] [4]
  let ⟨store⟩ ← save p md (base+4) 4
  let ⟨ret⟩ ← AutomaticOutcome.retAt p md (base+5) [4]
  return ⟨by decide,alloc,append,marker,pack,store,ret⟩

/-- Validate the immediate, allocator and selector of a checked failure. -/
def failureAt (p : Sierra) (md : Meta) (i r x y entry base : Nat) (word : Int) :
    Except String (PLift (Payload (strictMeaning p md) entry base word ∧
      Wrap (strictMeaning p md) (i+1) x y 0 (some r))) := do
  let ⟨code⟩ ← literal p md entry 0 word
  let ⟨store⟩ ← save p md (entry+1) 0
  let ⟨pass⟩ ← direct p md (entry+2) base [0] [0] [1]
  let ⟨endCall⟩ ← AutomaticOutcome.retAt p md (entry+3) [1]
  let ⟨maker⟩ ← makerAt p md base
  let ⟨init⟩ ← step p md (i+1) "enum_init" (.enumInit 1 0) [x] [y]
  let ⟨sr⟩ ← save p md (i+2) r
  let ⟨sy⟩ ← save p md (i+3) y
  let ⟨ret⟩ ← AutomaticOutcome.retAt p md (i+4) [r,y]
  if h : r ≠ x ∧ r ≠ y then
    return ⟨⟨code,store,pass,endCall,maker⟩,.checked h.1 h.2 init sr sy ret⟩
  else reject i "overlapping range binding"

/-- A numerical family identifies the typed evaluator's answer without relying
on a translation or assuming the existence of a machine execution. -/
theorem agreement_of_family {p : Sierra} {md : Meta} {f : SFunc} {args : List Sierra.Value}
    {expected : Outcome} {goal : Post}
    (ready : AutomaticOutcome.entryValid p md f) (input : Automatic.Admissible p f args)
    (answer : AutomaticOutcome.post p f = some goal) (ok : goal.Admit expected)
    (direct : ∀ H, TypedFlow.Family (strictMeaning p md) H f.entry
      (Refine.Env.ofList (f.params.map Prod.fst) args) expected) :
    AutomaticOutcome.evaluate p md f args = .ok expected := by
  let H : RunContext := ⟨fun _ => none,0⟩
  obtain ⟨_,o,ev⟩ := (AutomaticOutcome.entry_progress ready).2 _ input
  obtain ⟨_,⟨g,post,good⟩,typed⟩ := AutomaticOutcome.evaluate_sound ev H
  rw [answer] at post
  cases post
  have run := ((direct H).exact (expected.render 0)).mpr ⟨0,rfl⟩
  obtain ⟨_,same⟩ := (typed.exact _).mp run
  have eq := AutomaticOutcome.unambiguous ok good same
  rw [eq,ev]

end HairyCairoChecker.V1.OutcomeSteps
