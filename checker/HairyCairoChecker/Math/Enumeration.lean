import HairyCairoSpec.Refine.MathEnumeration
import HairyCairoChecker.Math.Structural
import HairyCairoChecker.Math.Store

/-! # Admission of enum operations over actual typed declarations

Resolve both nominal variants, including nested types. Check the precise
selector, projection widths and interpreter signature. A success-only layout
can supply only a first constructor, never an enum operand or an error value.
-/

namespace HairyCairoChecker.Math.Enumeration

open HairyCairoSpec HairyCairoSpec.Math.Enumeration HairyCairoSpec.Casm HairyCairoSpec.Sierra
open HairyCairoSpec.Refine hiding Value
open MathEnumeration MathUnsigned
open TypedFlow hiding erase

/-- Generic id for each admitted representation. -/
def name : Op → String
  | .inspect false => "enum_match"
  | .inspect true => "enum_match_v2"
  | _ => "enum_init"

/-- One representative for each distinct generic id. -/
def inventory : List Op := [.first false, .inspect false, .inspect true]

theorem inventory_exact (k : Op) : name k ∈ inventory.map name := by
  cases k with
  | inspect modern => cases modern <;> decide
  | first special => cases special <;> decide
  | second => decide

theorem inventory_unique : (inventory.map name).Nodup := by decide

/-- Specialization with a concrete enum and its first payload domain. -/
structure Spec where
  /-- Selector or match algorithm. -/
  op : Op
  /-- All three nominal ids and the first payload width. -/
  layout : Layout
  /-- Complete semantic domain of the first payload. -/
  payload : Ty
  deriving DecidableEq

/-- Ordinary enum domain, including the inactive tail on the second arm. -/
def Spec.ordinary (s : Spec) : Ty := .mk (some s.layout.id) (.bit :: s.payload.cells)

/-- Empty second variant for ordinary enums. -/
def Spec.unit (s : Spec) : Ty := .mk (some s.layout.second) []

/-- Name of the input type before erasure to raw cells. -/
def Spec.inputId (s : Spec) : Nat :=
  match s.op with
  | .first _ => s.layout.first
  | .second => s.layout.second
  | .inspect _ => s.layout.id

/-- The success-only result never serves as an input type. -/
def Spec.argument (s : Spec) : Ty :=
  match s.op with
  | .first _ => s.payload
  | .second => s.unit
  | .inspect _ => s.ordinary

/-- One result type per declared exit, in declaration order. -/
def Spec.outputs (s : Spec) : List (List Ty) :=
  match s.op with
  | .first true => [[successTy s.layout.id s.payload]]
  | .inspect _ => [[s.payload],[s.unit]]
  | _ => [[s.ordinary]]

/-- The program words in a modern match are the verifier's actual slice.
For the two-way unboxed case these words do not affect the chosen algorithm. -/
def impl (ctx : V1.ImplCtx) (s : Spec) : Impl :=
  let w := s.layout.width
  match s.op with
  | .first special => .enumInit 0 (if special then 2 - w else 0)
  | .second => .enumInit 1 w
  | .inspect false => .enumMatch w w 0
  | .inspect true => .enumV2 false [w,0] (ctx.code ()).toArray

private def index : Op → Option Int
  | .first _ => some 0
  | .second => some 1
  | .inspect _ => none

private def arguments (d : V1.Decl) : Option (Nat × Option Int) := do
  match d.args with
  | [a,b] =>
    guard ((V1.certFields b "variant" ["Value"]).isOk)
    return (← Structural.reference a, some (← V1.valueArg b))
  | [a] => return (← Structural.reference a, none)
  | _ => none

private def resultOnly : Op → Bool
  | .first true => true
  | _ => false

-- The other alternative cannot enter this rule as an operand. Its physical
-- layout and flags are still checked through the marker and array types.
private def resultShape (p : V1.Sierra) (s : Spec) : Bool := Id.run do
  let l := s.layout
  let some (t,err,array) := V1.Automatic.successLayout p l.id | return false
  let some [marker,a] := Structural.dependencies p err | return false
  let some d := p.types.lookup array | return false
  let some [field] := d.args.mapM Structural.reference | return false
  return t == s.payload && err == l.second && a == array &&
    Structural.dependencies p marker == some [] && Structural.unrestricted p 64 4096 field &&
    HairyCairoChecker.Math.Store.checkedTree p 64 4096 l.id

/-- Exact nominal and physical shape, rejecting aliases and mismatched
declared properties at every level of the argument and result layout. -/
def Nominal (p : V1.Sierra) (s : Spec) : Prop :=
  let l := s.layout
  (p.types.map Prod.fst).Nodup ∧ (p.declared.map Prod.fst).Nodup ∧
  (p.sizes.map Prod.fst).Nodup ∧ l.width ≤ maxTypeSize ∧ s.payload.flat ∧
  Structural.unrestricted p 64 4096 l.first ∧
  p.enumVariants l.id = some [l.width,if resultOnly s.op then 2 else 0] ∧
  if resultOnly s.op then
    V1.Automatic.domain p l.id = none ∧
    V1.Automatic.resultDomain p l.id = some (successTy l.id s.payload) ∧ resultShape p s
  else Structural.unrestricted p 64 4096 l.id ∧
    V1.Automatic.domain p l.id = some s.ordinary ∧ V1.Automatic.domain p l.second = some s.unit

instance (p : V1.Sierra) (s : Spec) : Decidable (Nominal p s) := by
  unfold Nominal
  infer_instance

/-- Require the actual interpreter to consume the exact semantic domain
and return the correct type at each branch, including an empty value. -/
def signature (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) (s : Spec) : Bool :=
  (V1.Automatic.ruleFor p d (impl ctx s)).any fun r =>
    decide (r.inputs = [s.argument] ∧ r.outputs = s.outputs)

/-- All conditions for admitting this declaration at the actual statement context. -/
def Declared (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) (s : Spec) : Prop :=
  let l := s.layout
  d.generic = name s.op ∧ arguments d = some (l.id, index s.op) ∧
  Structural.dependencies p l.id = some [l.first,l.second] ∧
  V1.Automatic.domain p l.first = some s.payload ∧ l.width = s.payload.cells.length ∧
  (V1.Automatic.successLayout p l.id).isSome = resultOnly s.op ∧ Nominal p s ∧
  p.implFor d ctx = some (impl ctx s) ∧ signature p d ctx s

instance (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) (s : Spec) :
    Decidable (Declared p d ctx s) := by
  unfold Declared
  infer_instance

private def findSpec (p : V1.Sierra) (d : V1.Decl) : Option Spec := do
  guard ((inventory.map name).contains d.generic)
  let (id,sel) ← arguments d
  let op : Op ← match d.generic,sel with
    | "enum_init", some 0 => some (.first (V1.Automatic.successLayout p id).isSome)
    | "enum_init", some 1 => some .second
    | "enum_match", none => some (.inspect false)
    | "enum_match_v2", none => some (.inspect true)
    | _, _ => none
  let [a,b] ← Structural.dependencies p id | none
  let t ← V1.Automatic.domain p a
  return ⟨op,⟨id,a,b,t.cells.length⟩,t⟩

/-- Only the exact representation and selected implementation can be used. -/
def resolve (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx) : Option Spec := do
  let s ← findSpec p d
  if Declared p d ctx s then return s else none

variable {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {s : Spec}

private theorem found (hd : Declared p d ctx s) : findSpec p d = some s := by
  obtain ⟨k,⟨id,a,b,w⟩,t⟩ := s
  obtain ⟨hn,ha,deps,dom,width,special,_⟩ := hd
  change w = t.cells.length at width
  subst w
  unfold findSpec
  rw [ha,hn]
  cases k with
  | first q => cases q <;> simp [inventory,guard,name,index,deps,dom,special,resultOnly]
  | inspect q => cases q <;> simp [inventory,guard,name,index,deps,dom]
  | second => simp [inventory,guard,name,index,deps,dom]

theorem resolve_iff : resolve p d ctx = some s ↔ Declared p d ctx s := by
  constructor
  · intro h
    obtain ⟨x,_,hx⟩ := Option.bind_eq_some_iff.mp h
    split at hx <;> try contradiction
    cases hx
    assumption
  · intro hd
    simp [resolve,found hd,hd]

theorem selected (hd : Declared p d ctx s) : p.implFor d ctx = some (impl ctx s) := by
  obtain ⟨_,_,_,_,_,_,_,sel,_⟩ := hd
  exact sel


/-- Match the id before erasure, and accept only canonical zero or one
selectors on constructors. A match has no selector argument. -/
theorem declaration (hd : Declared p d ctx s) :
    match d.args with
    | [a,b] => Structural.reference a = some s.layout.id ∧
      (V1.certFields b "variant" ["Value"]).isOk ∧
      ((s.op = .first false ∨ s.op = .first true) ∧ V1.valueArg b = some 0 ∨
       s.op = .second ∧ V1.valueArg b = some 1)
    | [a] => Structural.reference a = some s.layout.id ∧ ∃ modern, s.op = .inspect modern
    | _ => False := by
  obtain ⟨_,args,_⟩ := hd
  unfold arguments at args
  split at args <;> try contradiction
  · rename_i a b _
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at args
    obtain ⟨_,ok,n,hn,i,hi,rfl,idx⟩ := args
    have field : (V1.certFields b "variant" ["Value"]).isOk := by
      by_cases h : (V1.certFields b "variant" ["Value"]).isOk
      · exact h
      · simp [guard,h] at ok
    refine ⟨hn,field,?_⟩
    rw [hi]
    cases op : s.op <;> simp [op,index] at idx
    case first special => cases special <;> simp [idx]
    case second => simp [idx]
  · rename_i a _
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at args
    obtain ⟨n,hn,rfl,idx⟩ := args
    refine ⟨hn,?_⟩
    cases op : s.op <;> simp [op,index] at idx
    exact ⟨_,rfl⟩

/-- The ordinary enum can be supplied to a match, while the result-only
postcondition can arise solely from a first-arm constructor. -/
theorem operand (hd : Declared p d ctx s) :
    V1.Automatic.domain p s.inputId = some s.argument := by
  obtain ⟨k,l,t⟩ := s
  obtain ⟨_,_,_,data,_,_,nominal,_⟩ := hd
  obtain ⟨_,_,_,_,_,_,_,shape⟩ := nominal
  cases k with
  | first _ => exact data
  | second =>
    simp only [resultOnly,Bool.false_eq_true,↓reduceIte] at shape
    exact shape.2.2
  | inspect _ =>
    simp only [resultOnly,Bool.false_eq_true,↓reduceIte] at shape
    exact shape.2.1

/-- Only a zero-selector result constructor can refer to the special
two-cell ABI. It has a postcondition and no ordinary operand domain. -/
theorem result_only (hd : Declared p d ctx s) (special : s.op = .first true) :
    d.generic = "enum_init" ∧ p.enumVariants s.layout.id = some [s.layout.width,2] ∧
    V1.Automatic.domain p s.layout.id = none ∧
    V1.Automatic.resultDomain p s.layout.id = some (successTy s.layout.id s.payload) := by
  obtain ⟨hn,_,_,_,_,_,nominal,_⟩ := hd
  obtain ⟨_,_,_,_,_,_,widths,shape⟩ := nominal
  simp only [special,name,resultOnly,↓reduceIte] at hn widths shape
  exact ⟨hn,widths,shape.1,shape.2.1⟩

/-- Neither a snapshot nor a boxed representation is a plain match argument.
All stored fields and their sizes are checked before selecting the instruction. -/
theorem match_layout (hd : Declared p d ctx s) {modern : Bool} (hop : s.op = .inspect modern) :
    p.enumVariants s.layout.id = some [s.layout.width,0] ∧
    V1.Automatic.domain p s.layout.id = some s.ordinary ∧
    V1.Automatic.domain p s.layout.second = some s.unit ∧
    Structural.unrestricted p 64 4096 s.layout.id := by
  obtain ⟨_,_,_,_,_,_,nominal,_⟩ := hd
  obtain ⟨_,_,_,_,_,_,widths,shape⟩ := nominal
  simp only [hop,resultOnly,Bool.false_eq_true,↓reduceIte] at widths shape
  exact ⟨widths,shape.2.1,shape.2.2,shape.1⟩

/-- Semantic domain of a physical presentation. Inactive padding on
match is subject only to the actual input type, without a zero premise. -/
def Ready (s : Spec) (tag : Bool) (v : Sierra.Value) : Prop :=
  Legal s.op s.layout tag v ∧ s.argument.Valid (input s.op s.layout tag v).2

private theorem width (hd : Declared p d ctx s) :
    s.payload.cells.length = s.layout.width ∧ s.layout.width ≤ maxTypeSize := by
  obtain ⟨_,_,_,_,len,_,shape,_⟩ := hd
  exact ⟨len.symm,shape.2.2.2.1⟩

/-- Every semantic input exposes a mathematical presentation. -/
theorem total (hd : Declared p d ctx s) {x : Sierra.Value} (hx : s.argument.Valid x) :
    ∃ tag body, Ready s tag body ∧ input s.op s.layout tag body = (s.inputId,x) := by
  obtain ⟨k,l,t⟩ := s
  have len : t.cells.length = l.width := (width hd).1
  cases k with
  | first special =>
    exact ⟨false,x,⟨⟨rfl,hx.good.length.trans len⟩,hx⟩,rfl⟩
  | second =>
    cases hx
    exact ⟨true,[],⟨⟨rfl,rfl⟩,.nil⟩,rfl⟩
  | inspect modern =>
    cases hx with
    | @cons _ _ x xs bit tail =>
      have size : xs.length = l.width := tail.length.trans len
      rcases (show x = 0 ∨ x = 1 from bit) with rfl | rfl
      · exact ⟨false,xs,⟨size,.cons (.inl rfl) tail⟩,rfl⟩
      · exact ⟨true,xs,⟨size,.cons (.inr rfl) tail⟩,rfl⟩

theorem inhabited (s : Spec) : ∃ x, s.argument.Valid x := by
  obtain ⟨_,h⟩ := Typed.inhabited [s.argument]
  obtain ⟨v,_,hv⟩ := oneValid h
  exact ⟨v,hv⟩

/-- Neither physical selector can have a vacuous semantic domain. -/
theorem both (hd : Declared p d ctx s) {modern : Bool} (hop : s.op = .inspect modern)
    (tag : Bool) : ∃ v, Ready s tag v := by
  obtain ⟨_,h⟩ := Typed.inhabited [s.payload]
  obtain ⟨v,_,hv⟩ := oneValid h
  refine ⟨v, ?_⟩
  have len := hv.good.length.trans (width hd).1
  simp only [Ready, Spec.argument, Spec.ordinary, hop, Legal, input]
  exact ⟨len,.cons (by cases tag <;> decide) hv.good⟩

variable {tag : Bool} {v : Sierra.Value} {xs : List (Packet Felt)} {e : Effect Felt}
  {rules : String}

/-- The checker checks semantic legality before computing the mathematical effect. -/
def expected (rules : String) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List (Packet Felt)) : Option (Effect Felt) := do
  let s ← resolve p d ctx
  if rules = version ∧ Typed [s.argument] (xs.map Prod.snd) then
    run s.op s.layout xs
  else none

/-- Check the exact version, input, branch, result id, cells and step count. -/
def check (rules : String) (p : V1.Sierra) (d : V1.Decl) (ctx : V1.ImplCtx)
    (xs : List (Packet Felt)) (e : Effect Felt) : Bool :=
  decide (expected rules p d ctx xs = some e)

theorem check_iff : check rules p d ctx xs e = true ↔
    rules = version ∧ ∃ s tag v, Declared p d ctx s ∧ Ready s tag v ∧
      xs = [input s.op s.layout tag v] ∧ e = result s.op s.layout tag v := by
  rw [check,decide_eq_true_eq]
  simp only [expected,Option.bind_eq_bind,Option.bind_eq_some_iff,resolve_iff]
  constructor
  · rintro ⟨s,hd,h⟩
    split at h <;> try contradiction
    rename_i ok
    obtain ⟨tag,v,legal,rfl,rfl⟩ := (run_iff (by decide)).mp h
    obtain ⟨version',args⟩ := ok
    cases args with
    | cons ok _ => exact ⟨version',s,tag,v,hd,⟨legal,ok⟩,rfl,rfl⟩
  · rintro ⟨rfl,s,tag,v,hd,⟨legal,ok⟩,rfl,rfl⟩
    refine ⟨s,hd,?_⟩
    rw [ite_eq_left ⟨rfl,.cons ok .nil⟩]
    exact (run_iff (by decide)).mpr ⟨tag,v,legal,rfl,rfl⟩


private theorem sem_eq (ctx : V1.ImplCtx) (s : Spec) (R : RunContext) :
    (impl ctx s).sem R = sem s.op s.layout := by
  obtain ⟨k,l,t⟩ := s
  cases k with
  | inspect q =>
    cases q
    · rfl
    · change enumMatch2 (max l.width 0) l.width 0 = enumMatch2 l.width l.width 0
      rw [Nat.max_zero]
  | _ => rfl

private theorem builder_eq (ctx : V1.ImplCtx) (s : Spec) (target : Int) :
    (impl ctx s).build target = builder s.op s.layout target := by
  obtain ⟨k,l,t⟩ := s
  cases k with
  | inspect q =>
    cases q
    · rfl
    · change enumMatch2Impl (max l.width 0) l.width 0 target =
        enumMatch2Impl l.width l.width 0 target
      rw [Nat.max_zero]
  | _ => rfl

private theorem match_run (R : RunContext) (fresh x : Felt) (v : Sierra.Value) (n : Nat) :
    Executable.run R fresh (.enumMatch n n 0) [x :: v] =
      if v.length = n ∧ x = 0 then some (0,[v])
      else if v.length = n ∧ x = 1 then some (1,[[]]) else none := by
  have code : Executable.step R fresh (.enumMatch n n 0) [x :: v] =
      if h : v.length = n ∧ x = 0 then
        some ⟨0,[v.drop (n-n)],⟨x,v,rfl,h.1,.inl h.2⟩,⟨x,v,rfl,.inl ⟨rfl,h.2,rfl⟩⟩⟩
      else if h : v.length = n ∧ x = 1 then
        some ⟨1,[v.drop (n-0)],⟨x,v,rfl,h.1,.inr h.2⟩,⟨x,v,rfl,.inr ⟨rfl,h.2,rfl⟩⟩⟩
      else none := rfl
  rw [Executable.run,code]
  split
  · simp
  · split
    · rename_i h
      simp [← h.1]
    · rfl

private theorem same_match (R : RunContext) (fresh : Felt) (words : Array Int)
    (xs : List Sierra.Value) (n : Nat) :
    Executable.run R fresh (.enumV2 false [n,0] words) xs =
      Executable.run R fresh (.enumMatch n n 0) xs := by
  change Executable.run R fresh (.enumMatch (max n 0) n 0) xs = _
  rw [Nat.max_zero]

/-- The executable Sierra interpreter succeeds on every accepted input.
The actual relation gives the same branch and cells in both directions. -/
theorem evaluator (ctx : V1.ImplCtx) (ready : Ready s tag v) (R : RunContext) (fresh : Felt) :
    let xs := [(input s.op s.layout tag v).2]
    let a := erase (result s.op s.layout tag v)
    Exact ((impl ctx s).sem R) xs a ∧
      Executable.run R fresh (impl ctx s) xs = some (a.branch,a.outputs) := by
  refine ⟨by rw [sem_eq]; exact exact_result ready.1,?_⟩
  obtain ⟨k,l,t⟩ := s
  cases k with
  | first special => rfl
  | second =>
    have h : tag = true ∧ v = [] := ready.1
    obtain ⟨_,rfl⟩ := h
    change some (0,[(1 : Felt) :: (List.replicate l.width 0 ++ [])]) = _
    rw [List.append_nil]
    rfl
  | inspect q =>
    have len : v.length = l.width := ready.1
    cases q
    · cases tag <;> simp [impl,input,match_run,len,result,erase,show (1 : Felt) ≠ 0 by decide]
    · cases tag <;> simp [impl,input,same_match,match_run,len,result,erase,show (1 : Felt) ≠ 0 by decide]

/-- The interpreter consumes the original nominal domain and computes a
typed result in the correct branch's output domain on every accepted input. -/
theorem typed_execution (hd : Declared p d ctx s) (ready : Ready s tag v) :
    let a := erase (result s.op s.layout tag v)
    ∃ r, V1.Automatic.ruleFor p d (impl ctx s) = some r ∧ r.inputs = [s.argument] ∧
      r.outputs = s.outputs ∧ r.eval [(input s.op s.layout tag v).2] = (a.branch,a.outputs) ∧
      ∃ ts, s.outputs[a.branch]? = some ts ∧ Typed ts a.outputs := by
  obtain ⟨_,_,_,_,_,_,_,_,sig⟩ := hd
  obtain ⟨r,used,shape⟩ := (Option.any_eq_true ..).mp sig
  obtain ⟨args,outs⟩ := of_decide_eq_true shape
  have legal : Typed [s.argument] [(input s.op s.layout tag v).2] := .cons ready.2 .nil
  obtain ⟨ts,hit,good,valid⟩ := r.valid _ (args.symm ▸ legal)
  let R : RunContext := ⟨fun _ => none,0⟩
  obtain ⟨b,ys⟩ := ((evaluator ctx ready R 0).1.iff _ _).mp (valid R).2.2
  rw [outs,b] at hit
  exact ⟨r,used,args,outs,Prod.ext b ys,ts,hit,ys ▸ good⟩


/-- Conditional agreement of all exiting executions. These are the actual
references and target displacement, independent of the standalone frame. -/
theorem check_casm {i : Impl} {T : Int} {rs : List RefExpr} {c : Compiled}
    {limit steps : Nat} {mem : Memory} {u t : Registers}
    (ok : check rules p d ctx xs e) (chosen : p.implFor d ctx = some i)
    (lower : i.build T rs = some c)
    (setting : c.Setting (i.sem ⟨mem,limit⟩) rs mem u (xs.map Prod.snd))
    (trace : RunIn mem (InRange u.pc c.size) steps u t) (exit : ¬ InRange u.pc c.size t.pc) :
    Corresponds c T (i.sem ⟨mem,limit⟩) mem u t steps (xs.map Prod.snd) e := by
  obtain ⟨_,s,tag,v,hd,ready,rfl,rfl⟩ := check_iff.mp ok
  cases Option.some.inj (chosen.symm.trans (selected hd))
  rw [builder_eq] at lower
  rw [sem_eq] at setting ⊢
  exact all_exits ready.1 lower setting trace exit

/-- A concrete frame for the selected built implementation at target 1000. -/
def Realized (ctx : V1.ImplCtx) (s : Spec) (tag : Bool) (v : Sierra.Value) : Prop :=
  let rs := refs s.op v.length
  let mem := image tag v
  let u := start v.length
  let args := [(input s.op s.layout tag v).2]
  ∃ c t n, (impl ctx s).build 1000 rs = some c ∧
    RunIn mem (InRange u.pc c.size) n u t ∧ ¬ InRange u.pc c.size t.pc ∧
    ∀ limit, c.Setting ((impl ctx s).sem ⟨mem,limit⟩) rs mem u args ∧
      Corresponds c 1000 ((impl ctx s).sem ⟨mem,limit⟩) mem u t n args (result s.op s.layout tag v)

theorem realized (hd : Declared p d ctx s) (ready : Ready s tag v) : Realized ctx s tag v := by
  have bound := (width hd).2
  have len : v.length ≤ maxTypeSize := by
    have h := ready.1
    unfold Legal at h
    split at h
    · rw [h.2]; exact bound
    · rw [h.2]; decide
    · rw [h]; exact bound
  obtain ⟨c,t,n,lower,setting,trace,exit⟩ := constructed ready.1 len
  refine ⟨c,t,n,by rw [builder_eq]; exact lower,trace,exit,fun limit => ?_⟩
  rw [sem_eq]
  exact ⟨setting,all_exits ready.1 lower setting trace exit⟩

/-- Every accepted claim determines the exact result, agrees with the
selected interpreter and has a concrete standalone machine execution. -/
theorem check_sound (ok : check rules p d ctx xs e) :
    ∃ s tag v, Declared p d ctx s ∧ p.implFor d ctx = some (impl ctx s) ∧ Ready s tag v ∧
      xs = [input s.op s.layout tag v] ∧ e = result s.op s.layout tag v ∧ Realized ctx s tag v ∧
      (∀ R fresh, Exact ((impl ctx s).sem R) (xs.map Prod.snd) (erase e) ∧
        Executable.run R fresh (impl ctx s) (xs.map Prod.snd) = some (e.branch,[e.output.2])) ∧
      ∃ r, V1.Automatic.ruleFor p d (impl ctx s) = some r ∧ r.inputs = [s.argument] ∧
        r.outputs = s.outputs ∧ r.eval (xs.map Prod.snd) = (e.branch,[e.output.2]) ∧
        ∃ ts, s.outputs[e.branch]? = some ts ∧ Typed ts [e.output.2] := by
  obtain ⟨_,s,tag,v,hd,ready,rfl,rfl⟩ := check_iff.mp ok
  exact ⟨s,tag,v,hd,selected hd,ready,rfl,rfl,realized hd ready,evaluator ctx ready,
    typed_execution hd ready⟩

/-- All valid operands have a checked interpretation and actual execution,
including both tags and every admitted physical tail for matching. -/
theorem complete (hd : Declared p d ctx s) (x : Sierra.Value) (hx : s.argument.Valid x) :
    ∃ tag v, Ready s tag v ∧ input s.op s.layout tag v = (s.inputId,x) ∧
      check version p d ctx [(s.inputId,x)] (result s.op s.layout tag v) ∧
      Realized ctx s tag v := by
  obtain ⟨tag,v,ready,eq⟩ := total hd hx
  exact ⟨tag,v,ready,eq,check_iff.mpr ⟨rfl,s,tag,v,hd,ready,by rw [eq],rfl⟩,
    realized hd ready⟩

end HairyCairoChecker.Math.Enumeration
