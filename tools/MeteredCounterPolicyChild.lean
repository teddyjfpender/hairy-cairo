import MeteredCounterPolicyPlan

/-! Progress for the two compiled policies. The child reaches a real
return on its own typed ABI. One range check accounts for the honest
zero-withdrawal branch. The bit and refund are public outputs. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback.Child
set_option maxRecDepth 8192

variable {caller target budget : Nat} {s : World} {allow : Bool}
variable {m : Store} {c : Statement}

local notation "entryPoint" => Policy.method
local notation "q" => Policy.query allow caller target s budget
local notation "out" => Policy.response allow s budget
local notation "plan" => Plan.child (budget-10000) allow.toNat
local notation "cells" => Plan.memory q out plan
local notation "wit" => Plan.witness q entryPoint out plan
local notation "agrees" => m.read = Segments.view cells
local notation "atPC" => opcode (image (Policy.policy allow))

private theorem fits : Segments.Fits cells Route.ids := by
  constructor
  · intro seg absent
    simp [Route.ids] at absent
    simp [Plan.memory,Route.memory,absent]
  · simp [Route.ids]
  · intro seg hs
    simp [Route.ids] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact show 72 < 2^64 by decide
    · exact show 18 < 2^64 by decide
    · exact show 1 < 2^64 by decide
    · exact show 0 < 2^64 by decide
    · exact show 0 < 2^64 by decide
    · simp [Plan.memory,Route.memory,Profile.costs]
    · exact show 1 < 2^64 by decide
    · exact show 0 < 2^64 by decide
    · exact show 0 < 2^64 by decide
  · intro seg hs x hx
    simp [Route.ids] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Plan.memory] at hx
      rcases hx with ⟨_,_,rfl⟩ | rfl
      · trivial
      · exact show Address.Valid64 ⟨6,0⟩ from by decide
    all_goals
      revert x
      simp [Plan.memory,Route.memory,Plan.child,Policy.query,Policy.response,
        word,ptr,Value.Valid64,Address.Valid64]

private theorem full (read : agrees) (base : c.programBase = ⟨0,0⟩)
    (prog : c.program = image (Policy.policy allow)) : c.codeMatches m := by
  have all : ∀ i : Fin c.program.size, m.read (c.programAddress i) = some (.felt c.program[i]) := by
    rw [prog]
    rintro ⟨i,hi⟩
    simp [Statement.programAddress,base,read,Segments.view,Plan.memory,
      Policy.query,List.getElem?_append_left,hi]
  simpa [Statement.codeMatches,Nat.all_eq_finRange_all,List.all_eq_true,List.finRange,
    List.mem_ofFn] using all

private theorem port (read : agrees) (small : budget < 2^64) :
    Builtin.validateAll [Port.rc.binding 1 12] m := by
  let a : Builtin.Allocation := ⟨2,1,1,some ⟨1,12⟩⟩
  have ok : (Builtin.RangeCheck.binding .standard a).validate m := by
    rw [Builtin.RangeCheck.validate_iff,read]
    refine ⟨by decide,⟨?_,Or.inr ?_⟩,?_,?_⟩
    · rintro ⟨seg,i⟩ x h hs
      change seg = 2 at hs
      subst seg
      exact (Array.getElem?_eq_some_iff.mp h).choose
    · rfl
    · unfold Builtin.Binding.StopMatches
      rw [Builtin.RangeCheck.stop]
      rfl
    · intro i hi
      have h : i = 0 := by change i < 1 at hi; omega
      subst i
      exact ⟨Felt.ofNat (budget-10000),rfl,(Nat.mod_le ..).trans_lt
        ((Nat.sub_le ..).trans_lt (small.trans (by decide)))⟩
  rw [Builtin.validateAll_iff]
  exact ⟨by simp,fun b hb => (List.mem_singleton.mp hb).symm ▸ (Builtin.Binding.validate_iff _ _).mp ok⟩

private theorem bound (read : agrees) {seg : Int} {i : Nat} {x : Value}
    (h : (⟨seg,i⟩,x) ∈ m.bindings) : i < (cells seg).size := by
  have found := Store.mem_bindings_iff.mp h
  rw [read] at found
  exact (Array.getElem?_eq_some_iff.mp found).choose

private theorem host (read : agrees) : boundary q out wit m := by
  simp only [boundary,within,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,rfl⟩
  · rintro ⟨⟨seg,i⟩,x⟩ mem hs
    change seg = 6 at hs
    subst seg
    exact bound read mem
  · rintro ⟨⟨seg,i⟩,x⟩ mem
    have hi := bound read mem
    simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq]
    refine ⟨⟨or_iff_not_imp_left.mpr ?_,or_iff_not_imp_left.mpr ?_⟩,or_iff_not_imp_left.mpr ?_⟩
    · intro hs
      change ¬seg ≠ 0 at hs
      rw [not_not.mp hs] at hi
      exact hi
    · intro hs
      change ¬seg ≠ 4 at hs
      rw [not_not.mp hs] at hi
      exact hi
    · intro hs
      change ¬seg ≠ 3 at hs
      rw [not_not.mp hs] at hi
      exact hi
  · change words m 32 0 1 = some [allow.toNat]
    have payload : scalar m ⟨32,0⟩ = some allow.toNat :=
      scalarWord (by rw [read]; rfl) (by cases allow <;> decide)
    simp [words,payload]

private theorem header : (statement q entryPoint out wit).header (wit).fixture := by
  unfold Statement.header
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  have nodup : [Port.rc.name].Nodup := by simp
  have start : RegistersValid (initial entryPoint) := by decide
  have zero : Address.Valid64 ⟨0,0⟩ := by decide
  repeat' first | rfl | exact nodup | exact start | exact zero | apply And.intro

/-- Use indexed image reads when checking the 16 edges instead of
mapping the complete class on every fetch. The actual fixture retains
the full bytecode, including the unexecuted panic code. -/
private def fast (cls : Class) (mem : Int → Array Value) : MemoryView := fun a =>
  if a.segment = 0 then
    if a.offset = (image cls).size then some (ptr 6 0)
    else ((image cls)[a.offset]?).map Value.felt
  else (mem a.segment)[a.offset]?

private theorem fast_eq (a : Request) (r : Receipt) (t : Route) :
    Segments.view (Plan.memory a r t) = fast a.cls (Plan.memory a r t) := by
  funext addr
  rcases addr with ⟨seg,i⟩
  by_cases h : seg = 0
  · subst seg
    by_cases hi : i < (image a.cls).size
    · simp [fast,Segments.view,Plan.memory,hi,ne_of_lt hi,List.getElem?_append_left]
    · have le := Nat.le_of_not_lt hi
      have len : ((image a.cls).toList.map Value.felt).length ≤ i := by simpa
      rw [show Segments.view (Plan.memory a r t) ⟨0,i⟩ =
        ((image a.cls).toList.map Value.felt ++ [ptr 6 0])[i]? from by
          simp [Segments.view,Plan.memory], List.getElem?_append_right len]
      by_cases eq : i = (image a.cls).size
      · simp [fast,eq]
      · have pos : 0 < i - (image a.cls).size := by omega
        simp [fast,eq,Array.getElem?_eq_none le,
          List.getElem?_eq_none (show [ptr 6 0].length ≤ i - (image a.cls).size from pos)]
  · simp [fast,h,Segments.view]

private theorem append {f : MemoryView} {a b : Array Trace.Binding} :
    Route.Matches f (a ++ b) ↔ Route.Matches f a ∧ Route.Matches f b := by
  simp [Route.matches_iff,or_imp,forall_and]

private theorem publicIn (read : agrees) : publicMatches m (inputs q entryPoint) := by
  rw [fast_eq] at read
  have bs : Route.Matches (fast (q).cls cells) (inputs q entryPoint) := by
    unfold inputs
    simp only [append]
    refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
    · rfl
    · rfl
    · rfl
    · cases allow <;> rfl
    · rw [Route.matches_iff]
      intro b hb
      obtain ⟨i,hi,rfl⟩ := Array.mem_mapIdx.mp hb
      simp only [Array.size_map] at hi
      simp [fast,Plan.memory,Route.memory,hi]
  simpa only [publicMatches,Array.all_eq_true_iff_forall_mem,beq_iff_eq,read] using
    (Route.matches_iff ..).mp bs

private theorem publicOut (read : agrees) (paid : 10000 ≤ budget) :
    publicMatches m (outputs entryPoint out wit) := by
  have agreesOut : Route.Matches (Segments.view cells) (outputs entryPoint out wit) := by
    simp only [outputs,Route.stops (e := Policy.method) (r := out) (n := 1) rfl rfl,
      show (out).remaining = budget-10000+8430 by change budget-1570 = _; omega]
    rfl
  simpa only [publicMatches,Array.all_eq_true_iff_forall_mem,beq_iff_eq,read] using
    (Route.matches_iff ..).mp agreesOut

private def cell (f : MemoryView) (a : Address) : Execution.Base.Outcome Value :=
  match f a with
  | some v => .ok v
  | none => .error (.missingCell a)

private def readsAt (f : MemoryView) (r : Registers) (i : DecodedInstruction) :
    Execution.Base.Outcome Operands := do
  let ad ← dstAddress r i
  let a0 ← op0Address r i
  let dst ← cell f ad
  let op0 ← cell f a0
  let a1 ← op1Address r i a0 (some op0)
  let op1 ← cell f a1
  return ⟨dst, op0, op1⟩

/-- The exact operands are evaluated over a transparent memory view.
The proof below connects this view to the actual VM's readOperands. -/
private theorem childEdge {cur nxt : Registers} {mem : Int → Array Value}
    (base : c.programBase = ⟨0,0⟩) (prog : c.program = image (Policy.policy allow))
    (read : m.read = fast (Policy.policy allow) mem) (i : DecodedInstruction) (o : Operands)
    (valid : decide (RegistersValid cur ∧ cur.pc.segment = 0 ∧
      cur.pc.offset < (image (Policy.policy allow)).size ∧
      cur.pc.offset + i.size ≤ (image (Policy.policy allow)).size ∧ i.opcodeExtension = .stone))
    (load : decodeInstruction (((image (Policy.policy allow))[cur.pc.offset]?).getD 0).val = .ok i)
    (ops : readsAt (fast (Policy.policy allow) mem) cur i = .ok o)
    (ok : (finish cur i o).toOption == some nxt) : edge c m cur nxt := by
  obtain ⟨regs,seg,inside,len,ext⟩ := of_decide_eq_true valid
  refine Route.step i o regs ?_ ?_ ext ?_ ok
  · rw [Array.getElem?_eq_getElem inside,Option.getD_some] at load
    let program := image (Policy.policy allow)
    have wordAt : m.read cur.pc = some (.felt program[cur.pc.offset]) := by
      rw [read]
      simp [fast,seg,ne_of_lt inside,inside,program]
    unfold fetch readCell
    rw [wordAt]
    change (decodeInstruction (program[cur.pc.offset]).val).mapError _ = .ok i
    rw [load]
    rfl
  · simp only [Statement.Covers,base,prog,Nat.zero_add]
    exact ⟨seg,Nat.zero_le _,len⟩
  · rw [← read] at ops
    exact ops

local macro "both" k:ident : term => `(by cases ($k) <;> rfl)

-- The CPU run is independent of storage and caller. Directly check
-- the 16 assigned rows and both symbolic additions under a single read view.
set_option maxHeartbeats 2500000 in
private theorem walked (read : agrees) (small : budget < 2^64)
    (base : c.programBase = ⟨0,0⟩) (prog : c.program = image (Policy.policy allow))
    (last : c.final = exitReg 18) : checkSteps c m (initial entryPoint) (plan).path := by
  rw [fast_eq] at read
  let g := budget-10000
  have room : g+8430 < feltModulus := by
    have : 2^64+8430 < feltModulus := by decide
    unfold g
    omega
  simp only [Plan.child,checkSteps,Bool.and_eq_true,last,beq_iff_eq,
    show initial entryPoint = reg 0 7 7 from rfl]
  repeat' apply And.intro
  all_goals try exact True.intro
  · exact childEdge base prog read (atPC 0) ⟨word 1,ptr 5 0,word 7⟩
      (both allow) (both allow) (both allow) (both allow)
  · exact childEdge base prog read (atPC 7) ⟨word g,word g,word 0⟩
      (both allow) (both allow) (both allow)
      (Route.total _ _ g 0 g _ (by omega) (Nat.add_zero g) (both allow) (both allow) (both allow))
  · exact childEdge base prog read (atPC 9) ⟨word g,ptr 2 0,word g⟩
      (both allow) (both allow) (both allow)
      (Route.asserted _ _ _ _ (both allow) (both allow) (both allow))
  · exact childEdge base prog read (atPC 10) ⟨ptr 4 0,word 0,ptr 4 0⟩
      (both allow) (both allow) (both allow) (both allow)
  · exact childEdge base prog read (atPC 11) ⟨word 0,ptr 5 0,word 4⟩
      (both allow) (both allow) (both allow) (both allow)
  · exact childEdge base prog read (atPC 13) ⟨ptr 5 0,ptr 5 0,word 13⟩
      (both allow) (both allow) (both allow) (both allow)
  · exact childEdge base prog read (atPC 26) ⟨ptr 5 0,ptr 5 0,word 1⟩
      (both allow) (both allow) (both allow) (both allow)
  · exact childEdge base prog read (atPC 28) ⟨word allow.toNat,ptr 5 0,word allow.toNat⟩
      (both allow) (both allow) (both allow)
      (Route.asserted _ _ _ _ (both allow) (both allow) (both allow))
  · exact childEdge base prog read (atPC 30) ⟨word allow.toNat,ptr 32 0,word allow.toNat⟩
      (both allow) (both allow) (both allow)
      (Route.asserted _ _ _ _ (both allow) (both allow) (both allow))
  · exact childEdge base prog read (atPC 31) ⟨ptr 2 1,ptr 2 0,word 1⟩
      (both allow) (both allow) (both allow) (both allow)
  · exact childEdge base prog read (atPC 33) ⟨word (g+8430),word g,word 8430⟩
      (both allow) (both allow) (both allow)
      (Route.added _ _ _ _ _ room (both allow) (both allow) (both allow))
  · exact childEdge base prog read (atPC 35) ⟨ptr 3 0,ptr 5 0,ptr 3 0⟩
      (both allow) (both allow) (both allow) (both allow)
  · exact childEdge base prog read (atPC 36) ⟨word 0,ptr 5 0,word 0⟩
      (both allow) (both allow) (both allow) (both allow)
  · exact childEdge base prog read (atPC 38) ⟨ptr 32 0,ptr 5 0,ptr 32 0⟩
      (both allow) (both allow) (both allow) (both allow)
  · exact childEdge base prog read (atPC 39) ⟨ptr 32 1,ptr 32 0,word 1⟩
      (both allow) (both allow) (both allow) (both allow)
  · exact childEdge base prog read (atPC 41) ⟨ptr 1 0,ptr 5 0,ptr 5 0⟩
      (both allow) (both allow) (both allow) (both allow)

/-- The exact separately compiled child is reachable at every admitted
gas budget with sufficient CPU cap. Its required gas fee is 1570. -/
theorem complete (auth : (q).valid entryPoint) (paid : 10000 ≤ budget) :
    Metered.check q entryPoint out wit := by
  have small : budget < 2^64 := (Policy.valid_iff.mp auth).2.2.1
  have gate : admitCall q = .enter entryPoint (q).gas := admission.mpr ⟨rfl,auth,paid,rfl⟩
  obtain ⟨m,write,read⟩ := Segments.install (f := (wit).fixture)
    (fits (caller := caller) (target := target) (s := s) (allow := allow) (budget := budget)) rfl
  have data : m.read = Segments.view cells := read
  unfold Metered.check frame
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨rfl,⟨⟨gate,?_⟩,rfl⟩,?_⟩
  · have eq : shape q entryPoint out wit =
        (true && decide ((out).remaining ≤ budget) && true && true && true && true) := rfl
    have funds : (out).remaining ≤ budget := Nat.sub_le ..
    rw [eq]
    simp [funds]
  · unfold checkWith
    rw [write]
    simp only [Bool.and_eq_true]
    exact ⟨header,⟨⟨⟨⟨full data rfl rfl,publicIn data⟩,publicOut data paid⟩,
      port data small⟩,walked data small rfl rfl rfl⟩,host data⟩

#print axioms complete
end MeteredCounter.Callback.Child
