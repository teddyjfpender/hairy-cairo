import HairyCairoSpec.Math.Composite
import HairyCairoSpec.Refine.MathStore
import HairyCairoSpec.Refine.MathStruct
import HairyCairoSpec.Refine.MathStructural
import HairyCairoSpec.Refine.Libfuncs.Enum

/-! # Physical packet laws at the real machine boundary

The same prediction governs both a concrete standalone execution and
every exit for arbitrary evaluated references. Logical ownership of any
pointee is intentionally outside this value-level relation.
-/

namespace HairyCairoSpec.Refine.MathComposite

open Casm Sierra MathUnsigned Math.Composite Math.Struct

/-- Project from nominal to raw Sierra results. -/
def raw (e : Effect Felt) : Answer := ⟨e.branch,e.outputs.map Prod.snd⟩

/-- An independent prediction evaluated on physical cells. -/
abbrev effect := Rule.effect Felt.ofNat'

/-- Selected Sierra relation. -/
def sem : Rule → LibfuncSem
  | .store _ => identity
  | .move k _ => MathStructural.sem k
  | .snapshot _ _ => duplicate
  | .record op l => MathStruct.sem op (l.fields.map Prod.snd)
  | .inject v => enumInit (selector v.count v.index) v.padding

/-- Real CASM builders, including the exact selector immediate and padding. -/
def build : Rule → List RefExpr → Option Compiled
  | .store _ => storeTempImpl
  | .move k _ => MathStructural.builder k
  | .snapshot _ _ => dupImpl
  | .record op l => MathStruct.build op (l.fields.map Prod.snd)
  | .inject v => enumInitImpl (selector v.count v.index) v.padding

/-- Entire observation at a fragment exit, including all written cells. -/
structure Observation (k : LibfuncSem) (xs : List Value) (e : Effect Felt)
    (c : Compiled) (mem : Memory) (s t : Registers) (steps : Nat) : Prop where
  /-- Actual output references evaluate to the prediction. -/
  result : c.Outcome k mem s t steps xs e.branch (e.outputs.map Prod.snd)
  /-- Fallthrough. -/
  pc : t.pc = s.pc + c.size
  /-- Stack change. -/
  ap : t.ap = s.ap + e.advance
  /-- The frame remains the same. -/
  fp : t.fp = s.fp
  /-- Exact number of steps. -/
  count : steps = e.steps
  /-- Ordered contents of the new stack cells. -/
  writes : ∀ i (hi : i < e.writes.length), mem (s.ap + i) = some e.writes[i]

/-- Exact relation, all admitted physical executions, and a real execution
on independently chosen standalone references with no remaining premise. -/
structure Agreement (k : LibfuncSem) (builder : List RefExpr → Option Compiled)
    (xs : List Value) (e : Effect Felt) : Prop where
  /-- Both directions of the raw Sierra graph. -/
  result : Exact k xs (raw e)
  /-- Arbitrary evaluated references, including deferred ones. -/
  exits : ∀ rs c mem s t steps, builder rs = some c → c.Setting k rs mem s xs →
    RunIn mem (InRange s.pc c.size) steps s t → ¬ InRange s.pc c.size t.pc →
    Observation k xs e c mem s t steps
  /-- The canonical frame executes and exits. -/
  realized : ∃ rs c mem s t, builder rs = some c ∧ c.Setting k rs mem s xs ∧
    RunIn mem (InRange s.pc c.size) e.steps s t ∧ ¬ InRange s.pc c.size t.pc

private theorem zeroStep {k : LibfuncSem} {builder : List RefExpr → Option Compiled}
    {x : Value} (width : x.length ≤ 32767) (out : List (Packet Felt))
    (pred : Exact k [x] ⟨0,out.map Prod.snd⟩)
    (refs : RefExpr → List RefExpr)
    (built : ∀ r, builder [r] = some (MathStruct.empty (refs r)))
    (empty : ∀ rs c, builder rs = some c → c.code = [])
    (impl : ∀ rs c, builder rs = some c → c.Implements k rs) :
    Agreement k builder [x] ⟨0,out,[],0,0⟩ := by
  refine ⟨pred,?_,?_⟩
  · intro rs c mem s t steps ok ready trace exit
    obtain ⟨b,ys,h⟩ := impl rs c ok mem s t steps [x] ready trace exit
    have rel : k.rel b [x] ys := by
      obtain ⟨_,_,_,_,_,_,_,rel⟩ := h
      exact rel
    obtain ⟨rfl,rfl⟩ := (pred.iff ..).mp rel
    have size : c.size = 0 := by simp [Compiled.size, empty rs c ok, codeSize_nil]
    obtain ⟨rfl,rfl⟩ := trace.stop (by simp [InRange,size])
    exact ⟨h,by simp [size],rfl,rfl,rfl,by simp⟩
  · let s := MathStructural.start x.length
    refine ⟨_,_,MathStructural.image x,s,s,built (MathStructural.slots x.length),?_,.done _,
      by simp [MathStruct.empty,InRange,Compiled.size,codeSize_nil]⟩
    exact ⟨by simp [MathStruct.empty,Loaded,wordsOf], by simp [s,MathStructural.start],
      by simp [s,MathStructural.start]; omega,
      by simp [MathStruct.empty,InRange,Compiled.size,codeSize_nil,Exit.pc],
      by simp [evalRefs, s, MathStructural.input], pred.typed, by simp [MathStruct.empty,RcHyp],
      fun _ => rfl⟩

private theorem moved (k : Math.Structural.Op) {x : Value} (size : x.length ≤ 32767)
    (outs : List (Packet Felt)) (cells : outs.map Prod.snd = Math.Structural.result k x) :
    Agreement (MathStructural.sem k) (MathStructural.builder k) [x] ⟨0,outs,[],0,0⟩ := by
  apply zeroStep size outs (by rw [cells]; exact MathStructural.exact_result k x)
    (Math.Structural.result k) (MathStructural.built k)
  · intro rs c h
    cases k <;> simp only [MathStructural.builder,dropImpl,dupImpl,renameImpl] at h <;>
      split at h <;> cases h <;> rfl
  · intro rs c h
    cases k with
    | drop => exact dropImpl_sound h
    | dup => exact dupImpl_sound h
    | rename => exact renameImpl_sound h

/-- The independent selector formula coincides with the signed registry
selector without subtraction wrap, for every admitted variant. -/
theorem signedSelector {v : Variant} (h : (Rule.inject v).Fits) :
    (selector v.count v.index : Int) =
      if v.count ≤ 2 then (v.index : Int) else longSelector v.count v.index := by
  have bound := h.1
  unfold selector longSelector
  split <;> omega

/-- No field reduction can change the selected index. -/
theorem tag {v : Variant} (h : (Rule.inject v).Fits) :
    (Felt.ofInt (selector v.count v.index : Int)).val = selector v.count v.index := by
  rw [Felt.ofInt_natCast, Felt.val_ofNat', Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le (bounded h.2.1 h.1) (by decide)

private theorem injected (v : Variant) {x : Value} (size : x.length ≤ 32767) :
    Agreement (sem (.inject v)) (build (.inject v)) [x]
      ⟨0,[(v.id,v.encode Felt.ofNat' x)],[],0,0⟩ := by
  refine zeroStep size _ ?_ (fun r => [.imm (selector v.count v.index : Int) ::
    (List.replicate v.padding (.imm 0) ++ r)]) (fun _ => rfl) ?_
    (fun _ _ h => enumInitImpl_sound h)
  · refine ⟨⟨x,rfl⟩,Nat.zero_lt_one,⟨rfl,x,rfl,?_⟩,enumInit_det _ _⟩
    simp [Variant.encode,Felt.ofInt_natCast]
    exact Or.inr rfl
  · intro rs c h
    simp only [build,enumInitImpl] at h
    split at h <;> cases h
    rfl

/-- Product field lengths follow from the ordered representation. -/
theorem lengths {ms : List (Packet Felt)} {fields : List Slot} (h : ms.map stamp = fields) :
    (ms.map Prod.snd).map List.length = fields.map Prod.snd := by
  rw [← h,List.map_map,List.map_map]
  rfl

private theorem productLaw {op : Op} {l : Layout} {ms : List (Packet Felt)}
    (fit : (Rule.record op l).Fits) (shape : ms.map stamp = l.fields) :
    Agreement (sem (.record op l)) (build (.record op l))
      ((input op l ms).map Prod.snd) (answer op l ms) := by
  have sizes := lengths shape
  refine ⟨?_,?_,?_⟩
  · rw [MathStruct.input_cells]
    obtain ⟨pre,rel⟩ := MathStruct.relation op sizes
    refine ⟨pre,by cases op <;> exact Nat.zero_lt_one,?_,?_⟩
    · apply (rel ..).mpr
      exact ⟨rfl,MathStruct.output_cells op l ms⟩
    · cases op with
      | pack => exact structConstruct_det
      | unpack | snapshot => exact structDeconstruct_det _
  · intro rs c mem s t steps ok ready trace exit
    have o := MathStruct.all_exits (op := op) l sizes ok ready trace exit
    obtain ⟨_,rfl,_⟩ := o.references
    exact ⟨o.result,by simp [o.unchanged, MathStruct.empty,Compiled.size,codeSize_nil],
      by simp [o.unchanged,o.advance],by rw [o.unchanged],o.count.1,by simp [answer]⟩
  · obtain ⟨ok,ready,run,exit,_⟩ := MathStruct.realized op shape fit.2
    exact ⟨_,_,_,_,_,ok,ready,run,exit⟩

/-- All input cells may be arbitrary, even the inactive padding of any
nested sum or the two endpoints of an opaque descriptor. -/
theorem agree {r : Rule} (fit : r.Fits) {ms : List (Packet Felt)} (shape : ms.map stamp = r.fields) :
    Agreement (sem r) (build r) ((r.arguments ms).map Prod.snd) (effect r ms) := by
  cases r with
  | record op l => exact productLaw fit shape
  | store s =>
    obtain ⟨⟨id,x⟩,rfl,rfl⟩ := List.map_eq_singleton_iff.mp shape
    simp only [Rule.arguments,effect,Rule.effect,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_cons,List.map_nil]
    refine ⟨⟨⟨x,rfl⟩,Nat.zero_lt_one,⟨rfl,x,rfl,rfl⟩,identity_det⟩,?_,?_⟩
    · intro rs c mem s t steps built setting trace exit
      have o := MathStore.all_exits id built setting trace exit
      exact ⟨o.result,o.pc,o.ap,o.fp,o.count,o.cells⟩
    · have size : x.length ≤ 32767 := fit
      obtain ⟨ok,ready,run,exit,_⟩ := MathStore.realized (x := x) id (Nat.le_trans size (by decide))
      exact ⟨[stackRef x.length],MathStore.fragment x.length,MathStore.image x,
        MathStore.state x.length 0,MathStore.state x.length x.length,ok,ready,run,exit⟩
  | move k s =>
    obtain ⟨⟨id,x⟩,rfl,rfl⟩ := List.map_eq_singleton_iff.mp shape
    simp only [Rule.arguments,effect,Rule.effect,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_cons,List.map_nil]
    exact moved k fit _ (Math.Structural.natural Prod.snd k (id,x))
  | snapshot s view =>
    obtain ⟨⟨id,x⟩,rfl,rfl⟩ := List.map_eq_singleton_iff.mp shape
    simp only [Rule.arguments,effect,Rule.effect,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_cons,List.map_nil]
    exact moved .dup fit _ rfl
  | inject v =>
    obtain ⟨⟨id,x⟩,rfl,h⟩ := List.map_eq_singleton_iff.mp shape
    simp only [Rule.arguments,effect,Rule.effect,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_cons,List.map_nil]
    apply injected
    have len : x.length = v.member.2 := congrArg Prod.snd h
    exact len ▸ Nat.le_trans fit.2.2.1 (Nat.le_of_succ_le fit.2.2.2)

end HairyCairoSpec.Refine.MathComposite
