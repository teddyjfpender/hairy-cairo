import HairyCairoSpec.Math.Inspect
import HairyCairoSpec.Refine.MathComposite
import HairyCairoSpec.Sierra.Libfuncs.EnumV2

/-! # All nominal match arms against the underlying Sierra and VM relations -/

namespace HairyCairoSpec.Refine.MathInspect

open Casm Sierra Math.Composite Math.Inspect MathUnsigned

/-- A conventional direct match is heap-independent in both releases. -/
def relation (widths : List Nat) := enumMatchV2 false widths (fun _ => none)

/-- Selector as a raw VM cell. -/
def tag (count index : Nat) := Felt.ofNat' (selector count index)

/-- Returned payload according to the mathematical widths. -/
def payload (widths : List Nat) (k : Nat) (body : Value) :=
  body.drop (widths.foldl max 0 - widths.getD k 0)

theorem many_tag {n i : Nat} (h : 2 < n) (hi : i < n) :
    tag n i = Felt.ofInt (longSelector n i) := by
  have signed : (selector n i : Int) = longSelector n i := by
    simp only [selector,ite_eq_right (Nat.not_le.mpr h),longSelector]
    omega
  rw [← signed,Felt.ofInt_natCast,tag]

theorem width_two (a b : Nat) : [a,b].foldl max 0 = max a b := by simp

variable {l : Layout} {k : Nat} {body : Value}

theorem exactRaw {ws : List Nat} (bound : ws.length ≤ 127) (hk : k < ws.length)
    (size : body.length = ws.foldl max 0) :
    Exact (relation ws) [tag ws.length k :: body] ⟨k,[payload ws k body]⟩ := by
  match ws with
  | [] => contradiction
  | [a] =>
    obtain rfl : k = 0 := by simpa using hk
    have len : body.length = a := by simpa using size
    refine ⟨⟨body,rfl,len⟩,Nat.zero_lt_one,⟨rfl,body,rfl,len,?_⟩,enumMatchOne_det a⟩
    simp [payload]
  | [a,b] =>
    have len : body.length = max a b := size.trans (width_two a b)
    have either : k = 0 ∨ k = 1 := by simp only [List.length_cons,List.length_nil] at hk; omega
    rcases either with rfl | rfl
    · exact ⟨⟨0,body,rfl,len,.inl rfl⟩,hk,⟨0,body,rfl,.inl
        ⟨rfl,rfl,by simp [payload]⟩⟩,enumMatch2_det _ _ _⟩
    · exact ⟨⟨1,body,rfl,len,.inr rfl⟩,hk,⟨1,body,rfl,.inr
        ⟨rfl,rfl,by simp [payload]⟩⟩,enumMatch2_det _ _ _⟩
  | a::b::c::ws =>
    have many : 2 < (a::b::c::ws).length := by simp
    have sel := many_tag many hk
    exact ⟨⟨_,body,rfl,size,k,hk,sel⟩,hk,⟨_,body,rfl,hk,sel,rfl⟩,
      enumMatchN_det _ _ (Nat.lt_of_le_of_lt bound (by decide))⟩

/-- Completeness of the packet presentation for the entire admitted Sierra
input set. No restriction is imposed on any inactive cell. -/
theorem admitted {ws : List Nat} (positive : 0 < ws.length) (bound : ws.length ≤ 127)
    (xs : List Value) :
    (relation ws).pre xs ↔ ∃ i v, i < ws.length ∧ v.length = ws.foldl max 0 ∧
      xs = [tag ws.length i :: v] := by
  constructor
  · match ws with
    | [] => contradiction
    | [a] =>
      rintro ⟨v,rfl,len⟩
      exact ⟨0,v,by simp,by simpa using len,rfl⟩
    | [a,b] =>
      rintro ⟨x,v,rfl,len,h⟩
      rcases h with rfl|rfl
      · exact ⟨0,v,by simp,len.trans (width_two a b).symm,rfl⟩
      · exact ⟨1,v,by simp,len.trans (width_two a b).symm,rfl⟩
    | a::b::c::ws =>
      rintro ⟨x,v,rfl,len,i,hi,rfl⟩
      exact ⟨i,v,hi,len,by rw [many_tag (by simp) hi]⟩
  · rintro ⟨_,_,hi,len,rfl⟩
    exact (exactRaw bound hi len).typed

/-- Recover the input tuple from any valid branch and complete body. -/
def input (l : Layout) (k : Nat) (body : Value) : List Value := [tag l.count k :: body]

/-- Exact branch, entire right-aligned output, and no other accepted answer. -/
theorem exact_result (fit : Fits l) (hk : k < l.count) (size : body.length = l.capacity) :
    Exact (relation l.widths) (input l k body) ⟨k,[(answer l k body).output.2]⟩ := by
  have n : l.widths.length = l.count := List.length_map _
  have raw := exactRaw (ws := l.widths) (by rw [n]; exact fit.2.1) (k := k)
    (by rw [n]; exact hk) (body := body) size
  rw [n,payload,(member hk).2.1] at raw
  exact raw

/-- Per-branch certificate facts. The expected target is a word address.
Step count and AP are determined by the mathematical path alone. -/
def Aligned (l : Layout) (c : Compiled) (base k target : Nat) : Prop :=
  c.branches[k]?.any fun br => decide
    (br.exit.pc base c.size = target ∧ br.apChange = (choices l k).length ∧ br.steps = .fixed (steps l k))

instance (l : Layout) (c : Compiled) (base k target : Nat) :
    Decidable (Aligned l c base k target) := by unfold Aligned; infer_instance

/-- A complete observation at the boundary of an actual instance. -/
structure Observation (l : Layout) (k : Nat) (body : Value) (c : Compiled)
    (mem : Memory) (s t : Registers) (cost target : Nat) : Prop where
  /-- Evaluated references and the exact Sierra result. -/
  result : c.Outcome (relation l.widths) mem s t cost (input l k body) k [(answer l k body).output.2]
  /-- No extra or missing scratch cell. -/
  ap : t.ap = s.ap + (answer l k body).advance
  /-- Call frame is unchanged. -/
  fp : t.fp = s.fp
  /-- Actual continuation. -/
  pc : t.pc = target
  /-- Includes the selector assertion or jump when required. -/
  count : cost = (answer l k body).cost

/-- Every exiting execution, with no restriction on the dispatch hints. -/
theorem all_exits (fit : Fits l) (hk : k < l.count) (size : body.length = l.capacity)
    {rs : List RefExpr} {c : Compiled} {mem : Memory} {s t : Registers} {n target : Nat}
    (sound : c.Implements (relation l.widths) rs) (aligned : Aligned l c s.pc k target)
    (ready : c.Setting (relation l.widths) rs mem s (input l k body))
    (trace : RunIn mem (InRange s.pc c.size) n s t) (exit : ¬ InRange s.pc c.size t.pc) :
    Observation l k body c mem s t n target := by
  obtain ⟨b,ys,o⟩ := sound mem s t n _ ready trace exit
  have raw : (relation l.widths).rel b (input l k body) ys := by
    obtain ⟨_,_,_,_,_,_,_,rel⟩ := o
    exact rel
  obtain ⟨rfl,rfl⟩ := ((exact_result fit hk size).iff ..).mp raw
  have result := o
  obtain ⟨br,slot,pc,ap,fp,time,_⟩ := o
  simp only [Aligned,slot,Option.any_some,decide_eq_true_eq] at aligned
  rw [aligned.2.2,StepCount.eval_fixed] at time
  exact ⟨result,ap.trans (congrArg _ aligned.2.1),fp,pc.trans aligned.1,time⟩

end HairyCairoSpec.Refine.MathInspect
