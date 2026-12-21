import HairyCairoSpec.Refine.MathCast

/-! # Representation-preserving Sierra conversions

A retyping does not manufacture a pointer, an allocation, a range-check
record or a new hash state. The same memory predicate must hold before
and after. Validating this local rule cannot settle a consumer's duties.
-/

namespace HairyCairoSpec.Refine.MathReinterpret

open MathUnsigned Sierra Casm
open MathStructural (image slots start)

/-- The mathematical operation fixes the admissible physical input. -/
inductive Op where
  /-- Bytes31 injection into a field element. -/
  | bytes
  /-- Storage address projection. -/
  | storage
  /-- Base to storage address. -/
  | base
  /-- M31 embedding with three zero upper coordinates. -/
  | m31
  /-- Creation of a linear verification token. -/
  | guarantee
  /-- Snapshot of a box. -/
  | boxView
  /-- Snapshot of a nullable value. -/
  | nullableView
  /-- Non-null box as a nullable pointer. -/
  | nullableBox
  /-- Squashed entries as a slice of triples. -/
  | entries
  /-- Wrap an eight-word 32-bit state pointer. -/
  | init256
  /-- Recover a 32-bit state pointer. -/
  | digest256
  /-- Wrap an eight-word 64-bit state pointer. -/
  | init512
  /-- Recover a 64-bit state pointer. -/
  | digest512
  deriving DecidableEq, Repr

/-- Complete collection of one-argument representation rules. -/
def ops : List Op :=
  [.bytes,.storage,.base,.m31,.guarantee,.boxView,.nullableView,.nullableBox,
   .entries,.init256,.digest256,.init512,.digest512]

/-- A value of the source type, before any change in its nominal tag. -/
def Input (op : Op) (v : Sierra.Value) : Prop :=
  match op, v with
  | .bytes, [x] => x.val < 2^248
  | .storage, [x] => x.val < 2^251
  | .base, [x] => x.val < 2^251 - 256
  | .m31, [x] => x.val < 2^31 - 1
  | .guarantee, [x] => x.val < 2^96
  | .entries, [a,b] => a.val ≤ b.val ∧ (b.val - a.val) % 3 = 0
  | .entries, _ => False
  | .nullableView, [_] => True
  | _, [x] => x ≠ 0
  | _, _ => False

/-- The numerical and pointer invariants needed after retyping. -/
def Output (op : Op) (v : Sierra.Value) : Prop :=
  match op, v with
  | .bytes, [x] | .storage, [x] => x.val < PRIME
  | .base, [x] => x.val < 2^251
  | .m31, [x] => x.val < 2^31 - 1 ∧ x.val / 2^36 = 0
  | .nullableBox, [x] => x ≠ 0
  | _, _ => Input op v

theorem inhabited (op : Op) : ∃ v, Input op v := by
  cases op <;> first | (refine ⟨[1], ?_⟩; simp only [Input] <;> decide) | (refine ⟨[1,1], ?_⟩; simp only [Input] <;> decide)

theorem typed {op : Op} {v : Sierra.Value} (h : Input op v) :
    Output op v ∧ v.length ≤ 2 := by
  match v with
  | [] => cases op <;> contradiction
  | [x] =>
    cases op <;> simp [Output, Input] at h ⊢ <;> first
      | contradiction
      | exact x.isLt
      | exact h
      | exact ⟨h,Nat.div_eq_of_lt (Nat.lt_trans h (by decide))⟩
      | omega
  | [a,b] => cases op <;> simp_all [Input, Output]
  | a::b::c::xs => cases op <;> contradiction

/-- A constructor for every admitted operand. Neither an existing target
run nor a post-state is required. -/
def Realized (v : Sierra.Value) : Prop :=
  let rs := [slots v.length]
  let s := start v.length
  ∃ c, passthroughImpl rs = some c ∧ c.code = [] ∧
    c.Setting passthrough rs (image v) s [v] ∧ RunIn (image v) (InRange s.pc c.size) 0 s s ∧
    ¬ InRange s.pc c.size s.pc ∧ c.Outcome passthrough (image v) s s 0 [v] 0 [v]

theorem exact_result (v : Sierra.Value) : Exact passthrough [v] ⟨0,[v]⟩ :=
  ⟨trivial, Nat.zero_lt_one, ⟨rfl,rfl⟩, passthrough_det⟩

/-- Every exiting run has the unique output and transports any invariant
on the actual immutable memory, including the addressed contents. -/
theorem conditional {v : Sierra.Value} {c : Compiled} {mem : Memory}
    {s t : Registers} {steps : Nat} {rs : List RefExpr} (built : passthroughImpl rs = some c)
    (setting : c.Setting passthrough rs mem s [v])
    (run : RunIn mem (InRange s.pc c.size) steps s t) (exit : ¬ InRange s.pc c.size t.pc) :
    c.Outcome passthrough mem s t steps [v] 0 [v] := by
  obtain ⟨b,ys,out⟩ := passthroughImpl_sound built mem s t steps _ setting run exit
  have rel : passthrough.rel b [v] ys := by
    obtain ⟨_,_,_,_,_,_,_,proof⟩ := out
    exact proof
  obtain ⟨rfl,rfl⟩ := ((exact_result v).iff _ _).mp rel
  exact out

theorem realized {op : Op} {v : Sierra.Value} (h : Input op v) : Realized v := by
  have width := (typed h).2
  let s := start v.length
  let rs := [slots v.length]
  let c : Compiled := ⟨[], [⟨.fallthrough, 0, 0, rs⟩], 0, none⟩
  have setting : c.Setting passthrough rs (image v) s [v] := by
    exact ⟨by simp [c, Loaded, wordsOf], by simp [s, start], by simp [s, start]; omega,
      by simp [c, InRange, Compiled.size, codeSize_nil, Exit.pc],
      by simp [rs, s, evalRefs, MathStructural.input], trivial, by simp [c, RcHyp], fun _ => rfl⟩
  have exit : ¬ InRange s.pc c.size s.pc := by simp [c, InRange, Compiled.size, codeSize_nil]
  exact ⟨c,rfl,rfl,setting,.done _,exit,conditional rfl setting (.done _) exit⟩

end HairyCairoSpec.Refine.MathReinterpret
