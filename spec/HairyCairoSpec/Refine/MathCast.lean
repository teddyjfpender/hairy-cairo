import HairyCairoSpec.Math.Cast
import HairyCairoSpec.Refine.MathStructural

/-! # Exact integer inclusion, one or two cell unwrapping, and VM execution -/

namespace HairyCairoSpec.Refine.MathCast

open Math.Cast MathUnsigned Sierra Casm
open MathStructural (image slots start)

variable {r : Rule} {z : Int} {k : Kind} {v : Sierra.Value}

/-- One Sierra value, in the actual limb order. -/
def cells (k : Kind) (z : Int) : Sierra.Value := (encode PRIME k z).map Felt.ofNat'

/-- Endpoint-specific reading of one Sierra value. -/
def number (k : Kind) (v : Sierra.Value) : Int := read PRIME k (v.map Fin.val)

/-- One result, encoded according to its declared target. -/
def answer (r : Rule) (z : Int) : Answer := ⟨0, [cells r.target z]⟩

theorem representatives (h : Supported PRIME k) (inside : Fits PRIME k z) :
    (cells k z).map Fin.val = encode PRIME k z := by
  rw [cells, List.map_map]
  conv => rhs; rw [← List.map_id (encode PRIME k z)]
  apply List.map_congr_left
  intro n mem
  have bound := small (p := PRIME) (by decide) h inside n mem
  exact (Felt.val_ofNat' n).trans (Nat.mod_eq_of_lt (Int.ofNat_lt.mp bound))

theorem number_input (h : Legal PRIME r) (inside : Input PRIME r z) :
    number r.source (cells r.source z) = z := by
  rw [number, representatives h.2.1 inside.1, read_input h inside]

/-- Check arity, range, wrapper and every original cell, even if reading
the first cell alone would give an accepted value. -/
def argument (r : Rule) (v : Sierra.Value) : Option Int :=
  let z := number r.source v
  if Input PRIME r z ∧ v = cells r.source z then some z else none

theorem argument_iff (h : Legal PRIME r) :
    argument r v = some z ↔ Input PRIME r z ∧ v = cells r.source z := by
  constructor
  · simp only [argument]
    split
    · intro eq
      cases eq
      assumption
    · intro eq; contradiction
  · rintro ⟨inside, rfl⟩
    simp only [argument, number_input h inside, and_true]
    exact ite_eq_left inside

theorem same (h : Legal PRIME r) : cells r.target z = cells r.source z := by
  rw [cells, cells, same_cells h]

/-- Both mathematical endpoint readings and the exact limb sequence are
preserved. A field target denotes the canonical representative. -/
def Preserved (r : Rule) (z : Int) (v : Sierra.Value) (a : Answer) : Prop :=
  number r.source v = z ∧ Fits PRIME r.target z ∧ a.branch = 0 ∧ a.outputs = [v] ∧
    number r.target v = normalized PRIME r.target z ∧
    (r.op = .unwrap → ∃ x ∈ v, x.val ≠ 0)

theorem preserved (h : Legal PRIME r) (inside : Input PRIME r z) :
    Preserved r z (cells r.source z) (answer r z) := by
  have target := fits_target h inside
  refine ⟨number_input h inside, target, rfl, congrArg (fun ys => [ys]) (same h), ?_, ?_⟩
  · rw [← same h, number, representatives h.2.2.1 target, read_encode h.2.2.1 target]
  · intro op
    have nz := unwrap_nonzero h inside op
    rw [← representatives h.2.1 inside.1] at nz
    obtain ⟨n, mem, ne⟩ := nz
    obtain ⟨x, hit, rfl⟩ := List.mem_map.mp mem
    exact ⟨x, hit, ne⟩

theorem exact_result (h : Legal PRIME r) :
    Exact passthrough [cells r.source z] (answer r z) :=
  ⟨trivial, Nat.zero_lt_one, ⟨rfl, congrArg (fun ys => [ys]) (same h)⟩, passthrough_det⟩

/-- Any admissible exiting run yields the predicted branch and every limb. -/
theorem conditional (h : Legal PRIME r) {c : Compiled} {mem : Memory}
    {s t : Registers} {steps : Nat} {rs : List RefExpr} (built : passthroughImpl rs = some c)
    (setting : c.Setting passthrough rs mem s [cells r.source z])
    (run : RunIn mem (InRange s.pc c.size) steps s t) (exit : ¬ InRange s.pc c.size t.pc) :
    c.Outcome passthrough mem s t steps [cells r.source z] (answer r z).branch (answer r z).outputs := by
  obtain ⟨b, ys, out⟩ := passthroughImpl_sound built mem s t steps _ setting run exit
  have rel : passthrough.rel b [cells r.source z] ys := by
    obtain ⟨_, _, _, _, _, _, _, proof⟩ := out
    exact proof
  obtain ⟨rfl, rfl⟩ := ((exact_result h).iff _ _).mp rel
  exact out

/-- A complete zero-step execution on one actual stack argument. -/
def Realized (r : Rule) (z : Int) : Prop :=
  let v := cells r.source z
  let rs := [slots v.length]
  let s := start v.length
  ∃ c, passthroughImpl rs = some c ∧ c.code = [] ∧
    c.Setting passthrough rs (image v) s [v] ∧ RunIn (image v) (InRange s.pc c.size) 0 s s ∧
    ¬ InRange s.pc c.size s.pc ∧
    c.Outcome passthrough (image v) s s 0 [v] (answer r z).branch (answer r z).outputs

theorem realized (h : Legal PRIME r) (z : Int) : Realized r z := by
  let v := cells r.source z
  let s := start v.length
  let rs := [slots v.length]
  let c : Compiled := ⟨[], [⟨.fallthrough, 0, 0, rs⟩], 0, none⟩
  have width : v.length ≤ 2 := by
    unfold v cells
    cases r.source <;> simp [Math.Cast.encode, Math.PairConstant.split]
  have setting : c.Setting passthrough rs (image v) s [v] := by
    exact ⟨by simp [c, Loaded, wordsOf], by simp [s, start], by simp [s, start]; omega,
      by simp [c, InRange, Compiled.size, codeSize_nil, Exit.pc],
      by simp [rs, s, evalRefs, MathStructural.input], trivial, by simp [c, RcHyp], fun _ => rfl⟩
  have exit : ¬ InRange s.pc c.size s.pc := by simp [c, InRange, Compiled.size, codeSize_nil]
  exact ⟨c, rfl, rfl, setting, .done _, exit, conditional h rfl setting (.done _) exit⟩

end HairyCairoSpec.Refine.MathCast
