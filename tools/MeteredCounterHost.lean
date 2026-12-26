import MeteredCounterWitness

/-! Discharge the host, public and builtin obligations of the constructive
witness on one and the same immutable store. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter
set_option maxRecDepth 8192

variable {g v : Nat} {m : Store}

/-- The complete embedded image agrees even at instructions not visited. -/
theorem fullImage (read : m.read = view g v) (c : Statement)
    (base : c.programBase = ⟨0,0⟩) (prog : c.program = image contract) :
    c.codeMatches m := by
  have all : ∀ i : Fin c.program.size, m.read (c.programAddress i) = some (.felt c.program[i]) := by
    rw [prog]
    rintro ⟨i,hi⟩
    simp [Statement.programAddress,base,read,view,segments,List.getElem?_append_left,hi]
  simpa [Statement.codeMatches,Nat.all_eq_finRange_all,List.all_eq_true,List.finRange,
    List.mem_ofFn] using all

/-- The allocation contains exactly two valid u128 cells and returns
its stop on the stack, before the public output tuple. -/
theorem ports (read : m.read = view g v) (small : g < 2^64) (fit : v < 2^128) :
    Builtin.validateAll [Port.rc.binding 2 18] m := by
  let a : Builtin.Allocation := ⟨2,2,2,some ⟨1,18⟩⟩
  have ok : (Builtin.RangeCheck.binding .standard a).validate m := by
    rw [Builtin.RangeCheck.validate_iff,read]
    refine ⟨by decide,⟨?_,Or.inr ?_⟩,?_,?_⟩
    · rintro ⟨s,i⟩ x h hs
      change s = 2 at hs
      subst s
      exact (Array.getElem?_eq_some_iff.mp h).choose
    · rfl
    · unfold Builtin.Binding.StopMatches
      rw [Builtin.RangeCheck.stop]
      rfl
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl
      · exact ⟨Felt.ofNat g,rfl,(Nat.mod_le g feltModulus).trans_lt (small.trans (by decide))⟩
      · exact ⟨Felt.ofNat v,rfl,(Nat.mod_le v feltModulus).trans_lt fit⟩
  rw [Builtin.validateAll_iff]
  exact ⟨by simp,fun b hb => (List.mem_singleton.mp hb).symm ▸ (Builtin.Binding.validate_iff _ _).mp ok⟩

private theorem bound (read : m.read = view g v) {s : Int} {i : Nat} {x : Value}
    (h : (⟨s,i⟩,x) ∈ m.bindings) : i < (segments g v s).size := by
  have found := Store.mem_bindings_iff.mp h
  rw [read] at found
  exact (Array.getElem?_eq_some_iff.mp found).choose

private theorem recordOk {ctx : Context} (read : m.read = view g v)
    (funds : 5000 ≤ g) (small : g < 2^64) (fit : v < 2^128) :
    record m ctx 0 = some (.read g key v) := by
  have cpu : GetterRead m g := by constructor <;> rw [read] <;> rfl
  have remaining : scalar m ⟨3,4⟩ = some (g-5000) :=
    scalarWord (by rw [read]; rfl) ((Nat.sub_le ..).trans_lt (small.trans (by decide)))
  have tag : scalar m ⟨3,5⟩ = some 0 := scalarWord (by rw [read]; rfl) (by decide)
  have data : scalar m ⟨3,6⟩ = some v :=
    scalarWord (by rw [read]; rfl) (fit.trans (by decide))
  rw [getterRecord cpu funds small,remaining,tag,data]
  simp

variable (caller owner : Nat) (s : World) (budget : Nat)
local notation "q" => request caller owner s budget
local notation "rcpt" => success s budget
local notation "wit" => witness caller owner s budget
local notation "agrees" => m.read = view (budget-14480) (s.get key)

/-- Exact syscall coverage, response and host segment extents. -/
theorem host (read : agrees) (paid : 19480 ≤ budget) (small : budget < 2^64)
    (fit : s.get key < 2^128) : boundary q rcpt wit m := by
  simp only [boundary,within,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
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
      simp [segments] at hi
    · intro hs
      change ¬seg ≠ 3 at hs
      rw [not_not.mp hs] at hi
      exact hi
  · change words m 32 0 1 = some [s.get key]
    have payload : scalar m ⟨32,0⟩ = some (s.get key) :=
      scalarWord (by rw [read]; rfl) (fit.trans (by decide))
    simp [words,payload]
  · have site : visits (q).cls.sites (wit).fixture = [some (⟨1,2⟩,0)] := by rfl
    rw [site]
    change issued m (q).ctx 7 0 _ [.read (budget-14480) key (s.get key)]
    have base : pointer m ⟨1,2⟩ = some ⟨3,0⟩ := by unfold pointer; rw [read]; rfl
    have stored := recordOk (ctx := (q).ctx) read (by omega) ((Nat.sub_le ..).trans_lt small) fit
    simp [issued,base,stored,Op.size]

private theorem satisfied (bs : Array Trace.Binding) (f : MemoryView) :
    (bs.all fun x => f x.address == some x.value) = true ↔
      bs.toList.map (fun x => f x.address) = bs.toList.map (fun x => some x.value) := by
  rw [Array.all_eq_true_iff_forall_mem,List.map_inj_left]
  simp

/-- The entry stack contains the actual gas after charging the admission fee. -/
theorem publicIn (read : agrees) (paid : 19480 ≤ budget) :
    publicMatches m (inputs q entry) := by
  unfold publicMatches inputs
  rw [read]
  simp only [Array.all_append,Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · rw [satisfied,show (q).gas = budget-14480+4480 by change budget-10000 = _; omega]
    rfl
  · rfl
  · rfl
  · rfl
  · rw [satisfied]; rfl

/-- The terminal stack and payload bind the fully specified public receipt. -/
theorem publicOut (read : agrees) (paid : 19480 ≤ budget) :
    publicMatches m (outputs entry rcpt wit) := by
  unfold publicMatches outputs
  rw [read]
  simp only [Array.all_append,Bool.and_eq_true,satisfied]
  refine ⟨⟨?_,?_⟩,?_⟩
  · have portStop : ∀ k, (Port.rc.binding 2 k).stop = ⟨2,2⟩ := fun k =>
      Builtin.RangeCheck.stop .standard ⟨2,2,2,some ⟨1,k⟩⟩
    have stops (last : Nat) :
        ((bindings entry rcpt last).toArray.map
          (fun b => Value.relocatable b.2.stop)) = #[ptr 2 2] := by
      change #[Value.relocatable (Port.rc.binding 2 (last-5-1)).stop] = _
      rw [portStop]
      rfl
    rw [stops]
    rfl
  · rw [show (rcpt).remaining = budget-14480-5000+1640 by change budget-17840 = _; omega]
    rfl
  · rfl

#print axioms fullImage
#print axioms ports
#print axioms host
#print axioms publicIn
#print axioms publicOut
end MeteredCounter
