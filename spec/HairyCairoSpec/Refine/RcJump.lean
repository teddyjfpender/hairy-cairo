import HairyCairoSpec.Refine.RcExits

/-! # A first relative jump through a known cell

An ordinary range-check walk starts at instruction zero. When a separate proof gives the
value of an AP-relative cell on entry, the walker can also follow a relative jump through
that cell. In that case we establish the first step from the actual instruction and resume
the ordinary walk at the resulting offset. No fact is inferred from the jump table layout.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm

/-- An AP-relative cell and its literal, optionally known at a PC offset. -/
abbrev RcTags := Nat → Option (Int × Int)

/-- The entry condition for a first jump. -/
def RcTag (tag : Option (Int × Int)) (mem : Memory) (x : Registers) : Prop :=
  ∀ d v, tag = some (d, v) → CellRef.read mem x ⟨.ap, d⟩ = some (Felt.ofInt v)

/-- A checked indirect jump with a forward, bounded displacement. -/
def rcJump (code : List Instr) (d v : Int) : Bool :=
  let ins : Instr := ⟨.jump (.deref ⟨.ap, d⟩) true, false⟩
  (instrAt code 0 == some ins) && ins.valid && decide (0 < v ∧ v < 2 ^ 32)

/-- Walk a fragment, using a known displacement only for its first instruction. -/
def exitsWith (tag : Option (Int × Int)) (code : List Instr) (T : Option RetArea) :
    Option (List (Nat × Nat × List ExitFact)) :=
  match tag with
  | none => exitsOf code T
  | some (d, v) =>
    if rcJump code d v then walk T code (codeSize code + 1) v.toNat 0 []
    else exitsOf code T

/-- A proved selector lets the range-check walker use the same postcondition as
`exitsOf_sound`, including path facts and all intermediate program counters. -/
theorem exitsWith_sound {tag : Option (Int × Int)} {mem : Memory} {x : Registers}
    {T : Option RetArea} {code : List Instr} {exits : List (Nat × Nat × List ExitFact)} {n : Nat}
    {t : Registers} (htag : RcTag tag mem x) (hw : exitsWith tag code T = some exits)
    (hl : Loaded mem x.pc (wordsOf code))
    (hb : x.pc + codeSize code + 2 ^ 32 < 2 ^ 64) (hfb : x.fp < 2 ^ 64) (hret : RetArea.Loaded T mem x.pc)
    (hrun : RunS mem (fun y => Within T x.pc (codeSize code) y.pc ∧ y.ap < 2 ^ 64) n x t)
    (hout : ¬ Within T x.pc (codeSize code) t.pc) :
    (∃ o d fs, (o, d, fs) ∈ exits ∧ t.pc = x.pc + o ∧ t.ap = x.ap + d ∧ t.fp = x.fp ∧
      ∀ f ∈ fs, f.Holds mem x) ∧ RunS mem (fun y => y = x ∨ x.pc < y.pc) n x t := by
  cases tag with
  | none => exact exitsOf_sound hw hl hb hfb hret hrun hout
  | some dv =>
    obtain ⟨d, v⟩ := dv
    simp only [exitsWith] at hw
    split at hw
    case isFalse => exact exitsOf_sound hw hl hb hfb hret hrun hout
    rename_i ok
    simp only [rcJump, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨first, valid⟩, lo, hi⟩ := ok
    have pos : 0 < codeSize code := by
      cases code with
      | nil => cases first
      | cons i is => rw [codeSize_cons]; have := Instr.size_pos i; omega
    cases hrun with
    | done => exact absurd (.inl ⟨Nat.le_refl _, by omega⟩) hout
    | @step k _ y _ _ step rest =>
      have sem := Instr.sem_of_step valid (instrAt_loaded first hl) step
      obtain ⟨w, read, pc, ap, fp⟩ := sem
      have eq := htag d v rfl
      change CellRef.read mem x ⟨.ap, d⟩ = some w at read
      cases Option.some.inj (eq.symm.trans read)
      simp only [jumpTarget, ite_true] at pc
      have hlt : x.pc + v.toNat < PRIME := lt_prime_of_lt_64 (by omega)
      rw [Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega), Nat.mod_eq_of_lt hlt] at pc
      obtain ⟨post, later⟩ := walk_sound (e := x) hl hb hfb hret _ _ 0 [] exits k y t hw pc ap fp
        (fun _ h => by cases h) rest hout
      refine ⟨post, .step (.inl rfl) step (later.mono fun z h => .inr ?_)⟩
      rcases h with rfl | h <;> omega

end HairyCairoSpec.Refine
