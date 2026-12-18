import HairyCairoSpec.Refine.Squash.Block

/-! # Control transfer inside a recursive invocation

Every transfer uses the bytecode actually loaded at the source PC. CALL
saves a pair of cells used by the RET rule, including across recursive
calls. A conditional branch exposes both the tested cell and its value.
-/

namespace HairyCairoSpec.Refine.Squash

open HairyCairoSpec.Casm

/-- A valid block at a word offset in the fragment. -/
def Walk.Has (w : Walk) (p : Nat) (code : List Instr) : Prop :=
  p + codeSize code ≤ w.size ∧ code.all Instr.valid = true ∧
    Loaded w.mem (w.base+p) (wordsOf code)

/-- The two saved cells immediately below the callee FP. -/
structure Walk.Saved (w : Walk) (fp pc caller : Nat) : Prop where
  /-- Enough room for the two cells. -/
  enough : 2 ≤ fp
  /-- Return PC within the fragment. -/
  within : pc ≤ w.size
  /-- Saved caller FP. -/
  frame : w.mem (fp-2) = some (Felt.ofNat' caller)
  /-- Saved real return address. -/
  address : w.mem (fp-1) = some (Felt.ofNat' (w.base+pc))

/-- Branch instruction targeting a particular word of the fragment. -/
def branch (p t : Nat) (x : CellRef) (inc : Bool) : Instr :=
  ⟨.jnz (.imm ((t : Int) - p)) x, inc⟩

/-- Relative direct branch. -/
def jump (p t : Nat) : Instr := ⟨.jump (.imm ((t : Int) - p)) true, false⟩

/-- Relative direct call. -/
def call (p t : Nat) : Instr := callInstr ((t : Int) - p)

/-- Reserve locals in the current frame. -/
def locals (k : Nat) : Instr := ⟨.addAp (.imm k), false⟩

namespace Walk

variable {w : Walk} {n p t a f ao fo : Nat}

theorem read (w : Walk) (i : Nat) : w.mem i = some (get w.mem i) := by
  obtain ⟨x, h⟩ := Option.isSome_iff_exists.mp (w.total i)
  rw [get_eq h]
  exact h

theorem bound (run : w.At n p a f) (inside : p < w.size) : a < 2 ^ 64 := by
  have out := w.outside
  unfold At at run
  generalize hs : w.stop = stop at run out
  cases run with
  | done => exact absurd (show InRange w.base w.size (w.base+p) from ⟨by omega, by omega⟩) out
  | step h _ _ => exact h.2

theorem Has.one {i : Instr} (h : w.Has p [i]) :
    p < w.size ∧ i.valid = true ∧ Loaded w.mem (w.base+p) i.words := by
  obtain ⟨len, v, load⟩ := h
  rw [codeSize_cons, codeSize_nil] at len
  exact ⟨by have := i.size_pos; omega, by simpa using v, (loaded_cons.mp load).1⟩

theorem enter {es : List Eqn} (code : w.Has p (emit fo ao es)) (run : w.At n p (a+ao) (f+fo)) :
    ∃ m, n = m + es.length ∧ Facts w.mem a f es ∧
      w.At m (p + codeSize (emit fo ao es)) (a + height ao es) (f+fo) :=
  block run code.1 code.2.1 code.2.2

theorem relative (inside : p < w.size) (target : t ≤ w.size) :
    (w.base + p + (Felt.ofInt ((t : Int) - p)).val) % PRIME = w.base + t := by
  have := w.small
  apply exit_jump_pc (by omega) (by omega)
  omega

theorem go (code : w.Has p [jump p t]) (target : t ≤ w.size) (run : w.At n p a f) :
    ∃ m, n = m + 1 ∧ w.At m t a f := by
  obtain ⟨inside, valid, load⟩ := code.one
  obtain ⟨_, m, eq, ⟨pc, ap, fp⟩, ⟨z, hz, hp, ha, hf⟩, rest⟩ := step run inside valid load
  cases hz
  have pc' : pc = w.base + t := hp.trans (relative inside target)
  have ap' : ap = a := ha
  have fp' : fp = f := hf
  subst pc ap fp
  exact ⟨m, eq, rest⟩

theorem reserve {k : Nat} (code : w.Has p [locals k]) (small : k < 2 ^ 32)
    (run : w.At n p a f) : ∃ m, n = m+1 ∧ w.At m (p+2) (a+k) f := by
  obtain ⟨inside, valid, load⟩ := code.one
  obtain ⟨b, m, eq, ⟨pc, ap, fp⟩, ⟨z, hz, hp, ha, hf⟩, rest⟩ := step run inside valid load
  cases hz
  have pc' : pc = w.base + (p+2) := hp.trans (Nat.add_assoc _ _ _)
  have ap' : ap = a+k := ha.trans (apAdd_small (k := k) (by dsimp; omega) (by omega) (by omega))
  have fp' : fp = f := hf
  subst pc ap fp
  exact ⟨m, eq, rest⟩

theorem test {x : Slot} {inc : Bool} (code : w.Has p [branch p t (x.ref ao fo) inc])
    (target : t ≤ w.size) (run : w.At n p (a+ao) (f+fo)) :
    ∃ m, n = m+1 ∧
      ((get w.mem (x.pos a f) = 0 ∧ w.At m (p+2) (a+(ao + incApBy inc)) (f+fo)) ∨
       (get w.mem (x.pos a f) ≠ 0 ∧ w.At m t (a+(ao + incApBy inc)) (f+fo))) := by
  obtain ⟨inside, valid, load⟩ := code.one
  obtain ⟨_, m, eq, ⟨pc, ap, fp⟩, ⟨z, hz, zero, nz, ha, hf⟩, rest⟩ :=
    step run inside valid load
  have ap' : ap = a + (ao + incApBy inc) := ha.trans (Nat.add_assoc _ _ _)
  have fp' : fp = f+fo := hf
  subst ap fp
  rw [Slot.read] at hz
  refine ⟨m, eq, ?_⟩
  rw [get_eq hz]
  by_cases h : z = 0
  · have pc' : pc = w.base + (p+2) := (zero h).trans (Nat.add_assoc _ _ _)
    subst pc
    exact Or.inl ⟨h, rest⟩
  · obtain ⟨v, hv, pcEq⟩ := nz h
    cases hv
    have pc' : pc = w.base + t := pcEq.trans (relative inside target)
    subst pc
    exact Or.inr ⟨h, rest⟩

theorem push (code : w.Has p [call p t]) (target : t ≤ w.size) (run : w.At n p a f) :
    ∃ m, n = m+1 ∧ w.Saved (a+2) (p+2) f ∧ w.At m t (a+2) (a+2) := by
  obtain ⟨inside, valid, load⟩ := code.one
  obtain ⟨_, m, eq, ⟨pc, ap, fp⟩, ⟨v, hv, h₀, h₁, hp, ha, hf⟩, rest⟩ :=
    step run inside valid load
  cases hv
  have pc' : pc = w.base + t := hp.trans (relative inside target)
  have ap' : ap = a + 2 := ha
  have fp' : fp = a + 2 := hf
  subst pc ap fp
  refine ⟨m, eq, ⟨by omega, code.1, h₀, ?_⟩, rest⟩
  rw [← Nat.add_assoc]
  exact h₁

theorem pop {r caller : Nat} (code : w.Has p [retInstr]) (saved : w.Saved f r caller)
    (small : caller < 2 ^ 64) (run : w.At n p a f) :
    ∃ m, n = m+1 ∧ w.At m r a caller := by
  obtain ⟨inside, _, load⟩ := code.one
  have out := w.outside
  unfold At at *
  generalize hs : w.stop = stop at run out ⊢
  cases run with
  | done => exact absurd (show InRange w.base w.size (w.base+p) from ⟨by omega, by omega⟩) out
  | @step m _ u _ _ step rest =>
    obtain ⟨pc, fp, ap⟩ := ret_step load step saved.enough saved.frame saved.address
      (by rw [PRIME_eq]; omega) (by have := saved.within; have := w.small; rw [PRIME_eq]; omega)
    have same : u = ⟨w.base+r, a, caller⟩ := by cases u; simp only at pc fp ap; subst_vars; rfl
    subst u
    exact ⟨m, rfl, rest⟩

theorem finish (h : w.At n w.size a f) : n = 0 ∧ w.stop = ⟨w.base+w.size, a, f⟩ := by
  unfold At at h
  generalize w.stop = stop at h ⊢
  cases h with
  | done => exact ⟨rfl, rfl⟩
  | step h _ _ => have : w.base+w.size < w.base+w.size := h.1; omega

end Walk

end HairyCairoSpec.Refine.Squash
