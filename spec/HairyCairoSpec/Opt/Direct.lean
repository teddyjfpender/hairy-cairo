import HairyCairoSpec.Refine.Libfuncs.Overflow

/-! # Direct relative branches

A direct edge replaces an immediate branch followed, on the taken edge
only, by a finite sequence of immediate relative jumps. The first
instruction retains its AP flag. All skipped instructions preserve AP
and FP. Signed offsets are added in the same field as the VM's PC
update, so a backwards jump needs no special case.

These are local equivalences for `Instr.Sem`, the assembly semantics
derived by `Instr.sem_of_step`. The layout checker must resolve the
original edges to actual instruction boundaries, exclude hints on
skipped instructions, reject cycles, and check the relocated targets.
Other paths may still enter a bypassed instruction. Threading one edge
does not by itself justify deleting its old target.
-/

namespace HairyCairoSpec.Opt.Direct

open HairyCairoSpec HairyCairoSpec.Casm

/-- Immediate unconditional relative jump. -/
def jump (d : Int) (inc : Bool) : Instr := ⟨.jump (.imm d) true, inc⟩

/-- Immediate conditional relative jump. The condition is read before AP changes. -/
def jnz (d : Int) (c : CellRef) (inc : Bool) : Instr := ⟨.jnz (.imm d) c, inc⟩

/-- Relative target in the VM's PC arithmetic. -/
def target (pc : Nat) (d : Int) : Nat := (pc + (Felt.ofInt d).val) % PRIME

theorem target_add (pc : Nat) (a b : Int) :
    target pc (a + b) = target (target pc a) b := by
  unfold target
  rw [← Refine.encode_add, Felt.val_add, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

/-- The common register effect of the two branch forms. -/
def result (s : Registers) (inc : Bool) (pc : Nat) : Registers :=
  ⟨pc, s.ap + incApBy inc, s.fp⟩

private theorem result_eq (s t : Registers) (inc : Bool) (pc : Nat) :
    t.pc = pc ∧ t.ap = s.ap + incApBy inc ∧ t.fp = s.fp ↔ t = result s inc pc := by
  cases t
  simp [result]

theorem jump_iff (mem : Memory) (s t : Registers) (d : Int) (inc : Bool) :
    (jump d inc).Sem mem s t ↔ t = result s inc (target s.pc d) := by
  rw [← result_eq]
  change (∃ v : Felt, some (Felt.ofInt d) = some v ∧
    t.pc = (s.pc + v.val) % PRIME ∧ t.ap = s.ap + incApBy inc ∧ t.fp = s.fp) ↔ _
  constructor
  · rintro ⟨v, eq, h⟩
    cases eq
    exact h
  · intro h
    exact ⟨Felt.ofInt d, rfl, h⟩

theorem jnz_iff (mem : Memory) (s t : Registers) (d : Int) (c : CellRef) (inc : Bool) :
    (jnz d c inc).Sem mem s t ↔ ∃ x, c.read mem s = some x ∧
      t = result s inc (if x = 0 then s.pc + 2 else target s.pc d) := by
  change (∃ x, c.read mem s = some x ∧ (x = 0 → t.pc = s.pc + 2) ∧
    (x ≠ 0 → ∃ v : Felt, some (Felt.ofInt d) = some v ∧ t.pc = (s.pc + v.val) % PRIME) ∧
    t.ap = s.ap + incApBy inc ∧ t.fp = s.fp) ↔ _
  constructor
  · rintro ⟨x, read, zero, taken, ap, fp⟩
    refine ⟨x, read, (result_eq _ _ _ _).mp ⟨?_, ap, fp⟩⟩
    split
    · exact zero (by assumption)
    · obtain ⟨v, eq, pc⟩ := taken (by assumption)
      cases eq
      exact pc
  · rintro ⟨x, read, rfl⟩
    refine ⟨x, read, ?_, ?_, rfl, rfl⟩
    · intro zero
      simp [result, zero]
    · intro taken
      exact ⟨Felt.ofInt d, rfl, by simp [result, target, taken]⟩

/-- A taken unconditional edge may bypass a single jump. The source
can increment AP, but the bypassed instruction cannot. -/
theorem jump_two (before after : Memory) (s t : Registers) (a b : Int) (inc : Bool) :
    (jump (a + b) inc).Sem after s t ↔
      ∃ u, (jump a inc).Sem before s u ∧ (jump b false).Sem before u t := by
  simp only [jump_iff]
  constructor
  · rintro rfl
    refine ⟨_, rfl, ?_⟩
    rw [target_add] <;> rfl
  · rintro ⟨_, rfl, rfl⟩
    rw [target_add] <;> rfl

/-- Original path after taking the first edge. A list of length `n`
describes exactly `n` additional zero-AP jumps. -/
def Follow (mem : Memory) : List Int → Registers → Registers → Prop
  | [], s, t => t = s
  | d :: ds, s, t => ∃ u, (jump d false).Sem mem s u ∧ Follow mem ds u t

/-- Replace the original path by one relative jump. -/
theorem jump_chain (before after : Memory) (s t : Registers) (d : Int)
    (ds : List Int) (inc : Bool) :
    (jump (d + ds.sum) inc).Sem after s t ↔
      ∃ u, (jump d inc).Sem before s u ∧ Follow before ds u t := by
  induction ds generalizing d with
  | nil => simp [Follow, jump_iff]
  | cons b bs ih =>
    rw [List.sum_cons, ← Int.add_assoc, ih]
    simp only [Follow]
    constructor
    · rintro ⟨v, first, rest⟩
      obtain ⟨u, start, next⟩ := (jump_two before before s v d b inc).mp first
      exact ⟨u, start, v, next, rest⟩
    · rintro ⟨u, start, v, next, rest⟩
      exact ⟨v, (jump_two before before s v d b inc).mpr ⟨u, start, next⟩, rest⟩

/-- Conditional threading preserves the zero edge, including its AP
increment. In particular a missing condition cannot become a valid read. -/
theorem jnz_chain (before after : Memory) (s t : Registers) (d : Int)
    (ds : List Int) (c : CellRef) (inc : Bool) (same : c.read after s = c.read before s) :
    (jnz (d + ds.sum) c inc).Sem after s t ↔
      ∃ u, (jnz d c inc).Sem before s u ∧
        (if c.read before s = some 0 then t = u else Follow before ds u t) := by
  cases read : c.read before s with
  | none => simp [jnz_iff, same, read]
  | some x =>
    by_cases zero : x = 0
    · subst x
      simp [jnz_iff, same, read]
    · simpa [jnz_iff, jump_iff, same, read, zero] using jump_chain before after s t d ds inc

/-- Apply a code relocation to the PC alone. -/
def move (ρ : Nat → Nat) (s : Registers) : Registers := {s with pc := ρ s.pc}

/-- After relocation the new immediate must resolve to the image of
the end of the entire old chain. -/
theorem relocated_jump (before after : Memory) (ρ : Nat → Nat) (s t : Registers)
    (d : Int) (ds : List Int) (replacement : Int) (inc : Bool)
    (taken : ρ (target s.pc (d + ds.sum)) = target (ρ s.pc) replacement) :
    (jump replacement inc).Sem after (move ρ s) t ↔
      ∃ v, (∃ u, (jump d inc).Sem before s u ∧ Follow before ds u v) ∧ t = move ρ v := by
  have mapped : (jump replacement inc).Sem after (move ρ s) t ↔
      ∃ v, (jump (d + ds.sum) inc).Sem before s v ∧ t = move ρ v := by
    simp [jump_iff, move, result, taken]
  rw [mapped]
  constructor
  · rintro ⟨v, step, pc⟩
    exact ⟨v, (jump_chain before before s v d ds inc).mp step, pc⟩
  · rintro ⟨v, path, pc⟩
    exact ⟨v, (jump_chain before before s v d ds inc).mpr path, pc⟩

/-- Relocated JNZ needs the same observed condition and both PC
equations. The skipped chain executes only on the nonzero edge. -/
theorem relocated_jnz (before after : Memory) (ρ : Nat → Nat) (s t : Registers)
    (d : Int) (ds : List Int) (replacement : Int) (c : CellRef) (inc : Bool)
    (same : c.read after (move ρ s) = c.read before s)
    (fall : ρ (s.pc + 2) = ρ s.pc + 2)
    (taken : ρ (target s.pc (d + ds.sum)) = target (ρ s.pc) replacement) :
    (jnz replacement c inc).Sem after (move ρ s) t ↔
      ∃ v, (∃ u, (jnz d c inc).Sem before s u ∧
        (if c.read before s = some 0 then v = u else Follow before ds u v)) ∧ t = move ρ v := by
  have mapped : (jnz replacement c inc).Sem after (move ρ s) t ↔
      ∃ v, (jnz (d + ds.sum) c inc).Sem before s v ∧ t = move ρ v := by
    simp only [jnz_iff, same]
    cases read : c.read before s with
    | none => simp
    | some x =>
      by_cases zero : x = 0
      · subst x
        simp [move, result, fall]
      · simp [move, result, taken, zero]
  rw [mapped]
  constructor
  · rintro ⟨v, step, pc⟩
    exact ⟨v, (jnz_chain before before s v d ds c inc rfl).mp step, pc⟩
  · rintro ⟨v, path, pc⟩
    exact ⟨v, (jnz_chain before before s v d ds c inc rfl).mpr path, pc⟩

/-- If the end of the original chain becomes this very PC, zero new
instructions suffice. The original state at the end of the chain is
existential because deleting words makes relocation non-injective. -/
theorem erase_chain (mem : Memory) (ρ : Nat → Nat) (s t : Registers) (d : Int)
    (ds : List Int) (resume : ρ (target s.pc (d + ds.sum)) = ρ s.pc) :
    t = move ρ s ↔
      ∃ v, (∃ u, (jump d false).Sem mem s u ∧ Follow mem ds u v) ∧ t = move ρ v := by
  have mapped : t = move ρ s ↔
      ∃ v, (jump (d + ds.sum) false).Sem mem s v ∧ t = move ρ v := by
    simp [jump_iff, move, result, incApBy, resume]
  rw [mapped]
  constructor
  · rintro ⟨v, step, pc⟩
    exact ⟨v, (jump_chain mem mem s v d ds false).mp step, pc⟩
  · rintro ⟨v, path, pc⟩
    exact ⟨v, (jump_chain mem mem s v d ds false).mpr path, pc⟩

/-- A hint-free two-word relative jump to its successor changes only
the PC. The bound rules out wrapping the PC through the field modulus. -/
theorem fallthrough (mem : Memory) (s t : Registers) (bound : s.pc + 2 < PRIME) :
    (jump 2 false).Sem mem s t ↔ t = {s with pc := s.pc + 2} := by
  have pc : target s.pc 2 = s.pc + 2 := by
    unfold target
    rw [show (Felt.ofInt 2).val = 2 from by decide, Nat.mod_eq_of_lt bound]
  rw [jump_iff, pc] <;> rfl

/-- If both ends relocate to the same PC, erasing this jump costs
zero instructions and leaves exactly the original relocated state. -/
theorem erase_jump (mem : Memory) (ρ : Nat → Nat) (s t : Registers)
    (bound : s.pc + 2 < PRIME) (gap : ρ (s.pc + 2) = ρ s.pc)
    (step : (jump 2 false).Sem mem s t) : move ρ t = move ρ s := by
  rw [(fallthrough mem s t bound).mp step]
  simp [move, gap]

end HairyCairoSpec.Opt.Direct
