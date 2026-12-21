import HairyCairoSpec.Casm.Step

/-! # Which cells a step reads, and runs that avoid a set of cells

Memory is fixed for a whole run, so "writing" a cell means being the first
step whose constraints mention it. `Memory.hide S m` removes the cells of
`S`. A step that still holds in the hidden memory does not read any of them
(`Step.avoids`). A run prefix whose every step holds in the hidden memory
leaves `S` untouched (`Untouched`). This generalises the one-cell `mask` of
the payload certificate to arbitrary sets.

`Accesses m s c` lists the cells the instruction at `s.pc` reads: the
instruction word and the dst, op0 and op1 operands. All of them are
determined by `m` and `s`, so the statement does not depend on which
successor a step picks. `Direct m s c` is the subset addressed from `pc`,
`ap` or `fp` alone; every other access goes through a pointer held in the
first operand (`Accesses.direct_or_deref`).
-/

namespace HairyCairoSpec.Casm

/-- Remove the cells selected by `S`. -/
def Memory.hide (S : Nat → Bool) (m : Memory) : Memory := fun j => if S j then none else m j

theorem Memory.hide_some {S : Nat → Bool} {m : Memory} {j : Nat} {x : Felt}
    (h : m.hide S j = some x) : m j = some x ∧ S j = false := by
  unfold Memory.hide at h
  cases e : S j
  · simp [e] at h; exact ⟨h, rfl⟩
  · simp [e] at h

/-- One memory holds every assignment of another. -/
def Memory.Le (m m' : Memory) : Prop := ∀ j x, m j = some x → m' j = some x

theorem Memory.hide_le (S : Nat → Bool) (m : Memory) : (m.hide S).Le m :=
  fun _ _ h => (Memory.hide_some h).1

/-- Hiding fewer cells keeps more assignments. -/
theorem Memory.hide_anti {S S' : Nat → Bool} (sub : ∀ j, S' j = true → S j = true) (m : Memory) :
    (m.hide S).Le (m.hide S') := by
  intro j x h
  obtain ⟨hm, hs⟩ := Memory.hide_some h
  unfold Memory.hide
  cases e : S' j
  · simpa using hm
  · simp [sub j e] at hs

theorem Blake.Words.mono {m m' : Memory} (le : m.Le m') {p : Felt} {n : Nat}
    {ws : Vector Blake.Word n} (h : Blake.Words m p ws) : Blake.Words m' p ws := by
  intro i
  obtain ⟨v, hv, eq⟩ := h i
  exact ⟨v, le _ _ hv, eq⟩

theorem Blake.Holds.mono {m m' : Memory} (le : m.Le m') {last : Bool} {a b c d : Felt}
    (h : Blake.Holds m last a b c d) : Blake.Holds m' last a b c d := by
  obtain ⟨hs, msg, t, w1, w2, ct, w3⟩ := h
  exact ⟨hs, msg, t, w1.mono le, w2.mono le, ct, w3.mono le⟩

theorem extensionHolds.mono {m m' : Memory} (le : m.Le m') {i : Instruction} {s : Registers}
    {o : Operands} (h : extensionHolds m i s o) : extensionHolds m' i s o := by
  unfold extensionHolds at h ⊢
  cases hx : i.opcodeExtension <;> simp only [hx] at h ⊢
  all_goals first
    | exact h
    | unfold blakeStep at h ⊢
      obtain ⟨u, n, r, a, p, hp, hb⟩ := h
      exact ⟨u, n, r, a, p, le _ _ hp, hb.mono le⟩

/-- Every read of a step is a positive memory assertion, so a step survives
adding assignments. -/
theorem Step.mono {m m' : Memory} (le : m.Le m') {s t : Registers} (h : Step m s t) : Step m' s t := by
  cases h with
  | mk fetch dec ext dstAddr op0Addr dstVal op0Val op1Addr op1Val resDef asserts pc ap fp =>
    exact .mk (le _ _ fetch) dec (ext.mono le) dstAddr op0Addr (le _ _ dstVal) (le _ _ op0Val)
      op1Addr (le _ _ op1Val) resDef asserts pc ap fp

/-- A step in hidden memory is a step in the real memory. -/
theorem Step.of_hide {S : Nat → Bool} {m : Memory} {s t : Registers} (h : Step (m.hide S) s t) :
    Step m s t := h.mono (Memory.hide_le S m)

/-- The cells the instruction at `s.pc` reads, as determined by `m` and `s`. -/
inductive Accesses (m : Memory) (s : Registers) : Nat → Prop where
  /-- The instruction word. -/
  | fetch : Accesses m s s.pc
  /-- The destination operand. -/
  | dst {w : Felt} {i : Instruction} {d : Nat} : m s.pc = some w → decode w.val = some i →
      addr (s.base i.dstRegister) i.off0.val = some d → Accesses m s d
  /-- The first operand. -/
  | op0 {w : Felt} {i : Instruction} {a : Nat} : m s.pc = some w → decode w.val = some i →
      addr (s.base i.op0Register) i.off1.val = some a → Accesses m s a
  /-- The second operand, possibly addressed through the first. -/
  | op1 {w : Felt} {i : Instruction} {a b : Nat} {y : Felt} : m s.pc = some w →
      decode w.val = some i → addr (s.base i.op0Register) i.off1.val = some a →
      m a = some y → op1Address i s y = some b → Accesses m s b

/-- **A step that holds with `S` hidden reads no cell of `S`.** Every address
is a function of the memory and the registers, so any decomposition of the
hidden step reads exactly the cells listed by `Accesses`. -/
theorem Step.avoids {S : Nat → Bool} {m : Memory} {s t : Registers} {c : Nat}
    (h : Step (m.hide S) s t) (acc : Accesses m s c) : S c = false := by
  cases h with
  | mk fetch dec _ dstAddr op0Addr dstVal op0Val op1Addr op1Val =>
    obtain ⟨fm, fs⟩ := Memory.hide_some fetch
    obtain ⟨_, ds⟩ := Memory.hide_some dstVal
    obtain ⟨om, os⟩ := Memory.hide_some op0Val
    obtain ⟨_, ps⟩ := Memory.hide_some op1Val
    cases acc with
    | fetch => exact fs
    | dst hw hi hd =>
      rw [fm] at hw; cases hw
      rw [dec] at hi; cases hi
      rw [dstAddr] at hd; cases hd
      exact ds
    | op0 hw hi ha =>
      rw [fm] at hw; cases hw
      rw [dec] at hi; cases hi
      rw [op0Addr] at ha; cases ha
      exact os
    | op1 hw hi ha hy hb =>
      rw [fm] at hw; cases hw
      rw [dec] at hi; cases hi
      rw [op0Addr] at ha; cases ha
      rw [om] at hy; cases hy
      rw [op1Addr] at hb; cases hb
      exact ps

/-- The step's own destination is one of its accesses. -/
theorem Step.accesses_dst {m : Memory} {s t : Registers} (h : Step m s t) :
    ∃ w i d, m s.pc = some w ∧ decode w.val = some i ∧
      addr (s.base i.dstRegister) i.off0.val = some d ∧ Accesses m s d := by
  cases h with
  | mk fetch dec _ dstAddr => exact ⟨_, _, _, fetch, dec, dstAddr, .dst fetch dec dstAddr⟩

/-- The cells a step addresses from `pc`, `ap` or `fp` alone: the instruction
word, the destination, the first operand, and the second operand unless it is
addressed through the value of the first operand. In the runner these are
code, constant, stack and frame cells; a heap or builtin cell is only reached
through a pointer. -/
inductive Direct (m : Memory) (s : Registers) : Nat → Prop where
  /-- The instruction word. -/
  | fetch : Direct m s s.pc
  /-- The destination operand. -/
  | dst {w : Felt} {i : Instruction} {d : Nat} : m s.pc = some w → decode w.val = some i →
      addr (s.base i.dstRegister) i.off0.val = some d → Direct m s d
  /-- The first operand. -/
  | op0 {w : Felt} {i : Instruction} {a : Nat} : m s.pc = some w → decode w.val = some i →
      addr (s.base i.op0Register) i.off1.val = some a → Direct m s a
  /-- An immediate, `[ap + off2]` or `[fp + off2]` second operand. -/
  | op1 {w : Felt} {i : Instruction} {b : Nat} : m s.pc = some w → decode w.val = some i →
      i.op1Addr ≠ .op0 → op1Address i s 0 = some b → Direct m s b

/-- A second operand that is not addressed through the first operand does not
depend on its value. -/
theorem op1Address_irrel {i : Instruction} {s : Registers} (ne : i.op1Addr ≠ .op0) (y y' : Felt) :
    op1Address i s y = op1Address i s y' := by
  unfold op1Address op1AddressOf
  cases h : i.op1Addr <;> simp_all

/-- **Every access is direct or goes through a pointer.** The only cells a
step reads without addressing them from a register are `[op0 + off2]`
operands, whose address is the value `y` of the first operand. -/
theorem Accesses.direct_or_deref {m : Memory} {s : Registers} {c : Nat} (h : Accesses m s c) :
    Direct m s c ∨ ∃ w i a y, m s.pc = some w ∧ decode w.val = some i ∧ i.op1Addr = .op0 ∧
      addr (s.base i.op0Register) i.off1.val = some a ∧ m a = some y ∧ addr y.val i.off2.val = some c := by
  cases h with
  | fetch => exact .inl .fetch
  | dst hw hi hd => exact .inl (.dst hw hi hd)
  | op0 hw hi ha => exact .inl (.op0 hw hi ha)
  | @op1 w i a b y hw hi ha hy hb =>
    by_cases e : i.op1Addr = .op0
    · refine .inr ⟨w, i, a, y, hw, hi, e, ha, hy, ?_⟩
      unfold op1Address op1AddressOf at hb
      rw [e] at hb
      exact hb
    · exact .inl (.op1 hw hi e ((op1Address_irrel e 0 y).trans hb))

/-- `tr` lists the states of an `n`-step run in `m`. -/
def Trace (m : Memory) (n : Nat) (tr : Nat → Registers) : Prop :=
  ∀ j, j < n → Step m (tr j) (tr (j+1))

/-- No step strictly before `k` reads a cell of `S`: the first `k` steps
of the trace already run in the memory with `S` hidden. -/
def Untouched (m : Memory) (S : Nat → Bool) (tr : Nat → Registers) (k : Nat) : Prop :=
  ∀ j, j < k → Step (m.hide S) (tr j) (tr (j+1))

namespace Untouched

variable {m : Memory} {S S' : Nat → Bool} {tr : Nat → Registers} {k k' : Nat}

theorem shorten (h : Untouched m S tr k) (le : k' ≤ k) : Untouched m S tr k' :=
  fun j hj => h j (Nat.lt_of_lt_of_le hj le)

/-- A smaller set of cells is still untouched. -/
theorem mono (h : Untouched m S tr k) (sub : ∀ j, S' j = true → S j = true) :
    Untouched m S' tr k :=
  fun j hj => (h j hj).mono (Memory.hide_anti sub m)

theorem trace (h : Untouched m S tr k) : Trace m k tr :=
  fun j hj => (h j hj).of_hide

theorem zero : Untouched m S tr 0 := fun _ hj => absurd hj (Nat.not_lt_zero _)

theorem step_iff : Untouched m S tr (k+1) ↔ Untouched m S tr k ∧ Step (m.hide S) (tr k) (tr (k+1)) := by
  constructor
  · intro h; exact ⟨h.shorten (Nat.le_succ k), h k (Nat.lt_succ_self k)⟩
  · rintro ⟨h, g⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
    · exact h j lt
    · exact g

/-- No earlier step reads a hidden cell. -/
theorem no_access (h : Untouched m S tr k) {j c : Nat} (hj : j < k) (acc : Accesses m (tr j) c) :
    S c = false := (h j hj).avoids acc

/-- **Two first accesses of the same cell are the same step.** If both
prefixes leave the cell untouched and both steps read it, neither can come
before the other. -/
theorem first_unique {c k₁ k₂ : Nat} (hc : S c = true)
    (u₁ : Untouched m S tr k₁) (a₁ : Accesses m (tr k₁) c)
    (u₂ : Untouched m S tr k₂) (a₂ : Accesses m (tr k₂) c) : k₁ = k₂ := by
  rcases Nat.lt_trichotomy k₁ k₂ with lt | eq | gt
  · have := u₂.no_access lt a₁; rw [hc] at this; contradiction
  · exact eq
  · have := u₁.no_access gt a₂; rw [hc] at this; contradiction

end Untouched

/-- A run has a trace. -/
theorem Run.trace {m : Memory} : ∀ {n : Nat} {s t : Registers}, Run m n s t →
    ∃ tr : Nat → Registers, tr 0 = s ∧ tr n = t ∧ Trace m n tr
  | _, _, _, .refl s => ⟨fun _ => s, rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | _, s, _, .step (n := n) hs hr => by
    obtain ⟨tr, h0, hn, ht⟩ := Run.trace hr
    refine ⟨fun j => if j = 0 then s else tr (j-1), by simp, by simpa using hn, ?_⟩
    intro j hj
    cases j with
    | zero => simpa [h0] using hs
    | succ j => simpa using ht j (by omega)

/-- A trace is a run. -/
theorem Trace.run {m : Memory} {tr : Nat → Registers} :
    ∀ {n : Nat}, Trace m n tr → ∀ {j : Nat}, j ≤ n → Run m (n - j) (tr j) (tr n)
  | n, h, j, le => by
    induction hk : n - j generalizing j with
    | zero => have : j = n := by omega
              subst this; exact .refl _
    | succ k ih =>
      have step := h j (by omega)
      have rest := ih (j := j+1) (by omega) (by omega)
      exact .step step rest

/-- A run in hidden memory is a trace of the real memory leaving `S` untouched. -/
theorem Run.untouched {m : Memory} {S : Nat → Bool} {n : Nat} {s t : Registers}
    (h : Run (m.hide S) n s t) :
    ∃ tr : Nat → Registers, tr 0 = s ∧ tr n = t ∧ Trace m n tr ∧ Untouched m S tr n := by
  obtain ⟨tr, h0, hn, ht⟩ := Run.trace h
  exact ⟨tr, h0, hn, fun j hj => (ht j hj).of_hide, ht⟩

end HairyCairoSpec.Casm
