import HairyCairoSpec.Casm.Segmented

/-!
# Frames and accepted runs of typed cells

`Realizes` says that a run of flat memory has names for its addresses. It is the interface between two
builds that use different versions of Lean. `EndToEnd/Typed` derives it for every accepted run of checked
code. Chapter 23 proves that it is exactly a run of cairo-vm-lean. `Realizes.run` goes back to `Casm.Run`.
-/

namespace HairyCairoSpec.Casm.Segmented

/-! ## Cells of the frame -/

private theorem below {m : Store} {x k : Nat} {c : Cell} (h : m.at ⟨1, x⟩ (-(k : Int)) = some c) :
    k ≤ x ∧ m ⟨1, x - k⟩ = some c := by
  unfold Store.at Pointer.move at h
  split at h
  case isFalse => cases h
  rename_i low
  have low : 0 ≤ (x : Int) + -(k : Int) := low
  refine ⟨by omega, ?_⟩
  rw [show x - k = ((x : Int) + -(k : Int)).toNat by omega]
  exact h

/-- Two pointers into one segment with the same flat value. -/
theorem Placed.same {β : Bases} (placed : Placed β) {s : Int} {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : Felt.ofNat' (β s + x) = Felt.ofNat' (β s + y)) : x = y := by
  have fits := placed.small s
  have h := congrArg Fin.val h
  rw [Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

-- The flat value of a cell of the stack.
private theorem flat_value {β : Bases} {m : Store} {mem : Memory} (cover : Covers β m mem) {x A : Nat}
    {k : Int} {c : Cell} {v : Felt} (h : m.at ⟨1, x⟩ k = some c) (at_ : addr (β 1 + x) k = some A)
    (value : mem A = some v) : v = c.flat β := by
  unfold Store.at Pointer.move at h
  split at h
  case isFalse => cases h
  rename_i low
  have low : 0 ≤ (x : Int) + k := low
  rw [addr_eq (by omega)] at at_
  have there := cover _ _ h
  have eq : A = Pointer.flat β ⟨1, ((x : Int) + k).toNat⟩ := by
    simp only [Pointer.flat]
    have := Option.some.inj at_
    omega
  rw [eq] at value
  exact Option.some.inj (value.symm.trans there)

/-- What one typed step says about the frame. -/
inductive FrameStep (m : Store) (s t : State) (x : Nat) (β : Bases) : Prop where
  /-- Neither a `call` nor a `ret`. -/
  | keep (stay : home m s = true) (fp : t.fp = s.fp) (flat : x = β 1 + t.fp)
  /-- A `call` saves the old frame pointer below the new one. -/
  | call (stay : home m s = true) (saved : m ⟨1, t.fp - 2⟩ = some (.pointer ⟨1, s.fp⟩))
      (flat : x = β 1 + t.fp)
  /-- A `ret` goes to the address in `[fp - 1]` with the frame pointer in `[fp - 2]`. -/
  | ret (d : Cell) (stay : home m s = (d.kind == some 1)) (saved : m ⟨1, s.fp - 2⟩ = some d)
      (back : m ⟨1, s.fp - 1⟩ = some (.pointer t.pc)) (fp : t.fp = d.low)
      (flat : d.kind = some 1 → x = β 1 + t.fp)

theorem frame_step {on : OpcodeExtension → Bool} {β : Bases} {m : Store} {mem : Memory} {s t : State}
    {x : Nat} (typed : Typed on m s t) (placed : Placed β) (real : ∀ p c, m p = some c → c.Small)
    (cover : Covers β m mem) (fp64 : s.fp < 2 ^ 64)
    (step : Casm.Step mem (s.flat β) ⟨t.pc.flat β, β 1 + t.ap, x⟩) : FrameStep m s t x β := by
  obtain ⟨w, i, d, a, b, p, code, dec, shape, -, hd, -, hp, hb, clauses⟩ := typed_iff.mp typed
  simp only [operandClauses, List.append_eq_nil_iff, need_nil, beq_iff_eq] at clauses
  obtain ⟨⟨⟨⟨⟨⟨⟨-, saved⟩, target⟩, -⟩, width⟩, frame⟩, -⟩, -⟩ := clauses
  have width := of_decide_eq_true width
  have stay : home m s = (i.opcode != .ret || (m.at ⟨1, s.fp⟩ (-2)).any (·.kind == some 1)) := by
    unfold home; simp only [code, dec]
  unfold Instruction.dedicated at shape
  cases step with
  | @mk w' j c dA _ bA fetch decF _ dAt _ dV _ bAt bV resDef asserts pc _ fp =>
  cases Option.some.inj ((cover _ _ code).symm.trans fetch)
  cases Option.some.inj (dec.symm.trans decF)
  simp only at fp pc
  unfold nextFp at fp
  cases op : i.opcode <;> simp only [op] at frame fp stay
  · exact .keep stay frame (by rw [← fp, frame]; rfl)
  · exact .keep stay frame (by rw [← fp, frame]; rfl)
  · have shape : i.dstRegister = .ap ∧ i.off0.val = 0 := by
      cases e : i.opcodeExtension <;>
        simp only [op, e, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, and_false] at shape
      exact ⟨shape.2.1.1.1.1.2, shape.2.1.1.1.2⟩
    rw [shape.1, shape.2] at hd dAt
    have value := flat_value (x := s.ap) cover hd dAt dV
    simp only [op, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at saved
    simp only [opcodeHolds, op] at asserts
    obtain ⟨-, there⟩ := below (k := 0) hd
    have small := real _ _ there
    cases d with
    | number => cases saved.1
    | pointer q =>
      obtain ⟨seg, k⟩ := q
      cases saved.1
      have eq : k = s.fp := placed.same (s := 1) small.2.2 fp64 (value.symm.trans asserts.1)
      subst eq
      refine .call stay ?_ (by rw [← fp, frame]; exact Nat.add_assoc ..)
      rw [frame]
      exact there
  · have shape : i.dstRegister = .fp ∧ i.off0.val = -2 ∧ i.op1Addr = .fp ∧ i.off2.val = -1 ∧
        i.res = .op1 ∧ i.pcUpdate = .jump ∧ i.opcodeExtension = .stone := by
      cases e : i.opcodeExtension <;>
        simp only [op, e, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, and_false] at shape
      exact ⟨shape.2.1.1.1.1.2, shape.2.1.1.1.2, shape.2.1.2, shape.2.2, shape.2.1.1.1.1.1.1.1,
        shape.2.1.1.1.1.1.1.2, rfl⟩
    obtain ⟨r0, o0, src, o2, res, jump, stone⟩ := shape
    rw [r0, o0] at hd dAt
    rw [src] at hp
    cases Option.some.inj hp
    rw [o2] at hb
    unfold op1Address op1AddressOf at bAt
    simp only [src, o2] at bAt
    have valueD := flat_value (x := s.fp) cover hd dAt dV
    have valueB := flat_value (x := s.fp) cover hb bAt bV
    obtain ⟨-, thereD⟩ := below (k := 2) hd
    obtain ⟨-, thereB⟩ := below (k := 1) hb
    simp only [jump, res, resultKind, need_nil, beq_iff_eq, Option.some.injEq] at target
    simp only [vmRes, stone, res, computeRes] at resDef
    simp only [nextPc, jump, resDef, Option.some.injEq] at pc
    have hdAt : m.at ⟨1, s.fp⟩ (-2) = some d := hd
    refine .ret d (by simpa [hdAt] using stay) thereD ?_ frame ?_
    · have small := real _ _ thereB
      cases b with
      | number => cases target
      | pointer q =>
        rw [thereB]
        obtain ⟨seg, k⟩ := q
        obtain ⟨⟨seg', k'⟩, _, _⟩ := t
        cases target
        rw [valueB] at pc
        have eq : k = k' := by
          have fits := placed.small seg
          have small := small.2.2
          simp only [Cell.flat, Pointer.flat] at pc small
          rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)] at pc
          omega
        rw [eq]
    · intro on1
      cases d with
      | number => cases on1
      | pointer q =>
        obtain ⟨seg, k⟩ := q
        cases on1
        have small := (real _ _ thereD).2.2
        have fits := placed.small 1
        rw [← fp, frame, valueD]
        change (Felt.ofNat' (β 1 + k)).val = β 1 + k
        simp only at small
        rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]

/-! ## Frames of a run -/

/-- `fp` was reached from the frame `base` by calls. -/
inductive Framed (m : Store) (base : Nat) : Nat → Prop where
  /-- The first frame. -/
  | base : Framed m base base
  /-- The frame of a call. -/
  | call {f g : Nat} (saved : m ⟨1, g - 2⟩ = some (.pointer ⟨1, f⟩)) (rest : Framed m base f) :
      Framed m base g

/-- Inside a run the frame pointers agree. Only the `ret` of the first frame may leave the stack, and it
goes to the return address of that frame. -/
theorem framed_step {on : OpcodeExtension → Bool} {β : Bases} {m : Store} {mem : Memory} {s t : State}
    {x base : Nat} {target : Pointer} (typed : Typed on m s t) (placed : Placed β)
    (real : ∀ p c, m p = some c → c.Small) (cover : Covers β m mem) (fp64 : s.fp < 2 ^ 64)
    (step : Casm.Step mem (s.flat β) ⟨t.pc.flat β, β 1 + t.ap, x⟩) (framed : Framed m base s.fp)
    (back : m ⟨1, base - 1⟩ = some (.pointer target)) :
    (home m s = true ∧ x = β 1 + t.fp ∧ Framed m base t.fp) ∨
      (t.pc = target ∧ ((∃ c, m ⟨1, base - 2⟩ = some (.pointer ⟨1, c⟩)) → home m s = true ∧ x = β 1 + t.fp)) := by
  cases frame_step typed placed real cover fp64 step with
  | keep stay fp flat => exact .inl ⟨stay, flat, fp ▸ framed⟩
  | call stay saved flat => exact .inl ⟨stay, flat, .call saved framed⟩
  | ret d stay saved back' fp flat =>
    generalize s.fp = f at framed saved back'
    cases framed with
    | base =>
      refine .inr ⟨Cell.pointer.inj (Option.some.inj (back'.symm.trans back)), fun ⟨c, own⟩ => ?_⟩
      cases Option.some.inj (saved.symm.trans own)
      exact ⟨by rw [stay]; rfl, flat rfl⟩
    | call saved' rest =>
      cases Option.some.inj (saved.symm.trans saved')
      exact .inl ⟨by rw [stay]; rfl, flat rfl, fp ▸ rest⟩

/-- The next registers are 64-bit. -/
theorem typed_width {on : OpcodeExtension → Bool} {m : Store} {s t : State} (typed : Typed on m s t) :
    t.pc.Small ∧ t.ap < 2 ^ 64 ∧ t.fp < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, clauses⟩ := typed_iff.mp typed
  simp only [operandClauses, List.append_eq_nil_iff, need_nil] at clauses
  exact of_decide_eq_true clauses.1.1.1.2

theorem TypedRun.arrives {on : OpcodeExtension → Bool} {β : Bases} {m : Store} {mem : Memory} {n : Nat}
    {s u : State} {target : Pointer} (typed : TypedRun on β m mem target n s u) : u.pc = target := by
  induction typed with
  | done h => exact h
  | step _ _ _ _ _ ih => exact ih

private theorem flat_eq {β : Bases} {t : State} {x : Nat} (h : x = β 1 + t.fp) :
    (⟨t.pc.flat β, β 1 + t.ap, x⟩ : Registers) = t.flat β := by subst h; rfl

/-- **A typed run is a run of `Casm.Step`** between the flat registers, if the caller of the first frame is on
the stack too. -/
theorem TypedRun.run {on : OpcodeExtension → Bool} {β : Bases} {m : Store} {mem : Memory} {n base : Nat}
    {s u : State} {target : Pointer} (typed : TypedRun on β m mem target n s u) (placed : Placed β)
    (real : ∀ p c, m p = some c → c.Small) (cover : Covers β m mem) (fp64 : s.fp < 2 ^ 64)
    (framed : Framed m base s.fp) (back : m ⟨1, base - 1⟩ = some (.pointer target))
    (caller : ∃ c, m ⟨1, base - 2⟩ = some (.pointer ⟨1, c⟩)) : Run mem n (s.flat β) (u.flat β) := by
  induction typed with
  | done => exact .refl _
  | step _ one flat _ rest ih =>
    have fp64' := (typed_width one).2.2
    rcases framed_step one placed real cover fp64 flat framed back with ⟨-, eq, framed'⟩ | ⟨stop, last⟩
    · exact .step (flat_eq eq ▸ flat) (ih fp64' framed')
    · cases rest with
      | step more => exact (more stop).elim
      | done => exact .step (flat_eq (last caller).2 ▸ flat) (.refl _)

/-! ## Accepted runs -/

/-- **A run of flat memory, with names for its addresses.** The run from `a` to `b` is the typed run from `s`
to `u`, in a memory that a machine can hold and that agrees with the flat one. The first frame returns to
`target`, whose flat address is `halt`, and its caller is on the same stack. -/
structure Realizes (on : OpcodeExtension → Bool) (mem : Memory) (n : Nat) (a b : Registers) (halt : Nat)
    (β : Bases) (m : Store) (target : Pointer) (s u : State) : Prop where
  /-- The addresses. -/
  placed : Placed β
  /-- Finitely many 64-bit cells. -/
  real : m.Real
  /-- The same memory. -/
  covers : Covers β m mem
  /-- The same registers at the start. -/
  start : s.flat β = a
  /-- The same registers at the end. -/
  stop : u.flat β = b
  /-- The same return address. -/
  halt : target.flat β = halt
  /-- The registers are 64-bit. -/
  small : s.pc.Small ∧ s.ap < 2 ^ 64 ∧ s.fp < 2 ^ 64
  /-- The return address in the first frame. -/
  back : m ⟨1, s.fp - 1⟩ = some (.pointer target)
  /-- The saved frame pointer in the first frame. -/
  caller : ∃ c, m ⟨1, s.fp - 2⟩ = some (.pointer ⟨1, c⟩)
  /-- Every step is typed, up to the first arrival. -/
  run : TypedRun on β m mem target n s u

/-- The run from `a` to `b` has names for its addresses. -/
def Realizable (on : OpcodeExtension → Bool) (mem : Memory) (n : Nat) (a b : Registers) (halt : Nat) :
    Prop :=
  ∃ β m target s u, Realizes on mem n a b halt β m target s u

/-- **It is a run of `Casm.Step`** with the same registers and steps, and it ends at `halt`. -/
theorem Realizes.flat_run {on : OpcodeExtension → Bool} {mem : Memory} {n : Nat} {a b : Registers} {halt : Nat}
    {β : Bases} {m : Store} {target : Pointer} {s u : State} (r : Realizes on mem n a b halt β m target s u) :
    Run mem n a b ∧ b.pc = halt := by
  obtain ⟨_, fin⟩ := r.real
  refine ⟨?_, ?_⟩
  · rw [← r.start, ← r.stop]
    exact r.run.run r.placed (fun p c h => (fin p c h).2.2) r.covers r.small.2.2 .base r.back r.caller
  · rw [← r.stop, ← r.halt]
    exact congrArg (Pointer.flat β) r.run.arrives

/-- **Address 0 has no name.** It cannot be the entry point, the return address, or the final `fp`. -/
theorem Realizable.above {on : OpcodeExtension → Bool} {mem : Memory} {n : Nat} {a b : Registers}
    {halt : Nat} (h : Realizable on mem n a b halt) : 0 < a.pc ∧ 0 < halt ∧ 0 < b.fp := by
  obtain ⟨β, m, target, s, u, r⟩ := h
  have := r.placed.positive
  rw [← r.start, ← r.stop, ← r.halt]
  exact ⟨Nat.lt_of_lt_of_le (this _) (Nat.le_add_right _ _),
    Nat.lt_of_lt_of_le (this _) (Nat.le_add_right _ _), Nat.lt_of_lt_of_le (this _) (Nat.le_add_right _ _)⟩

/-! ## Compiled programs for both builds -/

/-- The words that the official compiler gives for `u8_overflowing_add`. `EndToEnd.Addition.example_words` in the
checker proves that they are the words of the certified program, and chapter 23 runs them on cairo-vm-lean. -/
def additionWords : List Int :=
  [722405534170316800, 8, 5200109446503366656, 5198420613823234047, 256, 4612389708016353279, 74168662805676031,
    12, 5200109446503366657, 5198420613823234047, 340282366920938463463374607431768211200, 4612389708016353278,
    5198983563776327680, 1, 5193354051357474816, 5189976364521848832, 0, 2345108766317314046, 5198983563776327680,
    1, 5193354051357474816, 5189976364521848832, 1, 2345108766317314046]

/-- The words of the corpus program `recursion_fib`: `fib` calls itself twice, and starts at offset 0.
`EndToEnd.Cells.fib_words` in the checker proves that they are the words of the compiled program. -/
def fibWords : List Int :=
  [290341444919459839, 1, 146226256843603965, 5, 5189976364521848832, 0,
    2345108766317314046, 5198702088799944701, 1, 145944781866893311, 5, 5189976364521848832,
    1, 2345108766317314046, 5198702088799944701, 1, 1226245742482522112, -16,
    5198702088799944701, 2, 4617174774030761984, 1226245742482522112, -21, 5202361254907248640,
    2345108766317314046, 1226245742482522112, 3, 2345108766317314046, 290341444919459839, 1,
    5189976364521848832, 14, 1226245742482522112, -32, 5189976364521848832, 13,
    4617174774030761984, 1226245742482522112, -37, 5202361254907248640, 2345108766317314046]

end HairyCairoSpec.Casm.Segmented
