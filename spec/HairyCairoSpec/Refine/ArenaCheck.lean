import HairyCairoSpec.Refine.Block

/-! # The segment-arena check of the executable wrapper

`cairo-lang-runnable-utils` 2.22.0 puts a header around an executable. Behind
the call of the entry function it runs `validate_segment_arena`
(`src/builder.rs`). `arenaCheck k` is the CASM of that function, instruction
for instruction, where `[ap - k]`, seen from its first word, is the cell in which
the entry function returned the arena pointer. `tools/check_arena_validation.py` compares it with
the header the upstream crate emits. The hint of the check
(`AddRelocationRule`) has no effect here: memory is one fixed function.

`arenaCheck_sound` is about every run through that code, in every memory. No
premise speaks of an honest allocator. The run proves

* the two counters of the last arena record are equal;
* for each table row but the first, the start is the end of the row before it
  plus one, as field elements (`Linked`).

It proves nothing else. In particular it does not compare a row's start with
its own end, so by itself it does not make the starts distinct
(`alone_run` and `alone_starts` in
`HairyCairoChecker.SierraCasm.ArenaControls`). It does not read the third
cell of a row. It says nothing about the first start or the last end.
-/

namespace HairyCairoSpec.Refine.WriteOnce

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-! ## The code -/

/-- `[ap + i]`. -/
private abbrev ap (i : Int) : CellRef := ⟨.ap, i⟩

/-- Read both counters and compare them. -/
def checkCounts (k : Int) : List Instr :=
  [ ⟨.assertEq (ap 0) (.doubleDeref (ap (-k)) (-2)), true⟩,
    ⟨.assertEq (ap 0) (.doubleDeref (ap (-k - 1)) (-1)), true⟩,
    ⟨.assertEq (ap (-2)) (.deref (ap (-1))), false⟩ ]

/-- Load the table's address and the number of remaining rows. -/
def checkEnter (k : Int) : List Instr :=
  [ ⟨.assertEq (ap 0) (.doubleDeref (ap (-k - 2)) (-3)), true⟩,
    ⟨.assertEq (ap (-3)) (.binOp .add (ap 0) (.imm 1)), true⟩ ]

/-- Compare one row's end with the next row's start, and advance. -/
def checkRow : List Instr :=
  [ ⟨.assertEq (ap 0) (.doubleDeref (ap (-2)) 1), true⟩,
    ⟨.assertEq (ap 0) (.doubleDeref (ap (-3)) 3), true⟩,
    ⟨.assertEq (ap (-1)) (.binOp .add (ap (-2)) (.imm 1)), false⟩,
    ⟨.assertEq (ap 0) (.binOp .add (ap (-4)) (.imm 3)), true⟩,
    ⟨.assertEq (ap (-4)) (.binOp .add (ap 0) (.imm 1)), true⟩ ]

/-- Jump over the exit if the cell is not zero. -/
private def checkTest (c : CellRef) (exit : Int) : List Instr :=
  [⟨.jnz (.imm 4) c, false⟩, ⟨.jump (.imm exit) true, false⟩]

/-- **`validate_segment_arena`**, with the arena pointer in `[ap - k]`. The
loop starts at word 10, and the code ends at word 24. -/
def arenaCheck (k : Int) : List Instr :=
  checkCounts k ++ (checkTest (ap (-2)) 19 ++ (checkEnter k ++ (checkTest (ap (-1)) 12 ++
    (checkRow ++ [⟨.jump (.imm (-12)) true, false⟩]))))

theorem arenaCheck_size (k : Int) : codeSize (arenaCheck k) = 24 := rfl

/-! ## What a run says -/

/-- `m` consecutive links of the arena table from the row at `p` on: each
next start is this end plus one. The addresses are those the code reads. -/
def Linked (H : Heap) : Felt → Nat → Prop
  | _, 0 => True
  | p, m + 1 => ∃ e, H (p.val + 1) = some e ∧ H (p.val + 3) = some (e + 1) ∧ Linked H (p + 3) m

/-- The memory at an integer address. -/
private def at' (mem : Memory) (i : Int) : Option Felt := (addr 0 i).bind mem

private theorem read_ap {mem : Memory} {s : Registers} {o j : Int} (e : (s.ap : Int) + o = j) :
    CellRef.read mem s ⟨.ap, o⟩ = at' mem j := by
  simp [CellRef.read, CellRef.addr, Registers.base, at', addr, e]

private theorem at_nat {mem : Memory} {j : Int} {n : Nat} (e : j = n) : at' mem j = mem n := by
  subst e; simp [at', addr]; rw [ite_eq_right (by omega)]; rfl

private theorem through {mem : Memory} {p : Felt} {k : Int} {x : Felt}
    (h : ∃ i, addr p.val k = some i ∧ mem i = some x) : 0 ≤ (p.val : Int) + k ∧ mem ((p.val : Int) + k).toNat = some x := by
  by_cases neg : (p.val : Int) + k < 0
  · simp [addr, neg] at h
  · obtain ⟨i, hi, h⟩ := h
    simp only [addr, neg, ↓reduceIte, Option.some.injEq] at hi
    exact ⟨by omega, by rw [hi]; exact h⟩

variable {mem : Memory} {base : Nat}

/-- One conditional exit: the run takes the exit to word 24 on zero, and
passes it otherwise. -/
private theorem test {c : CellRef} {q : Nat} {exit : Int} {n a f : Nat} {u : Registers}
    (code : Loaded mem (base + q) (wordsOf (checkTest c exit))) (valid : offsetOk c.offset = true)
    (inside : q + 4 < 24) (back : (q : Int) + 2 + exit = 24) (small : base + 24 < 2 ^ 64)
    (run : RunIn mem (InRange base 24) n ⟨base + q, a, f⟩ u) (out : ¬InRange base 24 u.pc) :
    ∃ x, c.read mem ⟨base + q, a, f⟩ = some x ∧
      (x = 0 ∧ n = 2 ∧ u = ⟨base + 24, a, f⟩ ∨
        x ≠ 0 ∧ ∃ m, n = m + 1 ∧ RunIn mem (InRange base 24) m ⟨base + (q + 4), a, f⟩ u) := by
  obtain ⟨l0, l1⟩ := loaded_cons.mp code
  obtain ⟨l1, -⟩ := loaded_cons.mp l1
  have v0 : Instr.valid ⟨.jnz (.imm 4) c, false⟩ = true := by
    simp [Instr.valid, Instr.rawOffsets, valid, DerefOrImm.toRes, ResOperand.desc]; decide
  obtain ⟨⟨tp, ta, tf⟩, m, rfl, ⟨x, hx, zero, pos, hap, hfp⟩, rest⟩ :=
    run.stepAt ⟨by simp, by simp; omega⟩ out v0 l0
  refine ⟨x, hx, ?_⟩
  simp only [incApBy, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at zero pos hap hfp
  subst hap hfp
  by_cases h : x = 0
  · left
    have hpc := zero h
    rw [show Instr.size ⟨.jnz (.imm 4) c, false⟩ = 2 from rfl] at hpc l1
    subst hpc
    have v1 : Instr.valid ⟨.jump (.imm exit) true, false⟩ = true := rfl
    obtain ⟨⟨tp, ta, tf⟩, m, rfl, ⟨v, hv, hpc, hap, hfp⟩, last⟩ :=
      rest.stepAt ⟨by simp; omega, by simp; omega⟩ out v1 l1
    simp only [DerefOrImm.eval, Option.some.injEq] at hv
    subst hv
    simp only [jumpTarget, ↓reduceIte, incApBy, Bool.false_eq_true, Nat.add_zero] at hpc hap hfp
    rw [relJump_small (by omega) (by omega) (by omega)] at hpc
    have : tp = base + 24 := by omega
    subst this hap hfp
    obtain ⟨rfl, rfl⟩ := last.stop (by simp [InRange])
    exact ⟨h, rfl, rfl⟩
  · right
    obtain ⟨v, hv, hpc⟩ := pos h
    simp only [DerefOrImm.eval, Option.some.injEq] at hv
    subst hv
    rw [relJump_small (by omega) (by decide) (by decide)] at hpc
    have : tp = base + (q + 4) := by rw [hpc]; simp; omega
    subst this
    exact ⟨h, m, rfl, rest⟩

/-- The loop: `p` is the current row and `r` the number of links left. -/
private theorem loop (small : base + 24 < 2 ^ 64)
    (code : Loaded mem (base + 10) (wordsOf (checkTest (ap (-1)) 12)))
    (row : Loaded mem (base + 14) (wordsOf checkRow))
    (again : Loaded mem (base + 22) (wordsOf [⟨.jump (.imm (-12)) true, false⟩])) :
    ∀ (n a f : Nat) (p r : Felt) (u : Registers), at' mem (a - 2) = some p → at' mem (a - 1) = some r →
      RunIn mem (InRange base 24) n ⟨base + 10, a, f⟩ u → ¬InRange base 24 u.pc →
      n = 7 * r.val + 2 ∧ u.pc = base + 24 ∧ u.fp = f ∧ Linked mem p r.val := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro a f p r u hp hr run out
  obtain ⟨x, hx, ⟨rfl, rfl, rfl⟩ | ⟨ne, m, rfl, r1⟩⟩ :=
    test code (by decide) (by decide) (by decide) small run out
  · rw [read_ap (j := a - 1) (by simp <;> omega), hr] at hx
    cases hx
    exact ⟨rfl, rfl, rfl, trivial⟩
  · rw [read_ap (j := a - 1) (by simp <;> omega), hr] at hx
    cases hx
    obtain ⟨holds, m, rfl, r2⟩ := r1.asserts (code := checkRow) (by decide) (by decide) row
      (fun j hj => ⟨by simp; omega, by have : j < 8 := hj; simp; omega⟩) out
    obtain ⟨⟨e, a0, b0⟩, ⟨s, a1, b1⟩, ⟨s', a2, b2⟩, ⟨p', a3, b3⟩, ⟨w, a4, b4⟩, -⟩ := holds
    have after : (Registers.mk (base + (10 + 4)) a f).afterAsserts checkRow = ⟨base + 22, a + 4, f⟩ := rfl
    rw [after] at r2
    simp only [Registers.afterAssert, incApBy, ↓reduceIte, Bool.false_eq_true, ResOperand.eval,
      DerefOrImm.eval, Option.bind_eq_some_iff, Option.map_some, Option.some.injEq, Operation.apply]
      at a0 b0 a1 b1 a2 b2 a3 b3 a4 b4
    obtain ⟨p0, c0, b0⟩ := b0
    obtain ⟨p1, c1, b1⟩ := b1
    obtain ⟨e1, c2, rfl⟩ := b2
    obtain ⟨p2, c3, rfl⟩ := b3
    obtain ⟨r', c4, rfl⟩ := b4
    rw [read_ap (j := a) (by simp <;> omega)] at a0
    rw [read_ap (j := a - 2) (by simp <;> omega), hp] at c0
    rw [read_ap (j := a + 1) (by simp <;> omega)] at a1
    rw [read_ap (j := a - 2) (by simp <;> omega), hp] at c1
    rw [read_ap (j := a + 1) (by simp <;> omega), a1] at a2
    rw [read_ap (j := a) (by simp <;> omega), a0] at c2
    rw [read_ap (j := a + 2) (by simp <;> omega)] at a3
    rw [read_ap (j := a - 2) (by simp <;> omega), hp] at c3
    rw [read_ap (j := a - 1) (by simp <;> omega), hr] at a4
    rw [read_ap (j := a + 3) (by simp <;> omega)] at c4
    cases c0; cases c1; cases c2; cases c3; cases a2; cases a4
    obtain ⟨-, b0⟩ := through b0
    obtain ⟨-, b1⟩ := through b1
    obtain ⟨again, -⟩ := loaded_cons.mp again
    obtain ⟨⟨tp, ta, tf⟩, m, rfl, ⟨v, hv, hpc, hap, hfp⟩, r3⟩ :=
      r2.stepAt ⟨by simp, by simp⟩ out (by decide) again
    simp only [DerefOrImm.eval, Option.some.injEq] at hv
    subst hv
    simp only [jumpTarget, ↓reduceIte, incApBy, Bool.false_eq_true, Nat.add_zero] at hpc hap hfp
    have back : (Felt.ofInt (-12)).val = PRIME - 12 := by decide +kernel
    have : tp = base + 10 := by rw [hpc, back, PRIME_eq]; omega
    subst this hap hfp
    have one : Felt.ofInt 1 = 1 := by decide
    have three : Felt.ofInt 3 = 3 := by decide
    rw [one] at ne b1 ⊢
    rw [three] at a3
    obtain ⟨steps, hpc, hfp, links⟩ := ih m (by omega) (a + 4) _ (p + 3) r' u
      (by rw [← a3]; congr 1; omega) (by rw [← c4]; congr 1; omega) r3 out
    have count : (r' + 1).val = r'.val + 1 := by
      have lt := r'.isLt
      rw [Felt.val_add, show (1 : Felt).val = 1 by decide]
      refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne lt fun eq => ne (Fin.ext ?_))
      rw [Felt.val_add, show (1 : Felt).val = 1 by decide, show r'.val + 1 = PRIME from eq, Nat.mod_self]
      rfl
    rw [count]
    refine ⟨?_, hpc, hfp, e, ?_, ?_, links⟩
    · have : checkRow.length = 5 := rfl
      omega
    · rw [← b0]; congr 1
    · rw [← b1]; congr 1

/-- **Every accepted run of the check, in every memory.** `s` is the state at
the first word of the check, with the arena pointer in `[ap - k]`. If the run leaves the check, it leaves it at the end. The last
arena record then has equal counters `count`, and the table at `info` is
linked: `count - 1` times, the next start is this end plus one. The number of
steps bounds `count`. -/
theorem arenaCheck_sound {k : Int} {n : Nat} {s u : Registers}
    (code : Loaded mem s.pc (wordsOf (arenaCheck k))) (valid : (arenaCheck k).all Instr.valid = true)
    (small : s.pc + 24 < 2 ^ 64)
    (run : RunIn mem (InRange s.pc 24) n s u) (out : ¬InRange s.pc 24 u.pc) :
    ∃ arena count : Felt, CellRef.read mem s ⟨.ap, -k⟩ = some arena ∧ 2 ≤ arena.val ∧
      mem (arena.val - 2) = some count ∧ mem (arena.val - 1) = some count ∧
      u.pc = s.pc + 24 ∧ u.fp = s.fp ∧
      (count = 0 ∧ n = 5 ∨ count ≠ 0 ∧ n = 7 * count.val + 1 ∧ 3 ≤ arena.val ∧
        ∃ info, mem (arena.val - 3) = some info ∧ Linked mem info (count.val - 1)) := by
  obtain ⟨base, a, f⟩ := s
  simp only at code small run out ⊢
  simp only [arenaCheck, List.all_append, Bool.and_eq_true] at valid
  obtain ⟨v0, v1, v2, -⟩ := valid
  simp only [arenaCheck, loaded_appendCode] at code
  obtain ⟨l0, l3, l7, l10, l14, l22⟩ := code
  obtain ⟨holds, m, rfl, r1⟩ := run.asserts (code := checkCounts k) rfl v0 l0
    (fun j hj => ⟨by simp, by have : j < 3 := hj; simp; omega⟩) out
  obtain ⟨⟨c, a0, b0⟩, ⟨d, a1, b1⟩, ⟨c', a2, b2⟩, -⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval, Option.bind_eq_some_iff]
    at a0 b0 a1 b1 a2 b2
  obtain ⟨arena, ha, b0⟩ := b0
  obtain ⟨arena', ha', b1⟩ := b1
  rw [read_ap (j := a - k) (by simp <;> omega)] at ha ha'
  rw [ha] at ha'
  cases ha'
  rw [read_ap (j := a) (by simp <;> omega)] at a0
  rw [read_ap (j := a + 1) (by simp <;> omega)] at a1
  rw [read_ap (j := a) (by simp <;> omega), a0] at a2
  rw [read_ap (j := a + 1) (by simp <;> omega), a1] at b2
  cases a2; cases b2
  obtain ⟨two, b0⟩ := through b0
  obtain ⟨-, b1⟩ := through b1
  refine ⟨arena, c, by rw [read_ap (j := a - k) (by simp <;> omega), ha], by omega,
    by rw [← b0]; congr 1; omega, by rw [← b1]; congr 1; omega, ?_⟩
  have r2 : RunIn mem (InRange base 24) m ⟨base + 3, a + 2, f⟩ u := r1
  obtain ⟨x, hx, h⟩ := test (q := 3) l3 (by decide) (by decide) (by decide) small r2 out
  rw [read_ap (j := a) (by simp <;> omega), a0] at hx
  cases hx
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨ne, m, rfl, r3⟩
  · exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨holds, m, rfl, r4⟩ := r3.asserts (code := checkEnter k) rfl v2 l7
    (fun j hj => ⟨by simp; omega, by have : j < 3 := hj; simp; omega⟩) out
  obtain ⟨⟨info, a3, b3⟩, ⟨c', a4, b4⟩, -⟩ := holds
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval, DerefOrImm.eval,
    Option.bind_eq_some_iff, Option.map_some, Option.some.injEq, Operation.apply] at a3 b3 a4 b4
  obtain ⟨arena', ha', b3⟩ := b3
  obtain ⟨r, hr, rfl⟩ := b4
  rw [read_ap (j := a - k) (by simp <;> omega), ha] at ha'
  cases ha'
  rw [read_ap (j := a + 2) (by simp <;> omega)] at a3
  rw [read_ap (j := a + 3) (by simp <;> omega)] at hr
  rw [read_ap (j := a) (by simp <;> omega), a0] at a4
  cases a4
  obtain ⟨three, b3⟩ := through b3
  have r5 : RunIn mem (InRange base 24) m ⟨base + 10, a + 4, f⟩ u := r4
  obtain ⟨steps, hpc, hfp, links⟩ := loop small l10 l14 l22 m (a + 4) f info r u
    (by rw [← a3]; congr 1; omega) (by rw [← hr]; congr 1; omega) r5 out
  have one : Felt.ofInt 1 = 1 := by decide
  rw [one] at ne ⊢
  have count : (r + 1).val = r.val + 1 := by
    have lt := r.isLt
    rw [Felt.val_add, show (1 : Felt).val = 1 by decide]
    refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne lt fun eq => ne (Fin.ext ?_))
    rw [Felt.val_add, show (1 : Felt).val = 1 by decide, show r.val + 1 = PRIME from eq, Nat.mod_self]
    rfl
  have : (checkCounts k).length = 3 := rfl
  have : (checkEnter k).length = 2 := rfl
  rw [count]
  exact ⟨hpc, hfp, .inr ⟨ne, by omega, by omega, info, by rw [← b3]; congr 1; omega, links⟩⟩

/-- The links at natural addresses, if the table does not wrap in the field. -/
theorem Linked.rows {H : Heap} : ∀ {m : Nat} {p : Felt}, Linked H p m → p.val + m * 3 + 3 < PRIME →
    ∀ i, i < m → ∃ e, H (p.val + i * 3 + 1) = some e ∧ H (p.val + (i + 1) * 3) = some (e + 1)
  | m + 1, p, ⟨e, he, hs, rest⟩, small, 0, _ => ⟨e, by simpa using he, by simpa using hs⟩
  | m + 1, p, ⟨_, _, _, rest⟩, small, i + 1, lt => by
    have next : (p + 3).val = p.val + 3 := by
      rw [Felt.val_add, show (3 : Felt).val = 3 by decide, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨e, he, hs⟩ := rest.rows (by rw [next]; omega) i (by omega)
    rw [next] at he hs
    exact ⟨e, by rw [← he]; congr 1; omega, by rw [← hs]; congr 1; omega⟩

/-! ## The first record -/

/-- The header's stores of the first arena record, before the call. The
arena's address and the table's come from two `AllocSegment` hints, so the
prover picks both. -/
def arenaInit : List Instr :=
  [ ⟨.assertEq (ap 2) (.imm 0), true⟩,
    ⟨.assertEq (ap 0) (.doubleDeref (ap (-1)) 0), true⟩,
    ⟨.assertEq (ap 0) (.doubleDeref (ap (-2)) 1), true⟩,
    ⟨.assertEq (ap (-1)) (.doubleDeref (ap (-3)) 2), false⟩ ]

/-- **The first arena record**, in every memory: at the address in `[ap]` a
table pointer and two zero counters. -/
theorem arenaInit_sound {inside : Nat → Prop} {n : Nat} {s u : Registers}
    (code : Loaded mem s.pc (wordsOf arenaInit)) (within : ∀ j, j < 5 → inside (s.pc + j))
    (run : RunIn mem inside n s u) (out : ¬inside u.pc) :
    ∃ seg info : Felt, mem s.ap = some seg ∧ mem seg.val = some info ∧
      mem (seg.val + 1) = some 0 ∧ mem (seg.val + 2) = some 0 := by
  obtain ⟨pc, a, f⟩ := s
  obtain ⟨⟨⟨z, a0, b0⟩, ⟨info, a1, b1⟩, ⟨x, a2, b2⟩, ⟨y, a3, b3⟩, -⟩, -⟩ :=
    run.asserts (code := arenaInit) (by decide) (by decide) code within out
  simp only [Registers.afterAssert, incApBy, ↓reduceIte, ResOperand.eval, Option.bind_eq_some_iff,
    Option.some.injEq] at a0 b0 a1 b1 a2 b2 a3 b3
  subst b0
  obtain ⟨seg, c1, b1⟩ := b1
  obtain ⟨seg', c2, b2⟩ := b2
  obtain ⟨seg'', c3, b3⟩ := b3
  rw [read_ap (j := a) (by simp <;> omega)] at c1 c2 c3
  rw [c1] at c2 c3
  rw [read_ap (j := a + 2) (by simp <;> omega)] at a0 a2 a3
  rw [a0] at a2 a3
  cases c2; cases c3; cases a2; cases a3
  have zero : Felt.ofInt 0 = 0 := by decide
  rw [zero] at b2 b3
  exact ⟨seg, info, by rw [← c1, at_nat rfl], (through b1).2, (through b2).2, (through b3).2⟩

end HairyCairoSpec.Refine.WriteOnce
