import HairyCairoChecker.SierraCasm.OwnershipProvenance

/-! # Deciding both memory contracts on a long listed run

`Alloc.contractB` and `Prov.provB` decide the two contracts on a short trace
given as a list. They repeat the whole prefix for each allocation, and they do
not accept the extended opcodes. This file decides both contracts in one pass
over a run of any length, blake2s and QM31 steps included. The tool
`tools/check_vm_contracts.lean` applies it to runs of the Cairo VM.

The untrusted part is a `Witness`: the relocation, the allocations, and two maps
of cells. `who c` is the number of the allocation that holds `c`, and `own c` the
number of the `AllocSegment` allocation whose segment the pointer in cell `c`
belongs to, both counted from 1, with 0 for none. The VM knows both, because
its values are relocatable. A wrong map can only make the check fail.

* `stepB` decides one step, whatever its opcode extension (`stepB_sound`).
* `stepCells` lists every cell the step's truth depends on: its operands and,
  for `blake2s`, the state, message and output words. A step still holds when
  other cells are hidden (`hide_of_cells`).
* `placedB` requires each listed cell at or above the floor to lie in an
  allocation made no later than the step. For the operands that is the contract's
  `cover` clause. With disjoint segments it also gives `fresh`, for all
  allocations at once.
* `contractB` and `provenanceB` are the two contracts, `check` is both on an
  accepted trace of a loaded image (`check_sound`).

`demo_check` is the non-vacuity witness. `demo_refused` refuses an overlapping
allocation, a late one, a segment one cell too short, a floor above the
allocation, a wrong pointer map and a changed state.

A pass says that one run, relocated as the VM relocates it, satisfies the
contracts. It says nothing about other inputs, and nothing about a prover that
does not use the VM's allocator.
-/

namespace HairyCairoChecker.V1.Traced

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoSpec.Trust HairyCairoChecker.V1.Own HairyCairoChecker.V1.Prov

/-! ## One step, with every opcode extension -/

/-- The packed value with these four 36-bit limbs, if they are reduced. `packedB` compares it. -/
def unpack (x : Felt) : Packed.Q :=
  let limb (k : Nat) : Packed.M := Fin.ofNat Packed.modulus (x.val / 2 ^ (36 * k) % 2 ^ 36)
  ⟨⟨limb 0, limb 1⟩, ⟨limb 2, limb 3⟩⟩

/-- `Packed.Holds` as a test. -/
def packedB (op : Res) (x y z : Felt) : Bool :=
  let a := unpack x
  let b := unpack y
  x == a.pack && y == b.pack &&
    match op with
    | .add => z == (a.add b).pack
    | .mul => z == (a.mul b).pack
    | _ => false

theorem packedB_sound {op : Res} {x y z : Felt} (h : packedB op x y z = true) :
    Packed.Holds op x y z := by
  simp only [packedB, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨unpack x, unpack y, h.1.1, h.1.2, ?_⟩
  have := h.2
  cases op
  case add => exact beq_iff_eq.mp this
  case mul => exact beq_iff_eq.mp this
  all_goals exact absurd this Bool.false_ne_true

/-- The `n` words stored at `p`. -/
def wordsAt (m : Memory) (p : Felt) (n : Nat) : Vector Blake.Word n :=
  Vector.ofFn fun i => BitVec.ofNat 32 ((m (p.val + i.val)).getD 0).val

/-- `Blake.Words` as a test. -/
def wordsB (m : Memory) (p : Felt) {n : Nat} (ws : Vector Blake.Word n) : Bool :=
  (List.finRange n).all fun i => (m (p.val + i.val)).any fun v => v.val == (ws.get i).toNat

theorem wordsB_sound {m : Memory} {p : Felt} {n : Nat} {ws : Vector Blake.Word n}
    (h : wordsB m p ws = true) : Blake.Words m p ws := by
  intro i
  have := List.all_eq_true.mp h i (List.mem_finRange i)
  simpa [Option.any_eq_true] using this

/-- `Blake.Holds` as a test. -/
def blakeB (m : Memory) (last : Bool) (state message count output : Felt) : Bool :=
  let h := wordsAt m state 8
  let b := wordsAt m message 16
  let t := BitVec.ofNat 32 count.val
  wordsB m state h && wordsB m message b && count.val == t.toNat &&
    wordsB m output (Blake.compress h b t last)

theorem blakeB_sound {m : Memory} {last : Bool} {state message count output : Felt}
    (h : blakeB m last state message count output = true) :
    Blake.Holds m last state message count output := by
  simp only [blakeB, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨_, _, _, wordsB_sound h.1.1.1, wordsB_sound h.1.1.2, h.1.2, wordsB_sound h.2⟩

/-- `extUpdates` as a test. -/
def updatesB (i : Instruction) : Bool :=
  i.pcUpdate == .regular && (i.apUpdate == .regular || i.apUpdate == .add1)

theorem updatesB_sound {i : Instruction} (h : updatesB i = true) : extUpdates i := by
  simpa [updatesB, extUpdates] using h

/-- `blakeStep` as a test. -/
def blakeStepB (m : Memory) (i : Instruction) (s : Registers) (o : Casm.Operands) (last : Bool) : Bool :=
  updatesB i && i.opcode == .nop && i.res == .op1 && (i.op1Addr == .ap || i.op1Addr == .fp) &&
    (m s.ap).any fun p => blakeB m last o.op0 o.op1 o.dst p

theorem blakeStepB_sound {m : Memory} {i : Instruction} {s : Registers} {o : Casm.Operands} {last : Bool}
    (h : blakeStepB m i s o last = true) : blakeStep m i s o last := by
  simp only [blakeStepB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.any_eq_true] at h
  obtain ⟨⟨⟨⟨u, op⟩, res⟩, src⟩, p, hp, holds⟩ := h
  exact ⟨updatesB_sound u, op, res, src, p, hp, blakeB_sound holds⟩

/-- `extensionHolds` as a test. -/
def extensionB (m : Memory) (i : Instruction) (s : Registers) (o : Casm.Operands) : Bool :=
  match i.opcodeExtension with
  | .stone => true
  | .qm31 => updatesB i && i.opcode == .assertEq && i.op1Addr != .op0 && packedB i.res o.op0 o.op1 o.dst
  | .blake2s => blakeStepB m i s o false
  | .blake2sFinalize => blakeStepB m i s o true

theorem extensionB_sound {m : Memory} {i : Instruction} {s : Registers} {o : Casm.Operands}
    (h : extensionB m i s o = true) : extensionHolds m i s o := by
  cases e : i.opcodeExtension <;> simp only [extensionB, extensionHolds, e] at h ⊢
  · exact blakeStepB_sound h
  · exact blakeStepB_sound h
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    exact ⟨updatesB_sound h.1.1.1, h.1.1.2, h.1.2, packedB_sound h.2⟩

/-- The operand values of the step at `s`, with the decoded instruction. -/
def fetchAt (m : Memory) (s : Registers) : Option (Instruction × Casm.Operands) := do
  let w ← m s.pc
  let i ← decode w.val
  let x ← m (← addr (s.base i.dstRegister) i.off0.val)
  let y ← m (← addr (s.base i.op0Register) i.off1.val)
  let z ← m (← op1Address i s y)
  pure (i, ⟨x, y, z, vmRes i.opcodeExtension i.res ⟨x, y, z, none⟩⟩)

/-- **One step, whatever its opcode extension.** -/
def stepB (m : Memory) (s t : Registers) : Bool :=
  (fetchAt m s).any fun (i, o) => extensionB m i s o && decide (opcodeHolds i s o) &&
    nextPc i s o == some t.pc && nextAp i s o == some t.ap && nextFp i s o == t.fp

theorem stepB_sound {m : Memory} {s t : Registers} (h : stepB m s t = true) : Step m s t := by
  unfold stepB at h
  obtain ⟨⟨i, o⟩, hf, h⟩ := Option.any_eq_true _ _ |>.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ext, op⟩, pc⟩, ap⟩, fp⟩ := h
  simp only [fetchAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨w, hw, _, hi, d, hd, x, hx, a, ha, y, hy, b, hb, z, hz, rfl, rfl⟩ := hf
  exact .mk hw hi (extensionB_sound ext) hd ha hx hy hb hz (by unfold vmRes; split <;> rfl) op pc ap fp

/-! ## The cells a step depends on -/

/-- The state, message and output words of a `blake2s` step, and the cell of its output pointer. -/
def wordCells (m : Memory) (s : Registers) : List Nat :=
  match fetchAt m s with
  | some (i, o) =>
    if i.opcodeExtension = .blake2s ∨ i.opcodeExtension = .blake2sFinalize then
      s.ap :: (List.range' o.op0.val 8 ++ List.range' o.op1.val 16 ++
        match m s.ap with
        | some p => List.range' p.val 8
        | none => [])
    else []
  | none => []

/-- Every cell the step's truth depends on. -/
def stepCells (m : Memory) (s : Registers) : List Nat := accessCells m s ++ wordCells m s

theorem words_hide {S : Nat → Bool} {m : Memory} {p : Felt} {n : Nat} {ws : Vector Blake.Word n}
    (h : Blake.Words m p ws) (avoid : ∀ c ∈ List.range' p.val n, S c = false) :
    Blake.Words (m.hide S) p ws := by
  intro i
  obtain ⟨v, hv, e⟩ := h i
  refine ⟨v, ?_, e⟩
  rw [Memory.hide_eq (avoid _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩))]
  exact hv

theorem blakeStep_hide {S : Nat → Bool} {m : Memory} {i : Instruction} {s : Registers}
    {o : Casm.Operands} {last : Bool} (h : blakeStep m i s o last) (ap : S s.ap = false)
    (state : ∀ c ∈ List.range' o.op0.val 8, S c = false)
    (message : ∀ c ∈ List.range' o.op1.val 16, S c = false)
    (output : ∀ p, m s.ap = some p → ∀ c ∈ List.range' p.val 8, S c = false) :
    blakeStep (m.hide S) i s o last := by
  obtain ⟨u, op, res, src, p, hp, hs, b, t, w1, w2, ct, w3⟩ := h
  exact ⟨u, op, res, src, p, by rw [Memory.hide_eq ap]; exact hp, hs, b, t, words_hide w1 state,
    words_hide w2 message, ct, words_hide w3 (output p hp)⟩

/-- **A step holds with any set of cells hidden that it does not list.** This
covers `blake2s`, which `Step.hide_of_avoids` leaves out. -/
theorem hide_of_cells {S : Nat → Bool} {m : Memory} {s t : Registers} (h : Step m s t)
    (avoid : ∀ c ∈ stepCells m s, S c = false) : Step (m.hide S) s t := by
  have acc : ∀ c, Accesses m s c → S c = false := fun c a =>
    avoid c (List.mem_append_left _ (accessCells_complete a))
  cases h with
  | mk fetch dec hx dstAddr op0Addr dstVal op0Val op1Addr op1Val resDef asserts pc ap fp =>
    rename_i w i o dstA op0A op1A
    have e1 := acc _ Accesses.fetch
    have e2 := acc _ (Accesses.dst fetch dec dstAddr)
    have e3 := acc _ (Accesses.op0 fetch dec op0Addr)
    have e4 := acc _ (Accesses.op1 fetch dec op0Addr op0Val op1Addr)
    refine .mk (by rw [Memory.hide_eq e1]; exact fetch) dec ?_ dstAddr op0Addr
      (by rw [Memory.hide_eq e2]; exact dstVal) (by rw [Memory.hide_eq e3]; exact op0Val) op1Addr
      (by rw [Memory.hide_eq e4]; exact op1Val) resDef asserts pc ap fp
    have hf : fetchAt m s = some (i, ⟨o.dst, o.op0, o.op1, vmRes i.opcodeExtension i.res ⟨o.dst, o.op0, o.op1, none⟩⟩) := by
      simp [fetchAt, fetch, dec, dstAddr, op0Addr, dstVal, op0Val, op1Addr, op1Val]
    have words : (i.opcodeExtension = .blake2s ∨ i.opcodeExtension = .blake2sFinalize) →
        S s.ap = false ∧ (∀ c ∈ List.range' o.op0.val 8, S c = false) ∧
          (∀ c ∈ List.range' o.op1.val 16, S c = false) ∧
          ∀ p, m s.ap = some p → ∀ c ∈ List.range' p.val 8, S c = false := by
      intro e
      have cell : ∀ c ∈ wordCells m s, S c = false := fun c mem =>
        avoid c (List.mem_append_right _ mem)
      simp only [wordCells, hf, e, ↓reduceIte, List.mem_cons, List.mem_append] at cell
      refine ⟨cell _ (.inl rfl), fun c mem => cell c (.inr (.inl (.inl mem))),
        fun c mem => cell c (.inr (.inl (.inr mem))), fun p hp c mem => cell c (.inr (.inr ?_))⟩
      rw [hp]
      exact mem
    unfold extensionHolds at hx ⊢
    split at hx
    · trivial
    · exact hx
    · next e =>
      obtain ⟨a, b, c, d⟩ := words (.inl e)
      exact blakeStep_hide hx a b c d
    · next e =>
      obtain ⟨a, b, c, d⟩ := words (.inr e)
      exact blakeStep_hide hx a b c d

/-! ## The two contracts -/

/-- What an untrusted reader of a VM run proposes. -/
structure Witness where
  /-- The relocation of the segments made before the first step. -/
  reloc : Relocation
  /-- The allocations of the run. -/
  allocs : Array Allocation
  /-- The number of the allocation that holds a cell, from 1. Zero for none. -/
  who : Nat → Nat
  /-- The number of the `AllocSegment` allocation the pointer in a cell belongs to, from 1. -/
  own : Nat → Nat

/-- The run as a function of the step number. -/
def rowsAt (rows : Array Registers) (k : Nat) : Registers := rows[k]?.getD ⟨0, 0, 0⟩

/-- The listed states form a trace of `n` steps. -/
def traceB (m : Memory) (tr : Nat → Registers) (n : Nat) : Bool :=
  (List.range n).all fun k => stepB m (tr k) (tr (k + 1))

theorem traceB_sound {m : Memory} {tr : Nat → Registers} {n : Nat} (h : traceB m tr n = true) :
    Trace m n tr := fun k hk => stepB_sound (List.all_eq_true.mp h k (List.mem_range.mpr hk))

/-- The allocation with this number, counted from 1. -/
def Witness.alloc (W : Witness) (i : Nat) : Option Allocation :=
  match i with
  | 0 => none
  | i + 1 => W.allocs[i]?

/-- Cell `c` is below the floor or in an allocation made by step `k`. -/
def Witness.holds (W : Witness) (k c : Nat) : Bool :=
  decide (c < W.reloc.floor) || (W.alloc (W.who c)).any fun a => a.seg.has c && decide (a.step ≤ k)

theorem Witness.holds_sound {W : Witness} {k c : Nat} (h : W.holds k c = true) (lo : W.reloc.floor ≤ c) :
    ∃ a ∈ W.allocs.toList, a.seg.has c = true ∧ a.step ≤ k := by
  simp only [Witness.holds, Bool.or_eq_true, decide_eq_true_eq, Option.any_eq_true, Bool.and_eq_true] at h
  rcases h with lt | ⟨a, ha, hc, le⟩
  · omega
  · refine ⟨a, ?_, hc, le⟩
    unfold Witness.alloc at ha
    split at ha
    · contradiction
    · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? ha)

/-- The image fits the program segment, the entry frame the execution segment, and the floor is a pointer. -/
def shapeB (W : Witness) (base : Nat) (ws : List Int) (fp : Nat) : Bool :=
  W.reloc.origin == base && decide (ws.length ≤ W.reloc.program) && decide (W.reloc.execBase ≤ fp) &&
    decide (fp ≤ W.reloc.builtinBase) && decide (W.reloc.floor < 2^64)

/-- Every register-addressed cell is a program or execution cell. -/
def registersB (W : Witness) (ws : List Int) (m : Memory) (tr : Nat → Registers) (n : Nat) : Bool :=
  let Lay := W.reloc.layout ws (tr 0).fp
  (List.range n).all fun k => (directCells m (tr k)).all Lay.direct

/-- Every step at an allocation hint allocates. -/
def completeB (W : Witness) (base : Nat) (sites : List AllocSite) (m : Memory) (tr : Nat → Registers)
    (n : Nat) : Bool :=
  (List.range n).all fun k => sites.all fun site => (tr k).pc != base + site.pc ||
    W.allocs.toList.any fun a => a.step == k && Alloc.hitB base m (tr k) site a

/-- Every allocation has a source, and lies above the floor and below `2^64`. -/
def eachB (W : Witness) (base : Nat) (sites : List AllocSite) (makers : List Nat) (m : Memory)
    (tr : Nat → Registers) (n : Nat) : Bool :=
  W.allocs.toList.all fun a => decide (a.step < n) &&
    (sites.any (fun site => Alloc.hitB base m (tr a.step) site a) ||
      makers.any fun o => (tr a.step).pc == base + o) &&
    decide (W.reloc.floor ≤ a.seg.base) && decide (a.seg.base ≤ a.seg.stop) && decide (a.seg.stop < 2^64)

/-- The allocated segments are pairwise disjoint. -/
def disjointB (W : Witness) : Bool :=
  decide (W.allocs.toList.Pairwise fun a b => Alloc.disjB a.seg b.seg = true)

/-- Every cell a step depends on is below the floor or in an allocation made by then. -/
def placedB (W : Witness) (m : Memory) (tr : Nat → Registers) (n : Nat) : Bool :=
  (List.range n).all fun k => (stepCells m (tr k)).all (W.holds k)

/-- **The allocator contract in one pass over the run.** -/
def contractB (W : Witness) (base : Nat) (ws : List Int) (sites : List AllocSite) (makers : List Nat)
    (m : Memory) (tr : Nat → Registers) (n : Nat) : Bool :=
  shapeB W base ws (tr 0).fp && registersB W ws m tr n && boundedB m tr n &&
    completeB W base sites m tr n && eachB W base sites makers m tr n && disjointB W && placedB W m tr n

/-- **The check is sound.** An accepted trace that passes it satisfies the allocator contract. -/
theorem contractB_sound {W : Witness} {base : Nat} {ws : List Int} {sites : List AllocSite}
    {makers : List Nat} {m : Memory} {tr : Nat → Registers} {n : Nat} (tr_ok : Trace m n tr)
    (h : contractB W base ws sites makers m tr n = true) :
    AllocatorContract W.reloc base ws sites makers m tr n W.allocs.toList := by
  simp only [contractB, shapeB, registersB, completeB, eachB, disjointB, placedB, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨origin, image⟩, fr1⟩, fr2⟩, fl⟩, direct⟩, bd⟩, complete⟩, each⟩, pw⟩, placed⟩ := h
  refine ⟨origin, image, ⟨fr1, fr2⟩, fl, fun k hk c d => direct k hk c (directCells_complete d),
    boundedB_sound bd, fun k hk site mem pc => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_,
    fun a ha j hj => ?_, pw.imp fun e => Alloc.disjB_sound e, fun k hk c acc lo => ?_⟩
  · rcases complete k hk site mem with ne | ⟨a, ha, ek, hit⟩
    · exact absurd pc ne
    · exact ⟨a, ha, ek, Alloc.hitB_sound hit⟩
  · obtain ⟨⟨⟨⟨lt, src⟩, _⟩, _⟩, _⟩ := each a ha
    refine ⟨lt, src.imp ?_ id⟩
    rintro ⟨site, ms, hit⟩
    exact ⟨site, ms, Alloc.hitB_sound hit⟩
  · obtain ⟨⟨⟨_, lo⟩, le⟩, _⟩ := each a ha
    exact ⟨lo, le⟩
  · exact (each a ha).2
  · obtain ⟨⟨⟨⟨lt, _⟩, lo⟩, _⟩, _⟩ := each a ha
    refine hide_of_cells (tr_ok j (by omega)) fun c mem => ?_
    cases hc : a.seg.has c with
    | false => rfl
    | true =>
      have low : W.reloc.floor ≤ c := by
        simp only [Segment.has, Bool.and_eq_true, decide_eq_true_eq] at hc; omega
      obtain ⟨b, hb, hcb, le⟩ := W.holds_sound (placed j (by omega) c mem) low
      obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem hb
      have order := List.pairwise_iff_getElem.mp pw
      rcases Nat.lt_trichotomy x y with lt' | rfl | gt
      · exact (Alloc.disjB_sound (order x y hx hy lt') c hc hcb).elim
      · omega
      · exact (Alloc.disjB_sound (order y x hy hx gt) c hcb hc).elim
  · obtain ⟨a, ha, hc, _⟩ := W.holds_sound (placed k hk c
      (List.mem_append_left _ (accessCells_complete acc))) lo
    exact ⟨a, ha, hc⟩

/-- One step respects the pointer map: a copy joins two cells of one segment, an
offset stays in the segment, and a read through a pointer lands in its segment. -/
def Witness.ownsB (W : Witness) (o : Prov.Operands) : Bool :=
  (o.code.opcode != .assertEq || o.code.res != .op1 || W.own o.dst == W.own o.op1) &&
  (o.code.opcode != .assertEq || o.code.res != .add || W.own o.op0 == 0 || W.own o.dst == W.own o.op0) &&
  (o.code.op1Addr != .op0 || W.own o.op0 == 0 || (W.alloc (W.own o.op0)).all fun a => a.seg.has o.op1)

/-- Each `AllocSegment` hint wrote a pointer to its own allocation. -/
def opensB (W : Witness) (base : Nat) (sites : List AllocSite) (tr : Nat → Registers) : Bool :=
  (List.range W.allocs.size).all fun i => (W.allocs[i]?).all fun a =>
    openOk base sites tr (fun c => W.own c == i + 1) a

/-- **Segment provenance in one pass over the run.** -/
def provenanceB (W : Witness) (base : Nat) (sites : List AllocSite) (m : Memory) (tr : Nat → Registers)
    (n : Nat) : Bool :=
  opensB W base sites tr && (List.range n).all fun k => (operands m (tr k)).all W.ownsB

/-- **The check is sound.** -/
theorem provenanceB_sound {W : Witness} {base : Nat} {sites : List AllocSite} {m : Memory}
    {tr : Nat → Registers} {n : Nat} (tr_ok : Trace m n tr) (h : provenanceB W base sites m tr n = true) :
    SegmentProvenance base sites m tr n W.allocs.toList := by
  simp only [provenanceB, opensB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨opens, steps⟩ := h
  refine of_closed (fun i c => W.own c == i + 1) tr_ok fun i hi => ⟨?_, fun k hk => ?_⟩
  · have hi' : i < W.allocs.size := by simpa using hi
    have := opens i hi'
    simpa [Array.getElem?_eq_getElem hi'] using this
  · have hi' : i < W.allocs.size := by simpa using hi
    have row := steps k hk
    cases ho : operands m (tr k) with
    | none => rfl
    | some o =>
      rw [ho] at row
      simp only [Option.all_some, Witness.ownsB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
        beq_iff_eq] at row
      obtain ⟨⟨copy, off⟩, thr⟩ := row
      simp only [Option.all_some, stepOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
        beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
      refine ⟨⟨copy.imp id fun e => by rw [e], ?_⟩, ?_⟩
      · by_cases e : W.own o.op0 = i + 1
        · rcases off with (a | z) | q
          · exact .inl (.inl a)
          · omega
          · exact .inr (q.trans e)
        · exact .inl (.inr e)
      · by_cases e : W.own o.op0 = i + 1
        · rcases thr with (a | z) | q
          · exact .inl (.inl a)
          · omega
          · rw [e] at q
            simp only [Witness.alloc, Array.getElem?_eq_getElem hi', Option.all_some] at q
            exact .inr (by simpa using q)
        · exact .inl (.inr e)

/-- The whole check: the image is loaded, the states form a trace, and both contracts hold. -/
def check (W : Witness) (base : Nat) (ws : List Int) (sites : List AllocSite) (makers : List Nat)
    (m : Memory) (tr : Nat → Registers) (n : Nat) : Bool :=
  Automatic.loadTest m base ws && traceB m tr n && contractB W base ws sites makers m tr n &&
    provenanceB W base sites m tr n

/-- **One run satisfies both contracts.** -/
theorem check_sound {W : Witness} {base : Nat} {ws : List Int} {sites : List AllocSite}
    {makers : List Nat} {m : Memory} {tr : Nat → Registers} {n : Nat}
    (h : check W base ws sites makers m tr n = true) :
    Loaded m base ws ∧ Trace m n tr ∧
      AllocatorContract W.reloc base ws sites makers m tr n W.allocs.toList ∧
      SegmentProvenance base sites m tr n W.allocs.toList := by
  simp only [check, Bool.and_eq_true] at h
  have tr_ok := traceB_sound h.1.1.2
  exact ⟨Automatic.loaded h.1.1.1, tr_ok, contractB_sound tr_ok h.1.2, provenanceB_sound tr_ok h.2⟩

/-! ## Non-vacuity and negative controls -/

/-- The demo `array_append` run: one allocation, held in `[fp+1]`. -/
def demoWitness : Witness where
  reloc := Alloc.demoReloc
  allocs := #[⟨0, ⟨100, 102⟩⟩]
  who c := if c = 100 ∨ c = 101 then 1 else 0
  own c := if c = 9 then 1 else 0

/-- **Non-vacuity.** The demo run passes the whole check. -/
theorem demo_check :
    check demoWitness 0 demoImage Alloc.demoSites [] demoAppendMemory (traceOf demoAppendStates) 2 = true := by
  decide

/-- The demo check with another witness and trace. -/
private def refuses (W : Witness) (states : List Registers := demoAppendStates) : Bool :=
  !check W 0 demoImage Alloc.demoSites [] demoAppendMemory (traceOf states) 2

/-- **Negative controls.** The check refuses a second allocation over the first,
an allocation at the wrong step, a segment one cell too short, a floor above the
allocation, a pointer map without the hint's cell, and a changed final state. -/
theorem demo_refused :
    refuses { demoWitness with allocs := #[⟨0, ⟨100, 102⟩⟩, ⟨0, ⟨100, 101⟩⟩] } = true ∧
      refuses { demoWitness with allocs := #[⟨1, ⟨100, 102⟩⟩] } = true ∧
      refuses { demoWitness with allocs := #[⟨0, ⟨100, 101⟩⟩] } = true ∧
      refuses { demoWitness with reloc := ⟨0, 2, 100, [], []⟩ } = true ∧
      refuses { demoWitness with own := fun _ => 0 } = true ∧
      refuses demoWitness (demoAppendStates.set 2 ⟨0, 0, 0⟩) = true := by decide

end HairyCairoChecker.V1.Traced
