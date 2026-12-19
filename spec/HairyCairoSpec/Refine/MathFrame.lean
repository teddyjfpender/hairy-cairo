import HairyCairoSpec.Math.Frame
import HairyCairoSpec.Refine.MathAlign
import HairyCairoSpec.Refine.Libfuncs.Locals

/-! # A single immutable memory for a complete frame prefix

The cells of an uninitialized local are opaque. The Sierra relation admits
every tuple of the declared width. The selected memory determines which
tuple the run exposes to a later store. All allocation references are
relative to FP and the reservation executes exactly once.
-/

namespace HairyCairoSpec.Refine.MathFrame

open HairyCairoSpec.Math.Frame Casm Sierra

/-- Erasing the unreadable contents yields a deterministic typed token. -/
def erase (x : Local) (b : Nat) (outs : List Sierra.Value) : Nat × List (Nat × Nat) :=
  (b, outs.map fun v => (x.wrapper, v.length))

theorem allocation_iff (x : Local) (b : Nat) (outs : List Sierra.Value) :
    (allocLocal x.width).rel b [] outs ↔ erase x b outs = token x := by
  simp only [allocLocal, erase, token, Prod.mk.injEq, List.map_eq_singleton_iff, true_and]

/-- Each slot uses the FP interval given by its two endpoints. -/
def allocation (slot width : Nat) : Compiled :=
  ⟨[], [⟨.fallthrough, 0, 0, [localCells slot width]⟩], 0, none⟩

/-- The single positive reservation, with its immediate operand. -/
def reservation (k : Nat) : Compiled :=
  ⟨[⟨.addAp (.imm k), false⟩], [⟨.fallthrough, k, 1, []⟩], 0, none⟩

theorem built (slot width : Nat) : allocLocalImpl slot width [] = some (allocation slot width) := rfl

theorem reserve_built {k : Nat} (hk : k < 2^15) :
    finalizeLocalsImpl k [] = some (reservation k) := by
  simp [finalizeLocalsImpl, reservation, show k < 2^32 by omega]

variable {mem : Memory} {s t : Registers} {n k : Nat} {xs : List Local}

/-- The frame starts at the current AP, beyond both code words. -/
structure Entry (k : Nat) (mem : Memory) (s : Registers) : Prop where
  /-- Fresh frame. -/
  fresh : s.ap = s.fp
  /-- No overlap between the local frame and the reservation instruction. -/
  beyond : s.pc + 2 ≤ s.fp
  /-- The last address and the updated AP fit the VM address range. -/
  fits : s.fp + k < 2^64
  /-- Real words, including the exact immediate. -/
  code : Loaded mem s.pc (wordsOf (reservation k).code)
  /-- Usual total-memory witness for the later local contents. -/
  total : ∀ a, (mem a).isSome

/-- Even arbitrary exits reveal exactly the cells at the designated FP offsets. -/
theorem allocated (x : Local) (slot : Nat)
    (setting : (allocation slot x.width).Setting (allocLocal x.width) [] mem s [])
    (run : RunIn mem (InRange s.pc (allocation slot x.width).size) n s t) :
    t = s ∧ n = 0 ∧ ∃ v, (localCells slot x.width).eval mem s = some v ∧
      erase x 0 [v] = token x ∧
      (allocation slot x.width).Outcome (allocLocal x.width) mem s t n [] 0 [v] := by
  obtain ⟨rfl, rfl⟩ := run.stop (by simp [InRange, allocation, Compiled.size, codeSize])
  obtain ⟨v, read, width⟩ := localCells_eval setting.total (s := t) slot x.width
  have rel : (allocLocal x.width).rel 0 [] [v] := ⟨rfl, rfl, v, rfl, width⟩
  exact ⟨rfl, rfl, v, read, (allocation_iff x _ _).mp rel,
    _, rfl, rfl, rfl, rfl, rfl, by simp [evalRefs, read], rel⟩

/-- The positive alignment proof transfers to this identical instruction. -/
theorem finalized (pos : 0 < k) (small : k < 2^15) (fresh : s.ap = s.fp)
    (setting : (reservation k).Setting nothing [] mem s [])
    (run : RunIn mem (InRange s.pc (reservation k).size) n s t)
    (exit : ¬ InRange s.pc (reservation k).size t.pc) :
    (t.pc, t.ap, t.fp, n) = finish s.pc s.fp k ∧
      (reservation k).Outcome nothing mem s t n [] 0 [] := by
  obtain ⟨c, _, built, agreement, _⟩ := MathAlign.realized k (by omega)
  have same : branchAlignImpl k [] = some (reservation k) := by
    simp [branchAlignImpl, reservation, Nat.ne_of_gt pos, show k < 2^32 by omega]
  rw [same] at built
  cases built
  obtain ⟨rfl, rfl, out⟩ := agreement mem s t n setting run exit
  exact ⟨by simp [MathAlign.after, Math.Align.transfer, Math.Align.cost, Nat.ne_of_gt pos,
    finish, fresh], out⟩

/-- The reservation works on any such image, including arbitrary values
in every cell of the frame. -/
theorem advance (entry : Entry k mem s) (hk : k < 2^15) :
    Step mem s ⟨s.pc+2, s.fp+k, s.fp⟩ := by
  obtain ⟨v, read⟩ := Option.isSome_iff_exists.mp (entry.total (s.fp-1))
  have below : addr s.fp (-1) = some (s.fp-1) := by
    have := entry.beyond
    rw [addr_eq (by omega)]
    congr 1
    omega
  refine Step.mk (w := Felt.ofInt (wordsOf (reservation 1).code)[0])
    (i := (reservation 1).code[0].repr.1) (o := ⟨v, v, Felt.ofInt k, some (Felt.ofInt k)⟩)
    (dstA := s.fp-1) (op0A := s.fp-1) (op1A := s.pc+1)
    (entry.code 0 (show 0 < 2 by decide)) rfl trivial below below read read
    ?_ (entry.code 1 (show 1 < 2 by decide)) rfl trivial rfl ?_ rfl
  · change addr s.pc 1 = some (s.pc + 1)
    exact addr_pc_one s.pc
  · change some ((s.ap + (Felt.ofInt k).val) % PRIME) = some (s.fp + k)
    rw [entry.fresh]
    have := entry.fits
    exact congrArg some (apAdd_small (ap := s.fp) (k := k) (by omega) (by omega) (by omega))

/-- All prefix fragments use the same registers and memory. -/
def Execution (xs : List Local) (mem : Memory) (s : Registers) : Prop :=
  Entry (size xs) mem s ∧
    (∀ i, ∀ hi : i < xs.length,
      let c := allocation (offset xs i) xs[i].width
      c.Setting (allocLocal xs[i].width) [] mem s [] ∧
        RunIn mem (InRange s.pc c.size) 0 s s ∧ ¬ InRange s.pc c.size s.pc ∧
        ∃ v, erase xs[i] 0 [v] = token xs[i] ∧ c.Outcome (allocLocal xs[i].width) mem s s 0 [] 0 [v]) ∧
    (let c := reservation (size xs)
     let u : Registers := ⟨s.pc+2, s.fp+size xs, s.fp⟩
     c.Setting nothing [] mem s [] ∧ RunIn mem (InRange s.pc c.size) 1 s u ∧
       ¬ InRange s.pc c.size u.pc ∧ c.Outcome nothing mem s u 1 [] 0 [])

theorem progress (valid : Admitted xs) (entry : Entry (size xs) mem s) :
    Execution xs mem s := by
  have pc := entry.beyond
  have fresh := entry.fresh
  have fits := entry.fits
  refine ⟨entry, fun i hi => ?_, ?_⟩
  · have setting : (allocation (offset xs i) xs[i].width).Setting (allocLocal xs[i].width)
        [] mem s [] := by
      refine ⟨?_, by omega, by omega, ?_, rfl, rfl, ?_, entry.total⟩
      · intro _ h; cases h
      · simp [allocation, Compiled.size, codeSize, InRange, Exit.pc]
      · intro _ _ h; cases h
    obtain ⟨_, _, v, _, tokenOk, out⟩ := allocated xs[i] _ setting (.done _)
    exact ⟨setting, .done _, by simp [allocation, Compiled.size, codeSize, InRange], v, tokenOk, out⟩
  · let c := reservation (size xs)
    have setting : c.Setting nothing [] mem s [] := by
      refine ⟨entry.code, by omega, by omega, ?_, rfl, rfl, ?_, entry.total⟩
      · intro br h
        cases List.mem_singleton.mp h
        change ¬ InRange s.pc 2 (s.pc+2)
        unfold InRange
        omega
      · intro _ _ h; cases h
    let u : Registers := ⟨s.pc+2, s.fp+size xs, s.fp⟩
    have exit : ¬ InRange s.pc c.size u.pc := by
      change ¬ InRange s.pc 2 (s.pc+2)
      unfold InRange
      omega
    have run : RunIn mem (InRange s.pc c.size) 1 s u :=
      .step (by change InRange s.pc 2 s.pc; unfold InRange; omega) (advance entry valid.2.1) (.done _)
    exact ⟨setting, run, exit, (finalized valid.1 valid.2.1 fresh setting run exit).2⟩

/-- A concrete frame with one local's future contents chosen arbitrarily. -/
def image (k slot : Nat) (v : Sierra.Value) : Memory := fun a =>
  if a < 2 then some (Felt.ofInt ((wordsOf (reservation k).code)[a]?.getD 0))
  else if a < 16 + slot then some 0 else some (v[a-(16+slot)]?.getD 0)

theorem entry_image (valid : Admitted xs) (slot : Nat) (v : Sierra.Value) :
    Entry (size xs) (image (size xs) slot v) ⟨0, 16, 16⟩ := by
  refine ⟨rfl, by decide, ?_, ?_, ?_⟩
  · have := valid.2.1
    change 16 + size xs < 2^64
    omega
  · intro i hi
    have bound : i < 2 := hi
    simp [image, bound, List.getElem?_eq_getElem hi]
  · intro a
    unfold image
    repeat' split
    all_goals rfl

theorem realized (valid : Admitted xs) : ∃ mem s, Execution xs mem s :=
  ⟨_, _, progress valid (entry_image valid 0 [])⟩

/-- Any allowed future contents are compatible with a real execution
of the whole prefix. This is stronger than realizing the zero filler. -/
theorem arbitrary (valid : Admitted xs) (i : Nat) (hi : i < xs.length) (v : Sierra.Value)
    (width : v.length = xs[i].width) :
    ∃ mem s, Execution xs mem s ∧
      (localCells (offset xs i) xs[i].width).eval mem s = some v := by
  let slot := offset xs i
  let read := fun (j : Nat) => v[j]?.getD (0 : Felt)
  have values : (List.range xs[i].width).map read = v := by
    apply List.ext_getElem (by simp [width])
    intro j _ hj
    simp [read, List.getElem?_eq_getElem hj]
  have fetch : CellExpr.eval (image (size xs) slot v) ⟨0, 16, 16⟩ ∘
      (fun j : Nat => CellExpr.deref ⟨.fp, (slot : Int) + j⟩) = fun j => pure (read j) := by
    funext j
    simp only [CellExpr.eval, CellRef.read, CellRef.addr, Registers.base, Function.comp_apply]
    rw [addr_eq (by omega)]
    have eq : ((16 : Int) + (slot + (j : Int))).toNat = 16 + slot + j := by omega
    simp [eq, image, read, show ¬ 16 + slot + j < 2 by omega, show ¬ 16 + slot + j < 16 + slot by omega]
  refine ⟨_, _, progress valid (entry_image valid slot v), ?_⟩
  rw [RefExpr.eval, localCells, List.mapM_map]
  change List.mapM (CellExpr.eval (image (size xs) slot v) ⟨0, 16, 16⟩ ∘
    (fun j : Nat => CellExpr.deref ⟨.fp, (slot : Int) + j⟩)) _ = _
  rw [fetch, List.mapM_pure, values]
  rfl

end HairyCairoSpec.Refine.MathFrame
