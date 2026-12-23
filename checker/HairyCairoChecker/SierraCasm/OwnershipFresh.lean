import HairyCairoChecker.SierraCasm.Allocator
import HairyCairoSpec.Refine.OwnershipFresh

/-! # Write-site freshness for a checked program

`HairyCairoSpec.Refine.Ownership.block_fresh` and its corollaries prove that
the stores of `into_box` and `array_append` are first accesses at their
write sites. This file ties them to the statements of a checked program.

* `boxOk` is a decidable check on the artifact. For every `into_box<nc>`
  statement the registry builds, the artifact's allocation sites list the
  hint `AllocConstantSize { size: nc, dst: [ap + 0] }` at the statement's
  first word, and the bytecode at that word is exactly the code the registry
  built (`slice`).
* `box_fresh`: for a program that passes `boxOk`, under the allocator
  contract with the layout derived from the relocation, every step at the
  first word of a nonempty `into_box` statement is followed by stores that
  are each the first access of their cell `P + j`, where `P` is the hint's
  pointer. `program_box_fresh` is the same for the live run of
  `Automatic.Run`. Neither is defined in terms of `realize`.
* `array_append` has no such theorem from the contract alone: its stores are
  fresh under the contract and `AppendProvenance`
  (`AllocatorContract.append_fresh`), which is an open premise.

Non-vacuity: `demo_box_fresh` runs the registry's real two-cell `into_box`
code under a decided contract and derives `HeapFirst` for its second store
from `intoBox_fresh`. `demo_append_fresh` does the same for `array_append`
under `AppendProvenance`, and `demo_append_stale` is the negative control:
provenance fails, under the contract, for an append whose first cell an
earlier step read.
-/

namespace HairyCairoChecker.V1.Fresh

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoSpec.Trust HairyCairoChecker.V1.Own HairyCairoChecker.V1.Alloc

/-! ## The bytecode at a statement -/

/-- The words `L` appear in `ws` from offset `o`. -/
def slice (ws : List Int) (o : Nat) (L : List Int) : Bool := (ws.drop o).take L.length == L

theorem loaded_slice {m : Memory} {base : Nat} {ws : List Int} (hl : Loaded m base ws) {o : Nat}
    {L : List Int} (h : slice ws o L = true) : Loaded m (base + o) L := by
  simp only [slice, beq_iff_eq] at h
  intro k hk
  have hk' : k < ((ws.drop o).take L.length).length := by rw [h]; exact hk
  have idx : o + k < ws.length := by simp at hk'; omega
  have e : L[k] = ws[o + k] := by
    have := List.getElem_take (xs := ws.drop o) (j := L.length) (i := k) (h := hk')
    simp only [h] at this
    rw [this, List.getElem_drop]
  rw [e, Nat.add_assoc]
  exact hl (o + k) idx

/-! ## The `into_box` statements of a program -/

/-- Every `into_box` statement has its code at its word, and its allocation hint
among `sites`. A box of a zero-size value has no hint: its pointer is the
constant 1, and its code must have no pointer operand. -/
def boxOk (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (sites : List AllocSite) : Bool :=
  (List.range p.stmts.size).all fun i =>
    match instAt p c cert md i, compAt p c cert md envs i with
    | some (.intoBox nc, _, _), some comp =>
      (if nc = 0 then comp.code.all fun ins => ins.through.isNone && ins.valid
        else sites.contains ⟨pcOfCert cert i, tmp 0, some nc⟩) &&
        slice c.bytecode.toList (pcOfCert cert i) (wordsOf comp.code)
    | some (.intoBox _, _, _), none => false
    | _, _ => true

theorem compAt_intoBox {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}
    {i nc : Nat} {args : List Nat} {brs : List SBranch} {comp : Compiled}
    (hi : instAt p c cert md i = some (.intoBox nc, args, brs))
    (hc : compAt p c cert md envs i = some comp) : ∃ r, intoBoxImpl nc [r] = some comp := by
  simp only [compAt, hi, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hc
  obtain ⟨_, _, ins, _, b⟩ := hc
  rw [build_intoBox] at b
  match ins, b with
  | [r], b => exact ⟨r, b⟩
  | [], b => simp [intoBoxImpl] at b
  | _ :: _ :: _, b => simp [intoBoxImpl] at b

/-- **`into_box` stores are fresh in every run of a checked program.** -/
theorem box_fresh {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}
    {sites : List AllocSite} {makers : List Nat} (ok : boxOk p c cert md envs sites = true) {m : Memory} {base : Nat}
    (hl : Loaded m base c.bytecode.toList) {R : Relocation} {allocs : List Allocation}
    {tr : Nat → Registers} {n : Nat}
    (hc : AllocatorContract R base c.bytecode.toList sites makers m tr n allocs) (tr_ok : Trace m n tr)
    {i nc : Nat} {args : List Nat} {brs : List SBranch} {comp : Compiled} (hi : i < p.stmts.size)
    (inst : instAt p c cert md i = some (.intoBox nc, args, brs))
    (hcomp : compAt p c cert md envs i = some comp) (pos : 0 < nc) {k₀ : Nat} (hk : k₀ < n)
    (pc : (tr k₀).pc = base + pcOfCert cert i) :
    ∃ P : Felt, (tmp 0).read m (tr k₀) = some P ∧
      ∀ j, j < nc → k₀ + j < n →
        HeapFirst m tr n (R.layout c.bytecode.toList (tr 0).fp) (P.val + j) (k₀ + j) := by
  have row := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simp only [inst, hcomp, Nat.pos_iff_ne_zero.mp pos, ↓reduceIte, Bool.and_eq_true,
    List.contains_iff_mem] at row
  obtain ⟨site, sl⟩ := row
  obtain ⟨r, built⟩ := compAt_intoBox inst hcomp
  have hl' : Loaded m (tr k₀).pc (wordsOf comp.code) := pc ▸ loaded_slice hl sl
  exact hc.intoBox_fresh tr_ok built pos site hk pc hl'

/-- **A box of a zero-size value touches no heap cell.** Every step at an
instruction of the statement reads cells below the floor only. -/
theorem box_empty {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}
    {sites : List AllocSite} (ok : boxOk p c cert md envs sites = true) {m : Memory} {base : Nat}
    (hl : Loaded m base c.bytecode.toList) {Lay : Layout} {tr : Nat → Registers} {n : Nat}
    (seg : SegHyp m tr n Lay) {i : Nat} {args : List Nat} {brs : List SBranch} {comp : Compiled}
    (hi : i < p.stmts.size) (inst : instAt p c cert md i = some (.intoBox 0, args, brs))
    (hcomp : compAt p c cert md envs i = some comp) {j k : Nat} (hj : j < comp.code.length) (hk : k < n)
    (pc : (tr k).pc = base + (pcOfCert cert i + codeSize (comp.code.take j))) {cell : Nat}
    (acc : Accesses m (tr k) cell) : cell < Lay.floor := by
  have row := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simp only [inst, hcomp, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at row
  obtain ⟨plain, sl⟩ := row
  obtain ⟨none, valid⟩ := plain _ (List.getElem_mem hj)
  have hl' : Loaded m (tr k).pc comp.code[j].words := by
    rw [pc, ← Nat.add_assoc]
    exact loaded_at (loaded_slice hl sl) j hj
  rcases Accesses.of_instr hl' valid acc with d | th
  · exact seg.ordered.below (seg.direct_runner hk d)
  · rw [Instr.throughCell_none (Option.isNone_iff_eq_none.mp none)] at th; contradiction

/-- **The same for the live run of the backend theorem.** -/
theorem program_box_fresh {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    {sites : List AllocSite} {makers : List Nat} (ok : boxOk p c cert md r.envs sites = true) {f : SFunc}
    {args : List Sierra.Value} {m : Memory} {base : Nat} {s₀ t : Registers}
    (run : Automatic.Run p c cert md r f args m base s₀ t) :
    ∃ N, ∃ tr : Nat → Registers, tr 0 = s₀ ∧ tr N = t ∧ Trace m N tr ∧
      ∀ R allocs, AllocatorContract R base c.bytecode.toList sites makers m tr N allocs →
        ∀ i nc as brs comp, i < p.stmts.size → instAt p c cert md i = some (.intoBox nc, as, brs) →
          compAt p c cert md r.envs i = some comp → 0 < nc →
          ∀ k₀, k₀ < N → (tr k₀).pc = base + pcOfCert cert i →
            ∃ P : Felt, (tmp 0).read m (tr k₀) = some P ∧
              ∀ j, j < nc → k₀ + j < N →
                HeapFirst m tr N (R.layout c.bytecode.toList s₀.fp) (P.val + j) (k₀ + j) := by
  obtain ⟨_, N, hr, _, _⟩ := run.trace
  obtain ⟨tr, h0, hn, ht, _⟩ := RunS.trace hr
  refine ⟨N, tr, h0, hn, ht, fun R allocs hc i nc as brs comp hi inst hcomp pos k₀ hk pc => ?_⟩
  have := box_fresh ok run.loaded hc ht hi inst hcomp pos hk pc
  rwa [h0] at this

/-! ## Non-vacuity: the registry's two-cell `into_box` -/

/-- The boxed value `[fp+0], [fp+1]`. -/
def demoBoxIn : RefExpr := [.deref ⟨.fp, 0⟩, .deref ⟨.fp, 1⟩]

/-- `[fp+0] = [[ap+0]+0], ap++` and `[fp+1] = [[ap-1]+1]`. -/
def demoBoxCode : List Instr :=
  [⟨.assertEq ⟨.fp, 0⟩ (.doubleDeref ⟨.ap, 0⟩ 0), true⟩, ⟨.assertEq ⟨.fp, 1⟩ (.doubleDeref ⟨.ap, -1⟩ 1), false⟩]

theorem demoBox_built : (intoBoxImpl 2 [demoBoxIn]).map (·.code) = some demoBoxCode := by decide

/-- The image of the demo box code. -/
def demoBoxImage : List Int := wordsOf demoBoxCode

/-- Code at 0 and 1; the value `7, 9` at `fp = 8`; the hint's pointer 100 at
`ap = 10`; the heap cells 100 and 101 receive the value. -/
def demoBoxMemory : Memory := fun j =>
  match j with
  | 0 => some (Felt.ofInt (demoBoxImage[0]!))
  | 1 => some (Felt.ofInt (demoBoxImage[1]!))
  | 8 => some 7
  | 9 => some 9
  | 10 => some 100
  | 100 => some 7
  | 101 => some 9
  | _ => none

/-- Two steps: the first store increments `ap`. -/
def demoBoxStates : List Registers := [⟨0, 10, 8⟩, ⟨1, 11, 8⟩, ⟨2, 11, 8⟩]

/-- The `AllocConstantSize { size: 2, dst: [ap + 0] }` hint at word 0. -/
def demoBoxSites : List AllocSite := [⟨0, tmp 0, some 2⟩]

theorem demo_box_contractB :
    contractB demoReloc 0 demoBoxImage demoBoxSites [] demoBoxMemory demoBoxStates 2 demoAllocs = true := by
  decide

/-- **Non-vacuity of `intoBox_fresh`.** Under the decided contract, the second
store of the registry's `into_box` code is the first access of cell 101, with
the hint's pointer 100 in `[ap]` at entry. -/
theorem demo_box_fresh :
    HeapFirst demoBoxMemory (traceOf demoBoxStates) 2 (demoReloc.layout demoBoxImage 8) 101 1 := by
  have hc := contractB_sound demo_box_contractB
  have ht : Trace demoBoxMemory 2 (traceOf demoBoxStates) := fun j hj => by
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> exact stepB_sound (by decide)
  obtain ⟨c, built, code⟩ := Option.map_eq_some_iff.mp demoBox_built
  have hl : Loaded demoBoxMemory (traceOf demoBoxStates 0).pc (wordsOf c.code) := by
    rw [code]; show Loaded demoBoxMemory 0 demoBoxImage; unfold Loaded; decide
  obtain ⟨P, hp, fresh⟩ := hc.intoBox_fresh ht built (by decide) (off := 0) (by simp [demoBoxSites])
    (by decide) rfl hl
  have e : P = 100 := by
    have : (tmp 0).read demoBoxMemory (traceOf demoBoxStates 0) = some 100 := rfl
    rw [this] at hp; exact (Option.some.inj hp).symm
  subst e
  exact fresh 1 (by decide) (by decide)

/-! ## `array_append` under provenance -/

/-- The demo append's end pointer 100 is in the allocation made at step 0. -/
theorem demo_provenance :
    AppendProvenance demoAllocs demoAppendMemory (traceOf demoAppendStates) 0 100 2 :=
  ⟨⟨⟨0, ⟨100, 102⟩⟩, by simp [demoAllocs], Nat.le_refl _,
    fun j hj => by
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> decide,
    fun k h1 h2 => absurd h2 (by omega)⟩⟩

/-- **Non-vacuity of `append_fresh`.** Under the decided contract and
`AppendProvenance`, the second store of the registry's `array_append` code is
the first access of cell 101. -/
theorem demo_append_fresh :
    HeapFirst demoAppendMemory (traceOf demoAppendStates) 2 (demoReloc.layout demoImage 8) 101 1 := by
  have hc := contractB_sound demo_contractB
  have ht : Trace demoAppendMemory 2 (traceOf demoAppendStates) := fun j hj => by
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> exact stepB_sound (by decide)
  have hl : Loaded demoAppendMemory (traceOf demoAppendStates 0).pc (wordsOf demoAppend.code) := by
    show Loaded demoAppendMemory 0 (wordsOf demoAppend.code); unfold Loaded; decide
  have hp : CellRef.read demoAppendMemory (traceOf demoAppendStates 0) ⟨.fp, 1⟩ = some 100 := rfl
  have e1 : (100 : Felt).val + 0 = 100 := by decide
  have e2 : demoAppend.code.length = 2 := rfl
  have prov : AppendProvenance demoAllocs demoAppendMemory (traceOf demoAppendStates) 0
      ((100 : Felt).val + 0) demoAppend.code.length := by
    rw [e1, e2]; exact demo_provenance
  have := hc.append_fresh ht (es := .deref ⟨.fp, 0⟩) (ee := .deref ⟨.fp, 1⟩)
    (elem := [.deref ⟨.ap, 0⟩, .deref ⟨.ap, 1⟩]) (ke := 0) demoAppend_built (by decide) hl hp
    prov (j := 1) (by decide) (by decide) (by decide)
  have e3 : (100 : Felt).val + (0 + 1) = 101 := by decide
  rw [e3] at this
  exact this

/-- **Negative control.** Under the contract, no provenance holds for an
append at step 1 that stores from cell 100, because step 0 already read it. -/
theorem demo_append_stale :
    ¬AppendProvenance demoAllocs demoAppendMemory (traceOf demoAppendStates) 1 100 1 :=
  AppendProvenance.not_of_read (contractB_sound demo_contractB) (by decide) (k := 0) (by decide)
    (accessesB_sound (by decide))

end HairyCairoChecker.V1.Fresh
