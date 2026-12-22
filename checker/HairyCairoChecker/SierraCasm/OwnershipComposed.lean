import HairyCairoChecker.SierraCasm.OwnershipFresh
import HairyCairoSpec.Refine.OwnershipComposed

/-! # Append ownership on a concrete composed run

`HairyCairoSpec.Refine.OwnershipComposed` proves that every `array_append` a
checked program reaches stores to fresh cells. This file shows that its
premises can hold together, on a real trace, and that dropping them is
refused.

`demoProg` creates an array, appends to it twice in a loop whose head joins
the entry and the back edge, and passes it to a function that appends once
more and returns it. `demoCode` is CASM for it, with the registry's code at
`array_new` and at both `array_append`s, and `demoStates` is a 21-step VM run
of that code. The trace, the allocator contract and the segment provenance
are decided, not assumed.

* `demo_loop_fresh`, `demo_call_fresh`: the store of the second iteration and
  the store inside the callee are first accesses, both from
  `Reach.append_fresh`.
* `demo_returned`: after the return the caller owns the array of three
  elements.

Negative controls: `refuse_*` (a stale descriptor, a double use, a lost
array, a disagreeing join and an append through a snapshot fail
`Prog.check`), `demo_stale` (the right before an append is dead after it) and
`demo_escape` (a store outside the derived segment violates
`SegmentProvenance`).

`quietB` and `provenanceB` decide `Quiet` and, for a run with one allocation,
`SegmentProvenance`. They read a concrete trace, so they serve these controls
and are not a check on artifacts.
-/

namespace HairyCairoChecker.V1.Composed

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoSpec.Refine.Ownership.Composed HairyCairoSpec.Trust
open HairyCairoChecker.V1.Own HairyCairoChecker.V1.Alloc

/-! ## Deciding `Quiet` and `SegmentProvenance` on a concrete trace -/

/-- The cell a step reads through a pointer, if its second operand is one. -/
def pointerCell (m : Memory) (s : Registers) : Option Nat := do
  let w ← m s.pc
  let i ← decode w.val
  let a ← addr (s.base i.op0Register) i.off1.val
  let y ← m a
  if i.op1Addr = .op0 then addr y.val i.off2.val else none

theorem pointerCell_complete {m : Memory} {s : Registers} {c : Nat} (h : Accesses m s c) :
    c ∈ directCells m s ++ (pointerCell m s).toList := by
  rcases h.direct_or_deref with d | ⟨w, i, a, y, hw, hi, e, ha, hy, hc⟩
  · exact List.mem_append_left _ (directCells_complete d)
  · refine List.mem_append_right _ ?_
    simp [pointerCell, hw, hi, ha, hy, hc, e]

theorem pointerCell_through {m : Memory} {s t : Registers} (h : Casm.Step m s t) {ins : Instr}
    (hl : Loaded m s.pc ins.words) (hv : ins.valid = true) {c : Nat}
    (hc : ins.throughCell m s = some c) : pointerCell m s = some c := by
  cases ht : ins.through with
  | none => rw [Instr.throughCell_none ht] at hc; contradiction
  | some pk =>
    obtain ⟨p, k⟩ := pk
    cases h with
    | mk fetch dec hx dstAddr op0Addr dstVal op0Val op1Addr op1Val resDef asserts hpc hap hfp =>
      rename_i w i o dstA op0A op1A
      have hi := fetch_decode hl fetch dec
      subst hi
      obtain ⟨e, hreg, h1, h2, m1, m2⟩ := Instr.repr_through ht
      have ok := Instr.offsetOk_of_valid hv
      have ha := op0Addr
      rw [hreg, h1, Offset.val_ofInt (ok _ m1)] at ha
      have hr : p.read m s = some o.op0 := by simp [CellRef.read, CellRef.addr, ha, op0Val]
      rw [Instr.throughCell_some ht hr] at hc
      simp [pointerCell, fetch, dec, op0Addr, op0Val, e, h2, Offset.val_ofInt (ok _ m2), hc]

/-- Decides `Quiet`. -/
def quietB (H : Heap) (k₀ k₁ : Nat) : Bool :=
  decide (k₀ ≤ k₁) && decide (k₁ ≤ H.n) && (List.range k₁).all fun j => decide (j < k₀) ||
    (directCells H.mem (H.tr j) ++ (pointerCell H.mem (H.tr j)).toList).all fun c =>
      decide (c < H.floor) || (List.range j).any (fun i => accessesB H.mem (H.tr i) c)

theorem quietB_sound {H : Heap} {k₀ k₁ : Nat} (h : quietB H k₀ k₁ = true) : Quiet H k₀ k₁ := by
  simp only [quietB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, List.any_eq_true] at h
  obtain ⟨⟨le, bound⟩, h⟩ := h
  refine ⟨le, bound, fun j lo hi c acc => ?_⟩
  rcases h j hi with early | h
  · omega
  · rcases h c (pointerCell_complete acc) with low | ⟨i, lt, acc'⟩
    · exact .inl (.inl low)
    · exact .inl (.inr ⟨i, lt, accessesB_sound acc'⟩)

/-- Every cell read through a pointer lies in every allocation. With one
allocation this implies its segment provenance. -/
def provenanceB (H : Heap) : Bool :=
  (List.range H.n).all fun k => (pointerCell H.mem (H.tr k)).toList.all fun c =>
    H.allocs.all fun a => a.seg.has c

theorem provenanceB_sound {H : Heap} (tr_ok : Trace H.mem H.n H.tr) (h : provenanceB H = true) :
    SegmentProvenance H.base H.sites H.mem H.tr H.n H.allocs := by
  intro k ins ex b off _ i p c _ _ hc hi
  have row := List.all_eq_true.mp h k (List.mem_range.mpr ex.1)
  rw [pointerCell_through (tr_ok k ex.1) ex.2.1 ex.2.2 hc] at row
  exact List.all_eq_true.mp (List.all_eq_true.mp row c (by simp)) _ (List.getElem_mem hi)

/-! ## The program -/

/-- `felt252`. -/
def feltS : Shape := .word 1

/-- `Array<felt252>`. -/
def arrS : Shape := .array feltS

/-- `fn main(x) { a = []; loop { a.append(x); if !c { break } }; a = g(a); a }`
and `fn g(a) { a.append(7); a }`. Variables: `0` the array, `1` `x`, `2` a
copy of `x`, `3` the condition; `4` the callee's array, `5` its element. -/
def demoStmts : List Stmt :=
  [ .invoke (.new feltS) [] [⟨1, [0]⟩],
    .invoke (.flow (.keep [arrS])) [0] [⟨2, [0]⟩],
    .invoke (.flow (.dup feltS rfl)) [1] [⟨3, [1, 2]⟩],
    .invoke (.append feltS) [0, 2] [⟨4, [0]⟩],
    .invoke (.flow (.plain [] [[1]])) [] [⟨5, [3]⟩],
    .invoke (.flow (.keep [arrS])) [0] [⟨6, [0]⟩],
    .invoke (.flow (.plain [feltS] [[], []])) [3] [⟨7, []⟩, ⟨2, []⟩],
    .call 1 [0] ⟨8, [0]⟩,
    .invoke (.flow (.plain [feltS] [[]])) [1] [⟨9, []⟩],
    .ret [0],
    .invoke (.flow (.plain [] [[1]])) [] [⟨11, [5]⟩],
    .invoke (.append feltS) [4, 5] [⟨12, [4]⟩],
    .invoke (.flow (.keep [arrS])) [4] [⟨13, [4]⟩],
    .ret [4] ]

/-- `main`. -/
def demoMain : Fn := ⟨0, [(1, feltS)], [arrS]⟩

/-- `g`. -/
def demoCallee : Fn := ⟨10, [(4, arrS)], [arrS]⟩

/-- The environments. Statement 2 is the loop head: 1 and 6 both lead to it. -/
def demoCtx : List (Option Ctx) :=
  [ [(1, feltS)], [(0, arrS), (1, feltS)], [(0, arrS), (1, feltS)],
    [(0, arrS), (1, feltS), (2, feltS)], [(0, arrS), (1, feltS)],
    [(0, arrS), (1, feltS), (3, feltS)], [(0, arrS), (1, feltS), (3, feltS)],
    [(0, arrS), (1, feltS)], [(0, arrS), (1, feltS)], [(0, arrS)],
    [(4, arrS)], [(4, arrS), (5, feltS)], [(4, arrS)], [(4, arrS)] ].map fun env => some ⟨[arrS], env⟩

/-- The program. -/
def demoProg : Prog := ⟨demoStmts, [demoMain, demoCallee], demoCtx⟩

theorem demo_check : demoProg.check = true := by decide

/-! ## Its code and its run -/

/-- The registry's code for the loop's append: `[fp-3] = [[ap-1] + 0]`. -/
def loopAppend : List Instr := [⟨.assertEq ⟨.fp, -3⟩ (.doubleDeref ⟨.ap, -1⟩ 0), false⟩]

/-- The registry's code for the callee's append: `[ap-1] = [[fp-3] + 0]`. -/
def calleeAppend : List Instr := [⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref ⟨.fp, -3⟩ 0), false⟩]

/-- `main` at words 0 to 16, `g` from word 17. -/
def demoCode : List Instr :=
  [ arrayNewInstr,
    ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, -1⟩), true⟩,
    ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, -2⟩), true⟩ ] ++ loopAppend ++
  [ ⟨.addAp (.imm 1), false⟩,
    ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, -3⟩), true⟩,
    ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.ap, -3⟩ (.imm 1)), true⟩,
    ⟨.jnz (.imm (-6)) ⟨.ap, -3⟩, false⟩,
    ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, -2⟩), true⟩,
    ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, -2⟩), true⟩,
    ⟨.call (.imm 3) true, false⟩,
    ⟨.ret, false⟩,
    ⟨.assertEq ⟨.ap, 0⟩ (.imm 7), true⟩ ] ++ calleeAppend ++
  [ ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.fp, -4⟩), true⟩,
    ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.fp, -3⟩ (.imm 1)), true⟩,
    ⟨.ret, false⟩ ]

/-- The bytecode. -/
def runImage : List Int := wordsOf demoCode

/-- The execution segment from cell 27 and the array's segment from cell 100. -/
def runCells : List (Nat × Felt) :=
  [ (27, 5), (28, 0), (29, 0), (30, 100), (31, 100), (32, 100), (33, 1), (34, 100), (35, 101), (36, 0),
    (37, 100), (38, 102), (39, 100), (40, 102), (41, 30), (42, 16), (43, 7), (44, 100), (45, 103),
    (100, 5), (101, 5), (102, 7) ]

/-- The memory of the run. -/
def runMemory : Memory := fun j => if j < 24 then runImage[j]?.map Felt.ofInt else runCells.lookup j

/-- The states of the run: `pc`, `ap`, `fp`. -/
def runStates : List Registers :=
  [ ⟨0, 30, 30⟩, ⟨2, 31, 30⟩, ⟨3, 32, 30⟩, ⟨4, 33, 30⟩, ⟨5, 33, 30⟩, ⟨7, 34, 30⟩, ⟨8, 35, 30⟩,
    ⟨10, 36, 30⟩, ⟨4, 36, 30⟩, ⟨5, 36, 30⟩, ⟨7, 37, 30⟩, ⟨8, 38, 30⟩, ⟨10, 39, 30⟩, ⟨12, 39, 30⟩,
    ⟨13, 40, 30⟩, ⟨14, 41, 30⟩, ⟨17, 43, 43⟩, ⟨19, 44, 43⟩, ⟨20, 44, 43⟩, ⟨21, 45, 43⟩, ⟨23, 46, 43⟩,
    ⟨16, 46, 30⟩ ]

/-- Program `[0, 24)`, execution `[24, 64)`: heap from 64. -/
def runReloc : Relocation := ⟨0, 24, 40, [], []⟩

/-- The run, with the segment `[100, 104)` allocated at step 0: three elements
and one spare cell. -/
def run : Heap :=
  ⟨runReloc, 0, runImage, [⟨0, ⟨.ap, 0⟩, none⟩], [], runMemory, traceOf runStates, 21, [⟨0, ⟨100, 104⟩⟩]⟩

/-- Every step is a VM step. -/
def traceB (m : Memory) (tr : Nat → Registers) (n : Nat) : Bool :=
  (List.range n).all fun k => stepB m (tr k) (tr (k + 1))

theorem traceB_sound {m : Memory} {tr : Nat → Registers} {n : Nat} (h : traceB m tr n = true) :
    Trace m n tr := fun k hk => stepB_sound (List.all_eq_true.mp h k (List.mem_range.mpr hk))

/-- No step uses a `blake2s` extension. -/
def plainB (H : Heap) : Bool :=
  (List.range H.n).all fun k => match (H.mem (H.tr k).pc).bind fun w => decode w.val with
    | some i => decide (i.opcodeExtension = .stone) || decide (i.opcodeExtension = .qm31)
    | none => true

theorem plainB_sound {H : Heap} (h : plainB H = true) : ∀ k, k < H.n → ∀ w i,
    H.mem (H.tr k).pc = some w → decode w.val = some i →
      i.opcodeExtension = .stone ∨ i.opcodeExtension = .qm31 := by
  intro k hk w i hw hi
  have := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simpa [hw, hi] using this

set_option maxRecDepth 8000 in
theorem run_trace : traceB run.mem run.tr run.n = true := by decide

set_option maxRecDepth 8000 in
theorem run_contract : contractB runReloc 0 runImage run.sites run.makers runMemory runStates 21 run.allocs = true := by
  decide

set_option maxRecDepth 8000 in
theorem run_provenance : provenanceB run = true := by decide

set_option maxRecDepth 8000 in
theorem run_plain : plainB run = true := by decide

/-- **The premises hold together.** -/
theorem run_valid : run.Valid :=
  ⟨traceB_sound run_trace, contractB_sound run_contract,
    provenanceB_sound (traceB_sound run_trace) run_provenance, plainB_sound run_plain⟩

/-! ## The composed execution -/

/-- The cell a word's provenance is read from. -/
def cellOf : CellExpr → Option CellRef
  | .deref c | .binOp .add c (.imm _) => some c
  | _ => none

/-- A word moved from cell `a` to cell `b`. -/
theorem word_le {s s' : Registers} {e e' : CellExpr} {c c' : CellRef} {a b : Nat}
    (he : cellOf e = some c) (he' : cellOf e' = some c') (ha : c.addr s = some a)
    (hb : c'.addr s' = some b) (val : (e'.eval run.mem s').getD 0 = (e.eval run.mem s).getD 0)
    (move : ∀ i, run.Derives i a → run.Derives i b) : (exprWord run s e).Le (exprWord run s' e') := by
  have open_ : ∀ {e : CellExpr} {c : CellRef} {s : Registers} {i : Nat}, cellOf e = some c →
      (exprOwner run s e i ↔ ∃ p, c.addr s = some p ∧ run.Derives i p) := by
    intro e c s i h
    unfold cellOf at h
    split at h <;> cases h <;> exact Iff.rfl
  refine ⟨val, fun i o => ?_⟩
  obtain ⟨p, hp, d⟩ := (open_ he).mp o
  rw [ha] at hp
  cases hp
  exact (open_ he').mpr ⟨b, hb, move i d⟩

theorem one_le {w w' : Word} (h : w.Le w') : Les [w] [w'] := .cons h .nil

theorem two_le {w w' x x' : Word} (h : w.Le w') (g : x.Le x') : Les [w, x] [w', x'] := .cons h (one_le g)

/-- Bind variable `x`. -/
def bind (v : Vals) (x : Nat) (w : List Word) : Vals := fun y => if y = x then w else v y

theorem bind_keeps (v : Vals) (x : Nat) (w : List Word) : Keeps v (bind v x w) [x] := by
  intro y hy
  have : y ≠ x := by simpa using hy
  simp only [bind, this, ite_false]
  exact Les.refl _

/-- A copy or an offset executed at step `k`. -/
theorem moved {k a b : Nat} {ins : Instr} (lt : k < run.n)
    (code : Loaded run.mem (run.tr k).pc ins.words) (valid : ins.valid = true)
    (h : ins.copies run.mem (run.tr k) = some (b, a) ∨ ins.offsets (run.tr k) = some (b, a)) (i : Nat)
    (d : run.Derives i a) : run.Derives i b :=
  h.elim (fun h => .copy ⟨lt, code, valid⟩ h d) (fun h => .offset ⟨lt, code, valid⟩ h d)

/-- The array in the two cells below `ap` at step `k`. -/
def topArray (k : Nat) : List Word := refWords run (run.tr k) [.deref ⟨.ap, -2⟩, .deref ⟨.ap, -1⟩]

/-- `x`, at step `k`. -/
def paramX (k : Nat) : List Word := refWords run (run.tr k) [.deref ⟨.fp, -3⟩]

/-- The start: `x` holds 5 and there is no array. -/
def runStart : Config := ⟨0, 0, bind (fun _ => []) 1 (paramX 0), []⟩

theorem run_start : Start demoProg run demoMain runStart :=
  ⟨by simp [demoProg], rfl, rfl, [], [], rfl, ⟨rfl, rfl⟩, rfl⟩

/-- `array_new` and the move into the loop's variables. -/
theorem reach_head : ∃ v, Reach demoProg run runStart ⟨3, 2, v, []⟩ ∧ v 0 = topArray 3 ∧ v 1 = paramX 0 := by
  have new : NewSite run 0 := ⟨by decide, ⟨_, List.mem_singleton.mpr rfl, rfl, rfl, rfl⟩,
    by unfold Loaded; decide, by decide⟩
  refine ⟨bind (bind runStart.vals 0 (refWords run (run.tr 1) newOut)) 0 (topArray 3),
    .tail (.tail .refl (.new (x := 0) rfl new rfl (bind_keeps _ _ _)))
      (.flow (b := 0) (t := ⟨2, [0]⟩) rfl rfl (quietB_sound (by decide)) ?_ (bind_keeps _ _ _)), rfl, rfl⟩
  refine .cons (two_le ?_ ?_) .nil
  · exact word_le (a := 30) (b := 31) rfl rfl (by decide) (by decide) (by decide)
      (moved (k := 1) (ins := ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, -1⟩), true⟩) (by decide)
        (by unfold Loaded; decide) (by decide) (.inl (by decide)))
  · exact word_le (a := 30) (b := 32) rfl rfl (by decide) (by decide) (by decide)
      (moved (k := 2) (ins := ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, -2⟩), true⟩) (by decide)
        (by unfold Loaded; decide) (by decide) (.inl (by decide)))

/-- What the registry builds for the loop's append. -/
def loopBuilt : Compiled :=
  ⟨loopAppend, [⟨.fallthrough, 0, 1, [[.deref ⟨.ap, -2⟩, .binOp .add ⟨.ap, -1⟩ (.imm 1)]]⟩], 0, none⟩

/-- What the registry builds for the callee's append. -/
def calleeBuilt : Compiled :=
  ⟨calleeAppend, [⟨.fallthrough, 0, 1, [[.deref ⟨.fp, -4⟩, .binOp .add ⟨.fp, -3⟩ (.imm 1)]]⟩], 0, none⟩

/-- The end pointer an iteration appends at. -/
def loopEnd (k : Nat) : Felt := if k = 3 then 100 else 101

/-- The loop's append, at the head's state in either iteration. -/
theorem loop_site {k : Nat} (hk : k = 3 ∨ k = 8) {v : Vals} (h0 : Les (v 0) (topArray k))
    (h1 : v 1 = paramX 0) : AppendSite run k (v 0) (v 1) (.deref ⟨.ap, -2⟩) (.deref ⟨.ap, -1⟩)
      [.deref ⟨.fp, -3⟩] loopBuilt ⟨.ap, -1⟩ 0 (loopEnd k) := by
  refine ⟨by decide, rfl, ?_, ?_, h0, ?_⟩
  · rcases hk with rfl | rfl <;> (unfold Loaded; decide)
  · rcases hk with rfl | rfl <;> decide
  · rw [h1]
    refine one_le ?_
    rcases hk with rfl | rfl <;>
      exact word_le (a := 27) (b := 27) rfl rfl (by decide) (by decide) (by decide) fun _ d => d

/-- The copy of `x`, then the append's configuration. -/
theorem reach_append {k : Nat} (hk : k = 3 ∨ k = 8) {v : Vals}
    (r : Reach demoProg run runStart ⟨k, 2, v, []⟩) :
    Reach demoProg run runStart ⟨k, 3, bind v 2 (v 1), []⟩ := by
  refine .tail r (.flow (b := 0) (t := ⟨3, [1, 2]⟩) rfl rfl ?_
    ⟨v 1, v 1, v 1, rfl, rfl, .refl _, .refl _⟩ fun y hy => ?_)
  · rcases hk with rfl | rfl <;> exact quietB_sound (by decide)
  · exact bind_keeps v 2 _ y (by simp at hy ⊢; exact hy.2)

/-- **One turn of the loop.** From the head at step 3 or 8, the body reaches
the branch five steps later: back to the head, or out of the loop. -/
theorem turn {k : Nat} (hk : k = 3 ∨ k = 8) {v : Vals} (r : Reach demoProg run runStart ⟨k, 2, v, []⟩)
    (h0 : Les (v 0) (topArray k)) (h1 : v 1 = paramX 0) :
    ∃ v', Reach demoProg run runStart ⟨k + 5, if k = 3 then 2 else 7, v', []⟩ ∧
      Les (v' 0) (topArray (k + 5)) ∧ v' 1 = paramX 0 := by
  let v₁ := bind v 2 (v 1)
  let grown := refWords run (run.tr (k + 1)) [.deref ⟨.ap, -2⟩, .binOp .add ⟨.ap, -1⟩ (.imm 1)]
  let v₂ := bind v₁ 0 grown
  let v₃ := bind v₂ 3 [⟨0, fun _ => False⟩]
  let v₄ := bind v₃ 0 (topArray (k + 5))
  have s₁ := reach_append hk r
  have site := loop_site hk h0 h1
  have s₂ : Reach demoProg run runStart ⟨k + 1, 4, v₂, []⟩ :=
    .tail s₁ (.append (x := 0) (c := loopBuilt) (out := [.deref ⟨.ap, -2⟩, .binOp .add ⟨.ap, -1⟩ (.imm 1)])
      rfl site (by rcases hk with rfl | rfl <;> decide) (List.mem_singleton.mpr rfl)
      (List.mem_singleton.mpr rfl) rfl (bind_keeps _ _ _))
  have s₃ : Reach demoProg run runStart ⟨k + 2, 5, v₃, []⟩ := by
    refine .tail s₂ (.flow (b := 0) (t := ⟨5, [3]⟩) rfl rfl ?_ ?_ (bind_keeps _ _ _))
    · rcases hk with rfl | rfl <;> exact quietB_sound (by decide)
    · intro ns e; cases e; rfl
  have s₄ : Reach demoProg run runStart ⟨k + 4, 6, v₄, []⟩ := by
    refine .tail s₃ (.flow (b := 0) (t := ⟨6, [0]⟩) rfl rfl ?_ ?_ (bind_keeps _ _ _))
    · rcases hk with rfl | rfl <;> exact quietB_sound (by decide)
    · refine .cons (two_le ?_ ?_) .nil
      · rcases hk with rfl | rfl
        · exact word_le (a := 31) (b := 34) rfl rfl (by decide) (by decide) (by decide)
            (moved (k := 5) (ins := ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, -3⟩), true⟩) (by decide)
              (by unfold Loaded; decide) (by decide) (.inl (by decide)))
        · exact word_le (a := 34) (b := 37) rfl rfl (by decide) (by decide) (by decide)
            (moved (k := 10) (ins := ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, -3⟩), true⟩) (by decide)
              (by unfold Loaded; decide) (by decide) (.inl (by decide)))
      · rcases hk with rfl | rfl
        · exact word_le (a := 32) (b := 35) rfl rfl (by decide) (by decide) (by decide)
            (moved (k := 6) (ins := ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.ap, -3⟩ (.imm 1)), true⟩) (by decide)
              (by unfold Loaded; decide) (by decide) (.inr (by decide)))
        · exact word_le (a := 35) (b := 38) rfl rfl (by decide) (by decide) (by decide)
            (moved (k := 11) (ins := ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.ap, -3⟩ (.imm 1)), true⟩) (by decide)
              (by unfold Loaded; decide) (by decide) (.inr (by decide)))
  refine ⟨v₄, ?_, .refl _, h1⟩
  rcases hk with rfl | rfl
  · exact .tail s₄ (.flow (b := 1) (t := ⟨2, []⟩) rfl rfl (quietB_sound (by decide))
      (fun ns e => by cases e; rfl) fun _ _ => .refl _)
  · exact .tail s₄ (.flow (b := 0) (t := ⟨7, []⟩) rfl rfl (quietB_sound (by decide))
      (fun ns e => by cases e; rfl) fun _ _ => .refl _)

/-- The loop's second append. -/
theorem reach_second : ∃ v, Reach demoProg run runStart ⟨8, 2, v, []⟩ ∧ Les (v 0) (topArray 8) ∧
    v 1 = paramX 0 := by
  obtain ⟨v, r, h0, h1⟩ := reach_head
  exact turn (.inl rfl) r (h0 ▸ .refl _) h1

/-- The array in the callee's parameters. -/
def paramArray (k : Nat) : List Word := refWords run (run.tr k) [.deref ⟨.fp, -4⟩, .deref ⟨.fp, -3⟩]

/-- The callee's append, with the caller suspended. -/
theorem reach_callee : ∃ v w, Reach demoProg run runStart ⟨17, 11, v, [⟨⟨8, [0]⟩, w⟩]⟩ ∧
    v 4 = paramArray 16 ∧ v 5 = refWords run (run.tr 17) [.deref ⟨.ap, -1⟩] := by
  obtain ⟨v, r, h0, h1⟩ := reach_second
  obtain ⟨w, r, h0, _⟩ := turn (.inr rfl) r h0 h1
  let v₁ := bind (fun _ => []) 4 (paramArray 16)
  refine ⟨bind v₁ 5 (refWords run (run.tr 17) [.deref ⟨.ap, -1⟩]), w, .tail (.tail r (.call (k' := 16)
    (vals' := v₁) (fn := demoCallee) rfl rfl (quietB_sound (by decide)) ?_))
    (.flow (b := 0) (t := ⟨11, [5]⟩) rfl rfl (quietB_sound (by decide)) (fun ns e => by cases e; rfl)
      (bind_keeps _ _ _)), rfl, rfl⟩
  have trans : ∀ {x y z : List Word}, Les x y → Les y z → Les x z := by
    intro x y z h g
    induction h generalizing z with
    | nil => exact g
    | cons w _ ih => cases g with
      | cons w' g => exact .cons ⟨w'.1.trans w.1, fun i o => w'.2 i (w.2 i o)⟩ (ih g)
  refine .cons (trans h0 (two_le ?_ ?_)) .nil
  · exact word_le (a := 37) (b := 39) rfl rfl (by decide) (by decide) (by decide)
      (moved (k := 13) (ins := ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, -2⟩), true⟩) (by decide)
        (by unfold Loaded; decide) (by decide) (.inl (by decide)))
  · exact word_le (a := 38) (b := 40) rfl rfl (by decide) (by decide) (by decide)
      (moved (k := 14) (ins := ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, -2⟩), true⟩) (by decide)
        (by unfold Loaded; decide) (by decide) (.inl (by decide)))

/-- The callee's append site. -/
theorem callee_site {v : Vals} (h4 : v 4 = paramArray 16)
    (h5 : v 5 = refWords run (run.tr 17) [.deref ⟨.ap, -1⟩]) :
    AppendSite run 17 (v 4) (v 5) (.deref ⟨.fp, -4⟩) (.deref ⟨.fp, -3⟩) [.deref ⟨.ap, -1⟩] calleeBuilt
      ⟨.fp, -3⟩ 0 102 := by
  refine ⟨by decide, rfl, by unfold Loaded; decide, by decide, ?_, h5 ▸ .refl _⟩
  rw [h4]
  exact two_le (word_le (a := 39) (b := 39) rfl rfl (by decide) (by decide) (by decide) fun _ d => d)
    (word_le (a := 40) (b := 40) rfl rfl (by decide) (by decide) (by decide) fun _ d => d)

/-! ## Conclusions -/

/-- **Non-vacuity: a store in the loop's second iteration.** Step 8 is the
first access of cell 101, by `Reach.append_fresh`. -/
theorem demo_loop_fresh : HeapFirst run.mem run.tr run.n run.layout 101 8 := by
  obtain ⟨v, r, h0, h1⟩ := reach_second
  exact (reach_append (.inr rfl) r).append_fresh demo_check run_valid run_start (brs := [⟨4, [0]⟩]) rfl
    (loop_site (.inr rfl) h0 h1) (j := 0) (by decide) (show 8 + 0 < run.n by decide)

/-- **Non-vacuity: a store inside the callee.** Step 17 is the first access of
cell 102, by `Reach.append_fresh`, with the caller suspended. -/
theorem demo_call_fresh : HeapFirst run.mem run.tr run.n run.layout 102 17 := by
  obtain ⟨v, w, r, h4, h5⟩ := reach_callee
  exact r.append_fresh demo_check run_valid run_start (brs := [⟨12, [4]⟩]) rfl (callee_site h4 h5)
    (j := 0) (by decide) (show 17 + 0 < run.n by decide)

/-- **After the return** the caller holds the array, and the right to append
at cell 103 is live and exclusive. -/
theorem demo_returned : ∃ v, Reach demoProg run runStart ⟨21, 8, v, []⟩ ∧
    v 0 = refWords run (run.tr 20) [.deref ⟨.ap, -2⟩, .deref ⟨.ap, -1⟩] ∧
    ∃ i R, Owned run 21 (⟨i, 103⟩ :: R) := by
  obtain ⟨v, w, r, h4, h5⟩ := reach_callee
  let out := refWords run (run.tr 18) [.deref ⟨.fp, -4⟩, .binOp .add ⟨.fp, -3⟩ (.imm 1)]
  let v₂ := bind (bind v 4 out) 4 (topArray 20)
  have s₁ : Reach demoProg run runStart ⟨18, 12, bind v 4 out, [⟨⟨8, [0]⟩, w⟩]⟩ :=
    .tail r (.append (x := 4) (c := calleeBuilt) (out := [.deref ⟨.fp, -4⟩, .binOp .add ⟨.fp, -3⟩ (.imm 1)])
      rfl (callee_site h4 h5) (by decide) (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) rfl
      (bind_keeps _ _ _))
  have s₂ : Reach demoProg run runStart ⟨20, 13, v₂, [⟨⟨8, [0]⟩, w⟩]⟩ := by
    refine .tail s₁ (.flow (b := 0) (t := ⟨13, [4]⟩) rfl rfl (quietB_sound (by decide)) ?_
      (bind_keeps _ _ _))
    refine .cons (two_le ?_ ?_) .nil
    · exact word_le (a := 39) (b := 44) rfl rfl (by decide) (by decide) (by decide)
        (moved (k := 18) (ins := ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.fp, -4⟩), true⟩) (by decide)
          (by unfold Loaded; decide) (by decide) (.inl (by decide)))
    · exact word_le (a := 40) (b := 45) rfl rfl (by decide) (by decide) (by decide)
        (moved (k := 19) (ins := ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.fp, -3⟩ (.imm 1)), true⟩) (by decide)
          (by unfold Loaded; decide) (by decide) (.inr (by decide)))
  have s₃ : Reach demoProg run runStart ⟨21, 8, bind w 0 (topArray 20), []⟩ :=
    .tail s₂ (.ret (f := ⟨⟨8, [0]⟩, w⟩) rfl (quietB_sound (by decide)) (.cons (.refl _) .nil)
      (bind_keeps _ _ _))
  refine ⟨_, s₃, rfl, ?_⟩
  obtain ⟨ctx, ts, us, hc, env, _, own⟩ := s₃.good demo_check run_valid run_start
  cases hc
  obtain ⟨_, b, rfl, h, _⟩ := env
  obtain ⟨_, _, _, _, words, _, _, _, i, _, rfl⟩ := h
  cases words
  exact ⟨i, _, own⟩

/-! ## Negative controls -/

/-- A program of one function `f(a: Array<felt252>, x: felt252)` whose first
statement is `s` and whose second is `return(rs)`, with environment `env`. -/
def twoStmts (s : Stmt) (rs : List Nat) (env : TyEnv) (rets : List Shape) : Prog :=
  ⟨[s, .ret rs], [⟨0, [(0, arrS), (1, feltS)], rets⟩],
    [some ⟨rets, [(0, arrS), (1, feltS)]⟩, some ⟨rets, env⟩]⟩

/-- The control: append and return the new array. -/
theorem accept_append :
    (twoStmts (.invoke (.append feltS) [0, 1] [⟨1, [2]⟩]) [2] [(2, arrS)] [arrS]).check = true := by decide

/-- **Stale descriptor.** After `append(a, x)`, `a` is gone. -/
theorem refuse_stale :
    (twoStmts (.invoke (.append feltS) [0, 1] [⟨1, [2]⟩]) [0, 2] [(0, arrS), (2, arrS)] [arrS, arrS]).check
      = false := by decide

/-- **Double use.** One descriptor cannot be returned twice. -/
theorem refuse_twice :
    (twoStmts (.invoke (.append feltS) [0, 1] [⟨1, [2]⟩]) [2, 2] [(2, arrS)] [arrS, arrS]).check = false := by
  decide

/-- **Lost array.** A return may not forget a live array. -/
theorem refuse_lost :
    (twoStmts (.invoke (.append feltS) [0, 1] [⟨1, [2]⟩]) [] [(2, arrS)] []).check = false := by decide

/-- **Append through a snapshot.** A snapshot does not have the type
`array_append` takes. -/
theorem refuse_snapshot : (Prog.mk
    [.invoke (.append feltS) [0, 1] [⟨1, [2]⟩], .ret [2]] [⟨0, [(0, .snap arrS), (1, feltS)], [arrS]⟩]
    [some ⟨[arrS], [(0, .snap arrS), (1, feltS)]⟩, some ⟨[arrS], [(2, arrS)]⟩]).check = false := by decide

/-- **Disagreeing join.** The demo with a loop head that also expects the
condition: the entry edge does not provide it. -/
theorem refuse_join : (Prog.mk demoStmts [demoMain, demoCallee]
    (demoCtx.set 2 (some ⟨[arrS], [(0, arrS), (1, feltS), (3, feltS)]⟩))).check = false := by decide

/-- **Stale right.** After the loop's first append, the right to append at
cell 100 is dead. -/
theorem demo_stale : ¬Live run 4 ⟨0, 100⟩ :=
  Live.revoked (h := by decide) (by decide) ⟨3, by decide, accessesB_sound (by decide)⟩

/-- **Escape.** Were the segment empty, the first store would leave it, and
the run would have no segment provenance. -/
theorem demo_escape :
    ¬SegmentProvenance run.base run.sites run.mem run.tr run.n [⟨0, ⟨100, 100⟩⟩] := by
  have load : ∀ {k : Nat} {ins : Instr}, k < run.n →
      (∀ i (h : i < ins.words.length), run.mem ((run.tr k).pc + i) = some (Felt.ofInt ins.words[i])) →
      ins.valid = true → Executes run.mem run.tr run.n k ins := fun a b c => ⟨a, b, c⟩
  refine SegmentProvenance.not_of_escape (k := 3)
    (ins := ⟨.assertEq ⟨.fp, -3⟩ (.doubleDeref ⟨.ap, -1⟩ 0), false⟩) (load (by decide) (by decide) (by decide))
    (b := ⟨.ap, -1⟩) (off := 0) rfl (i := 0) (p := 32) (c := 100) (by decide) ?_ (by decide) (by decide)
    (by decide)
  refine .copy (k := 2) (ins := ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, -2⟩), true⟩) (a := 32) (b := 30)
    (load (by decide) (by decide) (by decide)) (by decide) (.base ?_)
  exact ⟨by decide, _, List.mem_singleton.mpr rfl, rfl, hitB_sound (by decide), by decide⟩

end HairyCairoChecker.V1.Composed
