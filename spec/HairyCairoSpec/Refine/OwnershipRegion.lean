import HairyCairoSpec.Trust.Entry
import HairyCairoSpec.Refine.OwnershipAbstract

/-! # Append rights on the caller's arrays too

`Refine.OwnershipToken` names a right by an allocation of the run. Here a right
may also be on an array argument the caller handed over, so a token names a
`Label`: `run i` for an allocation, `arg i` for an array argument.

`World` is a `Heap` with the entry function's pointer arguments, and
`World.Valid` takes `AllocatorContract` and `EntryContract` as hypotheses. The
second includes `SegmentProvenance` (`EntryContract.provenance`).

* `World.seg l`: the segment of a label. Segments of distinct labels share no
  cell (`seg_unique`), and no step reads one from a register alone
  (`direct_off`).
* `Points l p`: cell `p` holds a pointer into label `l`, by `Flow`. A read
  through it lands in the label's segment (`Points.lands`).
* `Owns k ts`: the tokens `ts` are live before step `k` and name distinct
  labels. `Owns.step` keeps them over a step that reads nothing at or past an
  end, `Owns.grow` advances one over a store at its end, `Owns.mint` adds one
  at an `AllocSegment` hint.
* `Fresh`: what a store at a token's end proves.
-/

namespace HairyCairoSpec.Refine.Ownership.Calls

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Trust
open HairyCairoSpec.Refine.Ownership.Abstract (runner_reads)

/-- A run with the pointer arguments of its entry function. -/
structure World where
  /-- The run. -/
  heap : Heap
  /-- The entry function's pointer arguments. -/
  shape : EntryShape
  /-- The segments of its array arguments. -/
  lent : List Segment

/-- Where an append right points: an allocation of the run, or an array argument. -/
inductive Label
  /-- Allocation `i` of the run. -/
  | run (i : Nat)
  /-- Array argument `i` of the entry function. -/
  | arg (i : Nat)
  deriving DecidableEq, Repr

/-- The right to append at address `stop` in the segment of `label`. -/
structure Right where
  /-- The segment. -/
  label : Label
  /-- The next cell to write. -/
  stop : Nat
  deriving DecidableEq, Repr

namespace World

variable (W : World)

/-- The assumptions on a run: a trace, the allocator contract, the entry
contract, and no `blake2s` step. -/
structure Valid : Prop where
  /-- The states form a trace. -/
  trace : Trace W.heap.mem W.heap.n W.heap.tr
  /-- `alloc.segments`. -/
  contract : AllocatorContract W.heap.reloc W.heap.base W.heap.image W.heap.sites W.heap.makers
    W.heap.mem W.heap.tr W.heap.n W.heap.allocs
  /-- `alloc.entry`. -/
  entry : EntryContract W.heap.reloc W.heap.base W.heap.image.length W.heap.sites W.heap.mem
    W.heap.tr W.heap.n W.heap.allocs W.shape W.lent
  /-- No `blake2s` step. -/
  plain : ∀ k, k < W.heap.n → ∀ w i, W.heap.mem (W.heap.tr k).pc = some w → decode w.val = some i →
    i.opcodeExtension = .stone ∨ i.opcodeExtension = .qm31

/-- Pointer flow in this run. -/
abbrev Flows (s c : Nat) : Prop := Flow W.heap.mem W.heap.tr W.heap.n s c

/-- Step `k` executes `ins`. -/
abbrev Exec (k : Nat) (ins : Instr) : Prop := Executes W.heap.mem W.heap.tr W.heap.n k ins

/-- The segment of a label. -/
def seg : Label → Segment
  | .run i => (W.heap.allocs[i]?.map (·.seg)).getD ⟨0, 0⟩
  | .arg i => W.lent[i]?.getD ⟨0, 0⟩

/-- The label exists before step `k`. -/
def Made (k : Nat) : Label → Prop
  | .run i => ∃ h : i < W.heap.allocs.length, W.heap.allocs[i].step < k
  | .arg i => i < W.lent.length

/-- Cell `s` held a pointer of the label when it came into being. -/
def Source : Label → Nat → Prop
  | .run i, s => i < W.heap.allocs.length ∧
      Opens W.heap.base W.heap.sites W.heap.mem W.heap.tr W.heap.allocs i s
  | .arg i, s => ∃ h : i < W.shape.arrays.length,
      W.shape.arrays[i].start.addr (W.heap.tr 0) = some s ∨ W.shape.arrays[i].stop.addr (W.heap.tr 0) = some s

/-- Cell `p` holds a pointer into the label's segment. -/
def Points (l : Label) (p : Nat) : Prop := ∃ s, W.Source l s ∧ W.Flows s p

/-- A pointer that is no array of the run. -/
abbrev Elsewhere (s : Nat) : Prop :=
  Trust.Elsewhere W.shape W.heap.base W.heap.image.length W.heap.mem W.heap.tr W.heap.n s

/-- The first address the run may append at: the start of an allocation, the
end of an array argument. -/
def Low : Label → Nat → Prop
  | .run i, a => ∃ h : i < W.heap.allocs.length, W.heap.allocs[i].seg.base ≤ a
  | .arg i, a => ∃ h : i < W.shape.arrays.length, ∃ e : Felt,
      W.shape.arrays[i].stop.read W.heap.mem (W.heap.tr 0) = some e ∧ e.val ≤ a

end World

variable {W : World} {k k' : Nat} {ts : List Right}

theorem World.Made.mono {l : Label} (h : W.Made k l) (le : k ≤ k') : W.Made k' l := by
  cases l with
  | run i => obtain ⟨h, lt⟩ := h; exact ⟨h, by omega⟩
  | arg i => exact h

theorem World.Points.copy {l : Label} {ins : Instr} {a b : Nat} (ex : W.Exec k ins)
    (e : ins.copies W.heap.mem (W.heap.tr k) = some (a, b)) (h : W.Points l b) : W.Points l a :=
  let ⟨s, hs, f⟩ := h; ⟨s, hs, .copy ex e f⟩

private theorem no_has {c : Nat} : ¬(Segment.mk 0 0).has c = true := by simp [Segment.has]

/-- **One label per cell.** -/
theorem World.Valid.seg_unique (v : W.Valid) {l l' : Label} {c : Nat} (h : (W.seg l).has c = true)
    (h' : (W.seg l').has c = true) : l = l' := by
  have mixed : ∀ {i j : Nat}, (W.seg (.run i)).has c = true → (W.seg (.arg j)).has c = true → False := by
    intro i j a b
    simp only [World.seg] at a b
    cases ei : W.heap.allocs[i]? with
    | none => simp [ei, Segment.has] at a
    | some x =>
      cases ej : W.lent[j]? with
      | none => simp [ej, Segment.has] at b
      | some g =>
        have m := v.contract.above x (List.mem_of_getElem? ei)
        have m' := (v.entry.prior g (List.mem_of_getElem? ej)).2
        simp only [ei, ej, Option.map_some, Option.getD_some, Segment.has, Bool.and_eq_true,
          decide_eq_true_eq] at a b
        omega
  cases l with
  | run i =>
    cases l' with
    | run j =>
      simp only [World.seg] at h h'
      cases ei : W.heap.allocs[i]? with
      | none => simp [ei, Segment.has] at h
      | some x =>
        cases ej : W.heap.allocs[j]? with
        | none => simp [ej, Segment.has] at h'
        | some y =>
          obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.mp ei
          obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.mp ej
          simp only [ei, ej, Option.map_some, Option.getD_some] at h h'
          rw [v.contract.owner_unique li lj h h']
    | arg j => exact (mixed h h').elim
  | arg i =>
    cases l' with
    | run j => exact (mixed h' h).elim
    | arg j =>
      simp only [World.seg] at h h'
      cases ei : W.lent[i]? with
      | none => simp [ei, Segment.has] at h
      | some x =>
        cases ej : W.lent[j]? with
        | none => simp [ej, Segment.has] at h'
        | some y =>
          obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.mp ei
          obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.mp ej
          simp only [ei, ej, Option.getD_some] at h h'
          have pw := List.pairwise_iff_getElem.mp v.entry.apart
          rcases Nat.lt_trichotomy i j with lt | rfl | lt
          · exact (pw i j li lj lt c h h').elim
          · rfl
          · exact (pw j i lj li lt c h' h).elim

/-- A cell below the floor and off the array arguments is in no label. -/
theorem World.Valid.off (v : W.Valid) {c : Nat} (lo : c < W.heap.floor)
    (off : ∀ g ∈ W.lent, g.has c = false) (l : Label) : (W.seg l).has c = false := by
  cases l with
  | run i =>
    simp only [World.seg]
    cases ei : W.heap.allocs[i]? with
    | none => simp [Segment.has]
    | some x =>
      have m := v.contract.above x (List.mem_of_getElem? ei)
      simp only [Heap.floor] at lo
      simp only [Option.map_some, Option.getD_some, Segment.has, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      omega
  | arg i =>
    simp only [World.seg]
    cases ei : W.lent[i]? with
    | none => simp [Segment.has]
    | some g => exact off g (List.mem_of_getElem? ei)

/-- **A register-addressed cell is in no label's segment.** -/
theorem World.Valid.direct_off (v : W.Valid) (lt : k < W.heap.n) {c : Nat}
    (d : Direct W.heap.mem (W.heap.tr k) c) (l : Label) : (W.seg l).has c = false := by
  have r := v.contract.registers k lt c d
  refine v.off (v.contract.seg.ordered.below (v.contract.seg.direct_runner lt d)) (fun g hg => ?_) l
  have p := (v.entry.prior g hg).1
  simp only [Relocation.builtinBase] at p
  have r : (W.heap.reloc.origin ≤ c ∧ c < W.heap.reloc.execBase) ∨
      (W.heap.reloc.execBase ≤ c ∧ c < W.heap.reloc.execBase + W.heap.reloc.execution) := by
    simp only [Layout.direct, Relocation.layout, Segment.has, Relocation.builtinBase,
      Bool.or_eq_true, Bool.and_eq_true] at r
    exact r.imp (fun h => ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩)
      fun h => ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
  have : W.heap.reloc.execBase = W.heap.reloc.origin + W.heap.reloc.program := rfl
  simp only [Segment.has, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- **A read through a pointer into a label lands in its segment.** -/
theorem World.Valid.lands (v : W.Valid) {l : Label} {ins : Instr} (ex : W.Exec k ins) {b : CellRef}
    {off : Int} (thr : ins.through = some (b, off)) {p c : Nat} (hp : b.addr (W.heap.tr k) = some p)
    (h : W.Points l p) (hc : ins.throughCell W.heap.mem (W.heap.tr k) = some c) :
    (W.seg l).has c = true := by
  obtain ⟨s, src, f⟩ := h
  cases l with
  | run i =>
    obtain ⟨hi, o⟩ := src
    simpa [World.seg, List.getElem?_eq_getElem hi] using v.entry.opened i s o hi ex thr hp f hc
  | arg i =>
    obtain ⟨hi, o⟩ := src
    have hi' : i < W.lent.length := v.entry.count ▸ hi
    simpa [World.seg, List.getElem?_eq_getElem hi'] using v.entry.arrays i hi hi' s o ex thr hp f hc

/-- **The entry contract includes segment provenance.** -/
theorem _root_.HairyCairoSpec.Trust.EntryContract.provenance {R : Relocation} {base len : Nat}
    {sites : List AllocSite} {m : Memory} {tr : Nat → Registers} {n : Nat} {allocs : List Allocation}
    {shape : EntryShape} {lent : List Segment}
    (h : EntryContract R base len sites m tr n allocs shape lent) :
    SegmentProvenance base sites m tr n allocs := by
  have flow : ∀ {i c}, Derived base sites m tr n allocs i c → ∃ s, Opens base sites m tr allocs i s ∧
      Flow m tr n s c := by
    intro i c d
    induction d with
    | base o => exact ⟨_, o, .source⟩
    | copy ex e _ ih => obtain ⟨s, o, f⟩ := ih; exact ⟨s, o, .copy ex e f⟩
    | store ex e _ ih => obtain ⟨s, o, f⟩ := ih; exact ⟨s, o, .store ex e f⟩
    | offset ex e _ ih => obtain ⟨s, o, f⟩ := ih; exact ⟨s, o, .offset ex e f⟩
  intro k ins ex b off thr i p c hp d hc hi
  obtain ⟨s, o, f⟩ := flow d
  exact h.opened i s o hi ex thr hp f hc

/-! ## Rights -/

/-- Before step `k`, the label exists and its cells from `t.stop` on are unread. -/
structure Live (W : World) (k : Nat) (t : Right) : Prop where
  /-- It exists. -/
  made : W.Made k t.label
  /-- The end is where the run may append. -/
  low : W.Low t.label t.stop
  /-- The end is a valid address. -/
  bound : t.stop ≤ 2 ^ 64
  /-- The tail is unread. -/
  tail : ∀ c, (W.seg t.label).has c = true → t.stop ≤ c → ¬W.heap.Touched k c

/-- Every right is live, and no two name one label. -/
structure Owns (W : World) (k : Nat) (ts : List Right) : Prop where
  /-- Each right is good. -/
  live : ∀ t ∈ ts, Live W k t
  /-- Each right is the only one for its label. -/
  exclusive : (ts.map Right.label).Nodup

theorem Owns.perm {ts' : List Right} (h : Owns W k ts) (p : ts.Perm ts') : Owns W k ts' :=
  ⟨fun t m => h.live t (p.mem_iff.mpr m), (p.map Right.label).nodup_iff.mp h.exclusive⟩

theorem Owns.sub {ts' : List Right} (h : Owns W k ts) (s : ts'.Sublist ts) : Owns W k ts' :=
  ⟨fun t m => h.live t (s.subset m), h.exclusive.sublist (s.map Right.label)⟩

/-- Two owned rights with one label are the same right. -/
theorem Owns.unique (h : Owns W k ts) {t t' : Right} (m : t ∈ ts) (m' : t' ∈ ts)
    (e : t.label = t'.label) : t = t' := by
  have := h.exclusive
  clear h
  induction ts with
  | nil => simp at m
  | cons a ts ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at this
    rcases List.mem_cons.mp m with h | h <;> rcases List.mem_cons.mp m' with h' | h'
    · rw [h, h']
    · exact (this.1 _ h' (h ▸ e.symm)).elim
    · exact (this.1 _ h (h' ▸ e)).elim
    · exact ih h h' this.2

/-- **An array is never owned twice.** -/
theorem Owns.not_twice {l : Label} {a b : Nat} : ¬Owns W k (⟨l, a⟩ :: ⟨l, b⟩ :: ts) := by
  intro h
  have := h.exclusive
  simp at this

/-- **A step that reads nothing at or past an end keeps every right.** -/
theorem Owns.step (v : W.Valid) (h : Owns W k ts) {ins : Instr} (ex : W.Exec k ins)
    (reads : ∀ c, ins.throughCell W.heap.mem (W.heap.tr k) = some c → ∀ t ∈ ts,
      (W.seg t.label).has c = true → c < t.stop) : Owns W (k + 1) ts := by
  refine ⟨fun t m => ?_, h.exclusive⟩
  obtain ⟨made, low, bd, tail⟩ := h.live t m
  refine ⟨made.mono (by omega), low, bd, ?_⟩
  rintro c inside past ⟨j, lt, acc⟩
  by_cases e : j = k
  · subst e
    rcases Accesses.of_instr ex.2.1 ex.2.2 acc with d | th
    · have := v.direct_off ex.1 d t.label
      rw [inside] at this; contradiction
    · have := reads c th t m inside
      omega
  · exact tail c inside past ⟨j, by omega, acc⟩

/-- **A store at an end advances that right and keeps the others.** -/
theorem Owns.grow (v : W.Valid) {l : Label} {stop : Nat} (h : Owns W k (⟨l, stop⟩ :: ts)) {ins : Instr}
    (ex : W.Exec k ins) (cell : ins.throughCell W.heap.mem (W.heap.tr k) = some stop)
    (inside : (W.seg l).has stop = true) : Owns W (k + 1) (⟨l, stop + 1⟩ :: ts) := by
  have rest := (h.sub (List.sublist_cons_self _ _)).step v ex (fun c hc t m ht => by
    rw [cell] at hc; cases hc
    have e := v.seg_unique inside ht
    have := h.exclusive
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at this
    exact (this.1 t m e.symm).elim)
  refine ⟨fun t m => ?_, h.exclusive⟩
  rcases List.mem_cons.mp m with rfl | m
  · obtain ⟨made, low, _, tail⟩ := h.live _ List.mem_cons_self
    have bd := v.contract.bounded k ex.1 stop (Step.accesses_through (v.trace _ ex.1) ex.2.1 ex.2.2 cell)
    refine ⟨made.mono (by omega), ?_, by simp only; omega, ?_⟩
    · cases l with
      | run i => obtain ⟨hi, lo⟩ := low; exact ⟨hi, by simp only at lo ⊢; omega⟩
      | arg i => obtain ⟨hi, e, he, lo⟩ := low; exact ⟨hi, e, he, by simp only at lo ⊢; omega⟩
    · rintro c ins' past ⟨j, lt, acc⟩
      simp only at ins' past
      by_cases e : j = k
      · subst e
        rcases Accesses.of_instr ex.2.1 ex.2.2 acc with d | th
        · have := v.direct_off ex.1 d l
          rw [ins'] at this; contradiction
        · rw [cell] at th; cases th; omega
      · exact tail c ins' (by simp only; omega) ⟨j, by omega, acc⟩
  · exact rest.live t m

/-- **Minting.** A step at an `AllocSegment` hint that uses no pointer adds the
right to append at the base of a segment no right named before. -/
theorem Owns.mint (v : W.Valid) (h : Owns W k ts) {ins : Instr} (ex : W.Exec k ins)
    (thr : ins.through = none) {site : AllocSite} (mem : site ∈ W.heap.sites) (opens : site.size = none)
    (pc : (W.heap.tr k).pc = W.heap.base + site.pc) :
    ∃ i d P, site.dst.addr (W.heap.tr k) = some d ∧ W.heap.mem d = some P ∧ W.Points (.run i) d ∧
      ¬W.Made k (.run i) ∧ Owns W (k + 1) (⟨.run i, P.val⟩ :: ts) := by
  obtain ⟨a, ha, at_k, hit⟩ := v.contract.complete k ex.1 site mem pc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have hv := hit.2.1
  simp only [CellRef.read, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hv
  obtain ⟨P, ⟨d, hd, hP⟩, eb⟩ := hv
  have new : ¬W.Made k (.run i) := fun ⟨_, lt⟩ => by omega
  have none : ∀ c, ins.throughCell W.heap.mem (W.heap.tr k) = some c → False := fun c hc => by
    rw [Instr.throughCell_none thr] at hc; contradiction
  have rest := h.step v ex fun c hc => (none c hc).elim
  refine ⟨i, d, P, hd, hP, ⟨d, ⟨hi, hi, site, mem, opens, at_k ▸ hit, at_k ▸ hd⟩, .source⟩, new, ?_, ?_⟩
  · intro t m
    rcases List.mem_cons.mp m with rfl | m
    · have b1 := (v.contract.above _ ha).2
      have b2 := v.contract.below _ ha
      refine ⟨⟨hi, by omega⟩, ⟨hi, by simp only; omega⟩, by simp only; omega, ?_⟩
      rintro c inside _ ⟨j, lt, acc⟩
      simp only [World.seg, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] at inside
      by_cases e : j = k
      · subst e
        rcases Accesses.of_instr ex.2.1 ex.2.2 acc with dd | th
        · have := v.direct_off ex.1 dd (.run i)
          simp only [World.seg, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] at this
          rw [inside] at this; contradiction
        · exact none c th
      · exact v.contract.no_early ha inside (by omega) acc
    · exact rest.live t m
  · simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    refine ⟨fun t m e => new (e ▸ (h.live t m).made), h.exclusive⟩

/-! ## What a store at an end proves -/

/-- **A fresh append.** Step `k` stores cell `c`, no earlier step read it, and
it lies past the end of an array the run owns: an allocation of the run, or an
array argument, at or past the end the caller passed. -/
structure Fresh (W : World) (c k : Nat) : Prop where
  /-- The step reads the cell. -/
  reads : Accesses W.heap.mem (W.heap.tr k) c
  /-- No earlier step did. -/
  first : Untouched W.heap.mem (only c) W.heap.tr k
  /-- The address did not wrap. -/
  bound : c < 2 ^ 64
  /-- Whose array it is. -/
  owner : (AppendProvenance W.heap.allocs W.heap.mem W.heap.tr k c 1 ∧
      HeapFirst W.heap.mem W.heap.tr W.heap.n W.heap.layout c k) ∨
    ∃ i, ∃ h : i < W.shape.arrays.length, ∃ g e, W.lent[i]? = some g ∧ g.has c = true ∧
      W.shape.arrays[i].stop.read W.heap.mem (W.heap.tr 0) = some e ∧ e.val ≤ c

/-- **A store at an owned end is fresh.** -/
theorem Owns.fresh (v : W.Valid) (h : Owns W k ts) {t : Right} (m : t ∈ ts) {ins : Instr}
    (ex : W.Exec k ins) (cell : ins.throughCell W.heap.mem (W.heap.tr k) = some t.stop)
    (inside : (W.seg t.label).has t.stop = true) : Fresh W t.stop k := by
  obtain ⟨made, low, _, tail⟩ := h.live t m
  have acc := Step.accesses_through (v.trace _ ex.1) ex.2.1 ex.2.2 cell
  have hide : ∀ S : Nat → Bool, (∀ c, S c = true → (W.seg t.label).has c = true ∧ t.stop ≤ c) →
      ∀ j, j < k → Step (W.heap.mem.hide S) (W.heap.tr j) (W.heap.tr (j + 1)) := by
    intro S hS j lt
    have hj : j < W.heap.n := Nat.lt_trans lt ex.1
    refine Step.hide_of_avoids (v.trace j hj) (fun w i => v.plain j hj w i) fun c a => ?_
    cases e : S c
    · rfl
    · exact (tail c (hS c e).1 (hS c e).2 ⟨j, lt, a⟩).elim
  have first : Untouched W.heap.mem (only t.stop) W.heap.tr k := hide _ fun c e => by
    simp only [only, beq_iff_eq] at e
    subst e; exact ⟨inside, Nat.le_refl _⟩
  refine ⟨acc, first, by have := v.contract.bounded k ex.1 _ acc; omega, ?_⟩
  rcases t with ⟨l, stop⟩
  cases l with
  | run i =>
    obtain ⟨hi, lt⟩ := made
    simp only [World.seg, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] at inside hide
    refine .inl ⟨⟨W.heap.allocs[i], List.getElem_mem hi, by omega, fun j hj => ?_, fun j _ h1 => ?_⟩,
      ex.1, ?_, acc, first⟩
    · obtain rfl : j = 0 := by omega
      exact inside
    · exact hide _ (fun c e => by simpa using e) j h1
    · have := (v.contract.above _ (List.getElem_mem hi)).1
      simp only [Segment.has, Bool.and_eq_true, decide_eq_true_eq] at inside
      simp only [Heap.layout, Relocation.layout]
      omega
  | arg i =>
    obtain ⟨hi, e, he, le⟩ := low
    simp only [World.Made] at made
    simp only [World.seg, List.getElem?_eq_getElem made, Option.getD_some] at inside
    exact .inr ⟨i, hi, _, e, List.getElem?_eq_getElem made, inside, he, le⟩

end HairyCairoSpec.Refine.Ownership.Calls
