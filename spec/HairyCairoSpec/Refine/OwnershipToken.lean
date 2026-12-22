import HairyCairoSpec.Trust.Provenance

/-! # Append tokens: who may write past the end of an array

Memory is fixed for a whole run, so "may append" is not a property of the
descriptor's cells: any copy of an array's two pointers holds the same values.
It is a ghost right. A `Token` `⟨id, stop⟩` is the right to append at address
`stop` in allocation `id`. This file defines when a run supports a set of
tokens, and proves how each kind of step changes that set.

* `Live k t`: allocation `t.id` was made before step `k`, `t.stop` is in or
  just past its segment, and no step before `k` read a cell of the segment at
  or past `t.stop`. So `t.stop` is the exact end of what the run has written.
* `Owned k ts`: every token of `ts` is live and no two name one allocation.
  The second clause is what makes a right exclusive.
* `Quiet k₀ k₁`: between the steps `k₀` and `k₁` every heap access is of a cell
  an earlier step read, or of an allocation made since `k₀`. Reading the
  elements of an array, a snapshot or a box is quiet.

The rules:

* `Owned.quiet`: quiet steps keep every token (frames, moves, calls, returns).
* `Owned.mint`: a step at an `AllocSegment` hint adds a token at the new base.
* `Owned.grow`: a block of `len` stores through a pointer derived from the
  token's allocation advances that token by `len` and keeps all others.
* `Owned.perm`, `Owned.weaken`: order is irrelevant and a right may be dropped.

`Owned.provenance` turns a token into `AppendProvenance`, the premise that
`AllocatorContract.append_fresh` left open. The negative controls are
`Owned.not_twice` (no two rights to one allocation, so an array has no second
descriptor that may append) and `Live.revoked` (a store at the end of a token
kills it, so the descriptor from before an append may not append again).
-/

namespace HairyCairoSpec.Refine.Ownership

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Trust

/-- One run with its image, allocation hints, relocation and allocations. -/
structure Heap where
  /-- The relocation of the runner's segments. -/
  reloc : Relocation
  /-- Where the image is loaded. -/
  base : Nat
  /-- The words of the image. -/
  image : List Int
  /-- The allocation hints of the artifact. -/
  sites : List AllocSite
  /-- Word offsets of the hints that create memory at an unnamed place. -/
  makers : List Nat
  /-- The write-once memory of the run. -/
  mem : Memory
  /-- The states of the run. -/
  tr : Nat → Registers
  /-- The number of steps. -/
  n : Nat
  /-- The allocations of the run. -/
  allocs : List Allocation

namespace Heap

/-- First heap address. -/
abbrev floor (H : Heap) : Nat := H.reloc.floor

/-- The layout derived from the relocation. -/
abbrev layout (H : Heap) : Layout := H.reloc.layout H.image (H.tr 0).fp

/-- Cell `c` holds a pointer derived from allocation `i`. -/
abbrev Derives (H : Heap) (i c : Nat) : Prop :=
  Derived H.base H.sites H.mem H.tr H.n H.allocs i c

/-- What the ownership theorems assume of a run: it is a trace, it satisfies
the two trusted contracts, and no step uses a `blake2s` extension, whose memory
accesses `Accesses` does not list. -/
structure Valid (H : Heap) : Prop where
  /-- The states form a trace. -/
  trace : Trace H.mem H.n H.tr
  /-- `alloc.segments`. -/
  contract : AllocatorContract H.reloc H.base H.image H.sites H.makers H.mem H.tr H.n H.allocs
  /-- `alloc.provenance`. -/
  provenance : SegmentProvenance H.base H.sites H.mem H.tr H.n H.allocs
  /-- No `blake2s` step. -/
  plain : ∀ k, k < H.n → ∀ w i, H.mem (H.tr k).pc = some w → decode w.val = some i →
    i.opcodeExtension = .stone ∨ i.opcodeExtension = .qm31

/-- Some step before `k` read cell `c`. -/
def Touched (H : Heap) (k c : Nat) : Prop := ∃ j, j < k ∧ Accesses H.mem (H.tr j) c

/-- Reading `c` from step `k` on takes no right away: it is a runner cell or
some earlier step read it. -/
def Settled (H : Heap) (k c : Nat) : Prop := c < H.floor ∨ H.Touched k c

theorem Touched.mono {H : Heap} {k k' c : Nat} (h : H.Touched k c) (le : k ≤ k') : H.Touched k' c :=
  let ⟨j, lt, acc⟩ := h; ⟨j, by omega, acc⟩

theorem Settled.mono {H : Heap} {k k' c : Nat} (h : H.Settled k c) (le : k ≤ k') : H.Settled k' c :=
  h.imp id (·.mono le)

end Heap

/-- The right to append at address `stop` in allocation `id`. -/
structure Token where
  /-- Index of the allocation. -/
  id : Nat
  /-- The current end: the next cell to write. -/
  stop : Nat
  deriving DecidableEq, Repr

/-- Before step `k`, allocation `t.id` exists and its cells from `t.stop` on
are unread. -/
def Live (H : Heap) (k : Nat) (t : Token) : Prop :=
  ∃ h : t.id < H.allocs.length, H.allocs[t.id].step < k ∧ H.allocs[t.id].seg.base ≤ t.stop ∧
    ∀ c, H.allocs[t.id].seg.has c = true → t.stop ≤ c → ¬H.Touched k c

/-- Every token is live, and no two tokens name the same allocation. -/
structure Owned (H : Heap) (k : Nat) (ts : List Token) : Prop where
  /-- Each right is good. -/
  live : ∀ t ∈ ts, Live H k t
  /-- Each right is the only one for its allocation. -/
  exclusive : (ts.map Token.id).Nodup

/-- The steps from `k₀` to `k₁` read only runner cells, cells some earlier
step read, and cells of allocations made since `k₀`. -/
structure Quiet (H : Heap) (k₀ k₁ : Nat) : Prop where
  /-- In order. -/
  le : k₀ ≤ k₁
  /-- Within the run. -/
  bound : k₁ ≤ H.n
  /-- What each step may read. -/
  reads : ∀ j, k₀ ≤ j → j < k₁ → ∀ c, Accesses H.mem (H.tr j) c → H.Settled j c ∨
    ∃ i, ∃ h : i < H.allocs.length, k₀ ≤ H.allocs[i].step ∧ H.allocs[i].seg.has c = true

variable {H : Heap} {k k₀ k₁ : Nat} {ts : List Token} {t : Token}

theorem Owned.nil : Owned H k [] := ⟨fun _ h => by simp at h, by simp⟩

theorem Owned.perm {ts' : List Token} (h : Owned H k ts) (p : ts.Perm ts') : Owned H k ts' :=
  ⟨fun t mem => h.live t (p.mem_iff.mpr mem), (p.map Token.id).nodup_iff.mp h.exclusive⟩

/-- A right may be given up. -/
theorem Owned.weaken {ts' : List Token} (h : Owned H k (ts ++ ts')) : Owned H k ts :=
  ⟨fun t mem => h.live t (List.mem_append_left _ mem), by
    have := h.exclusive
    rw [List.map_append] at this
    exact (List.nodup_append.mp this).1⟩

/-- **Exclusive.** Two rights to one allocation are never both owned. -/
theorem Owned.not_twice {a b : Nat} {i : Nat} : ¬Owned H k (⟨i, a⟩ :: ⟨i, b⟩ :: ts) := by
  intro h
  have := h.exclusive
  simp at this

/-- **Revoked.** Once a step reads the cell at a token's end, the token is dead. -/
theorem Live.revoked {h : t.id < H.allocs.length} (inside : H.allocs[t.id].seg.has t.stop = true)
    (read : H.Touched k t.stop) : ¬Live H k t :=
  fun ⟨_, _, _, tail⟩ => tail _ inside (Nat.le_refl _) read

theorem Heap.Valid.heap_cell (v : H.Valid) {i c : Nat} {h : i < H.allocs.length}
    (inside : H.allocs[i].seg.has c = true) : H.floor ≤ c := by
  have := (v.contract.above _ (List.getElem_mem h)).1
  simp only [Segment.has, Bool.and_eq_true, decide_eq_true_eq] at inside
  exact Nat.le_trans this inside.1

/-- **Quiet steps keep every token.** -/
theorem Owned.quiet (v : H.Valid) (h : Owned H k₀ ts) (q : Quiet H k₀ k₁) : Owned H k₁ ts := by
  refine ⟨fun t mem => ?_, h.exclusive⟩
  obtain ⟨ht, made, lo, tail⟩ := h.live t mem
  refine ⟨ht, Nat.lt_of_lt_of_le made q.le, lo, fun c inside past => ?_⟩
  rintro ⟨j, lt, acc⟩
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases early : j < k₀
    · exact tail c inside past ⟨j, early, acc⟩
    · rcases q.reads j (by omega) lt c acc with (low | ⟨j', lt', acc'⟩) | ⟨i, hi, since, inside'⟩
      · exact absurd (v.heap_cell inside) (Nat.not_le.mpr low)
      · exact ih j' lt' (by omega) acc'
      · have := v.contract.owner_unique hi ht inside' inside
        subst this
        omega

/-- **Minting.** The step at an `AllocSegment` hint, when it reads no heap
cell, adds the right to append at the base of the new segment. The cell the
hint wrote holds that base and is derived from the allocation. -/
theorem Owned.mint (v : H.Valid) (h : Owned H k ts) (lt : k < H.n) {site : AllocSite}
    (mem : site ∈ H.sites) (opens : site.size = none) (pc : (H.tr k).pc = H.base + site.pc)
    (stack : ∀ c, Accesses H.mem (H.tr k) c → c < H.floor) :
    ∃ i d P, site.dst.addr (H.tr k) = some d ∧ H.mem d = some P ∧ H.Derives i d ∧
      Owned H (k + 1) (⟨i, P.val⟩ :: ts) := by
  obtain ⟨a, ha, at_k, hit⟩ := v.contract.complete k lt site mem pc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have hv := hit.2.1
  simp only [CellRef.read, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hv
  obtain ⟨P, ⟨d, hd, hP⟩, eb⟩ := hv
  refine ⟨i, d, P, hd, hP, .base ⟨hi, site, mem, opens, at_k ▸ hit, at_k ▸ hd⟩, ?_, ?_⟩
  · have q : Quiet H k (k + 1) := ⟨by omega, by omega, fun j h0 h1 c acc => by
      have : j = k := by omega
      subst this
      exact .inl (.inl (stack c acc))⟩
    intro t mt
    rcases List.mem_cons.mp mt with rfl | mt
    · refine ⟨hi, by simp only; omega, by simp only; omega, fun c inside _ => ?_⟩
      rintro ⟨j, hj, acc⟩
      by_cases e : j = k
      · subst e
        exact absurd (v.heap_cell inside) (Nat.not_le.mpr (stack c acc))
      · exact v.contract.no_early ha inside (by omega) acc
    · exact (h.quiet v q).live t mt
  · simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun bad => ?_, h.exclusive⟩
    obtain ⟨t, mt, e⟩ := List.mem_map.mp bad
    obtain ⟨_, made, _⟩ := h.live t mt
    simp only [e] at made
    omega

/-! ## Stores at the end of an array -/

/-- A straight block of assertions entered at step `k`, whose `j`-th
instruction reads `[[b] + off]` at cell `stop + j`, through a pointer cell
derived from allocation `i`. -/
structure Stores (H : Heap) (k i stop : Nat) (code : List Instr) : Prop where
  /-- The code is in memory. -/
  loaded : Loaded H.mem (H.tr k).pc (wordsOf code)
  /-- The instructions assemble. -/
  valid : code.all Instr.valid = true
  /-- Only assertions. -/
  asserts : code.all Instr.isAssert = true
  /-- Consecutive cells. -/
  cells : ∀ j (hj : j < code.length),
    code[j].throughCell H.mem ((H.tr k).afterAsserts (code.take j)) = some (stop + j)
  /-- The pointer's provenance. -/
  derived : ∀ j (hj : j < code.length), ∃ b off p, code[j].through = some (b, off) ∧
    b.addr ((H.tr k).afterAsserts (code.take j)) = some p ∧ H.Derives i p

namespace Stores

variable {i stop : Nat} {code : List Instr}

/-- The step at the `j`-th store, its instruction and its cell. -/
theorem step (s : Stores H k i stop code) (v : H.Valid) {j : Nat} (hj : j < code.length)
    (hn : k + j < H.n) : Executes H.mem H.tr H.n (k + j) code[j] ∧
      H.tr (k + j) = (H.tr k).afterAsserts (code.take j) ∧
      code[j].throughCell H.mem (H.tr (k + j)) = some (stop + j) := by
  have e := block_states v.trace s.loaded s.valid s.asserts rfl j (by omega) (by omega)
  have pc : (H.tr (k + j)).pc = (H.tr k).pc + codeSize (code.take j) := by
    rw [e, Registers.afterAsserts_pc]
  exact ⟨⟨hn, pc ▸ loaded_at s.loaded j hj, valid_at s.valid j hj⟩, e, e ▸ s.cells j hj⟩

/-- **Room.** The cell of an executed store is in the allocation's segment. -/
theorem room (s : Stores H k i stop code) (v : H.Valid) {j : Nat} (hj : j < code.length)
    (hn : k + j < H.n) (hi : i < H.allocs.length) : H.allocs[i].seg.has (stop + j) = true := by
  obtain ⟨ex, st, cell⟩ := s.step v hj hn
  obtain ⟨b, off, p, thr, hp, d⟩ := s.derived j hj
  exact v.provenance ex thr (st ▸ hp) d cell hi

/-- The step at the `j`-th store reads runner cells and cell `stop + j`. -/
theorem reads (s : Stores H k i stop code) (v : H.Valid) {j : Nat} (hj : j < code.length)
    (hn : k + j < H.n) {c : Nat} (acc : Accesses H.mem (H.tr (k + j)) c) :
    c < H.floor ∨ c = stop + j := by
  obtain ⟨ex, _, cell⟩ := s.step v hj hn
  rcases Accesses.of_instr ex.2.1 ex.2.2 acc with d | e
  · exact .inl (v.contract.seg.ordered.below (v.contract.seg.direct_runner hn d))
  · rw [cell] at e; exact .inr (Option.some.inj e).symm

/-- Every executed store has read its cell. -/
theorem touched (s : Stores H k i stop code) (v : H.Valid) {j k' : Nat} (hj : j < code.length)
    (hn : k + j < H.n) (after : k + j < k') : H.Touched k' (stop + j) := by
  obtain ⟨ex, _, cell⟩ := s.step v hj hn
  exact ⟨k + j, after, Step.accesses_through (v.trace _ hn) ex.2.1 ex.2.2 cell⟩

end Stores

/-- **Growing.** A block of stores at a token's end, through a pointer derived
from its allocation, moves that token past the stored cells and keeps every
other token. -/
theorem Owned.grow (v : H.Valid) {i stop : Nat} {code : List Instr}
    (h : Owned H k (⟨i, stop⟩ :: ts)) (s : Stores H k i stop code) (hn : k + code.length ≤ H.n) :
    Owned H (k + code.length) (⟨i, stop + code.length⟩ :: ts) := by
  obtain ⟨hi, made, lo, tail⟩ := h.live _ List.mem_cons_self
  simp only at hi made lo tail
  refine ⟨fun t mt => ?_, h.exclusive⟩
  have split : ∀ {c}, H.Touched (k + code.length) c → H.floor ≤ c →
      H.Touched k c ∨ ∃ j, j < code.length ∧ c = stop + j := by
    rintro c ⟨j, lt, acc⟩ heap
    by_cases early : j < k
    · exact .inl ⟨j, early, acc⟩
    · obtain ⟨j', rfl⟩ : ∃ j', j = k + j' := ⟨j - k, by omega⟩
      rcases s.reads v (j := j') (by omega) (by omega) acc with low | e
      · omega
      · exact .inr ⟨j', by omega, e⟩
  rcases List.mem_cons.mp mt with rfl | mt
  · refine ⟨hi, by simp only; omega, by simp only; omega, fun c inside past read => ?_⟩
    simp only at inside past
    rcases split read (v.heap_cell inside) with old | ⟨j, hj, rfl⟩
    · exact tail c inside (by omega) old
    · omega
  · obtain ⟨ht, made', lo', tail'⟩ := h.live t (List.mem_cons_of_mem _ mt)
    refine ⟨ht, by omega, lo', fun c inside past read => ?_⟩
    rcases split read (v.heap_cell inside) with old | ⟨j, hj, rfl⟩
    · exact tail' c inside past old
    · have same := v.contract.owner_unique ht hi inside (s.room v hj (by omega) hi)
      have := h.exclusive
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at this
      exact this.1 t mt same

/-- **A token discharges append provenance.** At step `k`, the owner of the
token `⟨i, stop⟩` may store through a pointer derived from allocation `i`:
the first `len` stores of the block that the run executes satisfy
`AppendProvenance`. -/
theorem Owned.provenance (v : H.Valid) {i stop : Nat} {code : List Instr}
    (h : Owned H k (⟨i, stop⟩ :: ts)) (s : Stores H k i stop code) {len : Nat}
    (hlen : len ≤ code.length) (hn : k + len ≤ H.n) :
    AppendProvenance H.allocs H.mem H.tr k stop len := by
  obtain ⟨hi, made, lo, tail⟩ := h.live _ List.mem_cons_self
  simp only at hi made lo tail
  refine ⟨H.allocs[i], List.getElem_mem hi, by omega,
    fun j hj => s.room v (by omega) (by omega) hi, fun j h0 h1 => ?_⟩
  refine Step.hide_of_avoids (v.trace j (by omega)) (fun w ins => v.plain j (by omega) w ins)
    (fun c acc => ?_)
  cases e : (H.allocs[i].seg.has c && decide (stop ≤ c))
  · rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    exact absurd ⟨j, h1, acc⟩ (tail c e.1 e.2)

end HairyCairoSpec.Refine.Ownership
