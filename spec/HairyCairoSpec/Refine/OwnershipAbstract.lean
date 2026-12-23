import HairyCairoSpec.Refine.OwnershipArray

/-! # Append rights read off machine code

`HairyCairoSpec.Refine.OwnershipComposed` carries `Token`s through a typed
Sierra program. This file carries them through CASM, one instruction at a
time, so a checker can compute them from the code alone.

An `AbsState` lists the append rights a state holds. Each right is an
`AbsToken`: stack and frame cells together with the distance from the value they hold up to
the token's end. `Holds` ties the list to a run: some `Owned` set of tokens
has exactly these ends, and every listed cell is derived from its token's
allocation. Nothing about linear use is assumed. Exclusivity is part of
`Owned`, and it is proved for each instruction:

* an access through no pointer keeps every right;
* an assertion whose operand `[[b] + off]` is the end of a held right is a
  store there and advances that right (`Owned.grow`);
* an access through any other pointer gives every right up, because the
  analysis does not know which cell it reads;
* a step at an `AllocSegment` hint adds a right (`Owned.mint`);
* an executed copy or immediate offset adds cells to a right.

`Holds.instr` is the resulting rule for one step, `Holds.covers` lets rights and
cells be forgotten at a join, and `Holds.store` proves that a store at a held
end satisfies `AppendProvenance` and is the first access of its cell. All of
them assume `Heap.Valid`, that is `alloc.segments` and `alloc.provenance`.
-/

namespace HairyCairoSpec.Refine.Ownership.Abstract

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Trust

/-! ## The abstract domain -/

/-- Where one right is held. `(c, d)` says that `[c] + d` is the next cell to write. -/
abbrev AbsToken := List (CellRef × Nat)

/-- The rights held at an offset, in order. -/
abbrev AbsState := List AbsToken

/-- The same cells in registers whose `ap` has moved up by `d`. -/
def shiftToken (d : Nat) (t : AbsToken) : AbsToken := t.map fun e => (e.1.shift d, e.2)

/-- The cells an executed assertion adds to a right: both sides of a copy, and
the destination of an immediate offset that does not pass the end. -/
def learned (ins : Instr) (t : AbsToken) : AbsToken :=
  match ins.body with
  | .assertEq a (.deref b) =>
    (t.filter fun e => e.1 == b).map (fun e => (a, e.2)) ++
      (t.filter fun e => e.1 == a).map fun e => (b, e.2)
  | .assertEq a (.binOp .add b (.imm v)) =>
    (t.filter fun e => e.1 == b && decide (0 ≤ v) && decide (v ≤ e.2)).map fun e => (a, e.2 - v.toNat)
  | _ => []

/-- `[[b] + off]` is the end of the right. -/
def atEnd (b : CellRef) (off : Int) (t : AbsToken) : Bool :=
  decide (0 ≤ off) && t.contains (b, off.toNat)

/-- The end moved past one stored cell. -/
def advance (t : AbsToken) : AbsToken := t.map fun e => (e.1, e.2 + 1)

/-- Advance the first right whose end the operand addresses. -/
def grow (b : CellRef) (off : Int) : AbsState → Option AbsState
  | [] => none
  | t :: ts => if atEnd b off t then some (advance t :: ts) else (grow b off ts).map (t :: ·)

/-- The rights after the instruction's memory accesses. -/
def access (ins : Instr) (s : AbsState) : AbsState :=
  match ins.through with
  | none => s
  | some (b, off) => if ins.isAssert then (grow b off s).getD [] else []

/-- The `AllocSegment` site at word offset `o`. -/
def opening (sites : List AllocSite) (o : Nat) : Option AllocSite :=
  sites.find? fun a => a.pc == o && a.size == none

/-- A step at an `AllocSegment` hint that uses no pointer adds a right at the
hint's destination. -/
def mint (sites : List AllocSite) (o : Nat) (ins : Instr) (s : AbsState) : AbsState :=
  match opening sites o with
  | some a => if ins.through.isNone then [(a.dst, 0)] :: s else s
  | none => s

/-- The rights after the instruction at `o`, in the registers before it. -/
def after (sites : List AllocSite) (o : Nat) (ins : Instr) (s : AbsState) : AbsState :=
  (mint sites o ins (access ins s)).map fun t => learned ins t ++ t

/-- How far the instruction moves `ap` within its frame, when that is known. -/
def moves (ins : Instr) : Option Nat :=
  match ins.body with
  | .assertEq .. | .jump .. | .jnz .. | .qm31 .. => some (incApBy ins.incAp)
  | .addAp (.imm v) => if 0 ≤ v ∧ v < 2 ^ 64 then some v.toNat else none
  | _ => none

/-- The rights at the successors of the instruction at `o` in the same frame. -/
def next (sites : List AllocSite) (o : Nat) (ins : Instr) (s : AbsState) : AbsState :=
  match moves ins with
  | some d => (after sites o ins s).map (shiftToken d)
  | none => []

/-- `s` holds at least the rights of `s'`, in the same order. -/
def covers : AbsState → AbsState → Bool
  | _, [] => true
  | [], _ :: _ => false
  | t :: ts, t' :: ts' => (t'.all (fun e => t.contains e) && covers ts ts') || covers ts (t' :: ts')

/-! ## Meaning -/

/-- The cells of `a`, read in registers `r`, hold token `t`. -/
def Rep (H : Heap) (r : Registers) (a : AbsToken) (t : Token) : Prop :=
  ∀ e ∈ a, ∃ p P, e.1.addr r = some p ∧ H.mem p = some P ∧ P.val + e.2 = t.stop ∧ H.Derives t.id p

/-- `Rep`, right by right. -/
def Reps (H : Heap) (r : Registers) : AbsState → List Token → Prop
  | [], [] => True
  | a :: s, t :: ts => Rep H r a t ∧ Reps H r s ts
  | _, _ => False

/-- Before step `k`, the run owns tokens that the cells of `s`, read in `r`, hold. -/
def Holds (H : Heap) (k : Nat) (r : Registers) (s : AbsState) : Prop :=
  ∃ ts, Owned H k ts ∧ (∀ t ∈ ts, t.stop ≤ 2 ^ 64) ∧ Reps H r s ts

variable {H : Heap} {k : Nat} {r r' : Registers} {s s' : AbsState} {ts : List Token}

theorem Holds.nil : Holds H k r [] := ⟨[], .nil, by simp, trivial⟩

theorem Reps.map {f : AbsToken → AbsToken} (h : ∀ a t, t.stop ≤ 2 ^ 64 → Rep H r a t → Rep H r' (f a) t) :
    ∀ {s : AbsState} {ts : List Token}, (∀ t ∈ ts, t.stop ≤ 2 ^ 64) → Reps H r s ts →
      Reps H r' (s.map f) ts
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, b, ⟨x, y⟩ =>
    ⟨h _ _ (b _ List.mem_cons_self) x, Reps.map h (fun t m => b t (List.mem_cons_of_mem _ m)) y⟩

theorem Holds.map {f : AbsToken → AbsToken} (h : ∀ a t, t.stop ≤ 2 ^ 64 → Rep H r a t → Rep H r' (f a) t)
    (hs : Holds H k r s) : Holds H k r' (s.map f) :=
  let ⟨ts, own, b, reps⟩ := hs; ⟨ts, own, b, Reps.map h b reps⟩

/-! ## Joins -/

theorem Owned.sublist {ts' : List Token} (h : Owned H k ts) (sub : ts'.Sublist ts) : Owned H k ts' :=
  ⟨fun t m => h.live t (sub.subset m), h.exclusive.sublist (sub.map Token.id)⟩

theorem Reps.covers : ∀ {s s' : AbsState} {ts : List Token}, Abstract.covers s s' = true → Reps H r s ts →
    ∃ ts', ts'.Sublist ts ∧ Reps H r s' ts'
  | _, [], _, _, _ => ⟨[], List.nil_sublist _, trivial⟩
  | [], _ :: _, _, h, _ => by simp [Abstract.covers] at h
  | a :: s, a' :: s', t :: ts, h, ⟨x, y⟩ => by
    simp only [Abstract.covers, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨sub, h⟩ | h
    · obtain ⟨ts', hs, hr⟩ := Reps.covers h y
      exact ⟨t :: ts', hs.cons_cons t, fun e m => x e (by simpa using sub e m), hr⟩
    · obtain ⟨ts', hs, hr⟩ := Reps.covers h y
      exact ⟨ts', hs.cons t, hr⟩

/-- **Joins forget.** Rights and cells may be dropped. -/
theorem Holds.covers (h : Holds H k r s) (c : Abstract.covers s s' = true) : Holds H k r s' := by
  obtain ⟨ts, own, b, reps⟩ := h
  obtain ⟨ts', sub, reps'⟩ := reps.covers c
  exact ⟨ts', Owned.sublist own sub, fun t m => b t (sub.subset m), reps'⟩

/-! ## One instruction -/

/-- An operand at a held end is the cell at that end. -/
theorem Rep.atEnd {a : AbsToken} {t : Token} {b : CellRef} {off : Int} (h : Rep H r a t)
    (e : Abstract.atEnd b off a = true) : ∃ p P, b.addr r = some p ∧ H.mem p = some P ∧
      addr P.val off = some t.stop ∧ H.Derives t.id p := by
  simp only [Abstract.atEnd, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at e
  obtain ⟨p, P, hp, hP, st, d⟩ := h _ e.2
  refine ⟨p, P, hp, hP, ?_, d⟩
  simp only at st
  rw [addr_eq (by omega)]
  congr 1
  omega

theorem Rep.advance {a : AbsToken} {t : Token} (h : Rep H r a t) :
    Rep H r (Abstract.advance a) ⟨t.id, t.stop + 1⟩ := by
  intro e m
  obtain ⟨e', m', rfl⟩ := List.mem_map.mp m
  obtain ⟨p, P, hp, hP, st, d⟩ := h _ m'
  exact ⟨p, P, hp, hP, by simp only; omega, d⟩

/-- `grow` advances one token in place, whose end the operand addresses. -/
theorem Reps.grow {b : CellRef} {off : Int} : ∀ {s s' : AbsState} {ts : List Token},
    Abstract.grow b off s = some s' → Reps H r s ts → ∃ l i stop l', ts = l ++ ⟨i, stop⟩ :: l' ∧
      (∃ p P, b.addr r = some p ∧ H.mem p = some P ∧ addr P.val off = some stop ∧ H.Derives i p) ∧
      Reps H r s' (l ++ ⟨i, stop + 1⟩ :: l')
  | [], _, _, h, _ => by simp [Abstract.grow] at h
  | a :: s, s', t :: ts, h, ⟨x, y⟩ => by
    simp only [Abstract.grow] at h
    split at h
    · next e =>
      cases h
      exact ⟨[], t.id, t.stop, ts, rfl, x.atEnd e, x.advance, y⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨s'', h, rfl⟩ := h
      obtain ⟨l, i, stop, l', rfl, cell, reps⟩ := Reps.grow h y
      exact ⟨t :: l, i, stop, l', rfl, cell, x, reps⟩

/-- Without a pointer operand a step reads runner cells only. -/
theorem runner_reads (v : H.Valid) {ins : Instr} (ex : Executes H.mem H.tr H.n k ins)
    (thr : ins.through = none) (c : Nat) (acc : Accesses H.mem (H.tr k) c) : c < H.floor := by
  rcases Accesses.of_instr ex.2.1 ex.2.2 acc with d | e
  · exact v.contract.seg.ordered.below (v.contract.seg.direct_runner ex.1 d)
  · rw [Instr.throughCell_none thr] at e; contradiction

/-- One assertion at a held end is a block of one store. -/
theorem stores_one {ins : Instr} (ex : Executes H.mem H.tr H.n k ins) (ha : ins.isAssert = true)
    {b : CellRef} {off : Int} (thr : ins.through = some (b, off)) {i stop p : Nat} {P : Felt}
    (hp : b.addr (H.tr k) = some p) (hP : H.mem p = some P) (cell : addr P.val off = some stop)
    (d : H.Derives i p) : Stores H k i stop [ins] where
  loaded := by simpa [wordsOf] using ex.2.1
  valid := by simp [ex.2.2]
  asserts := by simp [ha]
  cells j hj := by
    have : j = 0 := by simpa using hj
    subst this
    have hr : b.read H.mem (H.tr k) = some P := by simp [CellRef.read, hp, hP]
    simpa [Registers.afterAsserts] using (Instr.throughCell_some thr hr).trans cell
  derived j hj := by
    have : j = 0 := by simpa using hj
    subst this
    exact ⟨b, off, p, by simpa using thr, by simpa [Registers.afterAsserts] using hp, d⟩

theorem Holds.access (v : H.Valid) {ins : Instr} (ex : Executes H.mem H.tr H.n k ins)
    (h : Holds H k (H.tr k) s) : Holds H (k + 1) (H.tr k) (Abstract.access ins s) := by
  obtain ⟨ts, own, bd, reps⟩ := h
  unfold Abstract.access
  split
  · next thr =>
    exact ⟨ts, own.quiet v ⟨by omega, ex.1, fun j h0 h1 c acc => by
      have : j = k := by omega
      subst this
      exact .inl (.inl (runner_reads v ex thr c acc))⟩, bd, reps⟩
  · next b off thr =>
    split
    · next ha =>
      cases hg : Abstract.grow b off s with
      | none => exact .nil
      | some s' =>
        obtain ⟨l, i, stop, l', rfl, ⟨p, P, hp, hP, cell, d⟩, reps⟩ := reps.grow hg
        have st := stores_one ex ha thr hp hP cell d
        have own' := (own.perm List.perm_middle).grow v st (by have := ex.1; simp only [List.length_singleton]; omega)
        have hi := (own'.live _ List.mem_cons_self).1
        have inside := st.room v (j := 0) (by simp) (by simpa using ex.1) hi
        have hi : i < H.allocs.length := hi
        have below := v.contract.below _ (List.getElem_mem hi)
        simp only [Segment.has, Bool.and_eq_true, decide_eq_true_eq] at inside
        refine ⟨_, own'.perm List.perm_middle.symm, fun t m => ?_, reps⟩
        simp only [List.length_singleton, List.mem_append, List.mem_cons] at m
        rcases m with m | rfl | m
        · exact bd t (by simp [m])
        · simp only; omega
        · exact bd t (by simp [m])
    · exact .nil

theorem Holds.mint (v : H.Valid) {ins : Instr} (ex : Executes H.mem H.tr H.n k ins) {o : Nat}
    (pc : (H.tr k).pc = H.base + o) (h : Holds H k (H.tr k) s) :
    Holds H (k + 1) (H.tr k) (Abstract.mint H.sites o ins (Abstract.access ins s)) := by
  unfold Abstract.mint
  split
  · next a ha =>
    split
    · next thr =>
      have thr : ins.through = none := by simpa using thr
      obtain ⟨ts, own, bd, reps⟩ := h
      have mem := List.mem_of_find?_eq_some ha
      have good := List.find?_some ha
      simp only [Bool.and_eq_true, beq_iff_eq] at good
      have pc' : (H.tr k).pc = H.base + a.pc := by rw [pc, good.1]
      obtain ⟨i, d, P, hd, hP, der, own'⟩ := own.mint v ex.1 mem good.2 pc' (runner_reads v ex thr)
      obtain ⟨al, hal, _, hit⟩ := v.contract.complete k ex.1 a mem pc'
      have hv := hit.2.1
      simp only [CellRef.read, hd, Option.bind_some, hP, Option.map_some, Option.some.injEq] at hv
      have := (v.contract.above al hal).2
      have := v.contract.below al hal
      refine ⟨_, own', fun t m => ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp m with rfl | m
        · simp only; omega
        · exact bd t m
      · intro e m
        obtain rfl := List.mem_singleton.mp m
        exact ⟨d, P, hd, hP, rfl, der⟩
      · simpa [Abstract.access, thr] using reps
    · exact h.access v ex
  · exact h.access v ex

/-- An executed assertion makes its `learned` cells hold the right. -/
theorem Rep.learned {ins : Instr} (ex : Executes H.mem H.tr H.n k ins) {u : Registers}
    (sem : ins.Sem H.mem (H.tr k) u) {a : AbsToken} {t : Token} (bd : t.stop ≤ 2 ^ 64)
    (h : Rep H (H.tr k) a t) : Rep H (H.tr k) (Abstract.learned ins a ++ a) t := by
  intro e m
  rcases (List.mem_append.mp m).symm with m | m
  · exact h e m
  rcases ins with ⟨body, inc⟩
  rename e ∈ Abstract.learned _ a => mem
  clear m
  unfold Abstract.learned at mem
  split at mem
  · next x y hb =>
    simp only at hb
    subst hb
    obtain ⟨⟨w, hx, hy⟩, _⟩ := sem
    simp only [CellRef.read, ResOperand.eval, Option.bind_eq_some_iff] at hx hy
    obtain ⟨px, ax, hx⟩ := hx
    obtain ⟨py, ay, hy⟩ := hy
    have cp : Instr.copies ⟨.assertEq x (.deref y), inc⟩ H.mem (H.tr k) = some (px, py) := by
      simp [Instr.copies, ax, ay]
    rcases List.mem_append.mp mem with m | m <;> obtain ⟨e', m', rfl⟩ := List.mem_map.mp m <;>
      obtain ⟨mm, q⟩ := List.mem_filter.mp m' <;> obtain rfl := eq_of_beq q
    · obtain ⟨p, P, hp, hP, st, d⟩ := h _ mm
      rw [ay] at hp; cases hp
      rw [hy] at hP; cases hP
      exact ⟨px, w, ax, hx, st, .copy ex cp d⟩
    · obtain ⟨p, P, hp, hP, st, d⟩ := h _ mm
      rw [ax] at hp; cases hp
      rw [hx] at hP; cases hP
      exact ⟨py, w, ay, hy, st, .store ex cp d⟩
  · next x y v hb =>
    simp only at hb
    subst hb
    obtain ⟨⟨w, hx, hy⟩, _⟩ := sem
    simp only [CellRef.read, ResOperand.eval, DerefOrImm.eval, Operation.apply, Option.map_some,
      Option.bind_eq_some_iff, Option.some.injEq] at hx hy
    obtain ⟨px, ax, hx⟩ := hx
    obtain ⟨Y, ⟨py, ay, hY⟩, rfl⟩ := hy
    have cp : Instr.offsets ⟨.assertEq x (.binOp .add y (.imm v)), inc⟩ (H.tr k) = some (px, py) := by
      simp [Instr.offsets, ax, ay]
    obtain ⟨e', m', rfl⟩ := List.mem_map.mp mem
    obtain ⟨mm, q⟩ := List.mem_filter.mp m'
    simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at q
    obtain ⟨⟨rfl, v0⟩, v1⟩ := q
    obtain ⟨p, P, hp, hP, st, d⟩ := h _ mm
    rw [ay] at hp; cases hp
    rw [hY] at hP; cases hP
    have big : 2 ^ 64 < PRIME := by rw [PRIME_eq]; decide
    refine ⟨px, _, ax, hx, ?_, .offset ex cp d⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le v0
    have := HairyCairoSpec.Refine.Ownership.Composed.Felt.val_add_ofInt (y := Y) (b := n) (by omega)
    rw [this]
    simp only [Int.toNat_natCast]
    omega
  · simp at mem

/-- `moves` is the change of `ap`, and the frame stays. -/
theorem moves_sound {ins : Instr} {m : Memory} {x y : Registers} (sem : ins.Sem m x y)
    (hap : x.ap < 2 ^ 64) {d : Nat} (h : moves ins = some d) : y.ap = x.ap + d ∧ y.fp = x.fp := by
  rcases ins with ⟨body, inc⟩
  cases body with
  | assertEq a b => cases h; exact ⟨sem.2.2.1, sem.2.2.2⟩
  | qm31 a b c d => cases h; exact ⟨sem.2.2.1, sem.2.2.2⟩
  | jump a b => cases h; obtain ⟨_, _, _, h1, h2⟩ := sem; exact ⟨h1, h2⟩
  | jnz a b => cases h; obtain ⟨_, _, _, _, h1, h2⟩ := sem; exact ⟨h1, h2⟩
  | addAp a =>
    cases a with
    | imm v =>
      simp only [moves] at h
      split at h
      · next hv =>
        cases h
        obtain ⟨w, hw, _, h1, h2⟩ := sem
        simp only [ResOperand.eval, Option.some.injEq] at hw
        subst hw
        have big : 2 ^ 65 < PRIME := by rw [PRIME_eq]; decide
        rw [Felt.val_ofInt_of_nonneg hv.1 (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        exact ⟨h1, h2⟩
      · contradiction
    | _ => simp [moves] at h
  | _ => simp [moves] at h

/-- **One step.** The rights `next` computes hold after the step. -/
theorem Holds.instr (v : H.Valid) {ins : Instr} (ex : Executes H.mem H.tr H.n k ins) {o : Nat}
    (pc : (H.tr k).pc = H.base + o) (hap : (H.tr k).ap < 2 ^ 64) (h : Holds H k (H.tr k) s) :
    Holds H (k + 1) (H.tr (k + 1)) (next H.sites o ins s) := by
  have sem := Instr.sem_of_step ex.2.2 ex.2.1 (v.trace k ex.1)
  unfold next
  split
  · next d hd =>
    obtain ⟨e1, e2⟩ := moves_sound sem hap hd
    have h1 : Holds H (k + 1) (H.tr k) (after H.sites o ins s) :=
      (h.mint v ex pc).map fun a t bd ra => Rep.learned ex sem bd ra
    refine h1.map fun a t _ ra e m => ?_
    obtain ⟨e', m', rfl⟩ := List.mem_map.mp m
    obtain ⟨p, P, hp, rest⟩ := ra _ m'
    exact ⟨p, P, by simpa [CellRef.addr_shift e1 e2] using hp, rest⟩
  · exact .nil

/-! ## Stores -/

/-- **A store at a held end is fresh.** Its cell satisfies `AppendProvenance`
and the step is the first access of the cell. -/
theorem Holds.store (v : H.Valid) {ins : Instr} (ex : Executes H.mem H.tr H.n k ins)
    (ha : ins.isAssert = true) {b : CellRef} {off : Int} (thr : ins.through = some (b, off))
    (h : Holds H k (H.tr k) s) (held : s.any (atEnd b off) = true) :
    ∃ cell, ins.throughCell H.mem (H.tr k) = some cell ∧
      AppendProvenance H.allocs H.mem H.tr k cell 1 ∧
      HeapFirst H.mem H.tr H.n H.layout cell k := by
  obtain ⟨ts, own, _, reps⟩ := h
  have find : ∀ {s : AbsState} {ts : List Token}, s.any (atEnd b off) = true → Reps H (H.tr k) s ts →
      ∃ a t, t ∈ ts ∧ Rep H (H.tr k) a t ∧ atEnd b off a = true := by
    intro s
    induction s with
    | nil => intro _ h; simp at h
    | cons a s ih =>
      intro ts h hr
      match ts, hr with
      | t :: ts, ⟨x, y⟩ =>
        simp only [List.any_cons, Bool.or_eq_true] at h
        rcases h with h | h
        · exact ⟨a, t, List.mem_cons_self, x, h⟩
        · obtain ⟨a, t', m, ra, e⟩ := ih h y
          exact ⟨a, t', List.mem_cons_of_mem _ m, ra, e⟩
  obtain ⟨a, ⟨i, stop⟩, mem, ra, e⟩ := find held reps
  obtain ⟨p, P, hp, hP, cell, d⟩ := ra.atEnd e
  have st := stores_one ex ha thr hp hP cell d
  obtain ⟨l, l', rfl⟩ := List.append_of_mem mem
  have own' := own.perm List.perm_middle
  have prov := own'.provenance v st (len := 1) (by simp) ex.1
  have hr : b.read H.mem (H.tr k) = some P := by simp [CellRef.read, hp, hP]
  have hc : ins.throughCell H.mem (H.tr k) = some stop := (Instr.throughCell_some thr hr).trans cell
  refine ⟨stop, hc, prov, ?_⟩
  obtain ⟨hi, _, _, tail⟩ := own'.live _ List.mem_cons_self
  have inside := st.room v (j := 0) (by simp) (by simpa using ex.1) hi
  refine ⟨ex.1, v.heap_cell inside, Step.accesses_through (v.trace k ex.1) ex.2.1 ex.2.2 hc,
    fun j hj => ?_⟩
  refine Step.hide_of_avoids (v.trace j (Nat.lt_trans hj ex.1))
    (fun w i hw hd => v.plain j (Nat.lt_trans hj ex.1) w i hw hd) fun c acc => ?_
  simp only [only, beq_eq_false_iff_ne, ne_eq]
  rintro rfl
  exact tail _ inside (Nat.le_refl _) ⟨j, hj, acc⟩

end HairyCairoSpec.Refine.Ownership.Abstract
