import HairyCairoSpec.Refine.ArenaLog
import HairyCairoSpec.Trust.Arena

/-! # What the arena check gives every read of a run

`DictFlow` shows that a checked program keeps its dictionaries apart: its
invocations act on a ledger with one entry per dictionary. This file adds the
machine evidence. `Trust.ArenaCondition` is the one premise: the run started from the
wrapper's empty arena record, and the wrapper's `validate_segment_arena`
accepted the arena pointer the program returned, in the same memory.

`dictionaries` is the result, for a run that left no dictionary open. Each
dictionary was squashed in its own table row, and every read of it returned the
value of the last write to that key in that dictionary, or zero if there was
none (`Dict.Keeps`). `apart` says that the pointer of an access belongs to one
dictionary only, so the ledger is not a choice of the prover. `explained`
states the result for each invocation (`Explained`), and `Plan.consistent` for
a whole checked program.
-/

namespace HairyCairoSpec.Refine.DictFlow

open HairyCairoSpec.Casm HairyCairoSpec.Sierra HairyCairoSpec.Sierra.Dictionary
open HairyCairoSpec.Refine.WriteOnce HairyCairoSpec.Refine.WriteOnce.Arena
open HairyCairoSpec.Refine.Squash (Checked Pinned)
open HairyCairoSpec.Trust (ArenaCondition)

/-! ## The conclusion -/

/-- The value of the last access to `key`, or zero. -/
def lastWrite (log : List Access) (key : Felt) : Felt :=
  ((log.reverse.find? fun a => a.key == key).map Access.value).getD 0

/-- Every read returned the last value written before it. -/
def Dict.Keeps (D : Dict) : Prop :=
  ∀ i (h : i < D.log.length), D.log[i].previous = lastWrite (D.log.take i) D.log[i].key

theorem lastWrite_append (log : List Access) (a : Access) (key : Felt) :
    lastWrite (log ++ [a]) key = if key = a.key then a.value else lastWrite log key := by
  unfold lastWrite
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
  by_cases h : a.key = key
  · simp [h]
  · have : (a.key == key) = false := by simp [h]
    rw [this, ite_eq_right (Ne.symm h)]

/-! ## The invariant -/

/-- The three cells of a finished access. -/
private def Cells (H : Heap) (a : Nat) (x : Access) : Prop :=
  H a = some x.key ∧ H (a + 1) = some x.previous ∧ H (a + 2) = some x.value

/-- What the machine left behind for one dictionary. -/
private structure Kept (H : Heap) (D : Dict) (ends : List (Felt × Felt)) : Prop where
  start : D.start.val < 2 ^ 64
  bound : ∀ i, i < D.log.length → D.start.val + i * 3 < 2 ^ 64
  cells : ∀ i (h : i < D.log.length), Cells H (D.start.val + i * 3) D.log[i]
  inside : ∀ key prev, D.status = .inside key prev → D.start.val + D.log.length * 3 < 2 ^ 64 ∧
    H (D.start.val + D.log.length * 3) = some key ∧ H (D.start.val + D.log.length * 3 + 1) = some prev
  done : ∀ k, D.status = .done k → ∃ p rc gas rc' gas' q out stop,
    ends[k]? = some (p, D.at D.log.length) ∧ rc.val < 2 ^ 64 ∧ out.val < 2 ^ 64 ∧ Checked H rc.val rc'.val ∧
    (dictSquash H).rel 0 [[rc], [gas], [p], [D.at D.log.length]] [[rc'], [gas'], [q], [out, stop]]

private structure Inv (H : Heap) (info : Felt) (L : Ledger) : Prop where
  log : Log H info L.arena (L.dicts.map Dict.start) L.ends
  kept : ∀ (d : Nat) (D : Dict), L.dicts[d]? = some D → Kept H D L.ends
  once : ∀ (d e : Nat) (D E : Dict) (k : Nat), L.dicts[d]? = some D → L.dicts[e]? = some E →
    D.status = .done k → E.status = .done k → d = e

private theorem Kept.at_val {H : Heap} {D : Dict} {ends : List (Felt × Felt)} (h : Kept H D ends) :
    (D.at D.log.length).val = D.start.val + D.log.length * 3 := by
  have prime := PRIME_eq
  have : D.start.val + D.log.length * 3 < 2 ^ 64 + 3 := by
    have := h.start
    rcases Nat.eq_zero_or_pos D.log.length with z | pos
    · omega
    · have := h.bound (D.log.length - 1) (by omega); omega
  exact Squash.plus_val (by omega)

private theorem set_get {ds : List Dict} {d e : Nat} {E F : Dict} (h : (ds.set d E)[e]? = some F) :
    e = d ∧ F = E ∨ e ≠ d ∧ ds[e]? = some F := by
  rw [List.getElem?_set] at h
  split at h
  · next eq =>
    split at h <;> cases h
    exact .inl ⟨eq.symm, rfl⟩
  · next ne => exact .inr ⟨Ne.symm ne, h⟩

/-- An address in the field is one of two naturals. -/
private theorem reduce {H : Heap} (field : ∀ a, H a = H (a % PRIME)) {p : Felt} {a : Nat} (h : Address p a) (i : Nat) :
    H (a + i) = H (p.val + i) := by
  rw [field (a + i), field (p.val + i), h.1, Nat.mod_add_mod]

private theorem reduce_sub {H : Heap} (field : ∀ a, H a = H (a % PRIME)) {p : Felt} {a i : Nat} (h : Address p a)
    (lo : i ≤ p.val) : H (a - i) = H (p.val - i) := by
  have e : a = p.val + PRIME * (a / PRIME) := by rw [h.1]; exact (Nat.mod_add_div ..).symm
  rw [field (a - i), show a - i = (p.val - i) + PRIME * (a / PRIME) by omega, Nat.add_mul_mod_self_left, ← field]

private theorem map_set {ds : List Dict} {d : Nat} {D E : Dict} (h : ds[d]? = some D) (s : E.start = D.start) :
    (ds.set d E).map Dict.start = ds.map Dict.start := by
  rw [List.map_set, s]
  obtain ⟨hd, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact (List.ext_getElem? fun i => by
    rw [List.getElem?_set]; split
    · next e => subst e; simp [hd]
    · rfl)

private theorem Inv.step {H : Heap} {info : Felt} (field : ∀ a, H a = H (a % PRIME)) {op : Op}
    {vals outs : List Value} {L M : Ledger} (inv : Inv H info L) (st : Step H op vals outs L M)
    (real : Trust.RealCells H op vals outs) : Inv H info M := by
  have prime := PRIME_eq
  cases st with
  | move => exact inv
  | @new _ start rel =>
    obtain ⟨-, p, a, info', count, closed, start', vs, addr, alloc, ws⟩ := rel
    cases vs; cases ws
    obtain ⟨arenaBound, startBound⟩ := real
    have low := inv.log.last.1
    have alloc : Allocation H L.arena.val info' count closed start := by
      obtain ⟨-, a3, a2, a1, b0, b1, b2, slot⟩ := alloc
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, slot⟩
      · rw [← reduce_sub field addr (by omega)]; exact a3
      · rw [← reduce_sub field addr (by omega)]; exact a2
      · rw [← reduce_sub field addr (by omega)]; exact a1
      · rw [← b0]; exact (reduce field addr 0).symm
      · rw [← reduce field addr]; exact b1
      · rw [← reduce field addr]; exact b2
    refine ⟨?_, fun d D hd => ?_, fun d e D E k hd he sd se => ?_⟩
    · show Log H info (L.arena + 3) ((L.dicts ++ [_]).map Dict.start) L.ends
      rw [List.map_append]
      exact inv.log.new (by omega) alloc
    · rcases List.mem_append.mp (List.mem_of_getElem? hd) with h | h
      · obtain ⟨e, he⟩ := List.getElem?_of_mem h
        exact inv.kept e D he
      · cases List.mem_singleton.mp h
        exact ⟨startBound, by simp, by simp, by simp, by simp⟩
    · have old : ∀ (d : Nat) (D : Dict), (L.dicts ++ [⟨start, [], .idle⟩])[d]? = some D → D.status = .done k →
          L.dicts[d]? = some D := fun d D hd sd => by
        rw [List.getElem?_append] at hd
        split at hd
        · exact hd
        · have := List.mem_singleton.mp (List.mem_of_getElem? hd)
          subst this; cases sd
      exact inv.once d e D E k (old d D hd sd) (old e E he se) sd se
  | @get _ d D key previous hd idle rel =>
    obtain ⟨-, p, key', a, prev, vs, addr, ⟨hk, hp⟩, ws⟩ := rel
    cases vs
    simp only [List.cons.injEq, and_true] at ws
    obtain ⟨-, rfl⟩ := ws
    have kept := inv.kept d D hd
    have size := kept.at_val
    have real : (D.at D.log.length).val < 2 ^ 64 := real
    refine ⟨?_, fun e E he => ?_, fun e f E F k he hf se sf => ?_⟩
    · show Log H info L.arena _ _
      rw [map_set (E := { D with status := .inside key previous }) hd rfl]; exact inv.log
    · rcases set_get he with ⟨rfl, rfl⟩ | ⟨-, he⟩
      · refine ⟨kept.start, kept.bound, kept.cells, fun k' p' eq => ?_, fun k eq => (by cases eq)⟩
        cases eq
        refine ⟨by rw [← size]; exact real, ?_, ?_⟩
        · show H (D.start.val + D.log.length * 3) = _
          rw [← size, ← hk]; exact (reduce field addr 0).symm
        · show H (D.start.val + D.log.length * 3 + 1) = _
          rw [← size, ← reduce field addr]; exact hp
      · exact inv.kept e E he
    · rcases set_get he with ⟨rfl, rfl⟩ | ⟨-, he⟩
      · cases se
      · rcases set_get hf with ⟨rfl, rfl⟩ | ⟨-, hf⟩
        · cases sf
        · exact inv.once e f E F k he hf se sf
  | @finalize _ d D key previous value hd open' rel =>
    obtain ⟨-, p, value', a, vs, addr, ⟨pos, hv⟩, ws⟩ := rel
    cases vs
    have kept := inv.kept d D hd
    obtain ⟨low, hk, hp⟩ := kept.inside key previous open'
    have size : (D.at (D.log.length + 1)).val = D.start.val + D.log.length * 3 + 3 := by
      have : (D.at (D.log.length + 1)).val = D.start.val + (D.log.length + 1) * 3 := Squash.plus_val (by omega)
      omega
    rw [reduce_sub field addr (by omega), size] at hv
    refine ⟨?_, fun e E he => ?_, fun e f E F k he hf se sf => ?_⟩
    · show Log H info L.arena _ _
      rw [map_set (E := ⟨D.start, D.log ++ [Access.mk key previous value], .idle⟩) hd rfl]; exact inv.log
    · rcases set_get he with ⟨rfl, rfl⟩ | ⟨-, he⟩
      · refine ⟨kept.start, fun i hi => ?_, fun i hi => ?_, fun _ _ eq => (by cases eq), fun k eq => by cases eq⟩
        · simp only [List.length_append, List.length_singleton] at hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
          · exact kept.bound i lt
          · exact low
        · simp only [List.length_append, List.length_singleton] at hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
          · simp only [List.getElem_append_left lt]; exact kept.cells i lt
          · simp only [List.getElem_concat_length]
            exact ⟨hk, hp, hv⟩
      · exact inv.kept e E he
    · rcases set_get he with ⟨rfl, rfl⟩ | ⟨-, he⟩
      · cases se
      · rcases set_get hf with ⟨rfl, rfl⟩ | ⟨-, hf⟩
        · cases sf
        · exact inv.once e f E F k he hf se sf
  | @squash _ d D rc gas rc' gas' q out stop hd idle rel =>
    obtain ⟨rcBound, arenaBound, outBound, -, valid⟩ := real
    have kept := inv.kept d D hd
    have fresh : ∀ (e : Nat) (E : Dict), L.dicts[e]? = some E → E.status ≠ .done L.ends.length := fun e E he eq => by
      obtain ⟨_, _, _, _, _, _, _, _, at', -⟩ := (inv.kept e E he).done _ eq
      simp at at'
    refine ⟨?_, fun e E he => ?_, fun e f E F k he hf se sf => ?_⟩
    · show Log H info q _ _
      rw [map_set (E := { D with status := .done L.ends.length }) hd rfl]
      refine inv.log.squash (by omega) (valid.sub (Nat.le_refl _) ?_) rel
      obtain ⟨-, _, _, _, _, _, _, _, _, _, u, vs, ws, trace⟩ := id rel
      cases vs; cases ws
      exact Squash.trace_forward trace rcBound
    · rcases set_get he with ⟨rfl, rfl⟩ | ⟨-, he⟩
      · refine ⟨kept.start, kept.bound, kept.cells, fun _ _ eq => (by cases eq), fun k eq => ?_⟩
        cases eq
        exact ⟨_, rc, gas, rc', gas', q, out, stop, List.getElem?_concat_length, rcBound, outBound, valid, rel⟩
      · have old := inv.kept e E he
        refine ⟨old.start, old.bound, old.cells, old.inside, fun k eq => ?_⟩
        obtain ⟨p, rc, gas, rc', gas', q, out, stop, at', rest⟩ := old.done k eq
        exact ⟨p, rc, gas, rc', gas', q, out, stop,
          (List.getElem?_append_left (List.getElem?_eq_some_iff.mp at').1).trans at', rest⟩
    · rcases set_get he with ⟨rfl, rfl⟩ | ⟨-, he'⟩ <;> rcases set_get hf with ⟨rfl, rfl⟩ | ⟨-, hf'⟩
      · rfl
      · cases se; exact absurd sf (fresh f F hf')
      · cases sf; exact absurd se (fresh e E he')
      · exact inv.once e f E F k he' hf' se sf

private theorem Inv.track {H : Heap} {info : Felt} (field : ∀ a, H a = H (a % PRIME)) {op : Nat → Option Op}
    {es : List Call} {L M : Ledger} (track : Track op H es L M) (inv : Inv H info L)
    (real : ∀ e ∈ es, ∀ o, op e.site = some o → Trust.RealCells H o e.ins e.outs) : Inv H info M := by
  induction track with
  | nil => exact inv
  | cons ho st _ ih =>
    exact ih (inv.step field st (real _ List.mem_cons_self _ ho)) fun e he => real e (List.mem_cons_of_mem _ he)

/-! ## Histories -/

private theorem History.log {H : Heap} {start n : Nat} {state : State} (h : History H start n state) :
    ∀ {log : List Access}, log.length = n → (∀ i (hi : i < log.length), Cells H (start + i * 3) log[i]) →
      state = lastWrite log ∧ ∀ i (hi : i < log.length), log[i].previous = lastWrite (log.take i) log[i].key := by
  induction h with
  | empty =>
    intro log len _
    cases List.length_eq_zero_iff.mp len
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | @next n before key value _ opened closed ih =>
    intro log len cells
    obtain ⟨front, x, rfl⟩ : ∃ front x, log = front ++ [x] :=
      ⟨log.dropLast, log.getLast (by intro e; simp [e] at len), (List.dropLast_concat_getLast _).symm⟩
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at len
    subst len
    obtain ⟨state, all⟩ := ih (log := front) rfl fun i hi => by
      have := cells i (by simp; omega)
      rwa [List.getElem_append_left hi] at this
    have last := cells front.length (by simp)
    rw [List.getElem_concat_length rfl] at last
    obtain ⟨hk, hp, hv⟩ := last
    cases hk.symm.trans opened.1
    have hp := Option.some.inj (hp.symm.trans opened.2)
    cases hv.symm.trans closed.2
    refine ⟨funext fun k => ?_, fun i hi => ?_⟩
    · rw [lastWrite_append, update, state]
    · simp only [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
      · rw [List.getElem_append_left lt, List.take_append_of_le_length (Nat.le_of_lt lt)]
        exact all i lt
      · rw [List.getElem_concat_length rfl, List.take_left' rfl, hp, state]

/-! ## The theorem -/

/-- What one accepted run says about its dictionaries. -/
structure Accounted (H : Heap) (info : Felt) (M : Ledger) : Prop where
  /-- Every read of every dictionary returned the last value written to that key in it, or zero. -/
  keeps : ∀ D ∈ M.dicts, D.Keeps
  /-- One pointer belongs to one dictionary, at one position. -/
  apart : ∀ (d e : Nat) (D E : Dict) (i j : Nat), M.dicts[d]? = some D → M.dicts[e]? = some E →
    i ≤ D.log.length → j ≤ E.log.length → D.at i = E.at j → d = e ∧ i = j
  /-- The squash that finished a dictionary looked up that dictionary's own start. -/
  linked : ∀ (d : Nat) (D : Dict) (k : Nat) (a : Felt), M.dicts[d]? = some D → D.status = .done k →
    M.ends[k]? = some (a, D.at D.log.length) → D.start.val < 2 ^ 64 ∧
      (D.at D.log.length).val = D.start.val + D.log.length * 3 ∧ Pinned H a (D.at D.log.length) D.start
  /-- The rows of the arena table are the dictionaries, in order. -/
  validated : ∃ fin, Validated H info (M.dicts.map Dict.start) M.ends fin

theorem dictionaries {op : Nat → Option Op} {H : Memory} {es : List Call} {p : Felt} {M : Ledger}
    (env : ArenaCondition op H es p M.arena) (track : Track op H es ⟨p, [], []⟩ M)
    (closed : ∀ D ∈ M.dicts, ∃ k, D.status = .done k) : ∃ info, Accounted H info M := by
  have prime := PRIME_eq
  obtain ⟨field, ⟨info, low, base, i0, i1, i2⟩, ⟨k, steps, s, u, code, ok, small, run, out, short, passed⟩, real⟩ := env
  have inv : Inv H info M := Inv.track field track ⟨.init base i0 i1 i2, fun _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩ real
  have pick : ∀ d : Nat, ∃ k, ∀ D : Dict, M.dicts[d]? = some D → D.status = .done k := fun d => by
    cases h : M.dicts[d]? with
    | none => exact ⟨0, by simp⟩
    | some D =>
      obtain ⟨k, hk⟩ := closed D (List.mem_of_getElem? h)
      exact ⟨k, fun E e => by cases e; exact hk⟩
  obtain ⟨fin, hfin⟩ := Classical.axiomOfChoice pick
  have at' : ∀ (d : Nat) (hd : d < (M.dicts.map Dict.start).length), ∃ D : Dict, M.dicts[d]? = some D ∧
      (M.dicts.map Dict.start)[d] = D.start := fun d hd => by
    simp only [List.length_map] at hd
    exact ⟨M.dicts[d], List.getElem?_eq_getElem hd, by simp⟩
  have paired : Paired (M.dicts.map Dict.start) M.ends fin := by
    refine ⟨fun d hd => ?_, fun d e hd he eq => ?_, fun d hd hf => ?_⟩
    · obtain ⟨D, h, -⟩ := at' d hd
      obtain ⟨_, _, _, _, _, _, _, _, e, -⟩ := (inv.kept d D h).done _ (hfin d D h)
      exact (List.getElem?_eq_some_iff.mp e).1
    · obtain ⟨D, h, -⟩ := at' d hd
      obtain ⟨E, g, -⟩ := at' e he
      exact inv.once d e D E _ h g (hfin d D h) (eq ▸ hfin e E g)
    · obtain ⟨D, h, st⟩ := at' d hd
      have kept := inv.kept d D h
      obtain ⟨_, _, _, _, _, _, _, _, e, -⟩ := kept.done _ (hfin d D h)
      refine ⟨D.log.length, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos D.log.length with z | pos
        · omega
        · have := kept.bound (D.log.length - 1) (by omega); omega
      · rw [(List.getElem?_eq_some_iff.mp e).2, st]; rfl
  have valid := inv.log.checked code ok small run out short passed low paired
  refine ⟨info, ?_, ?_, ?_, fin, valid⟩
  · intro D hD
    obtain ⟨d, h⟩ := List.getElem?_of_mem hD
    have hd : d < (M.dicts.map Dict.start).length := by
      simpa using (List.getElem?_eq_some_iff.mp h).1
    have hf := paired.range d hd
    obtain ⟨D', h', st⟩ := at' d hd
    cases h.symm.trans h'
    have kept := inv.kept d D h
    obtain ⟨p', rc, gas, rc', gas', q, out', stop, e, rcB, outB, chk, rel⟩ := kept.done _ (hfin d D h)
    have link := valid.pinned d hd hf
    rw [(List.getElem?_eq_some_iff.mp e).2, st] at link
    obtain ⟨-, _, _, _, _, _, _, _, _, _, u, vs, ws, trace⟩ := rel
    cases vs; cases ws
    obtain ⟨len, -, state, keys, hist, -⟩ := Squash.trace_history trace rcB kept.start outB (link.registered trace rcB chk) chk
    rw [kept.at_val] at len
    exact (History.log hist (log := D.log) (by omega) kept.cells).2
  · obtain ⟨start, stop, chain, fwd, off⟩ := valid.chained
    have place : ∀ (d : Nat) (D : Dict) (i : Nat), M.dicts[d]? = some D → i ≤ D.log.length →
        d < (M.dicts.map Dict.start).length ∧ i * 3 < 2 ^ 66 ∧ start d + i * 3 ≤ stop d ∧ stop d < PRIME ∧
        (D.at i - (M.dicts.map Dict.start)[0]!).val = start d + i * 3 := fun d D i h hi => by
      have hd : d < (M.dicts.map Dict.start).length := by
        simpa using (List.getElem?_eq_some_iff.mp h).1
      have hf := paired.range d hd
      obtain ⟨D', h', st⟩ := at' d hd
      cases h.symm.trans h'
      have kept := inv.kept d D h
      obtain ⟨_, _, _, _, _, _, _, _, e, -⟩ := kept.done _ (hfin d D h)
      obtain ⟨a, b⟩ := off d hd hf
      rw [(List.getElem?_eq_some_iff.mp e).2] at b
      rw [st] at a
      have zero : (M.dicts.map Dict.start)[0]! = (M.dicts.map Dict.start)[0]'(by omega) :=
        getElem!_pos _ 0 (by omega)
      rw [zero]
      generalize (M.dicts.map Dict.start)[0]'(by omega) = z at a b
      have small : D.log.length * 3 < 2 ^ 64 + 3 := by
        rcases Nat.eq_zero_or_pos D.log.length with n | pos
        · omega
        · have := kept.bound (D.log.length - 1) (by omega); omega
      have shift : ∀ j, (D.at j - z).val = (start d + (j * 3) % PRIME) % PRIME := fun j => by
        rw [show D.at j - z = (D.start - z) + Felt.ofNat' (j * 3) by unfold Dict.at; grind,
          Felt.val_add, Felt.val_ofNat', a]
      have full := shift D.log.length
      have less := fwd d hd
      have sb : start d < PRIME := a ▸ Fin.isLt _
      rw [← b, Nat.mod_eq_of_lt (show D.log.length * 3 < PRIME by omega)] at full
      have fits : start d + D.log.length * 3 < PRIME := by
        refine Nat.lt_of_not_le fun big => ?_
        rw [Nat.mod_eq_sub_mod big, Nat.mod_eq_of_lt (by omega)] at full
        omega
      rw [Nat.mod_eq_of_lt fits] at full
      refine ⟨hd, by omega, by omega, by omega, ?_⟩
      rw [shift, Nat.mod_eq_of_lt (show i * 3 < PRIME by omega), Nat.mod_eq_of_lt (by omega)]
    intro d e D E i j h g hi hj eq
    obtain ⟨hd, -, di, -, vd⟩ := place d D i h hi
    obtain ⟨he, -, ej, -, ve⟩ := place e E j g hj
    rw [eq, ve] at vd
    rcases Nat.lt_trichotomy d e with lt | rfl | lt
    · have := chain.lt fwd lt he; omega
    · exact ⟨rfl, by omega⟩
    · have := chain.lt fwd lt hd; omega

  · intro d D k a h hs hk
    have hd : d < (M.dicts.map Dict.start).length := by
      simpa using (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨D', h', st⟩ := at' d hd
    cases h.symm.trans h'
    have kept := inv.kept d D h
    refine ⟨kept.start, kept.at_val, ?_⟩
    have same : k = fin d := by
      have := hs.symm.trans (hfin d D h)
      cases this; rfl
    subst same
    have link := valid.pinned d hd (paired.range d hd)
    rwa [(List.getElem?_eq_some_iff.mp hk).2, st] at link

/-! ## The invocations -/

/-- How a dictionary may change later in the run. -/
private def Grows (D E : Dict) : Prop :=
  E.start = D.start ∧ (∃ more, E.log = D.log ++ more) ∧
    ∀ key prev, D.status = .inside key prev → E = D ∨ ∃ value more, E.log = D.log ++ ⟨key, prev, value⟩ :: more

private theorem Grows.refl (D : Dict) : Grows D D := ⟨rfl, ⟨[], by simp⟩, fun _ _ _ => .inl rfl⟩

private theorem Grows.trans {D E F : Dict} (h : Grows D E) (g : Grows E F) : Grows D F := by
  obtain ⟨s, ⟨m, l⟩, o⟩ := h
  obtain ⟨s', ⟨m', l'⟩, o'⟩ := g
  refine ⟨s'.trans s, ⟨m ++ m', by rw [l', l, List.append_assoc]⟩, fun key prev st => ?_⟩
  rcases o key prev st with rfl | ⟨v, more, e⟩
  · exact o' key prev st
  · exact .inr ⟨v, more ++ m', by rw [l', e]; simp⟩

private theorem Step.grows {H : Heap} {op : Op} {vals outs : List Value} {L M : Ledger}
    (st : Step H op vals outs L M) {d : Nat} {D : Dict} (h : L.dicts[d]? = some D) :
    ∃ E, M.dicts[d]? = some E ∧ Grows D E := by
  have other : ∀ (e : Nat) (F G : Dict), L.dicts[e]? = some F → Grows F G →
      ∃ E, (L.dicts.set e G)[d]? = some E ∧ Grows D E := fun e F G hf g => by
    have hd := (List.getElem?_eq_some_iff.mp h).1
    by_cases eq : e = d
    · subst eq
      cases h.symm.trans hf
      exact ⟨G, by simp [hd], g⟩
    · exact ⟨D, by rw [List.getElem?_set_ne eq]; exact h, .refl D⟩
  cases st with
  | move => exact ⟨D, h, .refl D⟩
  | new => exact ⟨D, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1).trans h, .refl D⟩
  | get hf idle => exact other _ _ _ hf ⟨rfl, ⟨[], by simp⟩, fun _ _ e => by rw [idle] at e; cases e⟩
  | finalize hf inside =>
    exact other _ _ _ hf ⟨rfl, ⟨_, rfl⟩, fun _ _ e => by rw [inside] at e; cases e; exact .inr ⟨_, [], rfl⟩⟩
  | squash hf idle => exact other _ _ _ hf ⟨rfl, ⟨[], by simp⟩, fun _ _ e => by rw [idle] at e; cases e⟩

private theorem Track.grows {op : Nat → Option Op} {H : Heap} {es : List Call} {L M : Ledger}
    (track : Track op H es L M) : ∀ {d : Nat} {D : Dict}, L.dicts[d]? = some D →
      ∃ E, M.dicts[d]? = some E ∧ Grows D E := by
  induction track with
  | nil => exact fun h => ⟨_, h, .refl _⟩
  | cons _ st _ ih =>
    intro d D h
    obtain ⟨E, hE, g⟩ := st.grows h
    obtain ⟨F, hF, g'⟩ := ih hE
    exact ⟨F, hF, g.trans g'⟩

private theorem Step.ends {H : Heap} {op : Op} {vals outs : List Value} {L M : Ledger}
    (st : Step H op vals outs L M) : ∃ more, M.ends = L.ends ++ more := by
  cases st with
  | squash => exact ⟨_, rfl⟩
  | _ => exact ⟨[], (List.append_nil _).symm⟩

private theorem Track.ends {op : Nat → Option Op} {H : Heap} {es : List Call} {L M : Ledger}
    (track : Track op H es L M) : ∃ more, M.ends = L.ends ++ more := by
  induction track with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | cons _ st _ ih =>
    obtain ⟨a, ha⟩ := st.ends
    obtain ⟨b, hb⟩ := ih
    exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩

/-- What the ledger holds of one invocation, before the arena condition. -/
private def Recorded (H : Heap) (M : Ledger) : Op → Call → Prop
  | .move _, _ => True
  | .new, e => ∃ (d : Nat) (D : Dict) (p : Felt), M.dicts[d]? = some D ∧ e.ins = [[p]] ∧
      e.outs = [[p + Felt.ofNat' 3], [D.start]]
  | .get, e => ∃ (d i : Nat) (D : Dict) (a : Access), M.dicts[d]? = some D ∧ D.log[i]? = some a ∧
      e.ins = [[D.at i], [a.key]] ∧ e.outs = [[D.at (i + 1)], [a.previous]]
  | .finalize, e => ∃ (d i : Nat) (D : Dict) (a : Access), M.dicts[d]? = some D ∧ D.log[i]? = some a ∧
      e.ins = [[D.at (i + 1)], [a.value]] ∧ e.outs = [[D.at (i + 1)]]
  | .squash, e => ∃ (d k : Nat) (D : Dict) (rc gas p rc' gas' q out stop : Felt), M.dicts[d]? = some D ∧
      D.status = .done k ∧ M.ends[k]? = some (p, D.at D.log.length) ∧
      e.ins = [[rc], [gas], [p], [D.at D.log.length]] ∧ e.outs = [[rc'], [gas'], [q], [out, stop]] ∧
      (dictSquash H).rel 0 e.ins e.outs

/-- A squashed dictionary does not change. -/
private theorem Step.still {H : Heap} {op : Op} {vals outs : List Value} {L M : Ledger}
    (st : Step H op vals outs L M) {d k : Nat} {D : Dict} (h : L.dicts[d]? = some D) (s : D.status = .done k) :
    M.dicts[d]? = some D := by
  have other : ∀ (e : Nat) (F G : Dict), L.dicts[e]? = some F → F.status ≠ .done k →
      (L.dicts.set e G)[d]? = some D := fun e F G hf ne => by
    rw [List.getElem?_set_ne (fun eq => by subst eq; cases h.symm.trans hf; exact ne s)]; exact h
  cases st with
  | move => exact h
  | new => exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1).trans h
  | get hf idle => exact other _ _ _ hf (by rw [idle]; intro e; cases e)
  | finalize hf inside => exact other _ _ _ hf (by rw [inside]; intro e; cases e)
  | squash hf idle => exact other _ _ _ hf (by rw [idle]; intro e; cases e)

private theorem Track.still {op : Nat → Option Op} {H : Heap} {es : List Call} {L M : Ledger}
    (track : Track op H es L M) {d k : Nat} {D : Dict} (h : L.dicts[d]? = some D) (s : D.status = .done k) :
    M.dicts[d]? = some D := by
  induction track with
  | nil => exact h
  | cons _ st _ ih => exact ih (st.still h s)

private theorem Track.recorded {op : Nat → Option Op} {H : Heap} {es : List Call} {L M : Ledger}
    (track : Track op H es L M) (closed : ∀ D ∈ M.dicts, ∃ k, D.status = .done k) :
    ∀ e ∈ es, ∀ o, op e.site = some o → Recorded H M o e := by
  induction track with
  | nil => intro e he; cases he
  | @cons e es o L M N ho st rest ih =>
    intro f hf o' hg
    rcases List.mem_cons.mp hf with rfl | hf
    · cases ho.symm.trans hg
      obtain ⟨site, ins, outs⟩ := f
      cases st with
      | move => trivial
      | @new _ start rel =>
        obtain ⟨E, hE, g, -⟩ := rest.grows (d := L.dicts.length) (D := ⟨start, [], .idle⟩) (by simp)
        exact ⟨_, E, _, hE, rfl, by rw [g]⟩
      | @get _ d D key previous hd idle rel =>
        have here : (L.dicts.set d { D with status := .inside key previous })[d]? =
            some { D with status := .inside key previous } := by
          simp [(List.getElem?_eq_some_iff.mp hd).1]
        obtain ⟨E, hE, start, -, o⟩ := rest.grows here
        rcases o key previous rfl with rfl | ⟨value, more, log⟩
        · obtain ⟨k, hk⟩ := closed _ (List.mem_of_getElem? hE)
          cases hk
        · have same : ∀ n, D.at n = E.at n := fun n => by unfold Dict.at; rw [start]
          exact ⟨d, D.log.length, E, ⟨key, previous, value⟩, hE, by simp [log], by simp only [same],
            by simp only [same]⟩
      | @finalize _ d D key previous value hd inside rel =>
        have here : (L.dicts.set d ⟨D.start, D.log ++ [⟨key, previous, value⟩], .idle⟩)[d]? =
            some ⟨D.start, D.log ++ [⟨key, previous, value⟩], .idle⟩ := by
          simp [(List.getElem?_eq_some_iff.mp hd).1]
        obtain ⟨E, hE, start, ⟨more, log⟩, -⟩ := rest.grows here
        have same : ∀ n, D.at n = E.at n := fun n => by unfold Dict.at; rw [start]
        exact ⟨d, D.log.length, E, ⟨key, previous, value⟩, hE, by simp [log], by simp only [same],
          by simp only [same]⟩
      | @squash _ d D rc gas rc' gas' q out stop hd idle rel =>
        have here : (L.dicts.set d { D with status := .done L.ends.length })[d]? =
            some { D with status := .done L.ends.length } := by
          simp [(List.getElem?_eq_some_iff.mp hd).1]
        obtain ⟨more, ends⟩ := rest.ends
        exact ⟨d, L.ends.length, _, rc, gas, L.arena, rc', gas', q, out, stop, rest.still here rfl, rfl,
          by simp [ends, Dict.at], rfl, rfl, rel⟩
    · exact ih closed f hf o' hg

/-- What a run under the arena condition says of one invocation. `M` is the final ledger. -/
def Explained (H : Heap) (M : Ledger) : Op → Call → Prop
  /- Not a dictionary operation. -/
  | .move _, _ => True
  /- The result is the start of a dictionary. -/
  | .new, e => ∃ (d : Nat) (D : Dict) (p : Felt), M.dicts[d]? = some D ∧ e.ins = [[p]] ∧
      e.outs = [[p + Felt.ofNat' 3], [D.start]]
  /- **The result is the last value written to the key in that dictionary before
  this access, or zero.** -/
  | .get, e => ∃ (d i : Nat) (D : Dict) (key : Felt), M.dicts[d]? = some D ∧ i < D.log.length ∧
      e.ins = [[D.at i], [key]] ∧ e.outs = [[D.at (i + 1)], [lastWrite (D.log.take i) key]]
  /- The value is the one written by that access. -/
  | .finalize, e => ∃ (d i : Nat) (D : Dict) (a : Access), M.dicts[d]? = some D ∧ D.log[i]? = some a ∧
      e.ins = [[D.at (i + 1)], [a.value]] ∧ e.outs = [[D.at (i + 1)]]
  /- The output is the summary of that dictionary's own accesses, and the gas
  credit counts its repeated accesses. -/
  | .squash, e => ∃ (d : Nat) (D : Dict) (rc gas p rc' gas' q out stop : Felt) (u : Usage),
      M.dicts[d]? = some D ∧ e.ins = [[rc], [gas], [p], [D.at D.log.length]] ∧
      e.outs = [[rc'], [gas'], [q], [out, stop]] ∧ u.count = D.log.length ∧
      Squash.Correct H D.start (D.at D.log.length) out stop u ∧ rc.val + 2 ≤ rc'.val ∧ q.val = p.val + 3 ∧
      gas'.val = gas.val + u.repeated * 4050

/-- **Every dictionary invocation of the run is explained by the ledger.** -/
theorem explained {op : Nat → Option Op} {H : Memory} {es : List Call} {p : Felt} {M : Ledger}
    (env : ArenaCondition op H es p M.arena) (track : Track op H es ⟨p, [], []⟩ M)
    (closed : ∀ D ∈ M.dicts, ∃ k, D.status = .done k) :
    ∀ e ∈ es, ∀ o, op e.site = some o → Explained H M o e := by
  intro e he o hg
  obtain ⟨info, all⟩ := dictionaries env track closed
  have seen := track.recorded closed e he o hg
  cases o with
  | move => trivial
  | new => exact seen
  | finalize => exact seen
  | get =>
    obtain ⟨d, i, D, a, hd, hi, ins, outs⟩ := seen
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    exact ⟨d, i, D, _, hd, lt, ins, by rw [outs, all.keeps D (List.mem_of_getElem? hd) i lt]⟩
  | squash =>
    obtain ⟨d, k, D, rc, gas, a, rc', gas', q, out, stop, hd, hs, hk, ins, outs, rel⟩ := seen
    have real := env.real e he _ hg
    rw [ins, outs] at rel real
    obtain ⟨rcB, arenaB, outB, gasB, chk⟩ := real
    obtain ⟨startB, size, link⟩ := all.linked d D k a hd hs hk
    obtain ⟨-, _, _, _, _, _, _, _, _, _, u, vs, ws, trace⟩ := rel
    cases vs; cases ws
    have right := Squash.trace_history trace rcB startB outB (link.registered trace rcB chk) chk
    refine ⟨d, D, rc, gas, a, rc', gas', q, out, stop, u, hd, ins, outs, ?_, right,
      Squash.trace_forward trace rcB, ?_, ?_⟩
    · have := right.1; omega
    · obtain ⟨-, _, _, _, _, _, rfl, _⟩ := trace
      exact Squash.plus_three (by have := PRIME_eq; omega)
    · exact (Squash.trace_correct trace ⟨rcB, arenaB, startB, outB, gasB, link.registered trace rcB chk, chk⟩).2.2.2.1

/-! ## Programs -/

/-- One arena pointer and no other token. -/
def arenaOnly (ss : List Slot) : Bool := ss.filter (fun s => !tokenless s) == [(1, .cell .arena)]

private theorem arenaOnly_toks : ∀ {ss : List Slot} {vs : List Value}, arenaOnly ss = true → Fits ss vs →
    ∃ p, toks ss vs = [(.arena, p)]
  | [], _, h, _ => by simp [arenaOnly] at h
  | s :: ss, [], _, f => f.elim
  | s :: ss, v :: vs, h, f => by
    simp only [arenaOnly, beq_iff_eq, List.filter_cons] at h
    split at h
    · obtain ⟨rfl, rest⟩ := List.cons.inj h
      match v, f.1 with
      | [x], _ =>
        refine ⟨x, ?_⟩
        have : ss.all tokenless = true := by
          simpa [List.filter_eq_nil_iff, List.all_eq_true] using rest
        simp [toks, Shape.tokens, toks_plain this]
    · next pl =>
      obtain ⟨p, hp⟩ := arenaOnly_toks (ss := ss) (by simpa [arenaOnly] using h) f.2
      have : s.2 = .plain := by simpa [tokenless] using pl
      exact ⟨p, by simp [toks, this, Shape.tokens, hp]⟩

/-- What the arena condition gives a whole run: a ledger that accounts for
every invocation, in which every read of every dictionary returned the last
value written to its key in that dictionary, or zero. -/
def Consistent (op : Nat → Option Op) (H : Memory) (es : List Call) (p q : Felt) : Prop :=
  ∃ M, Track op H es ⟨p, [], []⟩ M ∧ M.arena = q ∧ (∃ info, Accounted H info M) ∧
    (∀ D ∈ M.dicts, ∃ k, D.status = .done k) ∧
    ∀ e ∈ es, ∀ o, op e.site = some o → Explained H M o e

/-- **Whole-run dictionary theorem.** Take a checked program and a function
that takes one arena pointer and returns one, with no dictionary among its
arguments and results. Every returning execution of it takes some arena pointer
`p` and returns some `q`, and if the arena condition holds of them, the run is
consistent. -/
theorem Plan.consistent {F : Plan} {P : Nat → Option PStmt} {H : RunContext} (ok : F.Ok P) (sound : F.Sound P H)
    {i : Nat} {ps : List Nat} {slots : List Slot} {vals vs : List Value} {es : List Call}
    (run : Traced P H i (Env.ofList ps vals) vs es) (start : F.lands (ps.zip slots) i (F.ret i) = true)
    (len : ps.length = slots.length) (fit : Fits slots vals)
    (takes : arenaOnly slots = true) (gives : arenaOnly (F.ret i) = true) :
    ∃ p q, toks slots vals = [(.arena, p)] ∧ toks (F.ret i) vs = [(.arena, q)] ∧ Fits (F.ret i) vs ∧
      (ArenaCondition F.op H.heap es p q → Consistent F.op H.heap es p q) := by
  obtain ⟨c, hc, perm, nd, -⟩ := Plan.lands_ok start
  have np : ps.Nodup := by
    have := (perm.map Prod.fst).nodup_iff.mpr nd
    rwa [List.map_fst_zip (by omega)] at this
  obtain ⟨held, own⟩ := entry_ctx np len fit
  obtain ⟨p, hp⟩ := arenaOnly_toks takes fit
  obtain ⟨M, track, fit', left⟩ := F.track ok sound run c hc nd (held.perm perm) ⟨p, [], []⟩ [] (by
    rw [List.append_nil]
    refine (ctoks_perm perm).symm.trans ?_
    rw [own, hp]; exact .refl _)
  obtain ⟨q, hq⟩ := arenaOnly_toks gives fit'
  rw [hq, List.append_nil] at left
  have eq := List.perm_singleton.mp left.symm
  simp only [Ledger.tokens, List.cons.injEq, Prod.mk.injEq, true_and] at eq
  obtain ⟨rfl, none⟩ := eq
  have closed : ∀ D ∈ M.dicts, ∃ k, D.status = .done k := fun D hD => by
    have := List.flatMap_eq_nil_iff.mp none D hD
    obtain ⟨start, log, status⟩ := D
    cases status with
    | done k => exact ⟨k, rfl⟩
    | idle => simp [Dict.tokens] at this
    | inside => simp [Dict.tokens] at this
  exact ⟨p, M.arena, hp, hq, fit', fun env =>
    ⟨M, track, rfl, dictionaries env track closed, closed, explained env track closed⟩⟩

end HairyCairoSpec.Refine.DictFlow
