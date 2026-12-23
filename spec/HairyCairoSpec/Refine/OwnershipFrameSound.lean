import HairyCairoSpec.Refine.OwnershipFrame

/-! # The frame domain is sound

`Holds W k I r s ts`: before step `k`, in registers `r`, the cells of the frame
`s` hold what it says, where `ts` are the rights the frame owns and `I` are the
labels of all rights owned by this frame and every suspended one. "Safe" is
relative to `I`: a safe pointer flows from elsewhere, or from a label not in `I`.
It stays safe because `I` only gains labels made later (`Newer`).

* `Holds.exec`: one instruction.
* `Holds.covers`: joins, and what a callee returns.
* `Holds.give`, `Holds.resume`: a call and a return.
* `Holds.store`: a store at a held end is `Fresh`.
-/

namespace HairyCairoSpec.Refine.Ownership.Calls

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Trust
open HairyCairoSpec.Refine.Ownership.Abstract (moves moves_sound)

/-! ## Lists side by side -/

/-- `R` relates the lists element by element. -/
inductive Each {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  /-- Empty lists. -/
  | nil : Each R [] []
  /-- One more element. -/
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → Each R as bs → Each R (a :: as) (b :: bs)

namespace Each

variable {α β γ : Type} {R : α → β → Prop} {S : γ → β → Prop}

theorem map {f : α → γ} : ∀ {as : List α} {bs : List β}, (∀ a b, b ∈ bs → R a b → S (f a) b) →
    Each R as bs → Each S (as.map f) bs
  | _, _, _, .nil => .nil
  | _, _, h, .cons x y => .cons (h _ _ List.mem_cons_self x)
      (map (fun a b m => h a b (List.mem_cons_of_mem _ m)) y)

theorem append : ∀ {as as' : List α} {bs bs' : List β}, Each R as bs → Each R as' bs' →
    Each R (as ++ as') (bs ++ bs')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons x y, h => .cons x (y.append h)

theorem of_mem : ∀ {as : List α} {bs : List β} {a : α}, Each R as bs → a ∈ as → ∃ b ∈ bs, R a b
  | _, _, _, .cons x y, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, List.mem_cons_self, x⟩
    · obtain ⟨b, mb, h⟩ := y.of_mem m
      exact ⟨b, List.mem_cons_of_mem _ mb, h⟩

theorem nil_left {bs : List β} (h : Each R [] bs) : bs = [] := by cases h; rfl

/-- A filter splits the second list too. -/
theorem split (p : α → Bool) : ∀ {as : List α} {bs : List β}, Each R as bs → ∃ yes no,
    bs.Perm (no ++ yes) ∧ Each R (as.filter p) yes ∧ Each R (as.filter (!p ·)) no
  | _, _, .nil => ⟨[], [], .refl _, .nil, .nil⟩
  | a :: _, b :: _, .cons x y => by
    obtain ⟨yes, no, pm, h1, h2⟩ := y.split p
    cases e : p a
    · exact ⟨yes, b :: no, pm.cons b, by simpa [e] using h1, by simpa [e] using .cons x h2⟩
    · exact ⟨b :: yes, no, (pm.cons b).trans List.perm_middle.symm, by simpa [e] using .cons x h1,
        by simpa [e] using h2⟩

end Each

/-! ## Meaning -/

/-- The labels of rights. -/
abbrev labels (ts : List Right) : List Label := ts.map Right.label

/-- Cell `p` holds a pointer that flows from a cell in `Q`. -/
def From (W : World) (Q : Nat → Prop) (p : Nat) : Prop := ∃ s, Q s ∧ W.Flows s p

/-- A source that no right in `I` names. -/
def Away (W : World) (k : Nat) (I : List Label) (s : Nat) : Prop :=
  W.Elsewhere s ∨ ∃ l, W.Made k l ∧ l ∉ I ∧ W.Source l s

/-- What `Dist` says of cell `p` for the right `t`. -/
def DistOk (W : World) (r : Registers) (t : Right) (p : Nat) : Dist → Prop
  | .at d => From W (W.Source t.label) p ∧ ∃ P, W.heap.mem p = some P ∧ P.val + d = t.stop
  | .mul w e => From W (W.Source t.label) p ∧
      ∃ P j, W.heap.mem p = some P ∧ P.val + w * j + e = t.stop
  | .gap c => ∃ P S, W.heap.mem p = some P ∧ c.read W.heap.mem r = some S ∧ P.val + S.val = t.stop
  | .any => From W (W.Source t.label) p

/-- What `Kind` says of cell `p`. -/
def KindOk (W : World) (k : Nat) (I : List Label) (p : Nat) : Kind → Prop
  | .any => From W (Away W k I) p
  | .room z => ∃ P l, W.heap.mem p = some P ∧ W.Made k l ∧ l ∉ I ∧ (W.seg l).base ≤ P.val ∧
      P.val + z ≤ (W.seg l).stop
  | .code a => From W (Away W k I) p ∧ ∃ P, W.heap.mem p = some P ∧ P.val = W.heap.base + a

/-- The cells hold the right. -/
def Rep (W : World) (r : Registers) (cs : Cells) (t : Right) : Prop :=
  ∀ e ∈ cs, ∃ p, e.1.addr r = some p ∧ DistOk W r t p e.2

/-- `u` is `ap - fp`, if it is known. -/
def UpOk (r : Registers) (u : Option Nat) : Prop := ∀ d, u = some d → r.ap = r.fp + d

/-- The cell is zero exactly if the tag says so. -/
def TagOk (W : World) (r : Registers) (e : CellRef × Bool) : Prop :=
  e.1.read W.heap.mem r = some 0 ↔ e.2 = true

/-- **The meaning of a frame.** -/
structure Holds (W : World) (k : Nat) (I : List Label) (r : Registers) (s : Frame) (ts : List Right) :
    Prop where
  /-- Each right is held. -/
  rights : Each (Rep W r) s.rights ts
  /-- Safe cells are safe. -/
  safe : ∀ e ∈ s.safe, ∃ p, e.1.addr r = some p ∧ KindOk W k I p e.2
  /-- Tags are right. -/
  tags : ∀ e ∈ s.tags, TagOk W r e
  /-- `ap - fp` is right. -/
  up : UpOk r s.up

/-- `I'` has the labels of `I` and labels made at or after step `k`. -/
def Newer (W : World) (k : Nat) (I I' : List Label) : Prop := ∀ l ∈ I', l ∈ I ∨ ¬W.Made k l

variable {W : World} {k k' : Nat} {I I' : List Label} {r y : Registers} {s s' : Frame}
  {ts cur kept : List Right}

theorem Newer.refl : Newer W k I I := fun _ h => .inl h

theorem Newer.of_sub (h : ∀ l ∈ I', l ∈ I) : Newer W k I I' := fun l m => .inl (h l m)

theorem KindOk.mono {p : Nat} {x : Kind} (h : KindOk W k I p x) (le : k ≤ k') (n : Newer W k I I') :
    KindOk W k' I' p x := by
  have keep : ∀ {l}, W.Made k l → l ∉ I → l ∉ I' := fun m a b => (n _ b).elim a (· m)
  have away : ∀ {s}, Away W k I s → Away W k' I' s :=
    Or.imp id fun ⟨l, m, a, b⟩ => ⟨l, m.mono le, keep m a, b⟩
  cases x with
  | any => obtain ⟨s, a, f⟩ := h; exact ⟨s, away a, f⟩
  | room z => obtain ⟨P, l, hP, m, a, b⟩ := h; exact ⟨P, l, hP, m.mono le, keep m a, b⟩
  | code a => obtain ⟨⟨s, a, f⟩, b⟩ := h; exact ⟨⟨s, away a, f⟩, b⟩

/-- **A frame survives while newer labels are made elsewhere.** -/
theorem Holds.mono (h : Holds W k I r s ts) (le : k ≤ k') (n : Newer W k I I') : Holds W k' I' r s ts :=
  ⟨h.rights, fun e m => let ⟨p, a, b⟩ := h.safe e m; ⟨p, a, b.mono le n⟩, h.tags, h.up⟩

theorem DistOk.ptr {t : Right} {p : Nat} {x : Dist} (h : DistOk W r t p x) (e : x.ptr = true) :
    From W (W.Source t.label) p := by
  cases x with
  | gap => simp [Dist.ptr] at e
  | any => exact h
  | _ => exact h.1

theorem DistOk.regs {t : Right} {p : Nat} {x : Dist} (h : DistOk W r t p x) (e : x.ptr = true) :
    DistOk W y t p x := by
  cases x with
  | gap => simp [Dist.ptr] at e
  | _ => exact h

theorem addr_norm {u : Option Nat} (h : UpOk r u) (c : CellRef) : (norm u c).addr r = c.addr r := by
  rcases c with ⟨rg, o⟩
  cases u with
  | none => rfl
  | some d =>
    cases rg
    · have := h d rfl
      simp only [norm, CellRef.addr, Registers.base, Casm.addr, this]
      congr 1 <;> simp <;> omega
    · rfl

theorem read_norm {u : Option Nat} (h : UpOk r u) (c : CellRef) :
    (norm u c).read W.heap.mem r = c.read W.heap.mem r := by simp [CellRef.read, addr_norm h]

theorem seg_bound (v : W.Valid) (l : Label) : (W.seg l).stop ≤ 2 ^ 64 := by
  cases l with
  | run i =>
    simp only [World.seg]
    cases e : W.heap.allocs[i]? with
    | none => simp
    | some a => have := v.contract.below a (List.mem_of_getElem? e); simp only [Option.map_some, Option.getD_some]; omega
  | arg i =>
    simp only [World.seg]
    cases e : W.lent[i]? with
    | none => simp
    | some a =>
      have := (v.entry.prior a (List.mem_of_getElem? e)).2
      have := v.contract.floor
      simp only [Option.getD_some]; omega

/-! ## Giving rights up -/

theorem freed_ok {l : List Cells} (h : Each (Rep W r) l ts)
    (out : ∀ t ∈ ts, W.Made k t.label ∧ t.label ∉ I) :
    ∀ e ∈ freed l, ∃ p, e.1.addr r = some p ∧ KindOk W k I p e.2 := by
  intro e m
  simp only [freed, List.mem_flatMap, List.mem_map, List.mem_filter] at m
  obtain ⟨cs, mc, e', ⟨me, pt⟩, rfl⟩ := m
  obtain ⟨t, mt, rep⟩ := h.of_mem mc
  obtain ⟨p, hp, d⟩ := rep e' me
  obtain ⟨s, a, f⟩ := d.ptr pt
  exact ⟨p, hp, s, .inr ⟨t.label, (out t mt).1, (out t mt).2, a⟩, f⟩

/-- Rights split off an owned list are outside the rest. -/
theorem Owns.outside {gone rest : List Right} (h : Owns W k ts) (p : ts.Perm (rest ++ gone)) :
    ∀ t ∈ gone, W.Made k t.label ∧ t.label ∉ labels rest := by
  intro t m
  have h := h.perm p
  refine ⟨(h.live t (List.mem_append_right _ m)).made, fun bad => ?_⟩
  have := h.exclusive
  rw [List.map_append] at this
  exact (List.nodup_append.mp this).2.2 _ bad _ (List.mem_map_of_mem m) rfl

theorem Holds.release (own : Owns W k (cur ++ kept)) (h : Holds W k' (labels (cur ++ kept)) r s cur)
    (le : k ≤ k') (p : Cells → Bool) : ∃ cur' gone, cur.Perm (cur' ++ gone) ∧
      Each (Rep W r) (s.rights.filter p) gone ∧ Holds W k' (labels (cur' ++ kept)) r (s.release p) cur' := by
  obtain ⟨gone, cur', pm, hg, hk⟩ := h.rights.split p
  have pm' : (cur ++ kept).Perm ((cur' ++ kept) ++ gone) := by
    refine (pm.append_right kept).trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact List.perm_append_comm.append_left cur'
  have out := own.outside pm'
  have less : Newer W k' (labels (cur ++ kept)) (labels (cur' ++ kept)) := .of_sub fun l m => by
    obtain ⟨t, mt, rfl⟩ := List.mem_map.mp m
    exact List.mem_map_of_mem (pm'.mem_iff.mpr (List.mem_append_left _ mt))
  refine ⟨cur', gone, pm, hg, hk, fun e m => ?_, h.tags, h.up⟩
  rcases List.mem_append.mp m with m | m
  · exact freed_ok hg (fun t mt => ⟨(out t mt).1.mono le, (out t mt).2⟩) e m
  · obtain ⟨p, a, b⟩ := h.safe e m; exact ⟨p, a, b.mono (Nat.le_refl _) less⟩

/-! ## Reads -/

theorem Rep.advance {cs : Cells} {t : Right} (h : Rep W r cs t) :
    Rep W r (advance cs) ⟨t.label, t.stop + 1⟩ := by
  intro e m
  simp only [Calls.advance, List.mem_filterMap, Option.map_eq_some_iff] at m
  obtain ⟨e', m, x, hx, rfl⟩ := m
  obtain ⟨p, hp, d⟩ := h e' m
  refine ⟨p, hp, ?_⟩
  rcases e' with ⟨c, d'⟩
  cases d' <;> simp only [Dist.next, Option.some.injEq, reduceCtorEq] at hx <;> subst hx
  · obtain ⟨f, P, hP, e⟩ := d; exact ⟨f, P, hP, by simp only; omega⟩
  · obtain ⟨f, P, j, hP, e⟩ := d; exact ⟨f, P, j, hP, by simp only; omega⟩
  · exact d

theorem growAt_ok {c : CellRef} {off : Int} : ∀ {rs rs' : List Cells} {ts : List Right},
    growAt c off rs = some rs' → Each (Rep W r) rs ts → ∃ l t l' p, ts = l ++ t :: l' ∧ 0 ≤ off ∧
      c.addr r = some p ∧ DistOk W r t p (.at off.toNat) ∧
      Each (Rep W r) rs' (l ++ ⟨t.label, t.stop + 1⟩ :: l')
  | [], _, _, h, _ => by simp [growAt] at h
  | cs :: rs, rs', t :: ts, h, .cons x y => by
    simp only [growAt] at h
    split at h
    · next e =>
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at e
      obtain ⟨p, hp, d⟩ := x _ e.2
      exact ⟨[], t, ts, p, rfl, e.1, hp, d, .cons x.advance y⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨rs'', h, rfl⟩ := h
      obtain ⟨l, t', l', p, rfl, h0, hp, d, reps⟩ := growAt_ok h y
      exact ⟨t :: l, t', l', p, rfl, h0, hp, d, .cons x reps⟩

/-- The cell a step reads through a pointer cell. -/
theorem through_cell {ins : Instr} {b : CellRef} {off : Int} (thr : ins.through = some (b, off)) {p c : Nat}
    (hp : b.addr r = some p) (hc : ins.throughCell W.heap.mem r = some c) :
    ∃ P, W.heap.mem p = some P ∧ addr P.val off = some c := by
  cases e : W.heap.mem p with
  | none => simp [Instr.throughCell, thr, CellRef.read, hp, e] at hc
  | some P =>
    rw [Instr.throughCell_some thr (y := P) (by simp [CellRef.read, hp, e])] at hc
    exact ⟨P, rfl, hc⟩

theorem addr_val {b c : Nat} {off : Int} (h : addr b off = some c) : (c : Int) = b + off := by
  simp only [addr] at h
  split at h
  · contradiction
  · cases h; omega

/-- **One read.** The step reads `[[b] + off]`, seen as `c` by the frame. -/
theorem Holds.read (v : W.Valid) {ins : Instr} (ex : W.Exec k ins) {b : CellRef} {off : Int}
    (thr : ins.through = some (b, off)) {c : CellRef} (hc : c.addr (W.heap.tr k) = b.addr (W.heap.tr k))
    (own : Owns W k (cur ++ kept)) (h : Holds W (k + 1) (labels (cur ++ kept)) (W.heap.tr k) s cur)
    (ok : (s.read c off ins.isAssert).2 = true ∨ kept = []) :
    ∃ cur', Owns W (k + 1) (cur' ++ kept) ∧
      Holds W (k + 1) (labels (cur' ++ kept)) (W.heap.tr k) (s.read c off ins.isAssert).1 cur' ∧
      ∀ l ∈ labels (cur' ++ kept), l ∈ labels (cur ++ kept) := by
  -- Keeping what is left after some rights were given up.
  have drop : ∀ p : Cells → Bool, (∀ cur' gone, cur.Perm (cur' ++ gone) →
      Each (Rep W (W.heap.tr k)) (s.rights.filter p) gone →
      Each (Rep W (W.heap.tr k)) (s.rights.filter (!p ·)) cur' → ∀ x,
      ins.throughCell W.heap.mem (W.heap.tr k) = some x → ∀ t ∈ cur' ++ kept,
        (W.seg t.label).has x = true → x < t.stop) →
      ∃ cur', Owns W (k + 1) (cur' ++ kept) ∧
        Holds W (k + 1) (labels (cur' ++ kept)) (W.heap.tr k) (s.release p) cur' ∧
        ∀ l ∈ labels (cur' ++ kept), l ∈ labels (cur ++ kept) := by
    intro p reads
    obtain ⟨cur', gone, pm, hg, hh⟩ := h.release own (by omega) p
    have sub : (cur ++ kept).Perm ((cur' ++ kept) ++ gone) := by
      refine (pm.append_right kept).trans ?_
      rw [List.append_assoc, List.append_assoc]
      exact List.perm_append_comm.append_left cur'
    have own' := (own.perm sub).sub (List.sublist_append_left _ _)
    refine ⟨cur', own'.step v ex (reads cur' gone pm hg hh.rights), hh, fun l m => ?_⟩
    obtain ⟨t, mt, rfl⟩ := List.mem_map.mp m
    exact List.mem_map_of_mem (sub.mem_iff.mpr (List.mem_append_left _ mt))
  unfold Frame.read at ok ⊢
  split
  · next rs hg =>
    split at hg
    · obtain ⟨l, t, l', p, rfl, h0, hp, ⟨src, P, hP, st⟩, reps⟩ := growAt_ok hg h.rights
      rw [hc] at hp
      have cell : ins.throughCell W.heap.mem (W.heap.tr k) = some t.stop := by
        rw [Instr.throughCell_some thr (y := P) (by simp [CellRef.read, hp, hP]), addr_eq (by omega)]
        congr 1; omega
      have inside := v.lands ex thr hp src cell
      have pm : ∀ x : Right, ((l ++ x :: l') ++ kept).Perm (x :: ((l ++ l') ++ kept)) :=
        fun x => (List.perm_middle.append_right kept)
      have own' := (own.perm (pm t)).grow v ex cell inside
      have same : labels ((l ++ ⟨t.label, t.stop + 1⟩ :: l') ++ kept) = labels ((l ++ t :: l') ++ kept) := by
        simp [labels]
      refine ⟨_, own'.perm (pm _).symm, ⟨reps, ?_, h.tags, h.up⟩, fun l m => same ▸ m⟩
      rw [same]; exact h.safe
    · contradiction
  · split
    · next good =>
      refine ⟨cur, own.step v ex (fun x hx t mt ht => ?_), h, fun _ m => m⟩
      simp only [Bool.or_eq_true, List.any_eq_true, inside, isSafe, Bool.and_eq_true, beq_iff_eq] at good
      rcases good with ⟨cs, mc, e, me, rfl, bf⟩ | ⟨e, me, rfl, ft⟩
      · obtain ⟨t', mt', rep⟩ := h.rights.of_mem mc
        obtain ⟨p, hp, d⟩ := rep e me
        rw [hc] at hp
        obtain ⟨P, hP, hx'⟩ := through_cell thr hp hx
        have ax := addr_val hx'
        have lt : x < t'.stop ∧ From W (W.Source t'.label) p := by
          rcases e with ⟨c', dd⟩
          cases dd <;> simp only [Dist.before, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at bf
          · obtain ⟨f, P', hP', st⟩ := d
            rw [hP] at hP'; cases hP'
            exact ⟨by omega, f⟩
          · obtain ⟨f, P', j, hP', st⟩ := d
            rw [hP] at hP'; cases hP'
            refine ⟨?_, f⟩
            generalize _ * j = q at st
            omega
        have := v.seg_unique (v.lands ex thr hp lt.2 hx) ht
        have := own.unique (List.mem_append_left _ mt') mt this
        exact this ▸ lt.1
      · obtain ⟨p, hp, kd⟩ := h.safe e me
        rw [hc] at hp
        have away : From W (Away W (k + 1) (labels (cur ++ kept))) p → x < t.stop := by
          rintro ⟨s, a | ⟨l, _, nl, src⟩, f⟩
          · obtain ⟨lo, off⟩ := v.entry.others s a ex thr hp f hx
            have := v.off lo off t.label
            rw [ht] at this; contradiction
          · have := v.seg_unique (v.lands ex thr hp ⟨s, src, f⟩ hx) ht
            exact (nl (this ▸ List.mem_map_of_mem mt)).elim
        rcases e with ⟨c', kk⟩
        cases kk with
        | any => exact away kd
        | code a => exact away kd.1
        | room z =>
          obtain ⟨P, l, hP, _, nl, lo, hi⟩ := kd
          obtain ⟨P', hP', hx'⟩ := through_cell thr hp hx
          rw [hP] at hP'; cases hP'
          have ax := addr_val hx'
          simp only [Kind.fits, Bool.and_eq_true, decide_eq_true_eq] at ft
          have : (W.seg l).has x = true := by
            simp only [Segment.has, Bool.and_eq_true, decide_eq_true_eq]; omega
          have := v.seg_unique this ht
          exact (nl (this ▸ List.mem_map_of_mem mt)).elim
    · split
      · next pt =>
        refine drop _ fun cur' gone pm hg hk x hx t mt ht => ?_
        simp only [List.any_eq_true] at pt
        obtain ⟨cs, mc, pc⟩ := pt
        obtain ⟨t', mt', rep⟩ := hg.of_mem (List.mem_filter.mpr ⟨mc, pc⟩)
        simp only [points, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at pc
        obtain ⟨e, me, rfl, pt⟩ := pc
        obtain ⟨p, hp, d⟩ := rep e me
        rw [hc] at hp
        have eq := v.seg_unique (v.lands ex thr hp (d.ptr pt) hx) ht
        have sub : (cur ++ kept).Perm ((cur' ++ kept) ++ gone) := by
          refine (pm.append_right kept).trans ?_
          rw [List.append_assoc, List.append_assoc]
          exact List.perm_append_comm.append_left cur'
        exact ((own.outside sub t' mt').2 (eq ▸ List.mem_map_of_mem mt)).elim
      · next n1 n2 =>
        have kn : kept = [] := by
          rcases ok with ok | ok
          · next hg => simp [hg, n1, n2] at ok
          · exact ok
        refine drop _ fun cur' gone pm hg hk x hx t mt ht => ?_
        have none : s.rights.filter (fun _ => !true) = [] := by simp
        rw [none] at hk
        rw [hk.nil_left, kn] at mt
        simp at mt

/-! ## Hints -/

theorem openAt_ok {sites : List AllocSite} {o : Nat} {a : AllocSite} (h : openAt sites o = some a) :
    a ∈ sites ∧ a.pc = o ∧ a.size = none := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨List.mem_of_find?_eq_some h, this.1, this.2⟩

theorem Holds.chunk (v : W.Valid) {ins : Instr} (ex : W.Exec k ins) {o : Nat}
    (pc : (W.heap.tr k).pc = W.heap.base + o) (own : Owns W k (cur ++ kept))
    (h : Holds W k (labels (cur ++ kept)) (W.heap.tr k) s cur) :
    Holds W (k + 1) (labels (cur ++ kept)) (W.heap.tr k) (s.chunk W.heap.sites o) cur := by
  have h' := h.mono (Nat.le_succ k) .refl
  unfold Frame.chunk
  split
  · next a _ ha =>
    have good := List.find?_some ha
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at good
    cases hz : a.size with
    | none => exact (good.2 hz).elim
    | some z =>
      obtain ⟨al, hal, at_k, _, hv, size⟩ := v.contract.complete k ex.1 a (List.mem_of_find?_eq_some ha)
        (by rw [pc, good.1])
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hal
      simp only [CellRef.read, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hv
      obtain ⟨P, ⟨p, hp, hP⟩, eb⟩ := hv
      refine ⟨h'.rights, fun e m => ?_, h'.tags, h'.up⟩
      rcases List.mem_cons.mp m with rfl | m
      · refine ⟨p, by rw [addr_norm h.up, hp], P, .run i, hP, ⟨hi, by omega⟩, fun bad => ?_, ?_⟩
        · obtain ⟨t, mt, e⟩ := List.mem_map.mp bad
          obtain ⟨_, lt⟩ := e ▸ (own.live t mt).made
          omega
        · have := size z hz
          simp only [World.seg, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
          omega
      · exact h'.safe e m
  · exact h'

/-- **The accesses and the hint of one step.** -/
theorem Holds.step (v : W.Valid) {ins : Instr} (ex : W.Exec k ins) {o : Nat}
    (pc : (W.heap.tr k).pc = W.heap.base + o) (own : Owns W k (cur ++ kept))
    (h : Holds W k (labels (cur ++ kept)) (W.heap.tr k) s cur)
    (ok : ((s.chunk W.heap.sites o).access ins).2 = true ∨ kept = []) :
    ∃ cur', Owns W (k + 1) (cur' ++ kept) ∧
      Holds W (k + 1) (labels (cur' ++ kept)) (W.heap.tr k)
        (((s.chunk W.heap.sites o).access ins).1.mint W.heap.sites o ins) cur' ∧
      Newer W k (labels (cur ++ kept)) (labels (cur' ++ kept)) := by
  have hc := h.chunk v ex pc own
  have up : (s.chunk W.heap.sites o).up = s.up := by unfold Frame.chunk; split <;> rfl
  cases thr : ins.through with
  | some bo =>
    obtain ⟨b, off⟩ := bo
    simp only [Frame.access, thr] at ok ⊢
    obtain ⟨cur', o1, h1, sub⟩ := hc.read v ex thr (addr_norm hc.up b) own ok
    refine ⟨cur', o1, ?_, .of_sub sub⟩
    unfold Frame.mint
    split
    · rw [ite_eq_right (by simp [thr])]; exact h1
    · exact h1
  | none =>
    simp only [Frame.access, thr]
    unfold Frame.mint
    split
    · next a ha =>
      rw [ite_eq_left (by simp [thr])]
      obtain ⟨mem, e, opens⟩ := openAt_ok ha
      obtain ⟨i, d, P, hd, hP, src, new, own'⟩ := own.mint v ex thr mem opens (by rw [pc, e])
      have n : Newer W k (labels (cur ++ kept)) (labels ((⟨.run i, P.val⟩ :: cur) ++ kept)) := by
        intro l m
        rcases List.mem_cons.mp m with rfl | m
        · exact .inr new
        · exact .inl m
      have hh := h.mono (Nat.le_succ k) n
      have same : s.chunk W.heap.sites o = s := by
        unfold Frame.chunk; split
        · next h1 _ => rw [ha] at h1; contradiction
        · rfl
      rw [same]
      refine ⟨⟨.run i, P.val⟩ :: cur, own', ⟨.cons (fun e m => ?_) hh.rights, hh.safe, hh.tags, hh.up⟩, n⟩
      obtain rfl := List.mem_singleton.mp m
      exact ⟨d, by rw [addr_norm h.up, hd], src, P, hP, rfl⟩
    · exact ⟨cur, own.step v ex (fun c hc => by rw [Instr.throughCell_none thr] at hc; contradiction), hc, .refl⟩

/-! ## What an instruction teaches -/

theorem mem_add {α : Type} [BEq α] {new old : List α} {e : α} (h : e ∈ add new old) : e ∈ new ∨ e ∈ old := by
  rcases List.mem_append.mp h with h | h
  · exact .inl (List.mem_filter.mp h).1
  · exact .inr h

/-- The rule of `carried`, for any meaning `Good` of an entry at a cell. -/
theorem carried_ok {α : Type} {Good : Nat → α → Prop} {plus : Int → α → Option α} {weak : α → Option α}
    {ins : Instr} (sem : ins.Sem W.heap.mem r y) {u : Option Nat} (hu : UpOk r u)
    (hc : ∀ a b x, ins.copies W.heap.mem r = some (a, b) → W.heap.mem a = W.heap.mem b →
      (Good b x → Good a x) ∧ (Good a x → Good b x))
    (ho : ∀ a b v X x z, ins.offsets r = some (a, b) → W.heap.mem b = some X →
      W.heap.mem a = some (X + Felt.ofInt v) →
      (plus v x = some z → Good b x → Good a z) ∧ (weak x = some z → Good a x → Good b z))
    (hs : ∀ a b c x z, ins.sums r = some (a, b, c) → weak x = some z →
      (Good b x → Good a z) ∧ (Good c x → Good a z))
    {t : List (CellRef × α)} (h : ∀ e ∈ t, ∃ p, e.1.addr r = some p ∧ Good p e.2) :
    ∀ e ∈ carried ins u plus weak t, ∃ p, e.1.addr r = some p ∧ Good p e.2 := by
  intro e m
  rcases ins with ⟨body, inc⟩
  unfold carried at m
  split at m
  · next a b hb =>
    simp only at hb; subst hb
    obtain ⟨⟨w, ha, hb⟩, _⟩ := sem
    simp only [CellRef.read, ResOperand.eval, Option.bind_eq_some_iff] at ha hb
    obtain ⟨pa, aa, ma⟩ := ha
    obtain ⟨pb, ab, mb⟩ := hb
    have cp := fun z => hc pa pb z (by simp [Instr.copies, aa, ab]) (ma.trans mb.symm)
    simp only [List.mem_flatMap, List.mem_append] at m
    obtain ⟨e', me, m⟩ := m
    obtain ⟨p, hp, g⟩ := h e' me
    rcases m with m | m <;> split at m <;> simp only [List.mem_singleton, List.not_mem_nil] at m
    · next q =>
      subst m
      rw [eq_of_beq q, addr_norm hu, ab] at hp; cases hp
      exact ⟨pa, by rw [addr_norm hu, aa], (cp _).1 g⟩
    · next q =>
      subst m
      rw [eq_of_beq q, addr_norm hu, aa] at hp; cases hp
      exact ⟨pb, by rw [addr_norm hu, ab], (cp _).2 g⟩
  · next a b v hb =>
    simp only at hb; subst hb
    obtain ⟨⟨w, ha, hb⟩, _⟩ := sem
    simp only [CellRef.read, ResOperand.eval, DerefOrImm.eval, Operation.apply, Option.map_some,
      Option.bind_eq_some_iff, Option.some.injEq] at ha hb
    obtain ⟨pa, aa, ma⟩ := ha
    obtain ⟨X, ⟨pb, ab, mb⟩, rfl⟩ := hb
    have off := fun x z => ho pa pb v X x z (by simp [Instr.offsets, aa, ab]) mb ma
    simp only [List.mem_flatMap, List.mem_append] at m
    obtain ⟨e', me, m⟩ := m
    obtain ⟨p, hp, g⟩ := h e' me
    rcases m with m | m <;> split at m <;>
      simp only [Option.mem_toList, Option.map_eq_some_iff, List.not_mem_nil] at m
    · next q =>
      obtain ⟨z, hz, rfl⟩ := m
      rw [eq_of_beq q, addr_norm hu, ab] at hp; cases hp
      exact ⟨pa, by rw [addr_norm hu, aa], (off _ _).1 hz g⟩
    · next q =>
      obtain ⟨z, hz, rfl⟩ := m
      rw [eq_of_beq q, addr_norm hu, aa] at hp; cases hp
      exact ⟨pb, by rw [addr_norm hu, ab], (off _ _).2 hz g⟩
  · next a b c hb =>
    simp only at hb; subst hb
    obtain ⟨⟨w, ha, hb⟩, _⟩ := sem
    simp only [CellRef.read, ResOperand.eval, DerefOrImm.eval, Operation.apply,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha hb
    obtain ⟨pa, aa, ma⟩ := ha
    obtain ⟨X, ⟨pb, ab, mb⟩, Y, ⟨pc, ac, mc⟩, _⟩ := hb
    have sm := fun x z => hs pa pb pc x z (by simp [Instr.sums, aa, ab, ac])
    simp only [List.mem_flatMap] at m
    obtain ⟨e', me, m⟩ := m
    obtain ⟨p, hp, g⟩ := h e' me
    split at m <;> simp only [Option.mem_toList, Option.map_eq_some_iff, List.not_mem_nil] at m
    next q =>
    obtain ⟨z, hz, rfl⟩ := m
    refine ⟨pa, by rw [addr_norm hu, aa], ?_⟩
    simp only [Bool.or_eq_true] at q
    rcases q with q | q
    · rw [eq_of_beq q, addr_norm hu, ab] at hp; cases hp
      exact (sm _ _ hz).1 g
    · rw [eq_of_beq q, addr_norm hu, ac] at hp; cases hp
      exact (sm _ _ hz).2 g
  · simp at m

namespace From

variable {Q : Nat → Prop} {ins : Instr} {a b c : Nat}

theorem copy (ex : W.Exec k ins) (e : ins.copies W.heap.mem (W.heap.tr k) = some (a, b)) :
    (From W Q b → From W Q a) ∧ (From W Q a → From W Q b) :=
  ⟨fun ⟨s, q, f⟩ => ⟨s, q, .copy ex e f⟩, fun ⟨s, q, f⟩ => ⟨s, q, .store ex e f⟩⟩

theorem offset (ex : W.Exec k ins) (e : ins.offsets (W.heap.tr k) = some (a, b)) :
    (From W Q b → From W Q a) ∧ (From W Q a → From W Q b) :=
  ⟨fun ⟨s, q, f⟩ => ⟨s, q, .offset ex e f⟩, fun ⟨s, q, f⟩ => ⟨s, q, .back ex e f⟩⟩

theorem sum (ex : W.Exec k ins) (e : ins.sums (W.heap.tr k) = some (a, b, c)) :
    (From W Q b → From W Q a) ∧ (From W Q c → From W Q a) :=
  ⟨fun ⟨s, q, f⟩ => ⟨s, q, .left ex e f⟩, fun ⟨s, q, f⟩ => ⟨s, q, .right ex e f⟩⟩

end From

theorem weak_ptr {x z : Dist} (h : x.weak = some z) : x.ptr = true ∧ z = .any := by
  cases x <;> simp [Dist.weak, Dist.ptr] at h ⊢ <;> exact h.symm

theorem weak_from {p : Nat} {x z : Kind} (h : x.weak = some z) (d : KindOk W k I p x) :
    From W (Away W k I) p ∧ z = .any := by
  cases x <;> simp only [Kind.weak, Option.some.injEq, reduceCtorEq] at h
  · exact ⟨d, h.symm⟩
  · exact ⟨d.1, h.symm⟩

theorem add_val {X : Felt} {v : Int} (h0 : 0 ≤ v) (h : X.val + v.toNat < PRIME) :
    (X + Felt.ofInt v).val = X.val + v.toNat := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact HairyCairoSpec.Refine.Ownership.Composed.Felt.val_add_ofInt (by simpa using h)

theorem prime_large : 2 ^ 66 < PRIME := by rw [PRIME_eq]; decide

theorem Rep.carried {ins : Instr} (ex : W.Exec k ins) (sem : ins.Sem W.heap.mem (W.heap.tr k) y)
    {u : Option Nat} (hu : UpOk (W.heap.tr k) u) {cs : Cells} {t : Right} (bd : t.stop ≤ 2 ^ 64)
    (h : Rep W (W.heap.tr k) cs t) : Rep W (W.heap.tr k) (carried ins u Dist.plus Dist.weak cs) t := by
  have big := prime_large
  refine carried_ok (Good := DistOk W (W.heap.tr k) t) sem hu (fun a b x e me => ?_)
    (fun a b w X x z e mb ma => ⟨fun hz d => ?_, fun hz d => ?_⟩)
    (fun a b c x z e hz => ⟨fun d => ?_, fun d => ?_⟩) h
  · have f := From.copy (Q := W.Source t.label) ex e
    cases x with
    | any => exact f
    | «at» d => simp only [DistOk, me]; exact ⟨And.imp_left f.1, And.imp_left f.2⟩
    | mul w e => simp only [DistOk, me]; exact ⟨And.imp_left f.1, And.imp_left f.2⟩
    | gap c => simp only [DistOk, me]; exact ⟨id, id⟩
  · have f := (From.offset (Q := W.Source t.label) ex e).1
    cases x <;> simp only [Dist.plus, Option.some.injEq, reduceCtorEq] at hz <;> subst hz
    · obtain ⟨src, P, hP, st⟩ := d
      split
      · next c =>
        rw [mb] at hP; cases hP
        refine ⟨f src, _, ma, ?_⟩
        rw [add_val c.1 (by omega)]; omega
      · exact f src
    · obtain ⟨src, P, j, hP, st⟩ := d
      split
      · next c =>
        rw [mb] at hP; cases hP
        refine ⟨f src, _, j, ma, ?_⟩
        rw [add_val c.1 (by omega)]; omega
      · exact f src
    · exact f d
  · obtain ⟨pt, rfl⟩ := weak_ptr hz
    exact (From.offset ex e).2 (d.ptr pt)
  · obtain ⟨pt, rfl⟩ := weak_ptr hz
    exact (From.sum ex e).1 (d.ptr pt)
  · obtain ⟨pt, rfl⟩ := weak_ptr hz
    exact (From.sum ex e).2 (d.ptr pt)

theorem Rep.gaps {ins : Instr} (sem : ins.Sem W.heap.mem r y) {u : Option Nat} (hu : UpOk r u)
    {cs : Cells} {t : Right} (h : Rep W r cs t) : Rep W r (gaps ins u cs) t := by
  intro e m
  rcases ins with ⟨body, inc⟩
  unfold Calls.gaps at m
  split at m
  · next a b c hb =>
    simp only at hb; subst hb
    split at m
    · next q =>
      obtain ⟨⟨w, ha, hb⟩, _⟩ := sem
      simp only [ResOperand.eval, DerefOrImm.eval, Operation.apply, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at ha hb
      obtain ⟨B, hB, C, hC, rfl⟩ := hb
      obtain ⟨p, hp, _, A, hA, st⟩ := h _ (List.contains_iff_mem.mp q)
      simp only [CellRef.read, Option.bind_eq_some_iff] at ha hB hC
      obtain ⟨pa, aa, ma⟩ := ha
      obtain ⟨pb, ab, mb⟩ := hB
      obtain ⟨pc, ac, mc⟩ := hC
      rw [addr_norm hu, aa] at hp; cases hp
      rw [ma] at hA; cases hA
      have total : (B + C).val = t.stop := by simpa using st
      -- One operand at most the end: the sum did not wrap.
      have key : (C.val ≤ t.stop ∨ B.val ≤ t.stop) → B.val + C.val = t.stop := by
        rw [Felt.val_add] at total
        have := B.isLt; have := C.isLt
        have hb : B.val < PRIME := B.isLt
        have hc : C.val < PRIME := C.isLt
        intro le
        by_cases lt : B.val + C.val < PRIME
        · rwa [Nat.mod_eq_of_lt lt] at total
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at total
          omega
      simp only [List.mem_flatMap] at m
      obtain ⟨⟨c', d⟩, me, m⟩ := m
      obtain ⟨p, hp, dk⟩ := h _ me
      cases d with
      | mul w z =>
        cases z with
        | succ => simp at m
        | zero =>
          obtain ⟨_, P, j, hP, st'⟩ := dk
          simp only at hp
          have le : P.val ≤ t.stop := by omega
          simp only [List.mem_append] at m
          rcases m with m | m <;> split at m <;> simp only [List.mem_singleton, List.not_mem_nil] at m
          · next q =>
            subst m
            rw [eq_of_beq q, addr_norm hu, ac] at hp; cases hp
            rw [mc] at hP; cases hP
            exact ⟨pb, by rw [addr_norm hu, ab], B, C, mb,
              by rw [read_norm hu]; simp [CellRef.read, ac, mc], key (.inl le)⟩
          · next q =>
            subst m
            rw [eq_of_beq q, addr_norm hu, ab] at hp; cases hp
            rw [mb] at hP; cases hP
            exact ⟨pc, by rw [addr_norm hu, ac], C, B, mc,
              by rw [read_norm hu]; simp [CellRef.read, ab, mb], by have := key (.inr le); omega⟩
      | _ => simp at m
    · simp at m
  · simp at m

theorem base_small (v : W.Valid) : W.heap.base + W.heap.image.length < 2 ^ 64 := by
  have a := v.contract.origin
  have b := v.contract.image
  have c := v.contract.floor
  simp only [Relocation.floor, Relocation.builtinBase, Relocation.execBase] at c
  omega

theorem safe_carried (v : W.Valid) {ins : Instr} (ex : W.Exec k ins)
    (sem : ins.Sem W.heap.mem (W.heap.tr k) y) {u : Option Nat} (hu : UpOk (W.heap.tr k) u) {cs : Safes}
    (h : ∀ e ∈ cs, ∃ p, e.1.addr (W.heap.tr k) = some p ∧ KindOk W k' I p e.2) :
    ∀ e ∈ carried ins u Kind.plus Kind.weak cs, ∃ p, e.1.addr (W.heap.tr k) = some p ∧ KindOk W k' I p e.2 := by
  have big := prime_large
  refine carried_ok (Good := KindOk W k' I) sem hu (fun a b x e me => ?_)
    (fun a b w X x z e mb ma => ⟨fun hz d => ?_, fun hz d => ?_⟩)
    (fun a b c x z e hz => ⟨fun d => ?_, fun d => ?_⟩) h
  · have f := From.copy (Q := Away W k' I) ex e
    cases x with
    | any => exact f
    | room z => simp only [KindOk, me]; exact ⟨id, id⟩
    | code a => simp only [KindOk, me]; exact ⟨And.imp_left f.1, And.imp_left f.2⟩
  · have f := (From.offset (Q := Away W k' I) ex e).1
    cases x with
    | any => simp only [Kind.plus, Option.some.injEq] at hz; subst hz; exact f d
    | room n =>
      simp only [Kind.plus] at hz
      split at hz
      · next c =>
        cases hz
        obtain ⟨P, l, hP, m, nl, lo, hi⟩ := d
        rw [mb] at hP; cases hP
        have := seg_bound v l
        have e := add_val (X := X) c.1 (by omega)
        exact ⟨_, l, ma, m, nl, by omega, by omega⟩
      · contradiction
    | code a' =>
      simp only [Kind.plus, Option.some.injEq] at hz; subst hz
      obtain ⟨src, P, hP, st⟩ := d
      split
      · next c =>
        rw [mb] at hP; cases hP
        have := base_small v
        exact ⟨f src, _, ma, by rw [add_val c.1 (by omega)]; omega⟩
      · exact f src
  · obtain ⟨src, rfl⟩ := weak_from hz d
    exact (From.offset ex e).2 src
  · obtain ⟨src, rfl⟩ := weak_from hz d
    exact (From.sum ex e).1 src
  · obtain ⟨src, rfl⟩ := weak_from hz d
    exact (From.sum ex e).2 src

theorem costs_ok {ins : Instr} (ex : W.Exec k ins) (sem : ins.Sem W.heap.mem (W.heap.tr k) y)
    {u : Option Nat} (hu : UpOk (W.heap.tr k) u) {cs : Safes}
    (h : ∀ e ∈ cs, ∃ p, e.1.addr (W.heap.tr k) = some p ∧ KindOk W k' I p e.2) :
    ∀ e ∈ costs W.heap.image.length ins u cs, ∃ p, e.1.addr (W.heap.tr k) = some p ∧ KindOk W k' I p e.2 := by
  intro e m
  rcases ins with ⟨body, inc⟩
  unfold costs at m
  split at m
  · next a b off hb =>
    simp only at hb; subst hb
    split at m
    · next q =>
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at q
      obtain ⟨⟨c', x⟩, me, rfl, q⟩ := q
      cases x with
      | code x =>
        simp only [decide_eq_true_eq] at q
        obtain ⟨p, hp, _, P, hP, st⟩ := h _ me
        simp only [addr_norm hu] at hp
        obtain ⟨⟨w, ha, _⟩, _⟩ := sem
        simp only [CellRef.read, Option.bind_eq_some_iff] at ha
        obtain ⟨pa, aa, _⟩ := ha
        have cell : Instr.throughCell ⟨.assertEq a (.doubleDeref b off), inc⟩ W.heap.mem (W.heap.tr k) =
            some (W.heap.base + W.heap.image.length + 1) := by
          rw [Instr.throughCell_some rfl (y := P) (by simp [CellRef.read, hp, hP]), addr_eq (by omega)]
          congr 1; omega
        obtain rfl := List.mem_singleton.mp m
        refine ⟨pa, by rw [addr_norm hu, aa], _, .inl .costs, .copy ex ?_ .source⟩
        simp [Instr.copies, aa, cell]
      | _ => simp at q
    · simp at m
  · simp at m

theorem zeros_ok {ins : Instr} (sem : ins.Sem W.heap.mem r y) {u : Option Nat} (hu : UpOk r u)
    {ts : List (CellRef × Bool)} (h : ∀ e ∈ ts, TagOk W r e) : ∀ e ∈ zeros ins u ts, TagOk W r e := by
  intro e m
  rcases ins with ⟨body, inc⟩
  unfold zeros at m
  split at m
  · next a b hb =>
    simp only at hb; subst hb
    obtain ⟨⟨w, ha, hb⟩, _⟩ := sem
    simp only [ResOperand.eval] at hb
    simp only [List.mem_flatMap, List.mem_append] at m
    obtain ⟨e', me, m⟩ := m
    have g := h e' me
    rcases m with m | m <;> split at m <;> simp only [List.mem_singleton, List.not_mem_nil] at m <;>
      · next q =>
        subst m
        unfold TagOk at g ⊢
        rw [eq_of_beq q, read_norm hu] at g
        rw [read_norm hu]
        first | rwa [ha, ← hb] | rwa [hb, ← ha]
  · next a v hb =>
    simp only at hb; subst hb
    obtain ⟨⟨w, ha, hb⟩, _⟩ := sem
    simp only [ResOperand.eval, Option.some.injEq] at hb
    subst hb
    split at m
    · next q =>
      obtain rfl := List.mem_singleton.mp m
      obtain rfl := eq_of_beq q
      simp only [TagOk, read_norm hu, ha, iff_true]
      rfl
    · split at m
      · next q =>
        obtain rfl := List.mem_singleton.mp m
        simp only [TagOk, read_norm hu, ha, Option.some.injEq, Bool.false_eq_true, iff_false]
        intro bad
        have := congrArg Fin.val bad
        have big := prime_large
        rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)] at this
        have z : (0 : Felt).val = 0 := rfl
        omega
      · simp at m
  · simp at m

/-- **What an executed instruction teaches is true.** -/
theorem Holds.learn (v : W.Valid) {ins : Instr} (ex : W.Exec k ins)
    (sem : ins.Sem W.heap.mem (W.heap.tr k) y) (bd : ∀ t ∈ ts, t.stop ≤ 2 ^ 64)
    (h : Holds W k' I (W.heap.tr k) s ts) :
    Holds W k' I (W.heap.tr k) (s.learn W.heap.image.length ins) ts where
  rights := h.rights.map fun cs t mt rep e m => by
    rcases mem_add m with m | m
    · rcases List.mem_append.mp m with m | m
      · exact rep.carried ex sem h.up (bd t mt) e m
      · exact rep.gaps sem h.up e m
    · exact rep e m
  safe e m := by
    rcases mem_add m with m | m
    · rcases List.mem_append.mp m with m | m
      · exact safe_carried v ex sem h.up h.safe e m
      · exact costs_ok ex sem h.up h.safe e m
    · exact h.safe e m
  tags e m := (mem_add m).elim (zeros_ok sem h.up h.tags e) (h.tags e)
  up := h.up

/-! ## Moving `ap` -/

theorem moveCell_ok {d : Option Nat} (hd : ∀ n, d = some n → y.ap = r.ap + n) (fp : y.fp = r.fp)
    {c c' : CellRef} (h : moveCell d c = some c') : c'.addr y = c.addr r := by
  rcases c with ⟨rg, o⟩
  cases rg with
  | fp =>
    simp only [moveCell, Option.some.injEq] at h
    subst h; simp [CellRef.addr, Registers.base, fp]
  | ap =>
    cases d with
    | none => simp [moveCell] at h
    | some n =>
      simp only [moveCell, Option.some.injEq] at h
      subst h; exact CellRef.addr_shift (hd n rfl) fp _

/-- **Moving `ap`** by a known or an unknown amount keeps the meaning. -/
theorem Holds.move {d : Option Nat} (hd : ∀ n, d = some n → y.ap = r.ap + n) (fp : y.fp = r.fp)
    (h : Holds W k I r s ts) : Holds W k I y (s.move d) ts where
  rights := h.rights.map fun cs t _ rep e m => by
    simp only [moveRight, List.mem_filterMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at m
    obtain ⟨e', me, c, hc, x, hx, rfl⟩ := m
    obtain ⟨p, hp, dk⟩ := rep e' me
    refine ⟨p, (moveCell_ok hd fp hc).trans hp, ?_⟩
    rcases e' with ⟨c', x'⟩
    cases x' with
    | gap g =>
      simp only [Dist.move, Option.map_eq_some_iff] at hx
      obtain ⟨g', hg, rfl⟩ := hx
      obtain ⟨P, S, hP, hS, st⟩ := dk
      exact ⟨P, S, hP, by rw [← hS]; simp [CellRef.read, moveCell_ok hd fp hg], st⟩
    | _ => simp only [Dist.move, Option.some.injEq] at hx; subst hx; exact dk
  safe e m := by
    simp only [Frame.move, moveAll, List.mem_filterMap, Option.map_eq_some_iff] at m
    obtain ⟨e', me, c, hc, rfl⟩ := m
    obtain ⟨p, hp, g⟩ := h.safe e' me
    exact ⟨p, (moveCell_ok hd fp hc).trans hp, g⟩
  tags e m := by
    simp only [Frame.move, moveAll, List.mem_filterMap, Option.map_eq_some_iff] at m
    obtain ⟨e', me, c, hc, rfl⟩ := m
    have := h.tags e' me
    simpa [TagOk, CellRef.read, moveCell_ok hd fp hc] using this
  up n hn := by
    simp only [Frame.move, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
    obtain ⟨u, hu, d', hd', rfl⟩ := hn
    rw [hd d' hd', h.up u hu, fp]; omega

/-- **One instruction.** -/
theorem Holds.exec (v : W.Valid) {ins : Instr} (ex : W.Exec k ins) {o : Nat}
    (pc : (W.heap.tr k).pc = W.heap.base + o) (hap : (W.heap.tr k).ap < 2 ^ 64)
    (call : (moves ins).isSome ∨ (W.heap.tr (k + 1)).fp = (W.heap.tr k).fp)
    (own : Owns W k (cur ++ kept)) (h : Holds W k (labels (cur ++ kept)) (W.heap.tr k) s cur)
    (ok : (s.exec W.heap.image.length W.heap.sites o ins).2 = true ∨ kept = []) :
    ∃ cur', Owns W (k + 1) (cur' ++ kept) ∧
      Holds W (k + 1) (labels (cur' ++ kept)) (W.heap.tr (k + 1))
        (s.exec W.heap.image.length W.heap.sites o ins).1 cur' ∧
      Newer W k (labels (cur ++ kept)) (labels (cur' ++ kept)) := by
  have sem := Instr.sem_of_step ex.2.2 ex.2.1 (v.trace k ex.1)
  obtain ⟨cur', own', h', n⟩ := h.step v ex pc own ok
  have hl := h'.learn v ex sem fun t m => (own'.live t (List.mem_append_left _ m)).bound
  refine ⟨cur', own', hl.move (fun d hd => (moves_sound sem hap hd).1) ?_, n⟩
  rcases call with c | c
  · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp c
    exact (moves_sound sem hap hd).2
  · exact c

/-- `dead` instructions do not execute. -/
theorem dead_ok {ins : Instr} (sem : ins.Sem W.heap.mem r y) (h : dead ins = true) : False := by
  rcases ins with ⟨body, inc⟩
  unfold dead at h
  split at h
  · next a b v hb =>
    simp only at hb; subst hb
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, v0⟩, v1⟩ := h
    obtain ⟨⟨w, ha, hb⟩, _⟩ := sem
    simp only [ResOperand.eval, ha, DerefOrImm.eval, Option.bind_some, Option.map_some, Operation.apply,
      Option.some.injEq] at hb
    have e := congrArg Fin.val hb
    have big := prime_large
    change (w + Felt.ofInt v).val = w.val at e
    rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by omega)] at e
    have hw : w.val < PRIME := w.isLt
    by_cases lt : w.val + v.toNat < PRIME
    · rw [Nat.mod_eq_of_lt lt] at e; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e; omega
  · contradiction

/-- **A zero test.** -/
theorem Holds.assume (h : Holds W k I r s ts) {c : CellRef} {zero : Bool}
    (z : c.read W.heap.mem r = some 0 ↔ zero = true) : ∃ s', s.assume c zero = some s' ∧ Holds W k I r s' ts := by
  have tag : TagOk W r (norm s.up c, zero) := by simpa [TagOk, read_norm h.up] using z
  unfold Frame.assume
  simp only
  split
  · next bad =>
    have := h.tags _ (List.contains_iff_mem.mp bad)
    simp only [TagOk] at this tag
    rw [tag] at this
    cases zero <;> simp at this
  · refine ⟨_, rfl, ?_, h.safe, fun e m => ?_, h.up⟩
    · cases zero with
      | true => exact h.rights
      | false =>
        refine h.rights.map fun cs t _ rep e m => ?_
        obtain ⟨⟨c', x⟩, me, rfl⟩ := List.mem_map.mp m
        have old := rep _ me
        cases x with
        | mul w e =>
          cases e with
          | succ => exact old
          | zero =>
            simp only
            split
            · next q =>
              obtain ⟨p, hp, src, P, j, hP, st⟩ := old
              obtain ⟨p', hp', G, S, hG, hS, st'⟩ := rep _ (List.contains_iff_mem.mp q)
              simp only at hp
              simp only [CellRef.read, hp, Option.bind_some, hP, Option.some.injEq] at hS
              subst hS
              have nz : G.val ≠ 0 := by
                intro e
                have : G = 0 := Fin.ext e
                have bad := tag.mp (by simp only [CellRef.read]; rw [hp', Option.bind_some, hG, this])
                contradiction
              refine ⟨p, hp, src, P, j - 1, hP, ?_⟩
              cases j with
              | zero => simp at st; omega
              | succ j => simp only [Nat.mul_succ, Nat.add_sub_cancel] at st ⊢; omega
            · exact old
        | _ => exact old
    · rcases mem_add m with m | m
      · obtain rfl := List.mem_singleton.mp m; exact tag
      · exact h.tags e m

/-! ## Forgetting -/

theorem Dist.le_ok {u : Option Nat} (hu : UpOk r u) {t : Right} {p : Nat} : ∀ {x x' : Dist},
    x.le u x' = true → DistOk W r t p x' → DistOk W r t p x
  | .any, _, h, d => d.ptr h
  | .at _, .at _, h, d => by obtain rfl := eq_of_beq h; exact d
  | .mul w e, .at d, h, ⟨src, P, hP, st⟩ => by
    simp only [Dist.le, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have := Nat.div_add_mod (d - e) w
    exact ⟨src, P, (d - e) / w, hP, by omega⟩
  | .mul w e, .mul w' e', h, ⟨src, P, j, hP, st⟩ => by
    simp only [Dist.le, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have a := Nat.div_add_mod (e' - e) w
    have b := Nat.div_add_mod w' w
    refine ⟨src, P, w' / w * j + (e' - e) / w, hP, ?_⟩
    rw [Nat.mul_add, ← Nat.mul_assoc]
    have : w * (w' / w) = w' := by omega
    rw [this]; omega
  | .gap c, .gap c', h, d => by
    obtain rfl := eq_of_beq h
    simpa [DistOk, read_norm hu] using d
  | .at _, .mul .., h, _ | .at _, .gap _, h, _ | .at _, .any, h, _ | .mul .., .gap _, h, _
  | .mul .., .any, h, _ | .gap _, .at _, h, _ | .gap _, .mul .., h, _ | .gap _, .any, h, _ => by
    simp [Dist.le] at h

theorem Kind.le_ok {p : Nat} : ∀ {x x' : Kind}, x.le x' = true → KindOk W k I p x' → KindOk W k I p x
  | .any, .any, _, d => d
  | .any, .code _, _, d => d.1
  | .room _, .room _, h, ⟨P, l, hP, m, a, b, c⟩ => by
    simp only [Kind.le, decide_eq_true_eq] at h
    exact ⟨P, l, hP, m, a, b, by omega⟩
  | .code _, .code _, h, d => by obtain rfl := eq_of_beq h; exact d
  | .any, .room _, h, _ | .room _, .any, h, _ | .room _, .code _, h, _ | .code _, .any, h, _
  | .code _, .room _, h, _ => by simp [Kind.le] at h

theorem follows_ok {u : Option Nat} (hu : UpOk r u) {cs cs' : Cells} {t : Right}
    (h : follows u cs cs' = true) (rep : Rep W r cs t) : Rep W r cs' t := by
  intro e m
  have := List.all_eq_true.mp h e m
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨e', me, eq, le⟩ := this
  obtain ⟨p, hp, d⟩ := rep e' me
  exact ⟨p, by rw [← addr_norm hu, eq, hp], Dist.le_ok hu le d⟩

theorem take_ok {u : Option Nat} (hu : UpOk r u) {cs : Cells} : ∀ {ss l : List Cells} {ts : List Right},
    take u cs ss = some l → Each (Rep W r) ss ts →
      ∃ t ts', ts.Perm (t :: ts') ∧ Rep W r cs t ∧ Each (Rep W r) l ts'
  | [], _, _, h, _ => by simp [take] at h
  | s :: ss, l, t :: ts, h, .cons x z => by
    simp only [take] at h
    split at h
    · next f => cases h; exact ⟨t, ts, .refl _, follows_ok hu f x, z⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨l', h, rfl⟩ := h
      obtain ⟨t', ts', pm, rep, rest⟩ := take_ok hu h z
      exact ⟨t', t :: ts', (pm.cons t).trans (.swap _ _ _), rep, .cons x rest⟩

/-- **Each right wanted is a different right owned.** -/
theorem takeAll_ok {u : Option Nat} (hu : UpOk r u) : ∀ {cs ss l : List Cells} {ts : List Right},
    takeAll u cs ss = some l → Each (Rep W r) ss ts →
      ∃ xs ts', ts.Perm (xs ++ ts') ∧ Each (Rep W r) cs xs ∧ Each (Rep W r) l ts'
  | [], _, _, ts, h, e => by
    simp only [takeAll, Option.some.injEq] at h
    subst h; exact ⟨[], ts, .refl _, .nil, e⟩
  | c :: cs, ss, l, ts, h, e => by
    simp only [takeAll, Option.bind_eq_some_iff] at h
    obtain ⟨m, h1, h2⟩ := h
    obtain ⟨t, ts1, p1, rep, e1⟩ := take_ok hu h1 e
    obtain ⟨xs, ts2, p2, r2, e2⟩ := takeAll_ok hu h2 e1
    exact ⟨t :: xs, ts2, p1.trans (p2.cons t), .cons rep r2, e2⟩

theorem hasSafe_ok {u : Option Nat} (hu : UpOk r u) {ss : Safes} {e : CellRef × Kind}
    (h : hasSafe u ss e = true) (all : ∀ e ∈ ss, ∃ p, e.1.addr r = some p ∧ KindOk W k I p e.2) :
    ∃ p, e.1.addr r = some p ∧ KindOk W k I p e.2 := by
  simp only [hasSafe, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨e', me, eq, le⟩ := h
  obtain ⟨p, hp, d⟩ := all e' me
  exact ⟨p, by rw [← addr_norm hu, eq, hp], Kind.le_ok le d⟩

/-- **Joins and hand-overs.** Rights the target does not want are given up. -/
theorem Holds.covers (own : Owns W k (cur ++ kept)) (h : Holds W k (labels (cur ++ kept)) r s cur)
    (c : s.covers s' = true) : ∃ cur', Owns W k (cur' ++ kept) ∧
      Holds W k (labels (cur' ++ kept)) r s' cur' ∧ ∀ l ∈ labels (cur' ++ kept), l ∈ labels (cur ++ kept) := by
  simp only [Frame.covers, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at c
  obtain ⟨cu, c⟩ := c
  split at c
  · contradiction
  · next l hl =>
    simp only [Bool.and_eq_true, List.all_eq_true] at c
    obtain ⟨xs, gone, pm, hx, hg⟩ := takeAll_ok h.up hl h.rights
    have sub : (cur ++ kept).Perm ((xs ++ kept) ++ gone) := by
      refine (pm.append_right kept).trans ?_
      rw [List.append_assoc, List.append_assoc]
      exact List.perm_append_comm.append_left xs
    have less : ∀ l ∈ labels (xs ++ kept), l ∈ labels (cur ++ kept) := fun l m => by
      obtain ⟨t, mt, rfl⟩ := List.mem_map.mp m
      exact List.mem_map_of_mem (sub.mem_iff.mpr (List.mem_append_left _ mt))
    refine ⟨xs, (own.perm sub).sub (List.sublist_append_left _ _), ⟨hx, fun e m => ?_, fun e m => ?_, ?_⟩, less⟩
    · refine hasSafe_ok h.up (c.1 e m) fun e m => ?_
      rcases List.mem_append.mp m with m | m
      · exact freed_ok hg (own.outside sub) e m
      · obtain ⟨p, a, b⟩ := h.safe e m; exact ⟨p, a, b.mono (Nat.le_refl _) (.of_sub less)⟩
    · have := h.tags _ (List.contains_iff_mem.mp (c.2 e m))
      simpa [TagOk, read_norm h.up] using this
    · intro d hd
      rcases cu with cu | cu
      · rw [cu] at hd; contradiction
      · exact h.up d (cu ▸ hd)

theorem Holds.coversAny (own : Owns W k (cur ++ kept)) (h : Holds W k (labels (cur ++ kept)) r s cur)
    {l : List Frame} (c : s.coversAny l = true) : ∃ s' ∈ l, ∃ cur', Owns W k (cur' ++ kept) ∧
      Holds W k (labels (cur' ++ kept)) r s' cur' ∧ ∀ l ∈ labels (cur' ++ kept), l ∈ labels (cur ++ kept) := by
  obtain ⟨s', m, c⟩ := List.any_eq_true.mp c
  exact ⟨s', m, h.covers own c⟩

/-! ## Calls and returns -/

theorem addr_pull (fp : y.fp = r.ap + 2) (ap : y.ap = r.ap + 2) (c : CellRef) :
    (pull c).addr r = c.addr y := by
  rcases c with ⟨rg, o⟩
  cases rg <;>
  · simp only [pull, CellRef.addr, Registers.base, Casm.addr, fp, ap]
    congr 1 <;> simp <;> omega

/-- **A call.** The callee starts with the rights it wants, and the caller
keeps the rest. `y` are the callee's registers. -/
theorem Holds.give {w : Wants} {clean : Bool} (own : Owns W k (cur ++ kept))
    (h : Holds W k (labels (cur ++ kept)) r s cur) (fp : y.fp = r.ap + 2) (ap : y.ap = r.ap + 2)
    (c : s.give w clean = some s') : ∃ got mine, Owns W k (got ++ (mine ++ kept)) ∧
      Holds W k (labels (got ++ (mine ++ kept))) y w.frame got ∧
      Holds W k (labels (got ++ (mine ++ kept))) r s' mine ∧ (clean = false → mine = []) ∧
      ∀ l ∈ labels (got ++ (mine ++ kept)), l ∈ labels (cur ++ kept) := by
  unfold Frame.give at c
  simp only at c
  split at c
  · contradiction
  · next l hl =>
    split at c
    · next safe =>
      cases c
      obtain ⟨got, rest, pm, hx, hr⟩ := takeAll_ok h.up hl h.rights
      have p1 : (cur ++ kept).Perm (rest ++ (got ++ kept)) := by
        refine (pm.append_right kept).trans ?_
        rw [List.append_assoc]
        exact List.perm_append_comm_assoc _ _ _
      have own1 := own.perm p1
      have eq1 : ∀ x, x ∈ labels (rest ++ (got ++ kept)) → x ∈ labels (cur ++ kept) := fun x m =>
        (p1.map Right.label).mem_iff.mpr m
      have h1 : Holds W k (labels (rest ++ (got ++ kept))) r {s with rights := l} rest :=
        ⟨hr, fun e m => let ⟨p, a, b⟩ := h.safe e m; ⟨p, a, b.mono (Nat.le_refl _) (.of_sub eq1)⟩, h.tags, h.up⟩
      obtain ⟨mine, gone, pm2, _, h2⟩ := h1.release own1 (Nat.le_refl k) (fun t => !clean ||
        w.pulled.safe.any fun e => !hasSafe s.up s.safe e && points (norm s.up e.1) t)
      have p2 : (mine ++ (got ++ kept)).Perm (got ++ (mine ++ kept)) := List.perm_append_comm_assoc _ _ _
      have p3 : (rest ++ (got ++ kept)).Perm ((mine ++ (got ++ kept)) ++ gone) := by
        refine (pm2.append_right _).trans ?_
        rw [List.append_assoc, List.append_assoc]
        exact List.perm_append_comm.append_left mine
      have own2 := ((own1.perm p3).sub (List.sublist_append_left _ _)).perm p2
      have eq2 : ∀ x, x ∈ labels (got ++ (mine ++ kept)) → x ∈ labels (mine ++ (got ++ kept)) := fun x m =>
        (p2.map Right.label).mem_iff.mpr m
      have h3 := h2.mono (Nat.le_refl k) (.of_sub eq2)
      refine ⟨got, mine, own2, ⟨?_, fun e m => ?_, by simp [Wants.frame], fun d hd => ?_⟩, h3, fun cl => ?_, fun x m => ?_⟩
      · -- The callee's rights, read in its own registers.
        have conv : ∀ {ws : List Cells} {ts : List Right},
            Each (Rep W r) (ws.map fun t => (t.filter (·.2.ptr)).map fun e => (pull e.1, e.2)) ts →
              Each (Rep W y) (ws.map (·.filter (·.2.ptr))) ts := by
          intro ws
          induction ws with
          | nil => intro ts e; cases e; exact .nil
          | cons a ws ih =>
            intro ts e
            cases e with
            | cons x z =>
              refine .cons (fun e m => ?_) (ih z)
              obtain ⟨p, hp, d⟩ := x _ (List.mem_map_of_mem (f := fun e => (pull e.1, e.2)) m)
              exact ⟨p, (addr_pull fp ap _).symm.trans hp, d.regs (List.mem_filter.mp m).2⟩
        exact conv hx
      · have := List.all_eq_true.mp safe _ (List.mem_map_of_mem (f := fun e => (pull e.1, e.2)) m)
        obtain ⟨p, hp, d⟩ := hasSafe_ok h.up this h3.safe
        exact ⟨p, (addr_pull fp ap _).symm.trans hp, d⟩
      · cases hd; rw [fp, ap]
      · have := h3.rights
        simp only [Frame.release, cl, Bool.not_false, Bool.true_or, Bool.not_true] at this
        have none : l.filter (fun _ => false) = [] := by simp
        rw [none] at this
        exact this.nil_left
      · refine eq1 x ?_
        obtain ⟨t, mt, rfl⟩ := List.mem_map.mp (eq2 x m)
        exact List.mem_map_of_mem (p3.mem_iff.mpr (List.mem_append_left _ mt))
    · contradiction

theorem addr_top (ap : y.ap = r.ap) {c : CellRef} (h : (c.register == .ap) = true) : c.addr y = c.addr r := by
  rcases c with ⟨rg, o⟩
  cases rg with
  | ap => simp [CellRef.addr, Registers.base, ap]
  | fp => simp at h

/-- **A return.** `r` are the caller's registers at the `call`, `x` the callee's
at its `ret`, and `y` the caller's after it. -/
theorem Holds.resume {q : Frame} {x : Registers} {back : Nat} {mine got : List Right} {R : Felt}
    (h : Holds W k I r s mine) (hq : Holds W k I x q got) (xf : x.fp = r.ap + 2) (ya : y.ap = x.ap)
    (yf : y.fp = r.fp) (src : W.Elsewhere (r.ap + 1)) (hR : W.heap.mem (r.ap + 1) = some R)
    (eR : R.val = W.heap.base + back) : Holds W k I y (s.resume back q) (got ++ mine) := by
  have hd : ∀ n, q.up.map (· + 2) = some n → y.ap = r.ap + n := by
    intro n hn
    simp only [Option.map_eq_some_iff] at hn
    obtain ⟨e, he, rfl⟩ := hn
    rw [ya, hq.up e he, xf]; omega
  have hm := h.move hd yf
  have hu := hm.up
  refine ⟨?_, fun e m => ?_, fun e m => ?_, hu⟩
  · refine Each.append (hq.rights.map fun cs t _ rep e m => ?_) hm.rights
    simp only [onTop, List.mem_map, List.mem_filter] at m
    obtain ⟨e', ⟨⟨me, pt⟩, top⟩, rfl⟩ := m
    obtain ⟨p, hp, d⟩ := rep e' me
    exact ⟨p, by simp only [addr_norm hu]; rw [addr_top ya top, hp], d.regs pt⟩
  · simp only [Frame.resume, List.mem_append, onTop, List.mem_map, List.mem_filter] at m
    rcases m with (⟨e', ⟨me, top⟩, rfl⟩ | m) | m
    · obtain ⟨p, hp, d⟩ := hq.safe e' me
      exact ⟨p, by simp only [addr_norm hu]; rw [addr_top ya top, hp], d⟩
    · split at m
      · next e he =>
        obtain rfl := List.mem_singleton.mp m
        refine ⟨r.ap + 1, ?_, ⟨_, .inl src, .source⟩, R, hR, eR⟩
        simp only [addr_norm hu]
        have := hd (e + 2) (by simp [he])
        simp only [CellRef.addr, Registers.base]
        rw [addr_eq (by omega)]
        congr 1; omega
      · simp at m
    · exact hm.safe e m
  · simp only [Frame.resume, List.mem_append, onTop, List.mem_map, List.mem_filter] at m
    rcases m with ⟨e', ⟨me, top⟩, rfl⟩ | m
    · have := hq.tags e' me
      simp only [TagOk, read_norm hu] at this ⊢
      simpa [CellRef.read, addr_top ya top] using this
    · exact hm.tags e m

/-! ## Stores -/

/-- **A store at a held end is fresh.** -/
theorem Holds.store (v : W.Valid) (own : Owns W k (cur ++ kept)) (h : Holds W k I (W.heap.tr k) s cur)
    {ins : Instr} (ex : W.Exec k ins) {b : CellRef} {off : Int} (thr : ins.through = some (b, off))
    (h0 : 0 ≤ off) (held : (s.rights.any fun t => t.contains (norm s.up b, .at off.toNat)) = true) :
    ∃ cell, ins.throughCell W.heap.mem (W.heap.tr k) = some cell ∧ Fresh W cell k := by
  obtain ⟨cs, mc, e⟩ := List.any_eq_true.mp held
  obtain ⟨t, mt, rep⟩ := h.rights.of_mem mc
  obtain ⟨p, hp, src, P, hP, st⟩ := rep _ (List.contains_iff_mem.mp e)
  simp only [addr_norm h.up] at hp
  have cell : ins.throughCell W.heap.mem (W.heap.tr k) = some t.stop := by
    rw [Instr.throughCell_some thr (y := P) (by simp [CellRef.read, hp, hP]), addr_eq (by omega)]
    congr 1; omega
  exact ⟨_, cell, own.fresh v (List.mem_append_left _ mt) ex cell (v.lands ex thr hp src cell)⟩

/-! ## Refusals

These are about the check alone, for every frame and every claim. No right
serves two, so no plan can make a call site pass one array for two owned
parameters, or keep an array it gave away. -/

theorem take_count {u : Option Nat} {t : Cells} : ∀ {ss l : List Cells}, take u t ss = some l →
    l.length + 1 = ss.length
  | [], _, h => by simp [take] at h
  | s :: ss, l, h => by
    unfold take at h
    split at h
    · cases h; rfl
    · obtain ⟨l', h', rfl⟩ := Option.map_eq_some_iff.mp h
      simpa using take_count h'

theorem takeAll_count {u : Option Nat} : ∀ {ts ss l : List Cells}, takeAll u ts ss = some l →
    l.length + ts.length = ss.length
  | [], _, _, h => by simp [takeAll] at h; simp [h]
  | t :: ts, ss, l, h => by
    obtain ⟨m, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have := take_count h1
    have := takeAll_count h2
    simp only [List.length_cons]
    omega

/-- **A join makes no right.** -/
theorem Frame.covers_count {s t : Frame} (h : s.covers t = true) : t.rights.length ≤ s.rights.length := by
  simp only [Frame.covers, Bool.and_eq_true] at h
  have h := h.2
  split at h
  · contradiction
  · next l e => have := takeAll_count e; omega

/-- **A call site supplies one right for each array the callee owns**, and
keeps at most the others. -/
theorem Frame.give_count {s k : Frame} {w : Wants} {clean : Bool} (h : s.give w clean = some k) :
    k.rights.length + w.rights.length ≤ s.rights.length := by
  unfold Frame.give at h
  simp only at h
  split at h
  · contradiction
  · next l e =>
    have c := takeAll_count e
    split at h
    · cases h
      have := List.length_filter_le (fun t => !(!clean || w.pulled.safe.any fun e =>
        !hasSafe s.up s.safe e && points (norm s.up e.1) t)) l
      simp only [Wants.pulled, List.length_map] at c
      simp only [Frame.release]
      simp only [Wants.pulled] at this ⊢
      omega
    · contradiction

/-- **Refused: an array passed twice**, or not at all. A caller with fewer
rights than the callee has owned arrays has no accepted call. -/
theorem Frame.give_refused {s : Frame} {w : Wants} {clean : Bool}
    (h : s.rights.length < w.rights.length) : s.give w clean = none := by
  cases e : s.give w clean with
  | none => rfl
  | some k => have := Frame.give_count e; omega

/-- **Refused: an array used after it was given away.** A caller that gave its
only right has none left, so no later store of its own can pass and it can give no other. -/
theorem Frame.give_spent {s k : Frame} {w : Wants} {clean : Bool} (h : s.give w clean = some k)
    (all : s.rights.length = w.rights.length) : k.rights = [] := by
  have := Frame.give_count h
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- **A callee that may read anywhere leaves its caller nothing.** -/
theorem Frame.give_unclean {s k : Frame} {w : Wants} (h : s.give w false = some k) : k.rights = [] := by
  unfold Frame.give at h
  simp only at h
  split at h
  · contradiction
  · split at h
    · cases h; simp [Frame.release]
    · contradiction

end HairyCairoSpec.Refine.Ownership.Calls
