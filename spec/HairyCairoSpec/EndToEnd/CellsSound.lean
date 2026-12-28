import HairyCairoSpec.EndToEnd.CellsCall
import HairyCairoSpec.EndToEnd.Typed

/-!
# Accepted runs of checked programs are runs of typed cells

`realizable` is the general theorem, and `Accepts.realizable` its form for a directly called function.
-/

namespace HairyCairoSpec.EndToEnd.Cells

open HairyCairoSpec.Casm HairyCairoSpec.Casm.Segmented HairyCairoSpec.Refine

section

variable {c : Cert} {ws : List Int} {base halt first last own bottom : Nat} {mem : Memory}

theorem Cert.checked (h : c.ok ws = true) : Checked c ws ∧ 2 ≤ c.step := by
  simp only [Cert.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨fun j n hn => ?_, h.1.2⟩
  obtain ⟨lt, rfl⟩ := Array.getElem?_eq_some_iff.mp hn
  exact Array.all_eq_true.mp h.1.1 j lt

/-- One step from a node. -/
theorem node_step (W : World c ws base halt first last mem) (ok : Checked c ws) (step2 : 2 ≤ c.step) {top : Nat} (t0 : first ≤ top)
    (t1 : top + c.step ≤ last) {K : Settled} {n : Node} {s t : Registers} (G : Good base halt c.low top mem K)
    (here : Here c ws base own bottom mem K n s) (apt : s.ap ≤ top) (st : Casm.Step mem s t)
    (given : ∀ o, t.pc = base + o → Given c mem o t.ap t.fp first) :
    Next c ws base halt last top own bottom mem K (named n.at_ s.ap s.fp) t := by
  obtain ⟨pc, ap, fp⟩ := s
  obtain rfl : pc = base + n.at_ := here.pc
  obtain ⟨j, listed⟩ := here.listed
  obtain ⟨i, at1, wf, shape, stone, size, h⟩ := node_parts (ok j n listed)
  cases op : i.opcode <;> simp only [op] at h
  · obtain ⟨up, move, h⟩ := h
    exact nop_step W ok t0 t1 G here apt st given at1 wf shape stone step2 size op move h
  · rcases h with h | ⟨up, e, a, move, after, h⟩
    · obtain ⟨x, dA, aA, bA, O⟩ := opened W at1 st
      exact (fails_sound W stone O h).elim
    · exact assert_step W ok t0 t1 G here apt st given at1 wf shape stone step2 op move after h
  · exact call_step W ok t0 t1 G here apt st given at1 wf shape stone step2 size op h
  · exact ret_step W ok t0 t1 G here apt st given at1 wf shape stone op h

theorem named_flat {o ap fp : Nat} (h1 : 1 ≤ ap) (h2 : 1 ≤ fp) : (named o ap fp).flat (bases base halt) = ⟨base + o, ap, fp⟩ := by
  simp only [State.flat, Pointer.flat, named, bases, Registers.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩ <;> simp <;> omega

/-- **A run from a node is typed**, up to the return to the caller of the program. -/
theorem run_typed (W : World c ws base halt first last mem) (ok : Checked c ws) (step2 : 2 ≤ c.step)
    (out : halt < base ∨ base + ws.length ≤ halt) {k : Nat} {s u : Registers} (run : RunS mem (fun x => x.pc ≠ halt) k s u)
    (stop : u.pc = halt) : ∀ {top : Nat} {K : Settled} {n : Node}, first ≤ top → top + k * c.step ≤ last → s.ap ≤ top →
      Good base halt c.low top mem K → Here c ws base own bottom mem K n s → n.at_ < ws.length →
      (∀ j t, j ≤ k → Run mem j s t → ∀ o, t.pc = base + o → Given c mem o t.ap t.fp first) →
      ∃ K' u', Later K K' ∧ Good base halt c.low last mem K' ∧ u'.flat (bases base halt) = u ∧
        TypedRun (· == .stone) (bases base halt) (store base halt c K' mem) mem ⟨3, 0⟩ k (named n.at_ s.ap s.fp) u' := by
  induction run with
  | done s =>
    intro top K n _ _ _ _ here lt _
    have := here.pc
    omega
  | @step k s t u _ st rest ih =>
    intro top K n t0 t1 apt G here lt given
    rw [Nat.succ_mul] at t1
    have le := here.facts.le
    have three := here.three
    obtain ⟨K1, t', later, G1, apt', typed, next⟩ := node_step W ok step2 t0 (by omega) G here apt st
      (given 1 t (by omega) (.step st (.refl _)))
    have flat : ∀ {t' : State}, t'.flat (bases base halt) = t → Casm.Step mem ((named n.at_ s.ap s.fp).flat (bases base halt))
        ⟨t'.pc.flat (bases base halt), bases base halt 1 + t'.ap, t.fp⟩ := by
      intro t' eq
      rw [named_flat (by omega) (by omega), ← here.pc]
      subst eq
      exact st
    rcases next with ⟨m, ltm, there, rfl⟩ | ⟨pc, a1, f1, rfl⟩
    · obtain ⟨K2, u', later2, G2, eq, typed2⟩ := ih stop (by omega) (by omega) apt' G1 there ltm
        (fun j x le r => given (j + 1) x (by omega) (.step st r))
      have one := typed K2 later2 G2
      have three' := there.three
      have le' := there.facts.le
      refine ⟨K2, u', fun a k x => later2 _ _ (later _ _ x), G2, eq, .step (x := t.fp) (by simp [named]) one.1 (flat ?_) one.2 typed2⟩
      rw [named_flat (by omega) (by omega), ← there.pc]
    · have G2 : Good base halt c.low last mem K1 := G1.mono (by omega)
      have one := typed K1 (fun _ _ h => h) G2
      have eq : (⟨⟨3, 0⟩, t.ap - 1, t.fp - 1⟩ : State).flat (bases base halt) = t := by
        obtain ⟨tp, ta, tf⟩ := t
        simp only at pc a1 f1
        simp only [State.flat, Pointer.flat, bases, Registers.mk.injEq]
        refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
      cases rest with
      | step more => exact (more pc).elim
      | done => exact ⟨K1, _, later, G2, eq, .step (x := t.fp) (by simp [named]) one.1 (flat eq) one.2 (.done rfl)⟩

/-- What the caller has settled. -/
def entryKinds (args : List Kind) (fp : Nat) : Settled := fun a =>
  if a + 1 = fp then some .halt else if a + 2 = fp then some .frame
  else if fp ≤ a + args.length + 2 ∧ a + 2 < fp then args[a + args.length + 2 - fp]? else none

/-- **Every run of a program that passes the check is a run of typed cells.** `W` says where the code is and that
every cell has a value. The first frame starts at `s.fp` with arguments of the kinds `args`. The addresses in the
arguments, and those that `c.given` lists, lie between `c.low` and `first`, and `last` leaves room for `k` steps. -/
theorem realizable (W : World c ws base halt first last mem) (check : c.ok ws = true) (out : halt < base ∨ base + ws.length ≤ halt)
    {args : List Kind} {f o k saved : Nat} {s u : Registers} (start : c.starts args f o = true)
    (pc : s.pc = base + o) (frame : s.ap = s.fp) (above : args.length + 3 ≤ s.fp) (stack : s.fp ≤ first)
    (room : first + k * c.step ≤ last)
    (words : mem (s.fp - 1) = some (Felt.ofNat' halt) ∧ mem (s.fp - 2) = some (Felt.ofNat' saved)) (caller : 0 < saved ∧ saved < 2 ^ 63)
    (inputs : ∀ (j : Nat) kind, args[j]? = some kind → ∀ x, mem (s.fp - 2 - args.length + j) = some x →
      kind.isRegion = true → c.low < x.val ∧ x.val ≤ first)
    (given : ∀ j t, j ≤ k → Run mem j s t → ∀ o, t.pc = base + o → Given c mem o t.ap t.fp first)
    (run : RunS mem (fun x => x.pc ≠ halt) k s u) (stop : u.pc = halt) :
    Realizable (· == .stone) mem k s u halt := by
  obtain ⟨ok, step2⟩ := c.checked check
  have c0 := W.code; have c1 := W.last63; have c2 := W.base0; have c3 := W.halt0
  have p := PRIME_eq
  simp only [Cert.starts, Bool.and_eq_true, Option.any_eq_true] at start
  obtain ⟨sorts, fn, -, go⟩ := start
  have k1 : entryKinds args s.fp (s.fp - 1) = some .halt := by unfold entryKinds; rw [ite_eq_left (by omega)]
  have k2 : entryKinds args s.fp (s.fp - 2) = some .frame := by
    unfold entryKinds; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have val : ∀ {n : Nat}, n < 2 ^ 63 → (Felt.ofNat' n).val = n := fun h => by rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
  have G : Good base halt c.low first mem (entryKinds args s.fp) := by
    intro a kind h
    unfold entryKinds at h
    split at h
    · cases h
      refine ⟨by omega, _, by rw [show a = s.fp - 1 by omega]; exact words.1, val c3.2⟩
    split at h
    · cases h
      refine ⟨by omega, _, by rw [show a = s.fp - 2 by omega]; exact words.2, ?_⟩
      change 1 ≤ (Felt.ofNat' saved).val ∧ _
      rw [val caller.2]; omega
    split at h
    · obtain ⟨x, cell⟩ := Option.isSome_iff_exists.mp (W.total a)
      refine ⟨by omega, x, cell, ?_⟩
      have fits := inputs _ kind h x (by rw [← cell]; congr 1; omega)
      have sort := List.all_eq_true.mp sorts kind (List.mem_of_getElem? h)
      cases kind with
      | number => trivial
      | region r => exact ⟨fits sort, of_decide_eq_true sort⟩
      | _ => cases sort
    · cases h
  have F : Facts base mem (entryKinds args s.fp) (entryEnv args) s.ap s.fp := by
    refine ⟨by omega, fun d h => by cases h; omega, ?_, nofun, ?_⟩
    · intro x hx
      simp only [entryEnv, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | rfl | ⟨⟨kind, j⟩, hx, rfl⟩
      · exact ⟨by simp only [Key.addr]; omega, by simp only [Key.addr]; rw [show ((s.fp : Int) + -1).toNat = s.fp - 1 by omega]; exact k1, nofun⟩
      · exact ⟨by simp only [Key.addr]; omega, by simp only [Key.addr]; rw [show ((s.fp : Int) + -2).toNat = s.fp - 2 by omega]; exact k2, nofun⟩
      · have hx := List.mk_mem_zipIdx_iff_getElem?.mp hx
        obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.mp hx
        have at_ : (Key.fp ((j : Int) - args.length - 2)).addr s.ap s.fp = ((s.fp - 2 - args.length + j : Nat) : Int) := by
          simp only [Key.addr]; omega
        simp only [at_]
        refine ⟨by omega, ?_, nofun⟩
        simp only [Int.toNat_natCast]
        unfold entryKinds
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ← hx]
        congr 1
        omega
    · intro a le used
      unfold entryKinds at used
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at used
      exact (used rfl).elim
  have wf : (entryEnv args).wf = true := by
    refine List.all_eq_true.mpr fun x hx => ?_
    simp only [entryEnv, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨⟨kind, j⟩, -, rfl⟩ <;> rfl
  obtain ⟨n, K, grow, GK, lt, here⟩ := goes_sound (own := f) (bottom := s.fp) (t := s) (s := ⟨0, false⟩) W ok (Nat.le_refl _) wf F G
    (by omega) go rfl rfl (fun m hm _ => by rw [beq_iff_eq.mp hm]; exact pc) (given 0 s (Nat.zero_le _) (.refl _))
    (fun K' g => .first (g.1 _ _ k1) (g.1 _ _ k2))
  obtain ⟨K', u', later, GL, eq, typed⟩ := run_typed W ok step2 out run stop (Nat.le_refl _) room (by omega) GK here lt given
  have cell : ∀ {a : Nat} {kind : Kind} {x : Felt} {j : Nat}, 1 ≤ a → a < 2 ^ 63 → K' a = some kind → mem a = some x → kind.segment = some j →
      store base halt c K' mem ⟨1, a - 1⟩ = some (.pointer ⟨j, x.val - bases base halt j⟩) := by
    intro a kind x j a1 a2 hk hx seg
    obtain ⟨-, y, hy, fits⟩ := GL _ _ hk
    cases hy.symm.trans hx
    have eq : 1 + (a - 1) = a := by omega
    simp only [store]
    rw [ite_eq_left (by omega), ite_eq_right (by decide), eq, hk, hx]
    simp only [ite_true, Option.map_some, Option.getD_some, (view_pointer c1 ⟨c2, by omega⟩ c3 fits seg).1]
  have flat := named_flat (base := base) (halt := halt) (o := n.at_) (ap := s.ap) (fp := s.fp) (by omega) (by omega)
  refine ⟨bases base halt, store base halt c K' mem, ⟨3, 0⟩, named n.at_ s.ap s.fp, u', ?_⟩
  constructor
  · constructor
    · intro z; unfold bases; split
      · omega
      · split <;> omega
    · intro z; unfold bases; split
      · omega
      · split <;> omega
  · exact store_real
  · exact store_covers
  · rw [flat, ← here.pc]
  · exact eq
  · simp [Pointer.flat, bases]
  · exact wide_named W lt (by omega) (by omega)
  · have := cell (a := s.fp - 1) (by omega) (by omega) (later _ _ (grow.1 _ _ k1)) words.1 (j := 3) rfl
    simp only [named]
    rw [this, val c3.2]
    simp [bases]
  · exact ⟨_, cell (a := s.fp - 2) (by omega) (by omega) (later _ _ (grow.1 _ _ k2)) words.2 (j := 1) rfl⟩
  · exact typed

end

/-! ## A directly called function -/

/-- The kind of an argument. The cells of the range-check segment belong to region `r`. -/
def argKind (r : Nat) : Arg → Kind
  | .word _ => .number
  | .rangeCheck => .region r

/-- **Every accepted run of a checked program is a run of typed cells**, with the same memory, registers and number of
steps. `check` and `start` are computed on the code. `legal` and `above` say where the loader puts it, and `apart`
that the range-check segment is not at the very start of memory. `top` is any address from the range-check segment on.
`room` says that `n` steps cannot leave the 64-bit addresses. `given` is empty talk if `c.given` is empty. Otherwise it
says that the listed addresses lie between `c.low` and `top`. Arguments are words and range-check pointers. For others
there is `Cells.realizable`, with its premise `inputs`. -/
theorem _root_.HairyCairoSpec.EndToEnd.Accepts.realizable {I : Type} {e : Entry I} {b : Artifact} {i : I} {l : Placement} {mem : Memory}
    {n : Nat} {t : Registers} (acc : Accepts (direct e) b i l mem n t)
    (legal : l.Legal b.words.length (e.args i).length (e.room i)) (above : Above l) {c : Cert} {f r top : Nat}
    (check : c.ok b.words = true) (plain : c.tail = none)
    (start : c.starts ((e.args i).map (argKind r)) f (b.offset (e.index i)) = true)
    (apart : c.low < l.cursor) (high : l.cursor ≤ top) (room : top + n * c.step < 2 ^ 63)
    (given : ∀ j s, j ≤ n → Run mem j (e.start b i l) s → ∀ o, s.pc = l.base + o → Given c mem o s.ap s.fp top) :
    Realizable (· == .stone) mem n (e.start b i l) t l.halt := by
  obtain ⟨code, over, outside, stack, hh, hs, hc⟩ := id legal
  have b0 := above.base
  have W : World c b.words l.base l.halt top (top + n * c.step) mem :=
    ⟨acc.code, acc.total, b0, ⟨above.halt, hh⟩, by omega, room, by omega, fun t k h => by rw [plain] at h; cases h⟩
  have len : (e.cells i l).length = (e.args i).length := List.length_map _
  refine Cells.realizable W check outside (args := (e.args i).map (argKind r)) (saved := l.saved) start rfl rfl
    (by simp only [List.length_map, Entry.start]; omega) (by simp only [Entry.start]; omega) (Nat.le_refl _) ⟨acc.frame.2, acc.frame.1⟩
    ⟨above.saved, hs⟩ ?_ given acc.run acc.halted
  intro j kind hj x hx region
  rw [List.getElem?_map] at hj
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hj
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  have cell := acc.loaded _
    (by simp only [direct, List.append_assoc, List.mem_append]
        exact .inr (.inl (block_cell (len ▸ lt))))
  simp only [Entry.start, List.length_map] at hx
  rw [hx] at cell
  have cell := Option.some.inj cell
  simp only [Entry.cells, List.getElem_map] at cell
  cases arg : (e.args i)[j] with
  | word v => rw [arg] at region; cases region
  | rangeCheck =>
    rw [arg] at cell
    rw [cell]
    have p := PRIME_eq
    change c.low < (Felt.ofNat' l.cursor).val ∧ (Felt.ofNat' l.cursor).val ≤ top
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact ⟨apart, high⟩

end HairyCairoSpec.EndToEnd.Cells
