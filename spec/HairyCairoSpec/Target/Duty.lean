import HairyCairoSpec.Refine.Libfuncs.Boolean
import HairyCairoSpec.Refine.Libfuncs.Arith
import HairyCairoSpec.Refine.Libfuncs.Array
import HairyCairoSpec.Refine.Libfuncs.Control
import HairyCairoSpec.Refine.Libfuncs.EnumV2
import HairyCairoSpec.Refine.Quotient
import HairyCairoSpec.Target.Script

/-! # The local duty of the libfuncs without range checks

HONEST ONLY. Each lemma gives the cells that the prover writes and proves `Serves`. The invocations
without code need no lemma of their own: `Silent` is a decidable condition on the references.
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-- No claim about the outputs beyond the refinement theorem. -/
abbrev NoClaim : List Sierra.Value → Nat → List Sierra.Value → Prop := fun _ _ _ => True

variable {m : Memory} {s : Registers} {K : Nat → Nat → Prop} {c : Compiled} {ins : List RefExpr}

/-! ## Tools -/

theorem Advice.fits_nil (c : Compiled) (ap : Nat) : ({} : Advice).Fits c ap :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by simp, fun _ => rfl, by simp⟩

/-- Advice for the stack only. -/
theorem Advice.fits_stack {vs : List Felt} (h : vs.length ≤ c.size) (ap : Nat) :
    ({ stack := vs } : Advice).Fits c ap :=
  ⟨h, Nat.zero_le _, Nat.zero_le _, by simp, fun _ => rfl, by simp⟩

/-- A cell above the entry `ap`, read in the entry frame. -/
theorem read_tmp (m : Memory) (s : Registers) (k : Nat) : (tmp k).read m s = m (s.ap + k) := by
  rw [tmp, read_ap m s k (by omega)]
  congr 1

/-- The cell just below `ap`. -/
theorem read_prev (m : Memory) (pc a fp : Nat) : CellRef.read m ⟨pc, a + 1, fp⟩ ⟨.ap, -1⟩ = m a := by
  rw [read_ap _ _ _ (by simp only; omega)]
  congr 1
  simp only
  omega

/-- A cell given by its distance from `ap`. -/
theorem read_at (m : Memory) (pc a fp : Nat) (o : Int) (k : Nat) (h : (a : Int) + o = k) :
    CellRef.read m ⟨pc, a, fp⟩ ⟨.ap, o⟩ = m k := by
  rw [read_ap _ _ _ (by simp only; omega)]
  congr 1
  simp only
  omega

/-- Assertions in the entry frame are walked through. -/
theorem walk_emit {rest : List Instr} : ∀ {qs : Checks} {o d : Nat}, qs.Holds m s →
    Walk m s K rest 0 (o + codeSize (qs.emit d)) (d + apIncs (qs.emit d)) →
    Walk m s K (qs.emit d ++ rest) 0 o d
  | [], o, d, _, h => by simpa [Checks.emit, codeSize, apIncs] using h
  | q :: qs, o, d, h, w => by
    obtain ⟨⟨x, hl, hr⟩, hs⟩ := h
    simp only [Checks.emit, List.cons_append, Walk]
    refine ⟨⟨x, ?_, ?_⟩, walk_emit hs ?_⟩
    · exact (CellRef.read_shift (s := s) (t := ⟨s.pc + o, s.ap + d, s.fp⟩) rfl rfl _).trans hl
    · exact (eval_adjust (s := s) (t := ⟨s.pc + o, s.ap + d, s.fp⟩) rfl rfl _).trans hr
    · simpa [Checks.emit, codeSize_cons, apIncs, Check.emit, Nat.add_assoc] using w

/-- `walk_emit` for the last instructions. -/
theorem walk_end {qs : Checks} {o d : Nat} (holds : qs.Holds m s)
    (out : K (s.pc + (o + codeSize (qs.emit d))) (d + apIncs (qs.emit d))) : Walk m s K (qs.emit d) 0 o d := by
  have := walk_emit (K := K) (rest := []) holds out
  rwa [List.append_nil] at this

namespace Walk
variable {rest : List Instr} {o d : Nat} {inc : Bool} {a : CellRef} {k : Int} {x : Felt}

/-- Past the last instruction. -/
theorem finish (out : K (s.pc + o) d) : Walk m s K [] 0 o d := out

/-- An assertion before `ap` has moved. -/
theorem first {q : Check} (holds : q.Holds m s)
    (next : Walk m s K rest 0 (o + Instr.size ⟨.assertEq q.lhs q.rhs, q.inc⟩) (incApBy q.inc)) :
    Walk m s K (⟨.assertEq q.lhs q.rhs, q.inc⟩ :: rest) 0 o 0 :=
  ⟨holds, by rwa [Nat.zero_add]⟩

/-- A test of a cell that is zero. -/
theorem zero {t : CellRef} (read : a.read m s = some 0) (next : Walk m s K rest 0 (o + 2) (d + incApBy inc))
    (cell : t = a.shift d := by rfl) : Walk m s K (⟨.jnz (.imm k) t, inc⟩ :: rest) 0 o d :=
  ⟨0, cell ▸ (CellRef.read_shift (s := s) (t := ⟨s.pc + o, s.ap + d, s.fp⟩) rfl rfl a).trans read,
    fun _ => next, fun nz => absurd rfl nz⟩

/-- A test of a cell that is not zero leaves the fragment. -/
theorem leave {t : CellRef} (read : a.read m s = some x) (nz : x ≠ 0)
    (out : K ((s.pc + o + (Felt.ofInt k).val) % PRIME) (d + incApBy inc)) (cell : t = a.shift d := by rfl) :
    Walk m s K (⟨.jnz (.imm k) t, inc⟩ :: rest) 0 o d :=
  ⟨x, cell ▸ (CellRef.read_shift (s := s) (t := ⟨s.pc + o, s.ap + d, s.fp⟩) rfl rfl a).trans read,
    fun z => absurd z nz, fun _ => .inl out⟩

/-- A test of a cell that is not zero jumps over the instructions `pre`. -/
theorem skipOver {pre dest : List Instr} (read : a.read m s = some x) (nz : x ≠ 0)
    (far : k = (2 + codeSize pre : Nat)) (small : 2 + codeSize pre < 2 ^ 32)
    (next : Walk m s K dest 0 (o + 2 + codeSize pre) (d + incApBy inc)) :
    Walk m s K (⟨.jnz (.imm k) (a.shift d), inc⟩ :: (pre ++ dest)) 0 o d := by
  refine ⟨x, (CellRef.read_shift (s := s) (t := ⟨s.pc + o, s.ap + d, s.fp⟩) rfl rfl a).trans read,
    fun z => absurd z nz, fun _ => .inr ⟨⟨by omega, by omega⟩, ?_⟩⟩
  rw [far, Int.toNat_natCast, Nat.add_sub_cancel_left]
  exact .skip (Nat.le_refl _) (by rwa [Nat.sub_self])

/-- A jump over the instructions `pre`. -/
theorem jumpOver {pre dest : List Instr} (far : k = (2 + codeSize pre : Nat)) (small : 2 + codeSize pre < 2 ^ 32)
    (next : Walk m s K dest 0 (o + 2 + codeSize pre) d) :
    Walk m s K (⟨.jump (.imm k) true, false⟩ :: (pre ++ dest)) 0 o d := by
  refine .inr ⟨⟨by omega, by omega⟩, ?_⟩
  rw [far, Int.toNat_natCast, Nat.add_sub_cancel_left]
  exact .skip (Nat.le_refl _) (by rwa [Nat.sub_self])

/-- `skipOver` for the first `n` instructions of a given code. -/
theorem past (n : Nat) (read : a.read m s = some x) (nz : x ≠ 0)
    (next : Walk m s K (rest.drop n) 0 (o + 2 + codeSize (rest.take n)) (d + incApBy inc))
    (far : k = (2 + codeSize (rest.take n) : Nat) := by rfl)
    (small : decide (2 + codeSize (rest.take n) < 2 ^ 32) = true := by rfl) :
    Walk m s K (⟨.jnz (.imm k) (a.shift d), inc⟩ :: rest) 0 o d := by
  have := skipOver (inc := inc) read nz far (of_decide_eq_true small) next
  rwa [List.take_append_drop] at this

end Walk

/-- An invocation that no well-typed state reaches. -/
theorem Serves.unreached {pre : List Sierra.Value → Prop} {adv : List Sierra.Value → Nat → Advice}
    {G : List Sierra.Value → Nat → List Sierra.Value → Prop} (h : ∀ vals, ¬ pre vals) : Serves c pre ins adv G :=
  ⟨fun vals _ p => (h vals p).elim, fun _ _ vals _ _ p => (h vals p).elim⟩

/-! ## Invocations without code -/

/-- The cells that an expression reads. A box read or a quotient must occur in the input as it is. -/
def readsOk (known : List CellExpr) (cells : List CellRef) (e : CellExpr) : Bool :=
  known.contains e || match e with
    | .deref c => cells.contains c
    | .imm _ => true
    | .doubleDeref .. => false
    | .binOp .div .. => false
    | .binOp _ a (.deref b) => cells.contains a && cells.contains b
    | .binOp _ a (.imm _) => cells.contains a

/-- Every cell that an expression reads. -/
def cellsOf : CellExpr → List CellRef
  | .deref c => [c]
  | .imm _ => []
  | .doubleDeref c _ => [c]
  | .binOp _ a (.deref b) => [a, b]
  | .binOp _ a (.imm _) => [a]

/-- **An invocation that only renames.** It has no code, and its outputs read only cells that the
inputs read. -/
def Silent (c : Compiled) (ins : List RefExpr) : Bool :=
  c.code.isEmpty && c.rcBase.isNone &&
    match c.branches with
    | [br] => decide (br.exit = .fallthrough) && br.apChange == 0 &&
        br.outs.flatten.all (readsOk ins.flatten (ins.flatten.flatMap cellsOf))
    | _ => false

theorem cellsOf_set {e : CellExpr} (h : (e.eval m s).isSome) : ∀ x ∈ cellsOf e, (x.read m s).isSome := by
  have bind {α β : Type} {x : Option α} {f : α → Option β} (h : (x.bind f).isSome) :
      ∃ a, x = some a ∧ (f a).isSome := by
    cases x with
    | none => cases h
    | some a => exact ⟨a, rfl, h⟩
  cases e with
  | deref c => intro x hx; cases List.mem_singleton.mp hx; exact h
  | imm => intro x hx; cases hx
  | doubleDeref c k =>
    intro x hx
    cases List.mem_singleton.mp hx
    obtain ⟨a, ha, _⟩ := bind h
    simp [ha]
  | binOp op a b =>
    have : (a.read m s).isSome ∧ (b.eval m s).isSome := by
      cases op <;>
        (obtain ⟨x, hx, h⟩ := bind h
         refine ⟨by simp [hx], ?_⟩
         first
         | (simp only [Option.isSome_map] at h; exact h)
         | (obtain ⟨y, hy, _⟩ := bind h; simp [hy]))
    cases b with
    | imm => intro x hx; cases List.mem_singleton.mp hx; exact this.1
    | deref b =>
      intro x hx
      simp only [cellsOf, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact this.1
      · exact this.2

theorem readsOk_sound {known : List CellExpr} (hk : ∀ e ∈ known, (e.eval m s).isSome) {e : CellExpr}
    (h : readsOk known (known.flatMap cellsOf) e = true) : (e.eval m s).isSome := by
  have cell : ∀ {x}, (known.flatMap cellsOf).contains x = true → ∃ v, x.read m s = some v := by
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp hx)
    exact Option.isSome_iff_exists.mp (cellsOf_set (hk e he) x hx)
  simp only [readsOk, Bool.or_eq_true] at h
  rcases h with h | h
  · exact hk e (List.contains_iff_mem.mp h)
  · split at h
    · obtain ⟨v, hv⟩ := cell h; simp [CellExpr.eval, hv]
    · rfl
    · cases h
    · cases h
    · rename_i op a b notDiv
      simp only [Bool.and_eq_true] at h
      obtain ⟨v, hv⟩ := cell h.1
      obtain ⟨w, hw⟩ := cell h.2
      cases op with
      | div => exact (notDiv rfl).elim
      | _ => simp only [CellExpr.eval, DerefOrImm.eval, hv, hw, Option.bind_some, Option.map_some, Option.isSome_some]
    · rename_i op a k notDiv
      obtain ⟨v, hv⟩ := cell h
      cases op with
      | div => exact (notDiv rfl).elim
      | _ => simp only [CellExpr.eval, DerefOrImm.eval, hv, Option.bind_some, Option.map_some, Option.isSome_some]

theorem silent_serves (h : Silent c ins = true) (pre : List Sierra.Value → Prop) :
    Serves c pre ins (fun _ _ => {}) NoClaim where
  fits _ ap _ _ _ := Advice.fits_nil c ap
  walks m s vals cur hev _ _ _ _ _ _ := by
    simp only [Silent, Bool.and_eq_true] at h
    obtain ⟨⟨nil, norc⟩, h⟩ := h
    split at h
    case h_2 => cases h
    rename_i br hbr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨hx, h0⟩, houts⟩ := h
    have code : c.code = [] := List.isEmpty_iff.mp nil
    have known : ∀ e ∈ ins.flatten, (e.eval m s).isSome := fun e he =>
      let ⟨_, _, h⟩ := mapM_some_mem (eval_flatten hev) he; Option.isSome_of_eq_some h
    have some_ : (evalRefs m s br.outs).isSome := mapM_isSome fun r hr => mapM_isSome fun e he =>
      readsOk_sound known (houts e (List.mem_flatten.mpr ⟨r, hr, he⟩))
    obtain ⟨outs, eq⟩ := Option.isSome_iff_exists.mp some_
    rw [code]
    refine ⟨0, br, outs, by rw [hbr]; rfl, by simp [hx, Exit.pc, Compiled.size, code, codeSize], h0.symm,
      Nat.zero_le _, ?_, ?_, by simp, trivial⟩
    · exact (evalRefs_congr (s := s) rfl rfl _).trans eq
    · intro site
      rw [Option.isNone_iff_eq_none.mp norc] at site; cases site

/-! ## `store_temp` -/

private theorem storeCell_walk {e : CellExpr} {i : Instr} (h : storeCellInstr e = some i) {v : Felt}
    (hv : e.eval m s = some v) (hc : m s.ap = some v) :
    ∃ a r, i = ⟨.assertEq a r, true⟩ ∧ ∃ x, a.read m s = some x ∧ r.eval m s = some x := by
  have top : CellRef.read m s ⟨.ap, 0⟩ = some v := by rw [CellRef.read_ap0]; exact hc
  cases e with
  | deref c | doubleDeref c k | imm => cases h; exact ⟨_, _, rfl, v, top, hv⟩
  | binOp op a b =>
    cases op with
    | add | mul => cases h; exact ⟨_, _, rfl, v, top, hv⟩
    | sub =>
      cases h
      simp only [CellExpr.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
      obtain ⟨x, hx, y, hy, rfl⟩ := hv
      refine ⟨_, _, rfl, x, hx, ?_⟩
      simp only [ResOperand.eval, top, hy, Option.bind_some, Option.map_some, Operation.apply]
      congr 1
      apply Fin.ext
      rw [Felt.val_add, Felt.val_sub]
      have := x.isLt; have := y.isLt
      simp only [PRIME_eq] at *
      omega
    | div =>
      simp only [storeCellInstr] at h
      split at h
      · cases h
        simp only [CellExpr.eval, Option.bind_eq_some_iff] at hv
        obtain ⟨x, hx, y, hy, hd⟩ := hv
        refine ⟨_, _, rfl, x, hx, ?_⟩
        simp only [ResOperand.eval, top, hy, Option.bind_some, Option.map_some, Operation.apply]
        obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hd
        rw [Fin.mul_assoc, Fin.mul_comm i y, Felt.inverse?_sound hi, Fin.mul_one]
      · cases h

/-- Each stored cell is written with the value of its expression. -/
theorem storeCells_walk {s₀ : Registers} : ∀ {d o : Nat} {es : List CellExpr} {code : List Instr} {vs : List Felt},
    storeCells d es = some code → es.mapM (CellExpr.eval m s) = some vs →
    (∀ k x, vs[k]? = some x → m (s.ap + d + k) = some x) → K (s.pc + (o + codeSize code)) (d + es.length) →
    Walk m s K code 0 o d
  | d, o, [], code, vs, hc, _, _, h => by
    cases hc
    simpa [Walk, codeSize] using h
  | d, o, e :: es, code, vs, hc, hv, hm, h => by
    simp only [storeCells, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hc
    obtain ⟨i, hi, is, his, rfl⟩ := hc
    obtain ⟨v, vs', hev, hvs', rfl⟩ := mapM_cons_some.mp hv
    have first := hm 0 v rfl
    obtain ⟨a, r, rfl, holds⟩ := storeCell_walk (s := ⟨s.pc + o, s.ap + d, s.fp⟩) hi
      ((CellExpr.eval_shift (s := s) (t := ⟨s.pc + o, s.ap + d, s.fp⟩) rfl rfl _).trans hev) (by simpa using first)
    refine ⟨holds, storeCells_walk (s₀ := s₀) his hvs' (fun k x hk => ?_) ?_⟩
    · have := hm (k + 1) x (by simpa using hk)
      simpa [incApBy, Nat.add_assoc, Nat.add_comm 1 k] using this
    · rw [codeSize_cons] at h
      simpa [incApBy, Nat.add_assoc, Nat.add_comm 1] using h

/-- Store the argument. -/
def storeAdvice (vals : List Sierra.Value) (_ : Nat) : Advice := { stack := vals.flatten }

theorem storeTemp_serves (h : storeTempImpl ins = some c) (pre : List Sierra.Value → Prop) :
    Serves c pre ins storeAdvice NoClaim := by
  unfold_impl storeTempImpl at h with ⟨code, hcode, valid, rfl⟩
  rename_i r
  constructor
  · intro vals ap _ shape _
    apply Advice.fits_stack
    have : vals.flatten.length = r.length := by rw [List.length_flatten, shape]; simp
    rw [this, ← storeCells_length hcode]
    exact length_le_codeSize code
  · intro m s vals cur hev _ _ _ _ _ w
    obtain ⟨v, vs', hv, hvs', rfl⟩ := evalRefs_cons.mp hev
    cases hvs'
    have cells : ∀ k x, v[k]? = some x → m (s.ap + k) = some x := by simpa [storeAdvice] using w.stack
    have len : v.length = r.length := mapM_length hv
    refine storeCells_walk (s₀ := s) hcode hv (by simpa using cells) ?_
    refine ⟨0, _, [v], rfl, by simp [Exit.pc, Compiled.size], by simp, by simp [storeAdvice, len], ?_,
      by simp, by simp [storeAdvice], trivial⟩
    have := stackRef_eval (mem := m) (u := ⟨s.pc + (0 + codeSize code), s.ap + (0 + r.length), s.fp⟩)
      (a := s.ap) (vs := v) (by simp [len]) fun i hi => cells i _ (List.getElem?_eq_getElem hi)
    rw [len] at this
    exact evalRefs_cons.mpr ⟨v, [], this, rfl, rfl⟩

/-! ## Control flow -/

theorem jump_serves {T : Int} (h : jumpImpl T ins = some c) (pre : List Sierra.Value → Prop) :
    Serves c pre ins (fun _ _ => {}) NoClaim := by
  unfold jumpImpl at h
  split at h <;> cases h
  constructor
  · exact fun _ ap _ _ _ => Advice.fits_nil _ ap
  · intro m s vals cur _ _ _ _ _ _ _
    simp only [Walk]
    exact .inl ⟨0, _, [], rfl, by simp [Exit.pc], rfl, Nat.zero_le _, rfl, by simp, by simp, trivial⟩

theorem branchAlign_serves {k : Nat} (h : branchAlignImpl k ins = some c) (pre : List Sierra.Value → Prop) :
    Serves c pre ins (fun _ _ => {}) NoClaim := by
  unfold branchAlignImpl at h
  split at h
  case isFalse => cases h
  split at h
  · cases h
    constructor
    · exact fun _ ap _ _ _ => Advice.fits_nil _ ap
    · intro m s vals cur _ _ _ _ _ _ _
      exact ⟨0, _, [], rfl, rfl, rfl, Nat.zero_le _, rfl, by simp, by simp, trivial⟩
  · split at h <;> cases h
    constructor
    · exact fun _ ap _ _ _ => Advice.fits_nil _ ap
    · intro m s vals cur _ _ _ _ _ _ _
      refine ⟨⟨by omega, by omega⟩, 0, _, [], rfl, rfl, by simp, Nat.zero_le _, rfl, by simp, by simp, trivial⟩

/-! ## Straight code -/

theorem refs_cons {r : RefExpr} {rs : List RefExpr} {v : Sierra.Value} {vs : List Sierra.Value} :
    evalRefs m s (r :: rs) = some (v :: vs) ↔ r.eval m s = some v ∧ evalRefs m s rs = some vs := by
  rw [evalRefs_cons]
  constructor
  · rintro ⟨_, _, h, h', e⟩
    cases e
    exact ⟨h, h'⟩
  · exact fun ⟨h, h'⟩ => ⟨_, _, h, h', rfl⟩

/-- The cell of an argument. -/
theorem cell_of {r : RefExpr} {a : CellRef} (h : r.asDeref = some a) {x : Felt} :
    r.eval m s = some [x] ↔ a.read m s = some x := by
  rw [RefExpr.eval_asDeref h, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, h, e⟩; cases e; exact h
  · exact fun h => ⟨x, h, rfl⟩

/-- The operand of an argument. -/
theorem operand_of {r : RefExpr} {a : DerefOrImm} (h : r.asDerefOrImm = some a) {x : Felt} :
    r.eval m s = some [x] ↔ a.eval m s = some x := by
  rw [RefExpr.eval_asDerefOrImm h, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, h, e⟩; cases e; exact h
  · exact fun h => ⟨x, h, rfl⟩

/-- A cell from the stack advice. -/
theorem Advice.Written.tmp {a : Advice} {cur : Nat} (w : a.Written m s.ap cur) {k : Nat} {x : Felt}
    (h : a.stack[k]? = some x) : (Refine.tmp k).read m s = some x := by
  rw [read_tmp]; exact w.stack k x h

/-- The values in the temporary cells from cell `k` on. -/
def Cells (m : Memory) (s : Registers) : List Felt → Nat → Prop
  | [], _ => True
  | x :: xs, k => (Refine.tmp k).read m s = some x ∧ Cells m s xs (k + 1)

/-- All cells from the stack advice. -/
theorem Advice.Written.cells {a : Advice} {cur : Nat} (w : a.Written m s.ap cur) : Cells m s a.stack 0 := by
  have later : ∀ xs k, (∀ i x, xs[i]? = some x → a.stack[k + i]? = some x) → Cells m s xs k := by
    intro xs
    induction xs with
    | nil => exact fun _ _ => trivial
    | cons x xs ih =>
      exact fun k h => ⟨w.tmp (h 0 x rfl), ih (k + 1) fun i y e => by
        rw [Nat.add_assoc, Nat.add_comm 1]; exact h (i + 1) y e⟩
  exact later _ 0 fun i x e => by rwa [Nat.zero_add]

theorem holds_plus {x y : CellRef} {z : DerefOrImm} {b : Bool} {p q : Felt} (hx : x.read m s = some (p + q))
    (hy : y.read m s = some p) (hz : z.eval m s = some q) : (plus x y z b).Holds m s :=
  ⟨_, hx, by simp [plus, ResOperand.eval, hy, hz, Operation.apply]⟩

theorem holds_times {x y : CellRef} {z : DerefOrImm} {b : Bool} {p q : Felt} (hx : x.read m s = some (p * q))
    (hy : y.read m s = some p) (hz : z.eval m s = some q) : (times x y z b).Holds m s :=
  ⟨_, hx, by simp [times, ResOperand.eval, hy, hz, Operation.apply]⟩

theorem sub_add_back (x y : Felt) : x - y + y = x := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_sub]
  have := x.isLt; have := y.isLt
  simp only [PRIME_eq] at *
  omega

theorem holds_diff {x y : CellRef} {z : DerefOrImm} {b : Bool} {p q : Felt} (hx : x.read m s = some (p - q))
    (hy : y.read m s = some p) (hz : z.eval m s = some q) : (Refine.diff x y z b).Holds m s :=
  ⟨p, hy, by simp [Refine.diff, ResOperand.eval, hx, hz, Operation.apply, sub_add_back]⟩

/-- The outputs of branch `b` after `ap` has grown by `d`, read in the entry frame. -/
def Outs (m : Memory) (s : Registers) (rc : Option (CellRef × Nat)) (a : Advice) (cur : Nat)
    (G : Nat → List Sierra.Value → Prop) (b : Nat) (outs : List RefExpr) (d : Nat) : Prop :=
  a.stack.length ≤ d ∧ ∃ ws, evalRefs m s outs = some ws ∧
    (rc.isSome = true → ws.head? = some [Felt.ofNat' (cur + a.checks.length)]) ∧
    (∀ p, a.fresh = some p → ws = [[p, p]]) ∧ G b ws

theorem Outs.leaves {cur : Nat} {rc : Option (CellRef × Nat)} {a : Advice} {G : Nat → List Sierra.Value → Prop}
    {b d pc : Nat} {outs : List RefExpr} {br : BranchImpl} (h : Outs m s rc a cur G b outs d) (hrc : c.rcBase = rc)
    (hb : c.branches[b]? = some br) (hd : br.apChange = d) (ho : br.outs = outs.map (RefExpr.shift d))
    (hpc : pc = br.exit.pc s.pc c.size) : Leaves c m s a cur G pc d := by
  obtain ⟨len, ws, hws, head, fresh, g⟩ := h
  refine ⟨b, br, ws, hb, hpc, hd.symm, len, ?_, by rw [hrc]; exact head, fresh, g⟩
  rw [ho]
  exact (evalRefs_shift (s := s) (t := ⟨pc, s.ap + d, s.fp⟩) rfl rfl outs).trans hws

/-- **Straight code.** Its equations must hold on the written cells, in the entry frame. -/
theorem linear_serves {qs : Checks} {outs : List RefExpr} {rc : Option (CellRef × Nat)} {uses : Nat}
    (h : linear qs outs rc uses = some c) {pre : List Sierra.Value → Prop}
    {adv : List Sierra.Value → Nat → Advice} {G : List Sierra.Value → Nat → List Sierra.Value → Prop}
    (fits : ∀ vals ap, pre vals → vals.map List.length = ins.map List.length → ap < 2 ^ 64 →
      (adv vals ap).Fits c ap)
    (proof : ∀ (m : Memory) (s : Registers) (vals : List Sierra.Value) (cur : Nat),
      evalRefs m s ins = some vals → pre vals → cur < 2 ^ 64 →
      (∀ cell k, rc = some (cell, k) → ∃ P : Felt, cell.read m s = some P ∧ P.val + k = cur) →
      (adv vals s.ap).Written m s.ap cur →
      (adv vals s.ap).stack.length ≤ apIncs (qs.emit 0) ∧ qs.Holds m s ∧
        ∃ ws, evalRefs m s outs = some ws ∧
          (rc.isSome = true → ws.head? = some [Felt.ofNat' (cur + (adv vals s.ap).checks.length)]) ∧
          (∀ p, (adv vals s.ap).fresh = some p → ws = [[p, p]]) ∧ G vals 0 ws) :
    Serves c pre ins adv G := by
  refine ⟨fits, fun m s vals cur hev hpre _ _ small ptr w => ?_⟩
  simp only [linear] at h
  split at h
  case isFalse => cases h
  cases h
  obtain ⟨len, holds, shows_⟩ := proof m s vals cur hev hpre small ptr w
  refine walk_end holds ?_
  rw [Nat.zero_add, Nat.zero_add]
  exact Outs.leaves ⟨len, shows_⟩ rfl rfl rfl rfl rfl

/-! ## Division and tests in the field -/

/-- The exit `b` with the outputs `rs` of an invocation without range checks. -/
theorem leaves_plain {a : Advice} {vals : List Sierra.Value} {cur d pc : Nat} {br : BranchImpl}
    {rs : List RefExpr} {vs : List Sierra.Value} (b : Nat) (shown : evalRefs m s rs = some vs)
    (hb : c.branches[b]? = some br := by rfl) (base : c.rcBase = none := by rfl) (fresh : a.fresh = none := by rfl)
    (hd : br.apChange = d := by rfl) (len : a.stack.length ≤ br.apChange := by exact Nat.le_of_ble_eq_true rfl)
    (out : br.outs = rs.map (RefExpr.shift br.apChange) := by rfl)
    (hpc : pc = br.exit.pc s.pc c.size := by rfl) : Leaves c m s a cur (NoClaim vals) pc d :=
  hd ▸ Outs.leaves ⟨len, vs, shown, by simp, by simp [fresh], trivial⟩ base hb rfl out hpc

/-- `leaves_plain` where `ap` has not moved. -/
theorem leaves_still {a : Advice} {vals : List Sierra.Value} {cur d pc : Nat} {br : BranchImpl}
    {rs : List RefExpr} {vs : List Sierra.Value} (b : Nat) (shown : evalRefs m s rs = some vs)
    (hb : c.branches[b]? = some br := by rfl) (still : br.apChange = 0 := by rfl) (hd : d = 0 := by rfl)
    (out : br.outs = rs := by rfl) (stack : a.stack = [] := by rfl) (base : c.rcBase = none := by rfl)
    (fresh : a.fresh = none := by rfl) (hpc : pc = br.exit.pc s.pc c.size := by rfl) :
    Leaves c m s a cur (NoClaim vals) pc d := by
  have cell : CellExpr.shift 0 = id := funext fun e => by
    cases e with
    | binOp op a b => cases b <;> simp [CellExpr.shift, DerefOrImm.shift, CellRef.shift_zero]
    | _ => simp [CellExpr.shift, CellRef.shift_zero]
  have ref : RefExpr.shift 0 = id := funext fun r => by simp [RefExpr.shift, cell]
  exact leaves_plain b shown hb base fresh (still.trans hd.symm) (by simp [stack])
    (by rw [still, ref, List.map_id, out]) hpc

theorem feltIsZero_serves {T : Int} (h : felt252IsZeroImpl T ins = some c)
    (pre : List Sierra.Value → Prop) : Serves c pre ins (fun _ _ => {}) NoClaim := by
  unfold_impl felt252IsZeroImpl at h with ⟨x, hx, _, rfl⟩
  refine ⟨fun _ ap _ _ _ => Advice.fits_nil _ ap, fun m s vals cur hev _ _ _ _ _ _ => ?_⟩
  obtain ⟨y, _, hy, _, rfl⟩ := inputCell hx hev
  by_cases zero : y = 0
  · subst zero
    exact .zero hy (leaves_still 0 (rs := []) rfl) (CellRef.shift_zero x).symm
  · exact .leave hy zero (leaves_still 1 (evalRefs_single_deref.mpr ⟨y, hy, rfl⟩)) (CellRef.shift_zero x).symm

/-- The quotient. -/
def divAdvice (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [[a], [b]] => { stack := [(Felt.div? a b).getD 0] }
  | _ => {}

theorem feltDiv_serves (h : felt252DivImpl ins = some c) :
    Serves c felt252Div.pre ins divAdvice NoClaim := by
  unfold_impl felt252DivImpl at h with ⟨a, ha, b, hb, _, rfl⟩
  constructor
  · rintro _ ap ⟨x, y, rfl, _⟩ _ _
    exact Advice.fits_stack (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (length_le_codeSize [felt252DivInstr a b])) ap
  · rintro m s _ cur hev ⟨x, y, rfl, nz⟩ _ _ _ _ w
    simp only [refs_cons, cell_of ha, operand_of hb] at hev
    obtain ⟨i, hi⟩ := CairoPrime.inverse_complete nz
    have cell := w.tmp (k := 0) rfl
    simp only [Felt.div?, hi, Option.map_some, Option.getD_some] at cell
    have product : x * i * y = x := by
      rw [Fin.mul_assoc, Fin.mul_comm i y, Felt.inverse?_sound hi, Fin.mul_one]
    refine .first (q := times a (tmp 0) b) (holds_times (hev.1.trans (congrArg some product.symm)) cell hev.2.1) ?_
    rw [Nat.zero_add]
    exact .finish (leaves_plain 0 (rs := [[.deref (tmp 0)]]) (evalRefs_single_deref.mpr ⟨_, cell, rfl⟩))

end HairyCairoSpec.Target
