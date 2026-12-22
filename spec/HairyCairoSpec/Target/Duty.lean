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

theorem jnz_size (k : Int) (c : CellRef) (f : Bool) : Instr.size ⟨.jnz (.imm k) c, f⟩ = 2 := rfl

theorem jump_size (k : Int) (r f : Bool) : Instr.size ⟨.jump (.imm k) r, f⟩ = 2 := rfl

/-- A cell given by its distance from `ap`. -/
theorem read_at (m : Memory) (pc a fp : Nat) (o : Int) (k : Nat) (h : (a : Int) + o = k) :
    CellRef.read m ⟨pc, a, fp⟩ ⟨.ap, o⟩ = m k := by
  rw [read_ap _ _ _ (by simp only; omega)]
  congr 1
  simp only
  omega

/-- The two sides of an assertion with an operation. -/
theorem assert_bin {u : Registers} {a t : CellRef} {b : DerefOrImm} {op : Operation} {p q : Felt}
    (ha : a.read m u = some (op.apply p q)) (ht : t.read m u = some p) (hb : b.eval m u = some q) :
    ∃ x, a.read m u = some x ∧ ResOperand.eval m u (.binOp op t b) = some x :=
  ⟨_, ha, by simp [ResOperand.eval, ht, hb]⟩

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

theorem mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, (f x).isSome) → (xs.mapM f).isSome
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (List.mem_cons_self ..))
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp (mapM_isSome fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp [hy, hys]

theorem mapM_each {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ x ∈ xs, (f x).isSome
  | [], _, _, x, hx => by cases hx
  | x :: xs, ys, h, z, hz => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, zs, hzs, _⟩ := h
    rcases List.mem_cons.mp hz with rfl | hz
    · simp [hy]
    · exact mapM_each hzs z hz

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
    · rename_i op a b _
      simp only [Bool.and_eq_true] at h
      obtain ⟨v, hv⟩ := cell h.1
      obtain ⟨w, hw⟩ := cell h.2
      cases op <;> simp_all [CellExpr.eval, DerefOrImm.eval]
    · rename_i op a k _
      obtain ⟨v, hv⟩ := cell h
      cases op <;> simp_all [CellExpr.eval, DerefOrImm.eval]

theorem silent_serves (h : Silent c ins = true) (pre : List Sierra.Value → Prop) :
    Serves c pre ins (fun _ _ => {}) NoClaim where
  fits _ ap _ _ _ := Advice.fits_nil c ap
  walks m s vals cur hev _ _ _ _ _ _ := by
    simp only [Silent, Bool.and_eq_true] at h
    obtain ⟨⟨nil, norc⟩, h⟩ := h
    split at h
    · rename_i br hbr
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨hx, h0⟩, houts⟩ := h
      have code : c.code = [] := List.isEmpty_iff.mp nil
      have known : ∀ e ∈ ins.flatten, (e.eval m s).isSome := mapM_each (eval_flatten hev)
      have some_ : (evalRefs m s br.outs).isSome := mapM_isSome fun r hr => mapM_isSome fun e he =>
        readsOk_sound known (houts e (List.mem_flatten.mpr ⟨r, hr, he⟩))
      obtain ⟨outs, eq⟩ := Option.isSome_iff_exists.mp some_
      rw [code]
      refine ⟨0, br, outs, by rw [hbr]; rfl, by simp [hx, Exit.pc, Compiled.size, code, codeSize], h0.symm,
        Nat.zero_le _, ?_, ?_, by simp, trivial⟩
      · exact (evalRefs_congr (s := s) rfl rfl _).trans eq
      · intro site
        rw [Option.isNone_iff_eq_none.mp norc] at site; cases site
    · cases h

/-! ## `store_temp` -/

private theorem storeCell_walk {e : CellExpr} {i : Instr} (h : storeCellInstr e = some i) {v : Felt}
    (hv : e.eval m s = some v) (hc : m s.ap = some v) :
    ∃ a r, i = ⟨.assertEq a r, true⟩ ∧ ∃ x, a.read m s = some x ∧ r.eval m s = some x := by
  have top : CellRef.read m s ⟨.ap, 0⟩ = some v := by rw [CellRef.read_ap0]; exact hc
  cases e with
  | deref c => cases h; exact ⟨_, _, rfl, v, top, hv⟩
  | doubleDeref c k => cases h; exact ⟨_, _, rfl, v, top, hv⟩
  | imm => cases h; exact ⟨_, _, rfl, v, top, hv⟩
  | binOp op a b =>
    cases op with
    | add => cases h; exact ⟨_, _, rfl, v, top, hv⟩
    | mul => cases h; exact ⟨_, _, rfl, v, top, hv⟩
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
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hv
    obtain ⟨v, hev, vs', hvs', rfl⟩ := hv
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
  unfold storeTempImpl at h
  split at h
  case h_2 => cases h
  rename_i r
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨code, hcode, h⟩ := h
  split at h
  case isFalse => cases h
  cases h
  constructor
  · intro vals ap _ shape _
    apply Advice.fits_stack
    have : vals.flatten.length = r.length := by rw [List.length_flatten, shape]; simp
    rw [this, ← storeCells_length hcode]
    have := storeCells_length hcode
    have size : ∀ code : List Instr, code.length ≤ codeSize code := by
      intro code
      induction code with
      | nil => exact Nat.le_refl _
      | cons i is ih => have := i.size_pos; rw [codeSize_cons, List.length_cons]; omega
    exact size code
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

theorem feltIsZero_serves {T : Int} (h : felt252IsZeroImpl T ins = some c)
    (pre : List Sierra.Value → Prop) : Serves c pre ins (fun _ _ => {}) NoClaim := by
  unfold felt252IsZeroImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, h⟩ := h
  split at h <;> cases h
  constructor
  · exact fun _ ap _ _ _ => Advice.fits_nil _ ap
  · intro m s vals cur hev _ _ _ _ _ _
    obtain ⟨v, _, hv, _, rfl⟩ := evalRefs_cons.mp hev
    rw [RefExpr.eval_asDeref hx] at hv
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hv
    have hy' : ∀ pc, x.read m ⟨pc, s.ap + 0, s.fp⟩ = some y := fun _ => (CellRef.read_congr rfl rfl x).trans hy
    refine ⟨y, hy' _, fun _ => ?_, fun _ => .inl ?_⟩
    · exact ⟨0, _, [], rfl, rfl, rfl, Nat.zero_le _, rfl, by simp, by simp, trivial⟩
    · refine ⟨1, _, [[y]], rfl, by simp [Exit.pc], rfl, Nat.zero_le _, ?_, by simp, by simp, trivial⟩
      exact evalRefs_single_deref.mpr ⟨y, hy' _, rfl⟩

/-! ## Field division -/

/-- The quotient. -/
def divAdvice (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [[a], [b]] => { stack := [(Felt.div? a b).getD 0] }
  | _ => {}

theorem feltDiv_serves (h : felt252DivImpl ins = some c) :
    Serves c felt252Div.pre ins divAdvice NoClaim := by
  unfold felt252DivImpl at h
  split at h
  case h_2 => cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, b, hb, h⟩ := h
  split at h <;> cases h
  constructor
  · rintro _ ap ⟨x, y, rfl, _⟩ _ _
    exact Advice.fits_stack (by simp only [Compiled.size, codeSize_cons, List.length_singleton]; exact Nat.le_trans (Instr.size_pos _) (Nat.le_add_right _ _)) _
  · rintro m s _ cur hev ⟨x, y, rfl, nz⟩ _ _ _ _ w
    obtain ⟨_, _, hx, h2, e⟩ := evalRefs_cons.mp hev
    simp only [List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨_, _, hy, _, e⟩ := evalRefs_cons.mp h2
    simp only [List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [RefExpr.eval_asDeref ha] at hx
    rw [RefExpr.eval_asDerefOrImm hb] at hy
    obtain ⟨_, hx, e⟩ := Option.map_eq_some_iff.mp hx; cases e
    obtain ⟨_, hy, e⟩ := Option.map_eq_some_iff.mp hy; cases e
    obtain ⟨i, hi⟩ := CairoPrime.inverse_complete nz
    have cell := w.stack 0 _ rfl
    simp only [Felt.div?, hi, Option.map_some, Option.getD_some, Nat.add_zero] at cell
    have top : ∀ pc, CellRef.read m ⟨pc, s.ap + 0, s.fp⟩ ⟨.ap, 0⟩ = some (x * i) := fun _ => by
      rw [CellRef.read_ap0]; exact cell
    have arg : ∀ pc, b.eval m ⟨pc, s.ap + 0, s.fp⟩ = some y :=
      fun _ => (DerefOrImm.eval_congr (s := s) rfl rfl b).trans hy
    simp only [felt252DivInstr, Walk]
    refine ⟨⟨x, (CellRef.read_congr (s := s) rfl rfl a).trans hx, ?_⟩, ?_⟩
    · simp only [ResOperand.eval, top, arg, Option.bind_some, Option.map_some, Operation.apply, Option.some.injEq]
      rw [Fin.mul_assoc, Fin.mul_comm i y, Felt.inverse?_sound hi, Fin.mul_one]
    · exact ⟨0, _, [[x * i]], rfl, by simp [Exit.pc, Compiled.size, codeSize], rfl, Nat.le_refl _,
        evalRefs_single_deref.mpr ⟨_, (read_prev m _ _ _).trans cell, rfl⟩, by simp, by simp [divAdvice], trivial⟩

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
  obtain ⟨len, holds, ws, hws, hhead, hfresh, hG⟩ := proof m s vals cur hev hpre small ptr w
  have := walk_emit (K := Leaves ⟨qs.emit 0, [⟨.fallthrough, apIncs (qs.emit 0), (qs.emit 0).length,
    outs.map (RefExpr.shift (apIncs (qs.emit 0)))⟩], uses, rc⟩ m s (adv vals s.ap) cur (G vals))
    (rest := []) (o := 0) (d := 0) holds (by
      refine ⟨0, _, ws, rfl, by rw [Nat.zero_add]; rfl, Nat.zero_add _, by rw [Nat.zero_add]; exact len, ?_, hhead,
        hfresh, hG⟩
      exact (evalRefs_shift (s := s) (t := ⟨_, s.ap + (0 + apIncs (qs.emit 0)), s.fp⟩)
        (by simp only [Nat.zero_add]) rfl outs).trans hws)
  simpa using this

end HairyCairoSpec.Target
