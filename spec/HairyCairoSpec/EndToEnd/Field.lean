import HairyCairoSpec.Air.Code
import HairyCairoSpec.EndToEnd.Direct

/-!
# The claim over field elements

`Accepts` asks for a run of `Casm.Step`. `FieldAccepts` asks for a run of `Air.Step`, the model of what
a Cairo AIR allows, in a field memory. `FieldCorrect` is `Correct` with the second notion. Neither
`Correct` nor any platform changes: the reader and the rules see the field memory at natural addresses
(`Air.Memory.lower`) and the canonical registers.

`Correct.field` obtains the second claim from the first, if accepted runs correspond in both directions.
For `direct` both directions are proved for checked code (`FieldAccepts.casm`, `Accepts.field`). The
premise that `Casm.Step` has every run of the machine is then replaced by a theorem about `Air.Step`.
That a deployed AIR has no other transitions than `Air.Step` is **not** proved here. See
docs/spec/19-end-to-end.md, section 19.7.
-/

namespace HairyCairoSpec.EndToEnd

open HairyCairoSpec.Source HairyCairoSpec.Casm HairyCairoSpec.Refine

variable {P P' I Q R O K L : Type}

/-- A run that the model of the AIR allows, with the public cells and the rules, up to the first arrival
at the final program counter. `Air.RunS.arrives` cuts it out of a longer trace. -/
structure FieldAccepts (m : Platform P I Q R O K L) (b : P) (i : I) (l : L) (mem : Air.Memory)
    (n : Nat) (t : Air.State) : Prop where
  /-- Public cells hold their public values. -/
  loaded : ∀ c ∈ m.cells b i l, mem (Felt.ofNat' c.1) = c.2
  /-- The run stops when it first reaches the final program counter. -/
  run : Air.RunS mem (fun x => x.pc ≠ Felt.ofNat' (m.halt l)) n (.of (m.start b i l)) t
  /-- It does reach it. -/
  halted : t.pc = Felt.ofNat' (m.halt l)
  /-- The enforced facts hold. -/
  rules : m.rules b i l mem.lower n t.regs

/-- `Shows`, over field elements. -/
inductive FieldShows (m : Platform P I Q R O K L) (b : P) (i : I) (l : L) (mem : Air.Memory) :
    Trace Q R → O → K → Prop where
  /-- The host turned it away. The memory plays no part. -/
  | refused {o k} : m.refuses b i = some (o, k) → FieldShows m b i l mem [] o k
  /-- An accepted run, as the verifier's reader sees it. -/
  | ran {n t tr o k} : m.refuses b i = none → FieldAccepts m b i l mem n t →
      m.read b i l mem.lower n t.regs = (tr, o, k) → FieldShows m b i l mem tr o k

/-- `Correct`, over field elements, with the same three clauses. -/
structure FieldCorrect (A : Interface I Q R) (rel : I → K → K → Prop) (fine : O → Prop)
    {s : Component P I Q R O} (src : Meter s K) (m : Platform P' I Q R O K L)
    (a : P) (b : P') : Prop where
  /-- Source and artifact are legal, some invocation exists, and each has a placement. -/
  real : s.admissible a ∧ m.admissible b ∧ Nonempty I ∧ ∀ i, ∃ l, m.fits b i l
  /-- Whatever any prover shows is a settled source behaviour at an allowed cost. -/
  sound : ∀ {i l mem tr o k}, A.Conforms i [] tr → m.fits b i l → FieldShows m b i l mem tr o k →
    fine o ∧ ∃ j, src.cost a i tr o j ∧ rel i k j
  /-- Against every allowed host, at every placement, some memory is accepted. -/
  provable : ∀ {i l e}, A.Meets i e → m.fits b i l →
    ∃ mem tr o k, FieldShows m b i l mem tr o k ∧ Follows e [] tr

/-- **From one claim to the other.** `into` is the premise about the machine, now a statement that can
be proved for an artifact. -/
theorem Correct.field {A : Interface I Q R} {rel : I → K → K → Prop} {fine : O → Prop}
    {s : Component P I Q R O} {src : Meter s K} {m : Platform P' I Q R O K L} {a : P} {b : P'}
    (h : Correct A rel fine src m a b)
    (into : ∀ {i l mem n t}, m.refuses b i = none → m.fits b i l → FieldAccepts m b i l mem n t →
      Accepts m b i l mem.lower n t.regs)
    (back : ∀ {i l mem n t}, m.refuses b i = none → m.fits b i l → Accepts m b i l mem n t →
      ∃ mem' t', FieldAccepts m b i l mem' n t' ∧
        m.read b i l mem'.lower n t'.regs = m.read b i l mem n t) :
    FieldCorrect A rel fine src m a b := by
  refine ⟨h.real, ?_, ?_⟩
  · intro i l mem tr o k con fits run
    cases run with
    | refused no => exact h.sound (mem := mem.lower) con fits (.refused no)
    | ran known acc eq => exact h.sound con fits (.ran known (into known fits acc) eq)
  · intro i l e meets fits
    obtain ⟨mem, tr, o, k, run, fol⟩ := h.provable meets fits
    cases run with
    | refused no => exact ⟨fun _ => 0, _, _, _, .refused no, fol⟩
    | ran known acc eq =>
      obtain ⟨mem', t', acc', same⟩ := back known fits acc
      exact ⟨mem', _, _, _, .ran known acc' (same.trans eq), fol⟩

/-! ## Every field-level run of checked code -/

variable {e : Entry I} {b : Artifact} {i : I} {l : Placement} {n : Nat}

/-- The placement rules give everything that `Air.Layout.covers` needs to know about addresses. -/
theorem Placement.Legal.placed {words args room : Nat} (legal : l.Legal words args room)
    {c : Air.Layout} (low : c.low ≤ words + args + 2) : Air.Placed c words l.base l.fp l.halt := by
  obtain ⟨code, above, outside, stack, hh, hs, hc⟩ := legal
  exact ⟨code, by omega, by omega, by omega, outside, hh⟩

/-- The public cells at natural addresses: all of them, the code and the entry frame. -/
private theorem known_of {mem : Air.Memory}
    (cells_ : ∀ c ∈ (direct e).cells b i l, mem (Felt.ofNat' c.1) = c.2) :
    (∀ c ∈ (direct e).cells b i l, mem.lower c.1 = some c.2) ∧ Loaded mem.lower l.base b.words ∧
      Air.Saved mem.lower l.fp l.saved l.halt := by
  have cells : ∀ c ∈ (direct e).cells b i l, mem.lower c.1 = some c.2 :=
    fun c hc => congrArg some (cells_ c hc)
  have load : Loaded mem.lower l.base b.words := by
    intro k hk
    have := cells (l.base + k, (b.words.map Felt.ofInt)[k]'(by simpa using hk))
      (by simp only [direct, List.append_assoc, List.mem_append]
          exact .inl (block_cell (by simpa using hk)))
    simpa using this
  have frame : Air.Saved mem.lower l.fp l.saved l.halt :=
    ⟨cells (l.fp - 2, Felt.ofNat' l.saved) (List.mem_append_right _ List.mem_cons_self),
      cells (l.fp - 1, Felt.ofNat' l.halt) (List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  exact ⟨cells, load, frame⟩

/-- **Every run that the model of the AIR allows is an accepted run of `Casm.Step`.** The code passed
`Layout.check`, the placement is legal, and the trace has at most `2^64` steps. `deep` is only needed
for pointers with a negative offset, and `fits` only for extended instructions. -/
theorem FieldAccepts.casm {mem : Air.Memory} {t : Air.State}
    (acc : FieldAccepts (direct e) b i l mem n t)
    (legal : l.Legal b.words.length (e.args i).length (e.room i)) {c : Air.Layout}
    (ok : c.check b.words = true) (low : c.low ≤ b.words.length + (e.args i).length + 2)
    (start : b.offset (e.index i) ∈ c.starts)
    (deep : Air.Deep mem c b.words l.base l.fp l.halt (e.start b i l)) (short : n ≤ 2 ^ 64)
    (fits : c.Fits b.words l.fp n) :
    Accepts (direct e) b i l mem.lower n t.regs := by
  obtain ⟨cells, load, frame⟩ := known_of acc.loaded
  obtain ⟨run, last⟩ := c.covers ok (legal.placed low) load frame start deep short fits acc.run
  exact ⟨fun _ => rfl, cells, run.mono fun _ h => h.running,
    (last.resolve_left fun h => h.1 acc.halted).1, acc.rules⟩

/-- **From a longer trace to an accepted call**, as `direct_part` for `Casm.Step`. Take any trace of the
model that enters the function in a frame of a caller and ends outside the code. The call returned to
its caller at a first arrival `t`. If the range rule holds there, that part of the trace is accepted. -/
theorem field_part {mem : Air.Memory}
    (cells : ∀ c ∈ (direct e).cells b i l, mem (Felt.ofNat' c.1) = c.2)
    (legal : l.Legal b.words.length (e.args i).length (e.room i)) {c : Air.Layout}
    (ok : c.check b.words = true) (low : c.low ≤ b.words.length + (e.args i).length + 2)
    (start : b.offset (e.index i) ∈ c.starts)
    (deep : Air.Deep mem c b.words l.base l.fp l.halt (e.start b i l)) (short : n ≤ 2 ^ 64)
    (fits : c.Fits b.words l.fp n) {P : Air.State → Prop} {u : Air.State} (trace : Air.RunS mem P n (.of (e.start b i l)) u)
    (out : ¬ InRange l.base b.words.length u.pc.val) :
    ∃ k t, k ≤ n ∧ t.pc = Felt.ofNat' l.halt ∧ t.fp = Felt.ofNat' l.saved ∧
      Air.RunS mem P (n - k) t u ∧
      (RangeRule mem.lower (e.pointer i) (e.start b i l) t.regs →
        FieldAccepts (direct e) b i l mem k t) := by
  obtain ⟨-, load, frame⟩ := known_of cells
  obtain ⟨k, t, le, pc, fp, first, rest⟩ :=
    c.returns ok (legal.placed low) load frame start deep short fits trace out
  exact ⟨k, t, le, pc, fp, rest, fun rule => ⟨cells, first, pc, rule⟩⟩

/-- Forward code ends within its fuel, or it is at its return address earlier. -/
theorem forward_short {f : Bounds} {fuel : Nat} {mem : Memory}
    (legal : l.Legal b.words.length (e.args i).length (e.room i))
    (long : f.size ≤ b.words.length) (room : f.room ≤ e.room i)
    (fwd : forward f b.words fuel (b.offset (e.index i)) 0 = true)
    (load : Loaded mem l.base b.words) (frame : Air.Saved mem l.fp l.saved l.halt) {t : Registers}
    (run : RunS mem (fun x => x.pc ≠ l.halt) n (e.start b i l) t) : n ≤ fuel := by
  have big : (2 : Nat) ^ 64 < PRIME := by rw [PRIME_eq]; decide
  obtain ⟨code, above, outside, stack, hh, hs, hc⟩ := legal
  obtain ⟨k, w, le, body, rest, last⟩ := run.split (f.Inside l.base l.fp)
  obtain ⟨m, o, d, eq, rfl, here⟩ := forward_run (fp := l.fp) (d := 0) load long (by omega) (by omega)
    (body.mono fun _ h => h.1) rfl fwd
  rcases last with out | ⟨-, rfl⟩
  case inr => omega
  have ret := Classical.byContradiction fun x => out ((forward_inside here).mpr x)
  obtain ⟨j, rfl, lt, -⟩ := forward_here here
  generalize hr : n - k = r at rest
  cases rest with
  | done => omega
  | step _ st more =>
    cases more with
    | done => omega
    | step running =>
      refine (running ?_).elim
      have word : Loaded mem (l.base + o) retInstr.words := by
        intro x hx
        have x0 : x = 0 := by have : retInstr.words.length = 1 := rfl; omega
        subst x0
        obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp (ret.trans (List.getElem?_eq_getElem hx))
        rw [← eq]
        exact load o lt
      exact (ret_step (u := ⟨l.base + o, l.fp + d, l.fp⟩) word st (by simp only; omega) frame.1
        frame.2 (by omega) (by omega)).1

/-- For forward code no bound on the length of the trace is needed. `forward` refuses extended
instructions, and `plain` says that the layout lists none either. -/
theorem FieldAccepts.casm_forward {mem : Air.Memory} {t : Air.State}
    (acc : FieldAccepts (direct e) b i l mem n t)
    (legal : l.Legal b.words.length (e.args i).length (e.room i)) {c : Air.Layout}
    (ok : c.check b.words = true) (plain : c.plain b.words = true)
    (low : c.low ≤ b.words.length + (e.args i).length + 2) (start : b.offset (e.index i) ∈ c.starts)
    (deep : Air.Deep mem c b.words l.base l.fp l.halt (e.start b i l)) {f : Bounds} {fuel : Nat}
    (long : f.size ≤ b.words.length) (room : f.room ≤ e.room i) (small : fuel < 2 ^ 64)
    (fwd : forward f b.words fuel (b.offset (e.index i)) 0 = true) :
    Accepts (direct e) b i l mem.lower n t.regs := by
  refine acc.casm legal ok low start deep (Nat.le_of_not_lt fun more => ?_) (.inl plain)
  obtain ⟨-, load, frame⟩ := known_of acc.loaded
  obtain ⟨u, first, -⟩ := acc.run.prefix (fuel + 1) (by omega)
  obtain ⟨run, -⟩ := c.covers ok (legal.placed low) load frame start deep (by omega) (.inl plain) first
  have := forward_short legal long room fwd load frame (run.mono fun _ h => h.running)
  omega

/-! ## Every accepted run of forward code, in the field -/

/-- The field memory with the cells below `PRIME`. -/
def _root_.HairyCairoSpec.Casm.Memory.field (mem : Memory) : Air.Memory := fun x => (mem x.val).getD 0

theorem field_lower {mem : Memory} (total : ∀ a, (mem a).isSome) {a : Nat} (h : a < PRIME) :
    mem.field.lower a = mem a := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (total a)
  simp [Air.Memory.lower, Memory.field, Felt.val_ofNat', Nat.mod_eq_of_lt h, hv]

/-- A step of an ordinary instruction depends only on the cells it reads. -/
theorem _root_.HairyCairoSpec.Casm.Step.congr {mem mem' : Memory} {s t : Registers}
    (h : Step mem s t)
    (stone : ∀ w j, mem s.pc = some w → decode w.val = some j → j.opcodeExtension = .stone)
    (same : ∀ c, Accesses mem s c → mem' c = mem c) : Step mem' s t := by
  cases h with
  | mk fetch dec ext dstAddr op0Addr dstVal op0Val op1Addr op1Val resDef asserts pc ap fp =>
    refine .mk ((same _ .fetch).trans fetch) dec ?_ dstAddr op0Addr
      ((same _ (.dst fetch dec dstAddr)).trans dstVal) ((same _ (.op0 fetch dec op0Addr)).trans op0Val)
      op1Addr ((same _ (.op1 fetch dec op0Addr op0Val op1Addr)).trans op1Val) resDef asserts pc ap fp
    simp [extensionHolds, stone _ _ fetch dec]

private theorem forward_stone {f : Bounds} {ws : List Int} {mem : Memory} {base o d k : Nat}
    (load : Loaded mem base ws) (long : f.size ≤ ws.length) (h : forward f ws k o d = true) :
    ∀ w j, mem (base + o) = some w → decode w.val = some j → j.opcodeExtension = .stone := by
  intro w j hw dec
  obtain ⟨k, rfl, lt, -⟩ := forward_here h
  have cell := load o (by omega)
  rw [hw] at cell
  cases cell
  simp only [forward, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  rw [show instrAt ws o = some j by simp [instrAt, show o < ws.length by omega, dec]] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

private theorem read_congr {mem mem' : Memory} (same : ∀ a, a < PRIME → mem' a = mem a)
    {s : Registers} {c : CellRef} (off : c.offset ≤ 0) (base : s.base c.register < PRIME) :
    c.read mem' s = c.read mem s := by
  simp only [CellRef.read, CellRef.addr, addr]
  split
  · rfl
  · exact same _ (by omega)

private theorem stack_congr {mem mem' : Memory} (same : ∀ a, a < PRIME → mem' a = mem a)
    {s : Registers} (ap : s.ap < PRIME) (w : Nat) :
    (stackRef w).eval mem' s = (stackRef w).eval mem s := by
  have go : ∀ xs : List Nat, (∀ x ∈ xs, x < w) →
      (xs.map fun k : Nat => CellExpr.deref ⟨.ap, (k : Int) - (w : Int)⟩).mapM (CellExpr.eval mem' s) =
        (xs.map fun k : Nat => CellExpr.deref ⟨.ap, (k : Int) - (w : Int)⟩).mapM
          (CellExpr.eval mem s) := by
    intro xs
    induction xs with
    | nil => exact fun _ => rfl
    | cons x xs ih =>
      intro h
      have lt := h x List.mem_cons_self
      simp only [List.map_cons, List.mapM_cons, CellExpr.eval]
      rw [read_congr (s := s) (c := ⟨.ap, (x : Int) - (w : Int)⟩) same (by simp only; omega) ap, ih fun y m => h y (List.mem_cons_of_mem _ m)]
  exact go _ fun _ h => List.mem_range.mp h

/-- **The converse, for forward code.** An accepted run of `Casm.Step` gives one that the model of the
AIR allows, with the same reading. Listed pointers are used at offset zero or below, so that no cell
from `PRIME` upwards is read. -/
theorem Accepts.field {mem : Memory} {t : Registers} (acc : Accepts (direct e) b i l mem n t)
    (legal : l.Legal b.words.length (e.args i).length (e.room i)) {f : Bounds} {fuel : Nat}
    (long : f.size ≤ b.words.length) (room : f.room ≤ e.room i) (low : f.low ≤ l.fp)
    (fwd : forward f b.words fuel (b.offset (e.index i)) 0 = true)
    (pointers : ∀ p ∈ f.pointers, p.2 ≤ 0)
    (cursor : ∀ x q, e.pointer i = some (x, q) → x.offset ≤ 0) :
    FieldAccepts (direct e) b i l mem.field n (.of t) ∧
      (direct e).read b i l mem.field.lower n (Air.State.of t).regs = (direct e).read b i l mem n t := by
  have big : (2 : Nat) ^ 64 < PRIME := by rw [PRIME_eq]; decide
  have load := acc.code
  have same : ∀ a, a < PRIME → mem.field.lower a = mem a := fun _ h => field_lower acc.total h
  have ⟨code, above, outside, stack, hh, hs, hc⟩ := legal
  obtain ⟨k, o, d, le, -, -, inside, dle, body, last, rest⟩ :=
    leaves legal long room fwd load acc.frame acc.run (by
      have : t.pc = l.halt := acc.halted
      simp only [InRange]; omega)
  have stop : n = k + 1 ∧ t = ⟨l.halt, l.fp + d, l.saved⟩ := by
    generalize hr : n - (k + 1) = r at rest
    cases rest with
    | done => exact ⟨by omega, rfl⟩
    | step more => exact (more rfl).elim
  obtain ⟨rfl, rfl⟩ := stop
  -- One step from a checked state.
  have hop : ∀ {j o d t}, forward f b.words j o d = true →
      Step mem ⟨l.base + o, l.fp + d, l.fp⟩ t →
        Step mem.field.lower ⟨l.base + o, l.fp + d, l.fp⟩ t := by
    intro j o d t h st
    refine st.congr (forward_stone load long h) fun a ha => same a ?_
    rcases forward_reads load long low h ha with x | x | ⟨p, hp, _, y, _, _, hy⟩
    · omega
    · omega
    · have := pointers p hp
      have := y.isLt
      unfold addr at hy
      simp only at hy
      split at hy
      · cases hy
      · cases hy; omega
  have move : ∀ {k s u}, RunS mem (f.Inside l.base l.fp) k s u → ∀ {j o d},
      s = ⟨l.base + o, l.fp + d, l.fp⟩ → forward f b.words j o d = true →
        RunS mem.field.lower (f.Inside l.base l.fp) k s u := by
    intro k s u run
    induction run with
    | done s => exact fun _ _ => .done s
    | step ok st _ ih =>
      intro j o d eq h
      subst eq
      obtain ⟨j, rfl, -⟩ := forward_here h
      obtain ⟨o', d', eq, h'⟩ := forward_step load long (by omega) (by omega) h
        ((forward_inside h).mp ok) st
      exact .step ok (hop h st) (ih eq h')
  have out : ∀ x : Registers, InRange l.base b.words.length x.pc → x.pc ≠ l.halt := by
    intro x h
    simp only [InRange] at h
    omega
  obtain ⟨_, o₁, d₁, -, eq, here⟩ :=
    forward_run (fp := l.fp) (d := 0) load long (by omega) (by omega) body rfl fwd
  simp only [Registers.mk.injEq, Nat.add_left_cancel_iff, and_true] at eq
  obtain ⟨rfl, rfl⟩ := eq
  have run : RunS mem.field.lower (fun x => InRange l.base b.words.length x.pc) (k + 1)
      (e.start b i l) ⟨l.halt, l.fp + d, l.saved⟩ := by
    refine ((move body (d := 0) rfl fwd).mono fun x h => ?_).append
      (.step ?_ (hop (here) last) (.done _))
    · have := h.1; simp only [InRange] at *; omega
    · simp only [InRange]; omega
  have regs : (Air.State.of ⟨l.halt, l.fp + d, l.saved⟩).regs = ⟨l.halt, l.fp + d, l.saved⟩ := by
    simp only [Air.State.regs, Air.State.of, Felt.val_ofNat']
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨?_, ?_, rfl, ?_⟩, ?_⟩
  · intro c hc
    have lt : c.1 < PRIME := by
      simp only [direct, List.append_assoc, List.mem_append] at hc
      rcases hc with hc | hc | hc
      · obtain ⟨_, lt, rfl⟩ := block_mem hc
        simp only [List.length_map] at lt ⊢
        omega
      · obtain ⟨_, lt, rfl⟩ := block_mem hc
        have : (e.cells i l).length = (e.args i).length := List.length_map _
        simp only
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp only <;> omega
    exact Option.some.inj ((same _ lt).trans (acc.loaded c hc))
  · refine Air.RunS.of_casm (fun _ _ h => h) (fun x h e => out x h ?_) run
    have e := congrArg Fin.val e
    simp only [InRange] at h
    simp only [direct, Air.State.of, Felt.val_ofNat'] at e
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  · rw [regs]
    intro x q hx
    obtain ⟨P, hP, small, rest⟩ := acc.rules x q hx
    have fp : ∀ r, (e.start b i l).base r < PRIME := by
      intro r; cases r <;> simp only [Registers.base, Entry.start] <;> omega
    refine ⟨P, (read_congr same (cursor x q hx) (fp _)).trans hP, small, fun Q hQ => ?_⟩
    obtain ⟨le, bound, valid⟩ := rest Q
      ((read_congr same (by simp only; omega) (by simp only [Registers.base]; omega)).symm.trans hQ)
    exact ⟨le, bound, fun a lo hi v hv => valid a lo hi v ((same a (by omega)).symm.trans hv)⟩
  · rw [regs]
    simp only [direct]
    rw [stack_congr same (by simp only; omega)]

end HairyCairoSpec.EndToEnd
