import HairyCairoSpec.Refine.AllPaths
import HairyCairoSpec.Target.Semantics
import HairyCairoSpec.Target.Steps

/-! # Controls for the target semantics

Small programs on real encoded instructions and the VM's `Step`. `copy_preserved` shows that the
contract can be met, for every input, placement and accepted memory. The rest show that it refuses
a wrong or missing hint, an unconstrained cell, a run without end, a value outside the range, a
range-check pointer that is not advanced, and Sierra code without an outcome. They say nothing
about compiled programs.
-/

namespace HairyCairoSpec.Target.Controls

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra HairyCairoSpec.Source

variable {O : Type}

/-! ## Running short programs -/

section Run
variable {m : Memory} {π : Plan} {fin n : Nat} {s z : Registers}

theorem read_fp {k : Nat} (h : k ≤ s.fp) : CellRef.read m s ⟨.fp, -(k : Int)⟩ = m (s.fp - k) := by
  simp only [CellRef.read, CellRef.addr, Registers.base]
  rw [addr_eq (by omega), Option.bind_some]
  congr 1
  omega

theorem read_ap (m : Memory) (s : Registers) : CellRef.read m s ⟨.ap, 0⟩ = m s.ap := by
  simp only [CellRef.read, CellRef.addr, Registers.base]
  rw [addr_eq (by omega), Option.bind_some]
  congr 1

theorem read_top {a : Nat} (h : s.ap = a + 1) : CellRef.read m s ⟨.ap, -1⟩ = m a := by
  simp only [CellRef.read, CellRef.addr, Registers.base]
  rw [addr_eq (by omega), Option.bind_some]
  congr 1
  omega

theorem one_cell {a : Nat} (h : s.ap = a + 1) :
    (stackRef 1).eval m s = (m a).map fun v => [v] := by
  have e : (stackRef 1).eval m s = (CellRef.read m s ⟨.ap, -1⟩).bind fun v => some [v] := by
    simp [stackRef, RefExpr.eval, CellExpr.eval, List.range_succ]
  rw [e, read_top h]
  cases m a <;> rfl

/-- The next instruction of an accepted run, as an assembly fact. -/
theorem next {ins : Instr} (h : RunS m (·.pc ≠ fin) n s z) (away : s.pc ≠ fin) (done : z.pc = fin)
    (valid : ins.valid = true) (code : Loaded m s.pc ins.words) :
    ∃ k t, ins.Sem m s t ∧ RunS m (·.pc ≠ fin) k t z := by
  cases h with
  | done => exact absurd done away
  | step _ a rest => exact ⟨_, _, Instr.sem_of_step valid code a, rest⟩

theorem over (h : RunS m (·.pc ≠ fin) n s z) (there : s.pc = fin) : z = s := by
  cases h with
  | done => rfl
  | step away => exact absurd there away

theorem small {a : Nat} (h : a < 2 ^ 64) : (Felt.ofNat' a).val = a := by
  rw [Felt.val_ofNat']
  exact Nat.mod_eq_of_lt (by rw [PRIME_eq]; omega)

/-- An honest assertion step, given what the plan writes. -/
theorem tick {a : CellRef} {r : ResOperand} {inc : Bool} {ws : Writes} {m' : Memory} {x : Felt}
    (plan : π m s = some ws) (write : writeAll m ws = some m')
    (valid : Instr.valid ⟨.assertEq a r, inc⟩ = true)
    (code : Loaded m s.pc (Instr.words ⟨.assertEq a r, inc⟩))
    (left : a.read m' s = some x) (right : r.eval m' s = some x)
    (link : 1 ≤ s.fp ∧ (m (s.fp - 1)).isSome) :
    Tick π ⟨m, s⟩ ⟨m', ⟨s.pc + Instr.size ⟨.assertEq a r, inc⟩, s.ap + incApBy inc, s.fp⟩⟩ := by
  have le := writeAll_le write
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp link.2
  exact ⟨ws, plan, write, step_assert valid (fun k h => le _ _ (code k h)) left right
    ⟨link.1, by simp [le _ _ hy]⟩⟩

/-- An honest return. The plan writes nothing. -/
theorem tick_ret {r f : Nat} (plan : π m s = some []) (code : Loaded m s.pc retInstr.words)
    (two : 2 ≤ s.fp) (ret : m (s.fp - 1) = some (Felt.ofNat' r))
    (saved : m (s.fp - 2) = some (Felt.ofNat' f)) (hr : r < 2 ^ 64) (hf : f < 2 ^ 64) :
    Tick π ⟨m, s⟩ ⟨m, ⟨r, s.ap, f⟩⟩ := by
  have a := step_ret code two ret saved
  rw [small hr, small hf] at a
  exact ⟨[], plan, rfl, a⟩

end Run

/-! ## A copy: `[ap] = [fp - 3]; ap++; ret` -/

/-- Programs are instruction lists. The input is one field element, returned in one cell. -/
def plain : Abi (List Instr) Felt where
  legal p := p.all Instr.valid = true
  code := wordsOf
  entry _ _ e := e = 0
  args x := [x]
  width _ := 1
  base _ := 0
  slot _ := none

/-- The view that hides nothing. -/
def raw {I : Type} : View I (Option (List Felt)) := fun _ cells => cells

/-- `fn f(x: felt252) -> felt252 { x }` in Sierra. -/
def identityCode : Meaning Unit Felt where
  legal _ := True
  code _ i := match i with
    | 0 => some (.invoke (fun _ => identity) [0] [(1, [1])])
    | 1 => some (.ret [1])
    | _ => none
  entry _ := 0
  env x := [(0, [x])]

/-- The assertion that constrains the result. -/
def move : Instr := ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.fp, -3⟩), true⟩
/-- A correct compilation. -/
def copy : List Instr := [move, retInstr]

/-- Write `g x` into the result cell, then nothing. -/
def writer (g : Felt → Felt) : Prover (List Instr) := fun _ base m s =>
  if s.pc = base then (m (s.fp - 3)).map fun x => [(s.ap, g x)] else some []

theorem identity_total (x : Felt) (H : RunContext) :
    TypedFlow.Total (identityCode.code ()) H 0 [(0, [x])] [[x]] :=
  .invoke (b := 0) (vals := [[x]]) (outs := [[x]]) (t := 1) (xs := [1]) rfl rfl
    ⟨_, rfl⟩ identity_det ⟨rfl, _, rfl, rfl⟩ rfl rfl (.ret rfl rfl)

theorem identity_answers (x : Felt) (o : Option (List Felt)) :
    (sierra identityCode raw).possible () x o ↔ o = some [x] := by
  constructor
  · rintro ⟨H, vs, run, rfl⟩
    rw [(identity_total x H).unique run]
    rfl
  · rintro rfl
    exact ⟨⟨fun _ => none, 0⟩, _, (identity_total x _).returns, rfl⟩

theorem identity_defined (view : View Felt O) : Defined (sierra identityCode view) () where
  inhabited := ⟨0⟩
  legal := trivial
  total x := ⟨_, ⟨fun _ => none, 0⟩, _, (identity_total x _).returns, rfl⟩
  safe x := by
    rintro ⟨H, bad⟩
    exact bad (SierraSteps.finishes (identity_total x H).allPaths fun _ _ => trivial)

/-- The argument cell of an accepted run. -/
theorem argument {p : List Instr} {x : Felt} {l : Layout} {e n : Nat} {m : Memory} {z : Registers}
    (h : Accepts plain p x l e m n z) : CellRef.read m (l.start e) ⟨.fp, -3⟩ = some x := by
  have params := h.params
  have shape : (paramCells (plain.args x).length).eval m (l.start e) =
      (CellRef.read m (l.start e) ⟨.fp, -3⟩).bind fun v => some [v] := by
    simp [plain, paramCells, RefExpr.eval, CellExpr.eval, List.range_succ]
  rw [shape, Option.bind_eq_some_iff] at params
  obtain ⟨v, read, eq⟩ := params
  simp only [plain, Option.some.injEq, List.cons.injEq, and_true] at eq
  exact eq ▸ read

/-- An accepted run of one `ap++` assertion and `ret`: the assertion holds and its cell is the
result. -/
theorem two_steps {ins : Instr} {a : CellRef} {r : ResOperand} (form : ins = ⟨.assertEq a r, true⟩)
    (valid : ins.valid = true) {x : Felt} {l : Layout} {n : Nat} {m : Memory} {z : Registers}
    (h : Accepts plain [ins, retInstr] x l 0 m n z) :
    (∃ v, a.read m (l.start 0) = some v ∧ r.eval m (l.start 0) = some v) ∧
      result plain x m z = (m l.fp).map fun v => [v] := by
  subst form
  obtain ⟨c1, c2⟩ := loaded_cons.mp h.loaded
  have size := Instr.size_pos ⟨.assertEq a r, true⟩
  have len : (plain.code [⟨.assertEq a r, true⟩, retInstr]).length =
      Instr.size ⟨.assertEq a r, true⟩ + 1 := by
    simp [plain, wordsOf, List.flatMap_cons, Instr.words_length]; rfl
  have caller := h.ok.caller
  rw [len] at caller
  obtain ⟨k, t, ⟨same, pc, ap, fp⟩, rest⟩ := next h.run (by simp only [Layout.start]; omega) h.done
    valid (by simpa [Layout.start] using c1)
  refine ⟨same, ?_⟩
  have pc' : t.pc = l.base + Instr.size ⟨.assertEq a r, true⟩ := by simpa [Layout.start] using pc
  have fp' : t.fp = l.fp := fp
  obtain ⟨j, u, sem, rest⟩ := next rest (by omega) h.done (ins := retInstr) rfl
    (by rw [pc']; simpa [wordsOf] using c2)
  obtain ⟨r, f, hr, _, upc, uap, _⟩ := sem
  rw [show (-1 : Int) = -((1 : Nat) : Int) from rfl, read_fp (by have := h.ok.frame; omega), fp',
    h.ret] at hr
  cases hr
  rw [small caller.2.1] at upc
  cases over rest upc
  exact one_cell (by rw [uap, ap]; rfl)

/-- **Every accepted memory of the copy shows the input**, whatever a prover wrote. -/
theorem copy_reflects (view : View Felt O) (π : Prover (List Instr)) (x : Felt) (o : O)
    (h : (casm plain view π).possible copy x o) : o = view x (some [x]) := by
  obtain ⟨l, m, _, e, n, z, rfl, acc, rfl⟩ := h
  obtain ⟨⟨v, left, right⟩, read⟩ := two_steps (ins := move) rfl (by decide) acc
  rw [read_ap] at left
  cases right.symm.trans (argument acc)
  rw [read, show m l.fp = some x from left]
  rfl

-- One proof, since both steps share the same write and its frame facts.
/-- The honest run of `[ins, ret]` when the plan writes a value that satisfies `ins`. -/
theorem writer_completes {ins : Instr} {r : ResOperand} (form : ins = ⟨.assertEq ⟨.ap, 0⟩ r, true⟩)
    (valid : ins.valid = true) (one : ins.size = 1) {g : Felt → Felt} {x : Felt}
    (view : View Felt O)
    (holds : ∀ m s, m s.ap = some (g x) → m (s.fp - 3) = some x → 3 ≤ s.fp →
      r.eval m s = some (g x))
    {l : Layout} (h : l.Honest 2 1 0) :
    Completes plain view (writer g) [ins, retInstr] x l 0 (view x (some [g x])) := by
  subst form
  let code := wordsOf [⟨.assertEq ⟨.ap, 0⟩ r, true⟩, retInstr]
  have len : code.length = 2 := by
    simp [code, wordsOf, List.flatMap_cons, Instr.words_length, one]; rfl
  have honest : l.Honest code.length [x].length 0 := by rw [len]; exact h
  let m := initial code [x] l
  let m' : Memory := fun a => if a = l.fp then some (g x) else m a
  have fits := h.fits
  have caller := h.ok.caller
  have pos := h.positive
  have rooms : 0 < room := by decide
  have free : m l.fp = none := initial_stack honest (Nat.le_refl _) (by omega)
  have arg : m (l.fp - 3) = some x := by
    have := initial_arg honest (k := 0) (by simp)
    simpa [m, show l.fp - 2 - 1 = l.fp - 3 by omega] using this
  have keep : ∀ a, a ≠ l.fp → m' a = m a := fun a ne => by simp [m', ne]
  have top : m' l.fp = some (g x) := by simp [m']
  have load : Loaded m l.base code := initial_loaded l
  obtain ⟨c1, c2⟩ := loaded_cons.mp load
  have ret : m (l.fp - 1) = some (Felt.ofNat' l.fin) := initial_ret honest
  have saved : m (l.fp - 2) = some (Felt.ofNat' l.old) := initial_saved honest
  have write : writeAll m [(l.fp, g x)] = some m' := by simp [writeAll, put, free, m']
  have le := writeAll_le write
  have first : Tick (writer g copy l.base) ⟨m, l.start 0⟩ ⟨m', ⟨l.base + 1, l.fp + 1, l.fp⟩⟩ := by
    have t := tick (π := writer g copy l.base) (s := l.start 0) (ws := [(l.fp, g x)]) (x := g x)
      (by simp [writer, Layout.start, arg]) write valid (by simpa [Layout.start] using c1)
      (by rw [read_ap]; exact top)
      (holds _ _ top ((keep _ (by simp only [Layout.start]; omega)).trans arg)
        (by simp only [Layout.start]; omega))
      ⟨by simp only [Layout.start]; omega, by
        show (m (l.fp - 1)).isSome = true
        rw [ret]; rfl⟩
    rw [one] at t
    exact t
  have second : Tick (writer g copy l.base) ⟨m', ⟨l.base + 1, l.fp + 1, l.fp⟩⟩
      ⟨m', ⟨l.fin, l.fp + 1, l.old⟩⟩ := by
    refine tick_ret (by simp [writer]) (fun k hk => le _ _ ?_) (by simp only; omega)
      (le _ _ ret) (le _ _ saved) caller.2.1 caller.2.2
    have := c2 k (by simpa [wordsOf] using hk)
    simpa [wordsOf, one] using this
  refine ⟨2, ⟨m', ⟨l.fin, l.fp + 1, l.old⟩⟩, [g x], ?_, ?_, fun _ => nofun, ?_, rfl⟩
  · exact .step (by simp only [Abi.begin, Layout.start]; omega) first
      (.step (by simp only; omega) second (.refl _))
  · have run : Plays (writer g copy l.base) l.fin 2 ⟨m, l.start 0⟩ ⟨m', ⟨l.fin, l.fp + 1, l.old⟩⟩ :=
      .step (by simp only [Layout.start]; omega) first (.step (by simp only; omega) second (.refl _))
    exact {
      ok := by simpa [plain, code, len] using honest.ok
      loaded := fun k hk => le _ _ (load k hk)
      params := paramCells_mono le (initial_params honest 0)
      ret := le _ _ ret
      saved := le _ _ saved
      run := run.run
      done := rfl
      checked := fun _ => nofun
      short := by have := h.ok.frame; simp only [maxGrowth]; omega }
  · show (stackRef 1).eval m' _ = _
    rw [one_cell (a := l.fp) rfl, top]
    rfl

theorem honest_placement : ∃ l : Layout, l.Honest 2 1 0 :=
  Layout.Honest.exists (by decide) (by decide) (by decide)

/-- **The contract can be met.** For every field element, honest placement and accepted memory the
copy does what the Sierra program says. -/
theorem copy_preserved :
    Preserves (sierra identityCode raw) (casm plain raw (writer id)) () copy := by
  have completes : ∀ (x : Felt) (l : Layout), l.Honest 2 1 0 →
      Completes plain raw (writer id) copy x l 0 (some [x]) := fun x l h =>
    writer_completes (ins := move) (g := id) rfl (by decide) rfl raw
      (fun m s _ arg three => (read_fp (k := 3) three).trans arg) h
  refine assemble (identity_defined raw) (show copy.all Instr.valid = true by decide) (fun x o h => ?_) (fun x => ?_) (fun x => ?_)
    fun x o o' h h' => ((identity_answers x o).mp h).trans ((identity_answers x o').mp h').symm
  · exact (identity_answers x o).mpr (copy_reflects raw _ x o h)
  · obtain ⟨l, h⟩ := honest_placement
    exact ⟨_, l, 0, h, rfl, completes x l h⟩
  · rintro ⟨l, h, no | ⟨e, rfl, no⟩⟩
    · exact no 0 rfl
    · exact no _ (completes x l h)

/-! ## Hints -/

/-- No first step is a stuck run, not a missing one. -/
theorem stuck_at_once {p : List Instr} {x : Felt} {π : Prover (List Instr)} {l : Layout}
    {code args rc : Nat} (h : l.Honest code args rc) (size : (plain.code p).length = code)
    (no : ∀ τ, ¬ Tick (π p l.base) (plain.begin p x l 0) τ) :
    Failure plain π p x l 0 := by
  have caller := h.ok.caller
  exact .stuck ⟨0, _, .refl _, by simp only [Abi.begin, Layout.start]; omega, no⟩

/-- **A wrong hint gets the prover stuck** at every input where it is wrong. -/
theorem wrong_hint {g : Felt → Felt} {x : Felt} (wrong : g x ≠ x) {l : Layout} (h : l.Honest 2 1 0) :
    Failure plain (writer g) copy x l 0 := by
  refine stuck_at_once h rfl fun τ ⟨ws, plan, write, a⟩ => ?_
  have honest : l.Honest (plain.code copy).length [x].length 0 := h
  have fits := h.fits
  have arg : initial (plain.code copy) [x] l (l.fp - 3) = some x := by
    have := initial_arg honest (k := 0) (by simp)
    simpa [show l.fp - 2 - 1 = l.fp - 3 by omega] using this
  have free : initial (plain.code copy) [x] l l.fp = none :=
    initial_stack honest (Nat.le_refl _) (by have : 0 < room := by decide
                                             omega)
  simp only [writer, Abi.begin, Layout.start, Nat.add_zero, ite_true, plain] at plan write a
  simp only [plain] at arg free
  rw [arg] at plan
  cases plan
  simp only [writeAll, put, free, Option.bind_some, Option.some.injEq] at write
  have load : Loaded τ.mem l.base (wordsOf copy) := by
    intro k hk
    rw [← write]
    have ne : l.base + k ≠ l.fp := by
      have := h.codeStack
      have : 0 < room := by decide
      have : k < 2 := hk
      omega
    simpa [ne] using initial_loaded (code := wordsOf copy) (args := [x]) l k hk
  obtain ⟨⟨v, left, right⟩, _⟩ := Instr.sem_of_step (ins := move) (by decide)
    (loaded_cons.mp load).1 a
  rw [read_ap, ← write] at left
  have right : CellRef.read τ.mem ⟨l.base, l.fp, l.fp⟩ ⟨.fp, -((3 : Nat) : Int)⟩ = some v := right
  rw [read_fp (by simp only; omega), ← write] at right
  simp only [ite_true, Option.some.injEq] at left
  simp only [show l.fp - 3 ≠ l.fp by omega, ite_false, arg, Option.some.injEq] at right
  exact wrong (left.trans right.symm)

/-- A hint that is right at zero only does not give a preserved program, although the code and
every accepted memory are right. -/
theorem wrong_hint_refused :
    ¬ Preserves (sierra identityCode raw) (casm plain raw (writer fun _ => 0)) () copy := by
  intro h
  obtain ⟨l, placed⟩ := honest_placement
  exact h.safe 1 ⟨l, placed, .inr ⟨0, rfl, (failure raw).mpr (wrong_hint (by decide) placed)⟩⟩

/-- The plan that writes nothing. -/
def silent : Prover (List Instr) := fun _ _ _ _ => some []

/-- **A missing hint gets the prover stuck.** The result cell has no value to assert about. -/
theorem missing_hint (x : Felt) {l : Layout} (h : l.Honest 2 1 0) :
    Failure plain silent copy x l 0 := by
  refine stuck_at_once h rfl fun τ ⟨ws, plan, write, a⟩ => ?_
  cases plan
  have honest : l.Honest (plain.code copy).length [x].length 0 := h
  simp only [writeAll, Option.some.injEq] at write
  rw [← write] at a
  obtain ⟨⟨v, left, _⟩, _⟩ := Instr.sem_of_step (ins := move) (by decide)
    (loaded_cons.mp (initial_loaded (code := wordsOf copy) (args := [x]) l)).1 a
  rw [read_ap] at left
  have free := initial_stack honest (Nat.le_refl _) (by have : 0 < room := by decide
                                                        omega)
  exact absurd (free.symm.trans left) nofun

/-- Memory is write-once: a plan that contradicts a cell has failed. -/
theorem no_overwrite {m : Memory} {a : Nat} {v w : Felt} (old : m a = some v) (ne : v ≠ w)
    (ws : Writes) : writeAll m ((a, w) :: ws) = none := by
  simp [writeAll, put, old, ne]

/-! ## A cell that nothing constrains -/

/-- `[ap] = [ap]; ap++`: a hint cell whose check was forgotten. -/
def free : Instr := ⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, 0⟩), true⟩
/-- The broken compilation. -/
def hole : List Instr := [free, retInstr]

theorem hole_completes (g : Felt → Felt) (x : Felt) (view : View Felt O) {l : Layout}
    (h : l.Honest 2 1 0) : Completes plain view (writer g) hole x l 0 (view x (some [g x])) :=
  writer_completes (ins := free) rfl (by decide) rfl view
    (fun m s top _ _ => (read_ap m s).trans top) h

/-- The verifier accepts a memory for **every** result. -/
theorem hole_shows (view : View Felt O) (π : Prover (List Instr)) (x y : Felt) :
    (casm plain view π).possible hole x (view x (some [y])) := by
  obtain ⟨l, h⟩ := honest_placement
  exact (casm plain view (writer fun _ => y)).honest_possible
    ⟨l, 0, h, rfl, hole_completes (fun _ => y) x view h⟩

/-- **An unconstrained cell is refused for every prover**, also for the honest one, whose own runs
are all right. -/
theorem hole_refused (π : Prover (List Instr)) :
    ¬ Preserves (sierra identityCode raw) (casm plain raw π) () hole := by
  intro h
  have wrong := (identity_answers 0 _).mp (h.reflect 0 _ (hole_shows raw π 0 1))
  exact absurd wrong (by simp only [raw]; decide)

/-- **A view that hides the result proves nothing.** The broken program passes. Claims must name
their view. -/
theorem blind_accepts :
    Preserves (sierra identityCode fun _ _ => ()) (casm plain (fun _ _ => ()) (writer id)) () hole := by
  have completes := fun x l => hole_completes id x (fun _ _ => ()) (l := l)
  refine assemble (identity_defined _) (show hole.all Instr.valid = true by decide) (fun x _ _ => ?_) (fun x => ?_) (fun x => ?_)
    fun _ _ _ _ _ => rfl
  · exact ⟨⟨fun _ => none, 0⟩, _, (identity_total x _).returns, rfl⟩
  · obtain ⟨l, h⟩ := honest_placement
    exact ⟨_, l, 0, h, rfl, completes x l h⟩
  · rintro ⟨l, h, no | ⟨e, rfl, no⟩⟩
    · exact no 0 rfl
    · exact no _ (completes x l h)

/-! ## A run without end -/

/-- `jmp rel 0`. -/
def spin : Instr := ⟨.jump (.imm 0) true, false⟩

/-- The instruction does not move. -/
theorem spin_stays {m : Memory} {s t : Registers} (bound : s.pc < 2 ^ 64) (sem : spin.Sem m s t) :
    t = s := by
  obtain ⟨v, value, pc, ap, fp⟩ := sem
  cases value
  rcases s with ⟨a, b, c⟩
  rcases t with ⟨a', b', c'⟩
  have zero : (Felt.ofInt 0).val = 0 := by decide
  simp only [jumpTarget, ite_true, zero, Nat.add_zero, spin, incApBy] at pc ap fp bound
  rw [Nat.mod_eq_of_lt (by rw [PRIME_eq]; omega)] at pc
  simp_all

theorem spin_steps {m : Memory} {s : Registers} (code : Loaded m s.pc spin.words)
    (bound : s.pc < 2 ^ 64) (two : 1 ≤ s.fp) (link : (m (s.fp - 1)).isSome) : Step m s s := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp link
  have imm : m (s.pc + 1) = some 0 := (code 1 (by decide)).trans (by decide)
  have low : ∀ a, addr s.fp (-1) = some a ↔ a = s.fp - 1 := by
    intro a
    rw [addr_eq (by omega), Option.some.injEq]
    omega
  refine .mk (i := spin.repr.1) (o := ⟨y, y, 0, some 0⟩) (dstA := s.fp - 1) (op0A := s.fp - 1)
    (op1A := s.pc + 1) (code 0 (by decide)) (by decide) trivial ((low _).mpr rfl) ((low _).mpr rfl)
    hy hy ?_ imm rfl trivial ?_ rfl rfl
  · show addr s.pc 1 = _
    exact addr_pc_one _
  · show some ((s.pc + (0 : Felt).val) % PRIME) = _
    rw [show ((0 : Felt).val) = 0 from rfl, Nat.add_zero,
      Nat.mod_eq_of_lt (by rw [PRIME_eq]; omega)]

/-- **A run that never returns is a failure of its own kind**, neither an answer nor a stuck
state. -/
theorem spin_diverges (x : Felt) {l : Layout} (h : l.Honest 2 1 0) :
    Diverges (silent [spin] l.base) l.fin (plain.begin [spin] x l 0) := by
  have honest : l.Honest (plain.code [spin]).length [x].length 0 := h
  have load := initial_loaded (code := plain.code [spin]) (args := [x]) l
  have caller := h.ok.caller
  have region := h.ok.region
  have fits := h.fits
  have ret := initial_ret honest
  have tick : Tick (silent [spin] l.base) (plain.begin [spin] x l 0) (plain.begin [spin] x l 0) :=
    ⟨[], rfl, rfl, spin_steps load (by simp only [Abi.begin, Layout.start]; omega)
      (by simp only [Abi.begin, Layout.start]; omega) (by
        show (initial (plain.code [spin]) [x] l (l.fp - 1)).isSome
        rw [ret]; rfl)⟩
  intro n
  refine ⟨plain.begin [spin] x l 0, ?_⟩
  induction n with
  | zero => exact .refl _
  | succ n ih => exact .step (by simp only [Abi.begin, Layout.start]; omega) tick ih

/-- No memory makes the verifier accept it. -/
theorem spin_shows_nothing (view : View Felt O) (π : Prover (List Instr)) (x : Felt) (o : O) :
    ¬ (casm plain view π).possible [spin] x o := by
  rintro ⟨l, m, _, e, n, z, rfl, acc, _⟩
  have caller := acc.ok.caller
  have region := acc.ok.region
  have loop : ∀ n, ¬ RunS m (·.pc ≠ l.fin) n (l.start 0) z := by
    intro n
    induction n with
    | zero =>
      intro run
      have done := acc.done
      cases run
      simp only [Layout.start] at done
      omega
    | succ n ih =>
      intro run
      cases run with
      | step _ a rest =>
        have same := spin_stays (by simp only [Layout.start]; omega)
          (Instr.sem_of_step (ins := spin) (by decide) acc.loaded a)
        subst same
        exact ih rest
  exact loop n acc.run

theorem spin_refused :
    ¬ Preserves (sierra identityCode raw) (casm plain raw silent) () [spin] := by
  intro h
  obtain ⟨l, placed⟩ := honest_placement
  exact h.safe 0 ⟨l, placed, .inr ⟨0, rfl, (failure raw).mpr (.diverges (spin_diverges 0 placed))⟩⟩

/-! ## Sierra without an outcome -/

/-- One invocation of `sem`, then a return of nothing. -/
def once (sem : LibfuncSem) : Meaning Unit Unit where
  legal _ := True
  code _ i := match i with
    | 0 => some (.invoke (fun _ => sem) [] [(1, [])])
    | 1 => some (.ret [])
    | _ => none
  entry _ := 0
  env _ := []

/-- An operation whose precondition fails. -/
def illTyped : LibfuncSem := ⟨1, fun _ => False, fun _ _ _ => True⟩
/-- An operation that permits no result. -/
def noOutcome : LibfuncSem := ⟨1, fun _ => True, fun _ _ _ => False⟩

/-- **Both are failures, never outcomes**, and neither has a complete execution tree. -/
theorem no_outcome {sem : LibfuncSem} (dead : ∀ vals b outs, sem.pre vals → ¬ sem.rel b vals outs)
    (view : View Unit O) :
    (sierra (once sem) view).honest () () none ∧ (∀ o, ¬ (sierra (once sem) view).possible () () o) ∧
      ∀ H, ¬ AllPaths ((once sem).code ()) H 0 [] := by
  have none : ∀ H vs, ¬ Returns ((once sem).code ()) H 0 [] vs := by
    intro H vs run
    cases run with
    | ret code => cases code
    | invoke code _ pre rel => cases code; exact dead _ _ _ pre rel
    | call code => cases code
  refine ⟨⟨⟨fun _ => .none, 0⟩, sierra_stuck .refl (fun _ => nofun) fun t a => ?_⟩, ?_, ?_⟩
  · cases a with
    | ret code => cases code
    | invoke code _ pre rel => cases code; exact dead _ _ _ pre rel
    | call code => cases code
  · rintro o ⟨H, vs, run, _⟩
    exact none H vs run
  · intro H tree
    obtain ⟨vs, run⟩ := tree.returns
    exact none H vs run

theorem illTyped_refused (view : View Unit O) : ¬ Defined (sierra (once illTyped) view) () :=
  fun d => d.safe () (no_outcome (fun _ _ _ h _ => h) view).1

theorem noOutcome_refused (view : View Unit O) : ¬ Defined (sierra (once noOutcome) view) () :=
  fun d => d.safe () (no_outcome (fun _ _ _ _ h => h) view).1

/-- A jump to itself. -/
def forever : Meaning Unit Unit where
  legal _ := True
  code _ _ := some (.invoke (fun _ => ⟨1, fun _ => True, fun b _ outs => b = 0 ∧ outs = []⟩) []
    [(0, [])])
  entry _ := 0
  env _ := []

/-- Sierra divergence is a failure as well. -/
theorem forever_refused (view : View Unit O) : ¬ Defined (sierra forever view) () := by
  intro d
  refine d.safe () ⟨⟨fun _ => none, 0⟩, sierra_diverges
    (fun n => if n % 2 = 0 then .running 0 [] [] else .select [(0, [])] 0 [] [] []) rfl fun n => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with even | odd
  · rw [ite_eq_left even, ite_eq_right (by omega)]
    exact .invoke (vals := []) rfl rfl trivial ⟨rfl, rfl⟩
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    exact .select (t := 0) (xs := []) (V := []) (outs := []) rfl rfl

end HairyCairoSpec.Target.Controls
