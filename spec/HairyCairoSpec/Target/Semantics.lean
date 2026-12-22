import HairyCairoSpec.Refine.Calls
import HairyCairoSpec.Refine.ExecutionTree
import HairyCairoSpec.Refine.RcSegment
import HairyCairoSpec.Source.Contract
import HairyCairoSpec.Target.Prover

/-! # Sierra and CASM as instances of `Source.Semantics`

Both levels take the same input and give the same observation. For CASM, `possible` ranges over
every total memory and every placement, so over every hint a dishonest prover can write. `honest`
is a run of a fixed `Prover`, which sees the artifact but neither the input nor the answer.

An honest run counts as failed if it is stuck, runs for ever, or arrives in a state the verifier
or the reference runner refuses. Nothing here is assumed about a prover: every premise of
`Accepts` is a public cell, a rule of the proof system or the visible bound `short`. See
docs/spec/21-target-progress.md.
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

variable {P I O : Type}

/-! ## The machine -/

/-- How a verifier invokes an artifact. All fields are read from public data. -/
structure Abi (P I : Type) where
  /-- Static rules for artifacts. -/
  legal : P → Prop
  /-- Bytecode words. -/
  code : P → List Int
  /-- Offset of the entry point in the code. -/
  entry : P → I → Nat → Prop
  /-- Argument cells, first to last. -/
  args : I → List Felt
  /-- Number of returned cells. -/
  width : I → Nat
  /-- First cell of the range-check segment. -/
  base : I → Nat
  /-- The returned range-check pointer is `[ap - q]`, if there is one. -/
  slot : I → Option Nat

/-- Reads the returned cells. `none` means that some of them have no address. Total, so that no
accepted run is dropped. -/
abbrev View (I O : Type) := I → Option (List Felt) → O

/-- Chosen by the loader. -/
structure Layout where
  /-- Address of the first bytecode word. -/
  base : Nat
  /-- Initial `fp`, which is also the initial `ap`. -/
  fp : Nat
  /-- Return address of the entry point. -/
  fin : Nat
  /-- Saved `fp` of the caller. -/
  old : Nat

/-- Entry registers. -/
def Layout.start (l : Layout) (e : Nat) : Registers := ⟨l.base + e, l.fp, l.fp⟩

/-- Public facts about a placement. The caller lies outside the code and the word after it. -/
structure Layout.Ok (l : Layout) (code : Nat) : Prop where
  /-- Room for every relative jump, as `V1.check_rc` asks. -/
  region : l.base + code + 2 ^ 32 < 2 ^ 64
  /-- The frame has its two saved cells. -/
  frame : 2 ≤ l.fp ∧ l.fp < 2 ^ 63
  /-- The caller. -/
  caller : (l.fin < l.base ∨ l.base + code < l.fin) ∧ l.fin < 2 ^ 64 ∧ l.old < 2 ^ 64

/-- Bound on the growth of `ap` in one instruction, used only by `Accepts.short`. -/
def maxGrowth : Nat := 2 ^ 16

/-- The range-check rule of the proof system (`air.range_check`), for the returned pointer. -/
def Checked (m : Memory) (z : Registers) (base : Nat) (slot : Option Nat) : Prop :=
  ∀ q, slot = some q → ∀ Q : Felt, CellRef.read m z ⟨.ap, -(q : Int)⟩ = some Q →
    RcSegment m base Q.val

/-- The verifier accepts this memory: a run of `n` steps from offset `e` that ends in `z`. -/
structure Accepts (abi : Abi P I) (b : P) (i : I) (l : Layout) (e : Nat) (m : Memory) (n : Nat)
    (z : Registers) : Prop where
  /-- A legal placement. -/
  ok : l.Ok (abi.code b).length
  /-- The artifact is loaded. -/
  loaded : Loaded m l.base (abi.code b)
  /-- The arguments lie below the frame. -/
  params : (paramCells (abi.args i).length).eval m (l.start e) = some (abi.args i)
  /-- Saved return address. -/
  ret : m (l.fp - 1) = some (Felt.ofNat' l.fin)
  /-- Saved `fp`. -/
  saved : m (l.fp - 2) = some (Felt.ofNat' l.old)
  /-- Execution up to the first arrival at the caller. -/
  run : RunS m (·.pc ≠ l.fin) n (l.start e) z
  /-- It does arrive. -/
  done : z.pc = l.fin
  /-- The range-check rule. -/
  checked : Checked m z (abi.base i) (abi.slot i)
  /-- Resource premise on the length of the trace. -/
  short : l.fp + n * maxGrowth < 2 ^ 64

/-- The returned cells. -/
def result (abi : Abi P I) (i : I) (m : Memory) (z : Registers) : Option (List Felt) :=
  (stackRef (abi.width i)).eval m z

/-- What an accepted memory shows. -/
def Shows (abi : Abi P I) (view : View I O) (b : P) (i : I) (l : Layout) (m : Memory) (o : O) :
    Prop :=
  ∃ e n z, abi.entry b i e ∧ Accepts abi b i l e m n z ∧ o = view i (result abi i m z)

/-! ## The reference prover -/

/-- What is in memory before an honest run: the code, the saved frame and the arguments. -/
def initial (code : List Int) (args : List Felt) (l : Layout) : Memory := fun a =>
  if l.base ≤ a ∧ a < l.base + code.length then code[a - l.base]?.map Felt.ofInt
  else if a + 1 = l.fp then some (Felt.ofNat' l.fin)
  else if a + 2 = l.fp then some (Felt.ofNat' l.old)
  else if l.fp ≤ a + 2 + args.length ∧ a + 2 < l.fp then args[a + 2 + args.length - l.fp]?
  else none

/-- Cells an honest run may use above `fp`, and from the range-check base. It stands for a whole
segment of the reference runner. -/
def room : Nat := 2 ^ 60

/-- HONEST ONLY. The code, the stack and the range-check segment do not overlap, and the last two
have `room` cells. They may come in any order. -/
structure Layout.Honest (l : Layout) (code args rc : Nat) : Prop where
  /-- The public rules. -/
  ok : l.Ok code
  /-- Address zero is not used. -/
  positive : 1 ≤ l.base
  /-- The arguments and the saved frame have addresses. -/
  fits : args + 2 ≤ l.fp
  /-- Code and stack. The word after the code stays free. -/
  codeStack : l.base + code + args + 2 < l.fp ∨ l.fp + room ≤ l.base
  /-- Code and range checks. -/
  codeChecks : l.base + code < rc ∨ rc + room ≤ l.base
  /-- Stack and range checks. -/
  stackChecks : l.fp + room ≤ rc ∨ rc + room + args + 2 ≤ l.fp

/-- HONEST ONLY. The plan for an artifact loaded at an address. It is not told the input or the
answer. It finds the arguments in memory, as hints do. -/
abbrev Prover (P : Type) := P → Nat → Plan

/-- HONEST ONLY. The reference runner refuses a returned builtin pointer that is not the end of
the used cells (`InvalidStopPointer`). -/
def Tight (m : Memory) (z : Registers) (base : Nat) (slot : Option Nat) : Prop :=
  ∀ q, slot = some q → ∃ Q : Felt, CellRef.read m z ⟨.ap, -(q : Int)⟩ = some Q ∧
    base ≤ Q.val ∧ (base < Q.val → (m (Q.val - 1)).isSome) ∧
    ∀ a, Q.val ≤ a → a < base + room → m a = none

/-- Memory and registers before the first step. -/
def Abi.begin (abi : Abi P I) (b : P) (i : I) (l : Layout) (e : Nat) : Config :=
  ⟨initial (abi.code b) (abi.args i) l, l.start e⟩

/-- HONEST ONLY. The prover's own run arrives, is accepted and returns cells that it wrote. -/
def Completes (abi : Abi P I) (view : View I O) (π : Prover P) (b : P) (i : I) (l : Layout)
    (e : Nat) (o : O) : Prop :=
  ∃ n σ cells, Plays (π b l.base) l.fin n (abi.begin b i l e) σ ∧
    Accepts abi b i l e σ.mem n σ.reg ∧ Tight σ.mem σ.reg (abi.base i) (abi.slot i) ∧
    result abi i σ.mem σ.reg = some cells ∧ o = view i (some cells)

/-! ## Unset cells

The proof system has a total memory. A prover leaves cells unset. Giving them the value zero
keeps an accepted run accepted. -/

/-- Give every unset cell the value zero. -/
def fill (m : Memory) : Memory := fun a => some ((m a).getD 0)

theorem fill_total (m : Memory) (a : Nat) : (fill m a).isSome := rfl

theorem fill_le (m : Memory) : m.Le (fill m) := fun a v h => by simp [fill, h]

theorem run_mono {m m' : Memory} (le : m.Le m') {inside : Registers → Prop} {n : Nat}
    {s t : Registers} (h : RunS m inside n s t) : RunS m' inside n s t := by
  induction h with
  | done s => exact .done s
  | step q st _ ih => exact .step q (st.mono le) ih

theorem eval_mono {m m' : Memory} (le : m.Le m') {s : Registers} {cs : List CellRef}
    {vs : List Felt} (h : RefExpr.eval m s (cs.map .deref) = some vs) :
    RefExpr.eval m' s (cs.map .deref) = some vs := by
  induction cs generalizing vs with
  | nil => exact h
  | cons c cs ih =>
    simp only [RefExpr.eval, List.map_cons, List.mapM_cons, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, CellExpr.eval,
      CellRef.read] at h ih ⊢
    obtain ⟨v, ⟨a, ha, hv⟩, ws, rest, rfl⟩ := h
    exact ⟨v, ⟨a, ha, le _ _ hv⟩, ws, ih rest, rfl⟩

theorem stackRef_mono {m m' : Memory} (le : m.Le m') {s : Registers} {n : Nat} {vs : List Felt}
    (h : (stackRef n).eval m s = some vs) : (stackRef n).eval m' s = some vs := by
  have shape : stackRef n =
      ((List.range n).map fun i : Nat => (⟨.ap, (i : Int) - n⟩ : CellRef)).map .deref := by
    simp [stackRef]
  rw [shape] at h ⊢
  exact eval_mono le h

theorem paramCells_mono {m m' : Memory} (le : m.Le m') {s : Registers} {n : Nat} {vs : List Felt}
    (h : (paramCells n).eval m s = some vs) : (paramCells n).eval m' s = some vs := by
  have shape : paramCells n =
      ((List.range n).map fun i : Nat => (⟨.fp, (i : Int) - n - 2⟩ : CellRef)).map .deref := by
    simp [paramCells]
  rw [shape] at h ⊢
  exact eval_mono le h

variable {abi : Abi P I} {view : View I O} {π : Prover P} {b : P} {i : I} {l : Layout} {e n : Nat}
  {m : Memory} {z : Registers} {o : O}

/-- **A partial accepted memory extends to a total one.** The premise says that the returned
pointer is set: a hole there could be filled with any value. -/
theorem Accepts.fill (h : Accepts abi b i l e m n z)
    (set : ∀ q, abi.slot i = some q → (CellRef.read m z ⟨.ap, -(q : Int)⟩).isSome) :
    Accepts abi b i l e (fill m) n z where
  ok := h.ok
  loaded k hk := fill_le m _ _ (h.loaded k hk)
  params := paramCells_mono (fill_le m) h.params
  ret := fill_le m _ _ h.ret
  saved := fill_le m _ _ h.saved
  run := run_mono (fill_le m) h.run
  done := h.done
  checked := by
    intro q hq Q read
    obtain ⟨R, own⟩ := Option.isSome_iff_exists.mp (set q hq)
    obtain ⟨a, address, cell⟩ := Option.bind_eq_some_iff.mp own
    have same : CellRef.read (Target.fill m) z ⟨.ap, -(q : Int)⟩ = some R := by
      simp only [CellRef.read, address, Option.bind_some]
      exact fill_le m _ _ cell
    cases read.symm.trans same
    have seg := h.checked q hq Q own
    refine ⟨seg.le, seg.bound, fun a lo hi v hv => ?_⟩
    cases old : m a with
    | none =>
      simp only [Target.fill, old, Option.getD_none, Option.some.injEq] at hv
      subst hv
      decide
    | some w =>
      simp only [Target.fill, old, Option.getD_some, Option.some.injEq] at hv
      subst hv
      exact seg.valid a lo hi _ old
  short := h.short

/-! ## The two instances -/

/-- **CASM.** `honest … none` says that under some honest placement the prover's run does not
complete. `failure` splits this into its cases. -/
def casm (abi : Abi P I) (view : View I O) (π : Prover P) : Source.Semantics P I O where
  admissible := abi.legal
  possible b i o := ∃ l m, (∀ a, (m a).isSome) ∧ Shows abi view b i l m o
  honest b i
    | some o => ∃ l e, l.Honest (abi.code b).length (abi.args i).length (abi.base i) ∧
        abi.entry b i e ∧ Completes abi view π b i l e o
    | none => ∃ l : Layout, l.Honest (abi.code b).length (abi.args i).length (abi.base i) ∧
        ((∀ e, ¬ abi.entry b i e) ∨ ∃ e, abi.entry b i e ∧ ∀ o, ¬ Completes abi view π b i l e o)
  honest_possible := by
    rintro b i o ⟨l, e, _, entry, n, σ, cells, _, accepted, tight, read, rfl⟩
    refine ⟨l, fill σ.mem, fill_total _, e, n, σ.reg, entry, accepted.fill fun q hq => ?_, ?_⟩
    · obtain ⟨Q, own, _⟩ := tight q hq
      simp [own]
    · rw [result, stackRef_mono (fill_le _) read]

/-- What a Sierra program means: its statements, and how an input enters it. -/
structure Meaning (P I : Type) where
  /-- Static rules for programs. -/
  legal : P → Prop
  /-- Statements by index. -/
  code : P → Nat → Option PStmt
  /-- Entry statement. -/
  entry : I → Nat
  /-- Parameters bound to the arguments. -/
  env : I → Env Sierra.Value

/-- **Sierra.** Libfuncs may read the heap and allocate at any address, so all contexts and all
permitted results count. A state without a step and a run without end are both failures. -/
def sierra (s : Meaning P I) (view : View I O) : Source.Semantics P I O where
  admissible := s.legal
  possible a i o := ∃ H vs, Returns (s.code a) H (s.entry i) (s.env i) vs ∧
    o = view i (some vs.flatten)
  honest a i
    | some o => ∃ H vs, Returns (s.code a) H (s.entry i) (s.env i) vs ∧
        o = view i (some vs.flatten)
    | none => ∃ H, ¬ SierraSteps.Finishes (s.code a) H (fun _ => True)
        (.running (s.entry i) (s.env i) [])
  honest_possible h := h

/-! ## What the failure clauses contain -/

/-- Why an honest run did not complete. The cases exclude each other (`Arrives.not_stuck`,
`Arrives.not_diverges`, `Stuck.not_diverges`). -/
inductive Failure (abi : Abi P I) (π : Prover P) (b : P) (i : I) (l : Layout) (e : Nat) : Prop where
  /-- The plan or the VM has no next step before the caller. -/
  | stuck : Stuck (π b l.base) l.fin (abi.begin b i l e) → Failure abi π b i l e
  /-- The run never returns. -/
  | diverges : Diverges (π b l.base) l.fin (abi.begin b i l e) → Failure abi π b i l e
  /-- It returns, but the verifier or the runner refuses the final state. -/
  | refused {n : Nat} {σ : Config} : Plays (π b l.base) l.fin n (abi.begin b i l e) σ →
      σ.reg.pc = l.fin →
      ¬ (Accepts abi b i l e σ.mem n σ.reg ∧ Tight σ.mem σ.reg (abi.base i) (abi.slot i) ∧
        (result abi i σ.mem σ.reg).isSome) → Failure abi π b i l e

/-- **The failure clause names every way to fail and nothing else.** -/
theorem failure (view : View I O) :
    (∀ o, ¬ Completes abi view π b i l e o) ↔ Failure abi π b i l e := by
  constructor
  · intro no
    rcases ending (π b l.base) l.fin (abi.begin b i l e) with ⟨n, σ, run, there⟩ | stuck | run
    · refine .refused run there fun ⟨acc, tight, read⟩ => ?_
      obtain ⟨cells, read⟩ := Option.isSome_iff_exists.mp read
      exact no _ ⟨n, σ, cells, run, acc, tight, read, rfl⟩
    · exact .stuck stuck
    · exact .diverges run
  · rintro bad o ⟨n, σ, cells, run, acc, tight, read, _⟩
    have arrives : Arrives (π b l.base) l.fin (abi.begin b i l e) := ⟨n, σ, run, acc.done⟩
    cases bad with
    | stuck h => exact arrives.not_stuck h
    | diverges h => exact arrives.not_diverges h
    | refused other there refuse =>
      obtain ⟨rfl, rfl⟩ := run.arrival other acc.done there
      exact refuse ⟨acc, tight, by simp [read]⟩

variable {c : Nat → Option PStmt} {H : RunContext} {k : Nat} {V : Env Sierra.Value}

/-- A reachable Sierra state that is not a return and has no step is a failure. -/
theorem sierra_stuck {s : SierraSteps.State} (path : SierraSteps.Reaches c H (.running k V []) s)
    (unfinished : ∀ vs, s ≠ .reply vs []) (stop : ∀ t, ¬ SierraSteps.Step c H s t) :
    ¬ SierraSteps.Finishes c H (fun _ => True) (.running k V []) := fun h => by
  rcases h.progress path with ⟨vs, eq, _⟩ | ⟨t, a⟩
  · exact unfinished vs eq
  · exact stop t a

/-- A Sierra run without end is a failure. -/
theorem sierra_diverges (run : Nat → SierraSteps.State) (start : run 0 = .running k V [])
    (steps : ∀ n, SierraSteps.Step c H (run n) (run (n + 1))) :
    ¬ SierraSteps.Finishes c H (fun _ => True) (.running k V []) :=
  fun h => h.noInfinite run start steps

/-! ## Honest placements exist, and hold what they should -/

/-- Every input of ordinary size has an honest placement, so the failure clause of `casm` always
speaks about some run. -/
theorem Layout.Honest.exists {code args rc : Nat} (hc : code < room) (ha : args < room)
    (hr : rc < 2 ^ 63) : ∃ l : Layout, l.Honest code args rc := by
  simp only [room] at hc ha
  by_cases low : rc < 2 ^ 62
  · refine ⟨⟨5 * 2 ^ 60, 7 * 2 ^ 60 + 2, 0, 0⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [room] <;> omega
  · refine ⟨⟨1, 2 * 2 ^ 60 + 3, 0, 0⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [room] <;> omega

section Initial
variable {code : List Int} {args : List Felt} {rc : Nat}

theorem initial_loaded (l : Layout) : Loaded (initial code args l) l.base code := by
  intro k hk
  simp [initial, hk]

/-- The cells at and above `fp` are free. -/
theorem initial_stack (h : l.Honest code.length args.length rc) {a : Nat} (lo : l.fp ≤ a)
    (hi : a < l.fp + room) : initial code args l a = none := by
  have sep := h.codeStack
  simp only [initial]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- The range-check segment is empty. -/
theorem initial_checks (h : l.Honest code.length args.length rc) {a : Nat} (lo : rc ≤ a)
    (hi : a < rc + room) : initial code args l a = none := by
  have := h.codeChecks
  have := h.stackChecks
  have : 0 < room := by decide
  simp only [initial]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

theorem initial_ret (h : l.Honest code.length args.length rc) :
    initial code args l (l.fp - 1) = some (Felt.ofNat' l.fin) := by
  have := h.codeStack
  have := h.fits
  have : 0 < room := by decide
  simp only [initial]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem initial_saved (h : l.Honest code.length args.length rc) :
    initial code args l (l.fp - 2) = some (Felt.ofNat' l.old) := by
  have := h.codeStack
  have := h.fits
  have : 0 < room := by decide
  simp only [initial]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

theorem initial_arg (h : l.Honest code.length args.length rc) {k : Nat} (hk : k < args.length) :
    initial code args l (l.fp - 2 - args.length + k) = args[k]? := by
  have := h.codeStack
  have := h.fits
  have : 0 < room := by decide
  simp only [initial]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  congr 1
  omega

private theorem mapM_total {f : Nat → Option Felt} {g : Nat → Felt} :
    ∀ {ks : List Nat}, (∀ k ∈ ks, f k = some (g k)) → ks.mapM f = some (ks.map g)
  | [], _ => rfl
  | k :: ks, h => by
    simp [List.mapM_cons, h k (List.mem_cons_self ..),
      mapM_total fun j hj => h j (List.mem_cons_of_mem _ hj)]

/-- The entry sees exactly the arguments. -/
theorem initial_params (h : l.Honest code.length args.length rc) (e : Nat) :
    (paramCells args.length).eval (initial code args l) (l.start e) = some args := by
  have cell : ∀ k ∈ List.range args.length,
      CellExpr.eval (initial code args l) (l.start e)
        (.deref ⟨.fp, (k : Int) - (args.length : Int) - 2⟩) = some (args[k]?.getD 0) := by
    intro k hk
    have hk := List.mem_range.mp hk
    have fits := h.fits
    have own := initial_arg h hk
    simp only [CellExpr.eval, CellRef.read, CellRef.addr, Registers.base, Layout.start]
    rw [addr_eq (by omega), Option.bind_some,
      show (((l.fp : Nat) : Int) + ((k : Int) - (args.length : Int) - 2)).toNat =
        l.fp - 2 - args.length + k by omega, own]
    simp [hk]
  simp only [RefExpr.eval, paramCells, List.mapM_map]
  refine (mapM_total (g := fun k => args[k]?.getD 0) cell).trans ?_
  refine congrArg some (List.ext_getElem (by simp) fun k _ hk => ?_)
  simp [hk]

end Initial

/-! ## Assembly -/

/-- **How the whole-program theorem is put together.** One honest completion at each input,
soundness for every accepted memory, and a source with one answer. The second premise ranges over
adversaries, so it does not follow from the first and `Step.det`. -/
theorem assemble {Q : Type} {s : Source.Semantics P I O} {t : Source.Semantics Q I O} {a : P} {b : Q}
    (source : Source.Defined s a) (legal : t.admissible b)
    (reflect : ∀ i o, t.possible b i o → s.possible a i o)
    (complete : ∀ i, ∃ o, t.honest b i (some o)) (safe : ∀ i, ¬ t.honest b i none)
    (unique : ∀ i x y, s.possible a i x → s.possible a i y → x = y) :
    Source.Preserves s t a b where
  source := source
  legal := legal
  safe := safe
  reflect := reflect
  realize i o h := by
    obtain ⟨x, run⟩ := complete i
    exact unique i x o (reflect i x (t.honest_possible run)) h ▸ run

end HairyCairoSpec.Target
