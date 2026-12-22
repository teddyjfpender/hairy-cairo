import HairyCairoSpec.EndToEnd.Arrival
import HairyCairoSpec.EndToEnd.Closed
import HairyCairoSpec.EndToEnd.Forward
import HairyCairoSpec.EndToEnd.Observation
import HairyCairoSpec.EndToEnd.Statement
import HairyCairoSpec.Refine.Calls
import HairyCairoSpec.Refine.RcSegment

/-!
# Running one function directly

The first concrete platform that executes real compiler output. The loader writes the bytecode,
the arguments, a saved frame and a halting loop, and starts at an entry point of the program. The
artifact is its list of words. Nothing here mentions Sierra, a certificate or a compiler.

This is the execution model of the existing receipts for closed programs. It has no system
calls and no gas, and it does not load the word after the code, so programs that call the
runtime helper there are out of scope. A Starknet entry point needs another platform.
-/

namespace HairyCairoSpec.EndToEnd

open HairyCairoSpec.Source HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- What a program can use without being able to read it. -/
inductive Counter where
  /-- Executed instructions, the last `ret` included. -/
  | steps
  /-- Range-check cells between the received and the returned pointer. -/
  | rangeChecks
  deriving DecidableEq, Repr

/-- Where the loader puts one invocation. -/
structure Placement where
  /-- First word of the code. -/
  base : Nat
  /-- Entry value of `fp` and `ap`. -/
  fp : Nat
  /-- The saved return address. -/
  halt : Nat
  deriving DecidableEq, Repr

/-- The calling convention of each invocation. The verifier fixes it. -/
structure Entry (I : Type) where
  /-- Entry point in words from the start of the code. -/
  offset : I → Nat
  /-- Argument cells, in order. Builtin pointers are included. -/
  args : I → List Felt
  /-- Number of result cells. -/
  width : I → Nat
  /-- The cell that receives the range-check pointer, and the distance below the final `ap` of
  the returned one. -/
  pointer : I → Option (CellRef × Nat)
  /-- The placement. -/
  place : List Int → I → Placement
  /-- The outcome shown by the result cells. -/
  finish : List Felt → Outcome
  /-- The range-check cells used, from the result cells. -/
  used : List Felt → Nat

/-- Consecutive public cells. -/
def block (base : Nat) (xs : List Felt) : List (Nat × Felt) :=
  (List.range xs.length).map fun k => (base + k, xs[k]?.getD 0)

theorem block_cell {base : Nat} {xs : List Felt} {k : Nat} (h : k < xs.length) :
    (base + k, xs[k]) ∈ block base xs := by
  simp only [block, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨k, h, rfl, by simp [h]⟩

/-- **AIR rule, opt-in contract `air.range_check`.** The received pointer is an address, and all
cells from it to the returned pointer hold values below `2^128`. The proof system enforces this
for an entry function whose received and returned pointers are tied to the public bounds of the
builtin segment. It is the only fact about the machine that `direct` assumes. -/
def RangeRule (mem : Memory) (pointer : Option (CellRef × Nat)) (s t : Registers) : Prop :=
  ∀ cell q, pointer = some (cell, q) → ∃ P : Felt, cell.read mem s = some P ∧ P.val < 2 ^ 64 ∧
    ∀ Q : Felt, CellRef.read mem t ⟨.ap, -(q : Int)⟩ = some Q → RcSegment mem P.val Q.val

/-- The words of the padding loop. -/
def padding : List Felt := spin.words.map Felt.ofInt

/-- What a result shows. Cells without a value cannot occur in a total memory. -/
def Entry.show {I : Type} (e : Entry I) (n : Nat) :
    Option (List Felt) → Trace Request Reply × Outcome × Usage Counter
  | some v => ([], e.finish v, fun | .steps => n | .rangeChecks => e.used v)
  | none => ([], ⟨.malformed, 0⟩, fun _ => n)

/-- The execution system for one directly started function. -/
def direct {I : Type} (e : Entry I) :
    Platform (List Int) I Request Reply Outcome (Usage Counter) Placement where
  admissible ws := ws.length < 2 ^ 32
  refuses _ _ := none
  fits ws i l := l = e.place ws i
  start _ i l := ⟨l.base + e.offset i, l.fp, l.fp⟩
  cells ws i l := block l.base (ws.map Felt.ofInt) ++
    block (l.fp - 2 - (e.args i).length) (e.args i) ++
    [(l.fp - 2, Felt.ofNat' l.halt), (l.fp - 1, Felt.ofNat' l.halt)] ++ block l.halt padding
  halt l := l.halt
  rules _ i l mem _ t := RangeRule mem (e.pointer i) ⟨l.base + e.offset i, l.fp, l.fp⟩ t
  read _ i _ mem n t := e.show n ((stackRef (e.width i)).eval mem t)

/-- Addresses do not overlap or wrap. Decidable for a concrete placement. -/
structure Placement.Sound (l : Placement) (size words low room args : Nat) : Prop where
  /-- The code ends in the address range. -/
  code : l.base + words < 2 ^ 63
  /-- The instructions are a part of it. -/
  long : size ≤ words
  /-- The frame does too. -/
  frame : l.fp + room < 2 ^ 63
  /-- Arguments and the saved frame lie above the code. -/
  above : l.base + words + args + 2 ≤ l.fp
  /-- Operands below `fp` are arguments or the saved frame. -/
  low : low ≤ args + 2
  /-- The return address is the first cell after the frame. -/
  halt : l.halt = l.fp + room

variable {I P : Type} {e : Entry I} {ws : List Int} {i : I} {l : Placement} {mem : Memory}
  {n : Nat} {t : Registers} {b : Bounds} {fuel : Nat}

/-- The code is loaded in every accepted memory. -/
theorem Accepts.code (acc : Accepts (direct e) ws i l mem n t) : Loaded mem l.base ws := by
  intro k hk
  have := acc.loaded (l.base + k, (ws.map Felt.ofInt)[k]'(by simpa using hk))
    (by simp only [direct, List.append_assoc, List.mem_append]
        exact .inl (block_cell (by simpa using hk)))
  simpa using this

/-- So are the arguments. -/
theorem Accepts.args (acc : Accepts (direct e) ws i l mem n t) {s : Registers} (fp : s.fp = l.fp)
    (room : (e.args i).length + 2 ≤ l.fp) :
    (paramCells (e.args i).length).eval mem s = some (e.args i) := by
  have cell : ∀ k (h : k < (e.args i).length),
      CellRef.read mem s ⟨.fp, (k : Int) - ((e.args i).length : Int) - 2⟩ = some ((e.args i)[k]) := by
    intro k h
    have := acc.loaded _
      (by simp only [direct, List.append_assoc, List.mem_append]
          exact .inr (.inl (block_cell h)))
    simp only [CellRef.read, CellRef.addr, Registers.base, fp]
    rw [addr_eq (by omega), Option.bind_some, ← this]
    exact congrArg mem (by omega)
  simp only [paramCells, RefExpr.eval, List.mapM_map]
  have go : ∀ m (_ : m ≤ (e.args i).length), (List.range m).mapM (fun k : Nat =>
      CellExpr.eval mem s (.deref ⟨.fp, (k : Int) - ((e.args i).length : Int) - 2⟩)) =
        some ((e.args i).take m) := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro h
      rw [List.range_succ, List.mapM_append, ih (by omega)]
      simp only [List.mapM_cons, List.mapM_nil, CellExpr.eval, cell m (by omega)]
      rw [List.take_add_one, List.getElem?_eq_getElem (show m < (e.args i).length by omega)]
      rfl
  exact (go _ (Nat.le_refl _)).trans (congrArg some (List.take_length))

/-- **An accepted run is the function's body and one `ret` in its own frame.** This needs the
control-flow check and the public cells, and nothing about the prover. -/
theorem Accepts.returns (acc : Accepts (direct e) ws i l mem n t)
    (ok : l.Sound b.size ws.length b.low b.room (e.args i).length)
    (fwd : forward b ws fuel (e.offset i) 0 = true) :
    ∃ k o d, n = k + 1 ∧ k < fuel ∧ o ∈ b.rets ∧ d ≤ b.room ∧ ws[o]? = retInstr.words[0]? ∧
      RunS mem (b.Inside l.base l.fp) k ⟨l.base + e.offset i, l.fp, l.fp⟩
        ⟨l.base + o, l.fp + d, l.fp⟩ ∧ t = ⟨l.halt, l.fp + d, l.halt⟩ := by
  have small : (2 : Nat) ^ 63 < PRIME := by rw [PRIME_eq]; decide
  obtain ⟨code, long, frame, above, low, halt⟩ := ok
  have load := acc.code
  have saved : mem (l.fp - 2) = some (Felt.ofNat' l.halt) ∧
      mem (l.fp - 1) = some (Felt.ofNat' l.halt) :=
    ⟨acc.loaded (l.fp - 2, Felt.ofNat' l.halt) (List.mem_append_left _ (List.mem_append_right _
        List.mem_cons_self)),
      acc.loaded (l.fp - 1, Felt.ofNat' l.halt) (List.mem_append_left _ (List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
  obtain ⟨k, o, d, lt, le, listed, room, word, body, tail⟩ :=
    forward_leaves (fp := l.fp) load long (by omega) (by omega) fwd acc.run
      (by have := acc.halted; simp only [direct, InRange] at *; omega)
  refine ⟨k, o, d, ?_⟩
  have loaded : Loaded mem (l.base + o) retInstr.words := by
    intro j hj
    have j0 : j = 0 := by have : retInstr.words.length = 1 := rfl; omega
    subst j0
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp (word.trans (List.getElem?_eq_getElem hj))
    rw [← eq]
    exact load o lt
  have inside : o < b.size := by
    obtain ⟨_, _, _, _, e, h⟩ := forward_run (d := 0) load long (by omega) (by omega) body rfl fwd
    obtain ⟨_, _, lt, _⟩ := forward_here h
    simp only [Registers.mk.injEq] at e
    omega
  generalize hr : n - k = r at tail
  have last := acc.halted
  simp only [direct] at last
  cases tail with
  | done => simp only at last; omega
  | @step r _ u _ _ st rest =>
    obtain ⟨x, y, hx, hy, pc, ap, fp⟩ := Instr.sem_of_step (ins := retInstr) rfl loaded st
    have val : (Felt.ofNat' l.halt).val = l.halt := by
      rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
    simp only [CellRef.read, CellRef.addr, Registers.base] at hx hy
    rw [addr_eq (by omega), Option.bind_some,
      show ((l.fp : Int) + -1).toNat = l.fp - 1 by omega, saved.2] at hx
    rw [addr_eq (by omega), Option.bind_some,
      show ((l.fp : Int) + -2).toNat = l.fp - 2 by omega, saved.1] at hy
    cases hx
    cases hy
    rw [val] at pc fp
    cases rest with
    | done =>
      refine ⟨by omega, lt, listed, room, word, body, ?_⟩
      cases t
      simp_all
    | step more => exact (more pc).elim

/-! ## Building an accepted memory -/

/-- Write the halting loop into a memory. -/
def padded (mem : Memory) (halt : Nat) : Memory := fun a =>
  if a = halt then padding[0]? else if a = halt + 1 then padding[1]? else mem a

theorem padded_other {halt a : Nat} (h : a ≠ halt) (h' : a ≠ halt + 1) :
    padded mem halt a = mem a := by
  simp [padded, h, h']

theorem block_mem {base : Nat} {xs : List Felt} {c : Nat × Felt} (h : c ∈ block base xs) :
    ∃ k, ∃ lt : k < xs.length, c = (base + k, xs[k]) := by
  simp only [block, List.mem_map, List.mem_range] at h
  obtain ⟨k, lt, rfl⟩ := h
  exact ⟨k, lt, by simp [lt]⟩

private theorem mapM_range {α : Type} {f : Nat → Option α} : ∀ {n : Nat} {ys : List α},
    (List.range n).mapM f = some ys → ys.length = n ∧ ∀ k (h : k < ys.length), f k = some ys[k] := by
  intro n
  induction n with
  | zero => intro ys h; cases h; exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro ys h
    rw [List.range_succ, List.mapM_append] at h
    obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs, hz, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨len, cells⟩ := ih hx
    simp only [List.mapM_cons, List.mapM_nil] at hz
    obtain ⟨z, value, h⟩ := Option.bind_eq_some_iff.mp hz
    cases h
    refine ⟨by simp [len], ?_⟩
    intro k h
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    by_cases lt : k < xs.length
    · rw [List.getElem_append_left lt]; exact cells k lt
    · have : k = n := by omega
      subst this
      rw [value, List.getElem_append_right (by omega)]
      simp [len]

/-- A single result cell. -/
theorem stack_cell {n k : Nat} {xs : List Felt} (h : (stackRef n).eval mem t = some xs)
    (lt : k < xs.length) : CellRef.read mem t ⟨.ap, (k : Int) - (n : Int)⟩ = some xs[k] := by
  simp only [stackRef, RefExpr.eval, List.mapM_map] at h
  exact (mapM_range h).2 k lt

/-- Arguments that can be read from the frame are the public argument cells. -/
theorem args_block {s : Registers} {xs : List Felt}
    (h : (paramCells xs.length).eval mem s = some xs) (room : xs.length + 2 ≤ s.fp) :
    ∀ c ∈ block (s.fp - 2 - xs.length) xs, mem c.1 = some c.2 := by
  intro c hc
  obtain ⟨k, lt, rfl⟩ := block_mem hc
  simp only [paramCells, RefExpr.eval, List.mapM_map] at h
  have cell := (mapM_range h).2 k lt
  simp only [Function.comp, CellExpr.eval, CellRef.read, CellRef.addr, Registers.base] at cell
  rw [addr_eq (by omega), Option.bind_some] at cell
  rw [← cell]
  exact congrArg mem (by omega)

/-- A run through the body and the last `ret`, in a memory without the halting loop, gives an
accepted memory. Checked code never reads the loop, so writing it changes nothing. -/
theorem direct_real (legal : l.Sound b.size ws.length b.low b.room (e.args i).length)
    (place : l = e.place ws i) (fwd : forward b ws fuel (e.offset i) 0 = true)
    (total : ∀ a, (mem a).isSome) (load : Loaded mem l.base ws)
    (args : (paramCells (e.args i).length).eval mem ⟨l.base + e.offset i, l.fp, l.fp⟩ =
      some (e.args i))
    (frame : mem (l.fp - 2) = some (Felt.ofNat' l.halt) ∧ mem (l.fp - 1) = some (Felt.ofNat' l.halt))
    (away : ∀ q ∈ b.pointers, ∀ a y c, addr l.fp q.1 = some a → mem a = some y →
      addr y.val q.2 = some c → c ≠ l.halt ∧ c ≠ l.halt + 1)
    {u : Registers} (body : RunS mem (b.Inside l.base l.fp) n ⟨l.base + e.offset i, l.fp, l.fp⟩ u)
    (last : Step mem u t) (halted : t.pc = l.halt)
    (rule : RangeRule (padded mem l.halt) (e.pointer i) ⟨l.base + e.offset i, l.fp, l.fp⟩ t) :
    Accepts (direct e) ws i (e.place ws i) (padded mem l.halt) (n + 1) t := by
  have small : (2 : Nat) ^ 63 < PRIME := by rw [PRIME_eq]; decide
  rw [← place]
  obtain ⟨code, long, hf, above, low, halt⟩ := legal
  let S : Nat → Bool := fun a => a == l.halt || a == l.halt + 1
  have le : (mem.hide S).Le (padded mem l.halt) := by
    intro a v h
    obtain ⟨h, out⟩ := Memory.hide_some h
    simp only [S, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at out
    rw [padded_other out.1 out.2, h]
  obtain ⟨path, final⟩ := forward_patch (d := 0) S load long (by omega) (by omega) (by omega) le
    (by intro c hc; simp only [S, Bool.or_eq_true, beq_iff_eq] at hc; omega)
    (by intro q hq a y c ha hy hc
        have := away q hq a y c ha hy hc
        simp [S, this.1, this.2]) body rfl fwd
  have outside : ∀ x, b.Inside l.base l.fp x → x.pc ≠ l.halt := by
    intro x h
    have := h.1.2
    omega
  have stop : u.pc ≠ l.halt := by
    obtain ⟨_, _, _, _, e', h⟩ := forward_run (d := 0) load long (by omega) (by omega) body rfl fwd
    obtain ⟨_, _, lt, _⟩ := forward_here h
    rw [e']
    simp only
    omega
  refine ⟨?_, ?_, ?_, halted, rule⟩
  · intro a
    unfold padded
    split
    · rfl
    · split
      · rfl
      · exact total a
  · intro c hc
    simp only [direct, List.append_assoc, List.mem_append] at hc
    have len : padding.length = 2 := rfl
    rcases hc with hc | hc | hc | hc
    · obtain ⟨k, lt, rfl⟩ := block_mem hc
      simp only [List.length_map] at lt
      rw [padded_other (by simp only; omega) (by simp only; omega)]
      simpa using load k lt
    · have cell := args_block (s := ⟨l.base + e.offset i, l.fp, l.fp⟩) args
        (by simp only; omega) c hc
      obtain ⟨k, lt, rfl⟩ := block_mem hc
      rw [padded_other (by simp only; omega) (by simp only; omega)]
      exact cell
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rw [padded_other (by simp only; omega) (by simp only; omega)]; exact frame.1
      · rw [padded_other (by simp only; omega) (by simp only; omega)]; exact frame.2
    · obtain ⟨k, lt, rfl⟩ := block_mem hc
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp [padded, lt]
  · exact (path.mono outside).append (.step stop (final _ last) (.done _))

/-! ## From local facts to the claim -/

/-- Steps may be fewer than printed. Range checks are exact. -/
def allowance {I : Type} (_ : I) : Counter → Allowance
  | .steps => .atMost
  | .rangeChecks => .exact

/-- The readable claim from two facts: every accepted run ends with cells that the source allows,
within the printed price, and one accepted run exists. -/
theorem direct_correct {s : Semantics P I (List Felt)} {a : P} (A : Interface I Request Reply)
    (price : I → Usage Counter) (legal : ws.length < 2 ^ 32) (d : Defined s a)
    (settled : ∀ i v, s.possible a i v → (e.finish v).Settled ∧ e.used v = price i .rangeChecks)
    (sound : ∀ {i mem n t}, Accepts (direct e) ws i (e.place ws i) mem n t →
      n ≤ price i .steps ∧ ∃ v, (stackRef (e.width i)).eval mem t = some v ∧ s.possible a i v)
    (real : ∀ i, ∃ mem n t, Accepts (direct e) ws i (e.place ws i) mem n t) :
    Correct A (within allowance) Outcome.Settled (tariff (s.map e.finish) fun i _ => price i)
      (direct e) a ws := by
  have shows : ∀ {i mem tr o k}, Shows (direct e) ws i (e.place ws i) mem tr o k →
      ∃ n t v, Accepts (direct e) ws i (e.place ws i) mem n t ∧ n ≤ price i .steps ∧
        s.possible a i v ∧ e.show n (some v) = (tr, o, k) := by
    intro i mem tr o k run
    cases run with
    | refused no => cases no
    | ran _ acc eq =>
      obtain ⟨le, v, cells, p⟩ := sound acc
      simp only [direct, cells] at eq
      exact ⟨_, _, v, acc, le, p, eq⟩
  refine ⟨⟨d.legal, legal, d.inhabited, fun i => ⟨_, rfl⟩⟩, ?_, ?_⟩
  · rintro i l mem tr o k - rfl run
    obtain ⟨n, t, v, -, le, p, eq⟩ := shows run
    cases eq
    obtain ⟨good, checks⟩ := settled i v p
    refine ⟨good, _, ⟨⟨rfl, v, p, rfl⟩, rfl⟩, ?_⟩
    intro c
    cases c
    · exact le
    · exact checks
  · rintro i l e' - rfl
    obtain ⟨mem, n, t, acc⟩ := real i
    obtain ⟨-, v, cells, -⟩ := sound acc
    exact ⟨mem, [], e.finish v, (e.show n (some v)).2.2, .ran rfl acc
      (by simp only [direct, cells]; rfl), trivial⟩

/-- The same facts give the composable form when the source has one answer per invocation. -/
theorem direct_receipt {s : Semantics P I (List Felt)} {a : P} (A : Interface I Request Reply)
    (price : I → Usage Counter) (legal : ws.length < 2 ^ 32) (d : Defined s a)
    (one : ∀ i v w, s.possible a i v → s.possible a i w → v = w)
    (settled : ∀ i v, s.possible a i v → (e.finish v).Settled ∧ e.used v = price i .rangeChecks)
    (sound : ∀ {i mem n t}, Accepts (direct e) ws i (e.place ws i) mem n t →
      n ≤ price i .steps ∧ ∃ v, (stackRef (e.width i)).eval mem t = some v ∧ s.possible a i v)
    (real : ∀ i, ∃ mem n t, Accepts (direct e) ws i (e.place ws i) mem n t) :
    EndToEnd A (within allowance) Outcome.Settled (tariff (s.map e.finish) fun i _ => price i)
      (direct e) a ws := by
  refine (direct_correct A price legal d settled sound real).endToEnd ?_ ?_
  · refine ⟨d.inhabited.elim fun i => ⟨⟨(i, A.answer i), A.answer_ok i⟩⟩, d.legal, ?_,
      fun x => d.safe x.1.1⟩
    intro x
    obtain ⟨v, run⟩ := d.total x.1.1
    exact ⟨([], e.finish v), rfl, v, run, rfl⟩
  · rintro x ⟨_, _⟩ ⟨_, _⟩ ⟨⟨rfl, v, hv, rfl⟩, -⟩ ⟨⟨rfl, w, hw, rfl⟩, -⟩
    rw [one _ _ _ hv hw]

end HairyCairoSpec.EndToEnd
