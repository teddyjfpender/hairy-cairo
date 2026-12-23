import HairyCairoSpec.EndToEnd.Arrival
import HairyCairoSpec.EndToEnd.Closed
import HairyCairoSpec.EndToEnd.Enabled
import HairyCairoSpec.EndToEnd.Forward
import HairyCairoSpec.EndToEnd.Observation
import HairyCairoSpec.EndToEnd.Statement
import HairyCairoSpec.Refine.Calls
import HairyCairoSpec.Refine.OwnershipCode
import HairyCairoSpec.Refine.RcSegment

/-!
# Calling one function

The first concrete platform that executes real compiler output. Some caller has loaded the
bytecode, written the arguments and the two saved words of a frame, and jumped to an entry point.
The platform observes the call until control first arrives at the saved return address. The caller
can be the entry code of `cairo-lang-runner` 2.22.0, which calls the function in this way, or a
sentinel frame as in the images of the existing receipts. The claim covers every legal placement.

The artifact is the list of words and the table of entry points, both compiler output. Nothing here
mentions Sierra or a certificate. There are no system calls and no gas, and the word after the code
is not public, so programs that call the runtime helper there are out of scope. A Starknet entry
point needs another platform.
-/

namespace HairyCairoSpec.EndToEnd

open HairyCairoSpec.Source HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- What a program can use without being able to read it. -/
inductive Counter where
  /-- Executed instructions, from the entry point to the last `ret`, which is included. The entry
  code of the caller is not counted. -/
  | steps
  /-- Range-check cells between the received and the returned pointer. -/
  | rangeChecks
  deriving DecidableEq, Repr

/-- What a compiler delivers. -/
structure Artifact where
  /-- The bytecode. -/
  words : List Int
  /-- Entry points in declaration order, in words from the start of the code. A function for which
  the compiler reports none keeps its position. -/
  entries : List (Option Nat)
  deriving DecidableEq, Repr

/-- The entry point of a function, if the artifact has one. -/
def Artifact.entry (b : Artifact) (k : Nat) : Option Nat := b.entries[k]?.join

/-- The same as a number. Only used for functions that have an entry point, because `direct` refuses
the others. -/
def Artifact.offset (b : Artifact) (k : Nat) : Nat := (b.entry k).getD 0

/-- What the caller and the loader choose for one call. -/
structure Placement where
  /-- First word of the code. -/
  base : Nat
  /-- Entry value of `fp` and `ap`. -/
  fp : Nat
  /-- The saved `fp` of the caller. -/
  saved : Nat
  /-- The return address. -/
  halt : Nat
  /-- The first free range-check cell. -/
  cursor : Nat
  deriving DecidableEq, Repr

/-- An argument cell. -/
inductive Arg where
  /-- A word of the invocation. -/
  | word (x : Felt)
  /-- The range-check pointer, which the loader chooses. -/
  | rangeCheck
  deriving DecidableEq, Repr

/-- The word in an argument cell. -/
def Arg.cell (cursor : Nat) : Arg → Felt
  | .word x => x
  | .rangeCheck => Felt.ofNat' cursor

/-- How each invocation calls the program, and how its result is read. The verifier fixes it, so a
compiler cannot adapt it to an artifact. -/
structure Entry (I : Type) where
  /-- The called function, by its position in the program. -/
  index : I → Nat
  /-- Argument cells, in order. Builtin pointers are included. -/
  args : I → List Arg
  /-- Number of result cells. -/
  width : I → Nat
  /-- The cell that receives the range-check pointer, and the distance below the final `ap` of
  the returned one. -/
  pointer : I → Option (CellRef × Nat)
  /-- Stack cells above `fp` that the loader leaves before the range-check segment. -/
  room : I → Nat
  /-- The outcome shown by the result cells. -/
  finish : I → List Felt → Outcome
  /-- The range-check cells used, from the received cursor and the result cells. -/
  used : I → Nat → List Felt → Nat

/-- Consecutive public cells. -/
def block (base : Nat) (xs : List Felt) : List (Nat × Felt) :=
  (List.range xs.length).map fun k => (base + k, xs[k]?.getD 0)

theorem block_cell {base : Nat} {xs : List Felt} {k : Nat} (h : k < xs.length) :
    (base + k, xs[k]) ∈ block base xs := by
  simp only [block, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨k, h, rfl, by simp [h]⟩

theorem block_mem {base : Nat} {xs : List Felt} {c : Nat × Felt} (h : c ∈ block base xs) :
    ∃ k, ∃ lt : k < xs.length, c = (base + k, xs[k]) := by
  simp only [block, List.mem_map, List.mem_range] at h
  obtain ⟨k, lt, rfl⟩ := h
  exact ⟨k, lt, by simp [lt]⟩

/-- **Machine rule, opt-in contract `air.range_check`.** It assumes four things, for the received
pointer `P` and the returned pointer `Q`: `P < 2^64`, `P ≤ Q`, `Q < 2^64`, and that every cell from
`P` up to but excluding `Q` holds a value below `2^128`. The proof system enforces this for an entry
function whose two pointers are tied to the public bounds of the builtin segment. A run that breaks
any of the four is not covered by a claim on `direct`.

It is the only entry of `rules`. A claim also rests on `Casm.Step` as the description of the
machine, which accepts fewer runs than the AIR in two cases. `EndToEnd/Field` states the claim without
that premise (chapter 19, section 19.7). -/
def RangeRule (mem : Memory) (pointer : Option (CellRef × Nat)) (s t : Registers) : Prop :=
  ∀ cell q, pointer = some (cell, q) → ∃ P : Felt, cell.read mem s = some P ∧ P.val < 2 ^ 64 ∧
    ∀ Q : Felt, CellRef.read mem t ⟨.ap, -(q : Int)⟩ = some Q → RcSegment mem P.val Q.val

/-- **Placements the claim covers.** Code, then the frame with its arguments, then the range-check
segment, in the order in which the runner of 2.22.0 relocates its segments. The caller continues
anywhere outside the code. The first four bounds keep addresses from overlapping or wrapping. -/
structure Placement.Legal (l : Placement) (words args room : Nat) : Prop where
  /-- The code ends in the address range. -/
  code : l.base + words < 2 ^ 63
  /-- Arguments and the two saved words lie above the code. -/
  above : l.base + words + args + 2 ≤ l.fp
  /-- The return address is not in the code. -/
  outside : l.halt < l.base ∨ l.base + words ≤ l.halt
  /-- The stack ends before the range-check segment. -/
  stack : l.fp + room ≤ l.cursor
  /-- All three are addresses. -/
  small : l.halt < 2 ^ 63 ∧ l.saved < 2 ^ 63 ∧ l.cursor < 2 ^ 63

/-- What a result shows. Cells without a value cannot occur in a total memory. -/
def Entry.show {I : Type} (e : Entry I) (i : I) (cursor n : Nat) :
    Option (List Felt) → Trace Request Reply × Outcome × Usage Counter
  | some v => ([], e.finish i v, fun | .steps => n | .rangeChecks => e.used i cursor v)
  | none => ([], ⟨.malformed, 0⟩, fun _ => n)

/-- Argument cells at a placement. -/
def Entry.cells {I : Type} (e : Entry I) (i : I) (l : Placement) : List Felt :=
  (e.args i).map (Arg.cell l.cursor)

/-- Entry registers. -/
def Entry.start {I : Type} (e : Entry I) (b : Artifact) (i : I) (l : Placement) : Registers :=
  ⟨l.base + b.offset (e.index i), l.fp, l.fp⟩

/-- The execution system for one directly called function. A function that the artifact does not
have, or has without an entry point, is refused. A dropped entry point therefore shows
(`Correct.refusal`). -/
def direct {I : Type} (e : Entry I) :
    Platform Artifact I Request Reply Outcome (Usage Counter) Placement where
  admissible b := b.words.length < 2 ^ 32
  refuses b i :=
    if (b.entry (e.index i)).isSome then none else some (⟨.refused [], 0⟩, fun _ => 0)
  fits b i l := l.Legal b.words.length (e.args i).length (e.room i)
  start := e.start
  cells b i l := block l.base (b.words.map Felt.ofInt) ++
    block (l.fp - 2 - (e.args i).length) (e.cells i l) ++
    [(l.fp - 2, Felt.ofNat' l.saved), (l.fp - 1, Felt.ofNat' l.halt)]
  halt l := l.halt
  rules b i l mem _ t := RangeRule mem (e.pointer i) (e.start b i l) t
  read _ i l mem n t := e.show i l.cursor n ((stackRef (e.width i)).eval mem t)

/-- Every invocation has a legal placement, for any artifact of admissible size. -/
theorem legal_exists {words args room : Nat} (h : words < 2 ^ 32) (g : args + room < 2 ^ 62) :
    ∃ l : Placement, l.Legal words args room :=
  ⟨⟨1, words + args + 3, 0, 0, words + args + 3 + room⟩, by
    constructor <;> simp only <;> omega⟩

variable {I P : Type} {e : Entry I} {b : Artifact} {i : I} {l : Placement} {mem : Memory}
  {n : Nat} {t : Registers} {f : Bounds} {fuel : Nat}

/-- The code is loaded in every accepted memory. -/
theorem Accepts.code (acc : Accepts (direct e) b i l mem n t) : Loaded mem l.base b.words := by
  intro k hk
  have := acc.loaded (l.base + k, (b.words.map Felt.ofInt)[k]'(by simpa using hk))
    (by simp only [direct, List.append_assoc, List.mem_append]
        exact .inl (block_cell (by simpa using hk)))
  simpa using this

/-- So are the arguments. -/
theorem Accepts.args (acc : Accepts (direct e) b i l mem n t) {s : Registers} (fp : s.fp = l.fp)
    (room : (e.args i).length + 2 ≤ l.fp) :
    (paramCells (e.args i).length).eval mem s = some (e.cells i l) := by
  have len : (e.cells i l).length = (e.args i).length := List.length_map _
  have cell : ∀ k (h : k < (e.cells i l).length),
      CellRef.read mem s ⟨.fp, (k : Int) - ((e.args i).length : Int) - 2⟩ =
        some ((e.cells i l)[k]) := by
    intro k h
    have := acc.loaded _
      (by simp only [direct, List.append_assoc, List.mem_append]
          exact .inr (.inl (block_cell h)))
    simp only [CellRef.read, CellRef.addr, Registers.base, fp]
    rw [addr_eq (by omega), Option.bind_some, ← this]
    exact congrArg mem (by omega)
  simp only [paramCells, RefExpr.eval, List.mapM_map]
  have go : ∀ m (_ : m ≤ (e.cells i l).length), (List.range m).mapM (fun k : Nat =>
      CellExpr.eval mem s (.deref ⟨.fp, (k : Int) - ((e.args i).length : Int) - 2⟩)) =
        some ((e.cells i l).take m) := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro h
      rw [List.range_succ, List.mapM_append, ih (by omega)]
      simp only [List.mapM_cons, List.mapM_nil, CellExpr.eval, cell m (by omega)]
      rw [List.take_add_one, List.getElem?_eq_getElem (show m < (e.cells i l).length by omega)]
      rfl
  exact (go _ (Nat.le_of_eq len.symm)).trans (congrArg some (len ▸ List.take_length))

/-- The saved words of the frame. -/
theorem Accepts.frame (acc : Accepts (direct e) b i l mem n t) :
    mem (l.fp - 2) = some (Felt.ofNat' l.saved) ∧ mem (l.fp - 1) = some (Felt.ofNat' l.halt) :=
  ⟨acc.loaded (l.fp - 2, Felt.ofNat' l.saved) (List.mem_append_right _ List.mem_cons_self),
    acc.loaded (l.fp - 1, Felt.ofNat' l.halt) (List.mem_append_right _
      (List.mem_cons_of_mem _ List.mem_cons_self))⟩

private theorem small : (2 : Nat) ^ 64 < PRIME := by rw [PRIME_eq]; decide

private theorem address {a : Nat} (h : a < 2 ^ 63) : (Felt.ofNat' a).val = a := by
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by have := small; omega)]

/-- **A run that has left the code went through the body and one `ret` of its own frame.** The run
may be a part of a longer trace, and it may continue after the return. -/
theorem leaves (legal : l.Legal b.words.length (e.args i).length (e.room i))
    (long : f.size ≤ b.words.length) (room : f.room ≤ e.room i)
    (fwd : forward f b.words fuel (b.offset (e.index i)) 0 = true)
    (load : Loaded mem l.base b.words)
    (frame : mem (l.fp - 2) = some (Felt.ofNat' l.saved) ∧
      mem (l.fp - 1) = some (Felt.ofNat' l.halt))
    {Q : Registers → Prop} (run : RunS mem Q n (e.start b i l) t)
    (out : ¬ InRange l.base b.words.length t.pc) :
    ∃ k o d, k + 1 ≤ n ∧ k < fuel ∧ o ∈ f.rets ∧ o < f.size ∧ d ≤ f.room ∧
      RunS mem (f.Inside l.base l.fp) k (e.start b i l) ⟨l.base + o, l.fp + d, l.fp⟩ ∧
      Step mem ⟨l.base + o, l.fp + d, l.fp⟩ ⟨l.halt, l.fp + d, l.saved⟩ ∧
      RunS mem Q (n - (k + 1)) ⟨l.halt, l.fp + d, l.saved⟩ t := by
  have := small
  obtain ⟨code, above, outside, stack, hh, hs, hc⟩ := legal
  obtain ⟨k, o, d, lt, le, listed, dle, word, body, tail⟩ :=
    forward_leaves (fp := l.fp) load long (by omega) (by omega) fwd run
      (by simp only [InRange] at *; omega)
  have inside : o < f.size := by
    obtain ⟨_, _, _, _, x, h⟩ := forward_run (d := 0) load long (by omega) (by omega) body rfl fwd
    obtain ⟨_, _, lt, _⟩ := forward_here h
    simp only [Registers.mk.injEq] at x
    omega
  have loaded : Loaded mem (l.base + o) retInstr.words := by
    intro j hj
    have j0 : j = 0 := by have : retInstr.words.length = 1 := rfl; omega
    subst j0
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp (word.trans (List.getElem?_eq_getElem hj))
    rw [← eq]
    exact load o lt
  generalize hr : n - k = r at tail
  cases tail with
  | done => exact (out ⟨by simp only; omega, by simp only; omega⟩).elim
  | @step r _ u _ _ st rest =>
    obtain ⟨x, y, hx, hy, pc, ap, fp⟩ := Instr.sem_of_step (ins := retInstr) rfl loaded st
    simp only [CellRef.read, CellRef.addr, Registers.base] at hx hy
    rw [addr_eq (by omega), Option.bind_some,
      show ((l.fp : Int) + -1).toNat = l.fp - 1 by omega, frame.2] at hx
    rw [addr_eq (by omega), Option.bind_some,
      show ((l.fp : Int) + -2).toNat = l.fp - 2 by omega, frame.1] at hy
    cases hx
    cases hy
    rw [address hh] at pc
    rw [address hs] at fp
    have eq : u = ⟨l.halt, l.fp + d, l.saved⟩ := by
      cases u
      simp_all
    subst eq
    exact ⟨k, o, d, by omega, lt, listed, inside, dle, body, st,
      by rw [show n - (k + 1) = r by omega]; exact rest⟩

/-- **An accepted run is the function's body and one `ret` in its own frame.** This needs the
control-flow check and the public cells, and nothing about the prover. -/
theorem Accepts.returns (acc : Accepts (direct e) b i l mem n t)
    (legal : l.Legal b.words.length (e.args i).length (e.room i))
    (long : f.size ≤ b.words.length) (room : f.room ≤ e.room i)
    (fwd : forward f b.words fuel (b.offset (e.index i)) 0 = true) :
    ∃ k o d, n = k + 1 ∧ k < fuel ∧ o ∈ f.rets ∧ o < f.size ∧ d ≤ f.room ∧
      RunS mem (f.Inside l.base l.fp) k (e.start b i l) ⟨l.base + o, l.fp + d, l.fp⟩ ∧
      t = ⟨l.halt, l.fp + d, l.saved⟩ := by
  obtain ⟨k, o, d, le, lt, listed, inside, dle, body, -, rest⟩ :=
    leaves legal long room fwd acc.code acc.frame acc.run (by
      have := acc.halted
      have := legal.outside
      simp only [direct, InRange] at *
      omega)
  generalize hr : n - (k + 1) = r at rest
  cases rest with
  | done => exact ⟨k, o, d, by omega, lt, listed, inside, dle, body, rfl⟩
  | step more => exact (more rfl).elim

/-- **From a longer trace to an accepted call.** Take any trace that enters the function in a frame
of a caller and is outside the code at its end, for example the whole run of the runner's entry
code. Then the call returned to its caller with the caller's `fp`, at a first arrival `t`. If the
range rule holds between the entry state and `t`, that part of the trace is an accepted run. The
rule is asked for at `t` only. For another final `ap` the cell of the returned pointer would be
some other cell of the frame, and the rule would be false (`Addition.other_ap`). -/
theorem direct_part (legal : l.Legal b.words.length (e.args i).length (e.room i))
    (long : f.size ≤ b.words.length) (room : f.room ≤ e.room i)
    (fwd : forward f b.words fuel (b.offset (e.index i)) 0 = true) (total : ∀ a, (mem a).isSome)
    (cells : ∀ c ∈ (direct e).cells b i l, mem c.1 = some c.2) {u : Registers}
    (trace : Run mem n (e.start b i l) u) (out : ¬ InRange l.base b.words.length u.pc) :
    ∃ k t, k ≤ n ∧ t.pc = l.halt ∧ t.fp = l.saved ∧
      RunS mem (fun x => x.pc ≠ l.halt) k (e.start b i l) t ∧ Run mem (n - k) t u ∧
      (RangeRule mem (e.pointer i) (e.start b i l) t → Accepts (direct e) b i l mem k t) := by
  have load : Loaded mem l.base b.words := by
    intro k hk
    have := cells (l.base + k, (b.words.map Felt.ofInt)[k]'(by simpa using hk))
      (by simp only [direct, List.append_assoc, List.mem_append]
          exact .inl (block_cell (by simpa using hk)))
    simpa using this
  have frame : mem (l.fp - 2) = some (Felt.ofNat' l.saved) ∧
      mem (l.fp - 1) = some (Felt.ofNat' l.halt) :=
    ⟨cells (l.fp - 2, Felt.ofNat' l.saved) (List.mem_append_right _ List.mem_cons_self),
      cells (l.fp - 1, Felt.ofNat' l.halt) (List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  have whole : RunS mem (fun _ => True) n (e.start b i l) u := by
    clear out cells
    generalize e.start b i l = s at trace
    induction trace with
    | refl => exact .done _
    | step st _ ih => exact .step trivial st ih
  obtain ⟨k, o, d, le, -, -, inside, -, body, last, rest⟩ :=
    leaves legal long room fwd load frame whole out
  have first : RunS mem (fun x => x.pc ≠ l.halt) (k + 1) (e.start b i l)
      ⟨l.halt, l.fp + d, l.saved⟩ := by
    refine (body.mono ?_).append (.step ?_ last (.done _))
    · intro x h
      have := h.1.2
      have := h.1.1
      have := legal.outside
      omega
    · have := legal.outside
      simp only
      omega
  refine ⟨k + 1, _, le, rfl, rfl, first, ?_, fun rule => ⟨total, cells, first, rfl, rule⟩⟩
  · clear whole trace last body first
    generalize n - (k + 1) = r at rest
    revert rest
    generalize (⟨l.halt, l.fp + d, l.saved⟩ : Registers) = s
    intro rest
    clear out
    induction rest with
    | done => exact .refl _
    | step _ st _ ih => exact .step st ih

/-! ## Building an accepted memory -/

/-- The memory of an honest prover: code, the frame with its arguments, saved words and
`locals`, and the range-check cells. Everything else is zero. -/
def image (words : List Int) (l : Placement) (args locals checked : List Felt) : Memory := fun a =>
  let frame := args ++ [Felt.ofNat' l.saved, Felt.ofNat' l.halt] ++ locals
  let low := l.fp - 2 - args.length
  some (if a < l.base + words.length then
      if l.base ≤ a then Felt.ofInt (words[a - l.base]?.getD 0) else 0
    else if a < l.fp + locals.length then
      if low ≤ a then frame[a - low]?.getD 0 else 0
    else if l.cursor ≤ a then checked[a - l.cursor]?.getD 0 else 0)

section Image

variable {words : List Int} {args locals checked : List Felt} {room : Nat}

theorem image_code :
    Loaded (image words l args locals checked) l.base words := by
  intro k hk
  simp [image, hk]

/-- A cell of the frame, counted from the first argument. -/
theorem image_frame (legal : l.Legal words.length args.length room) {a k : Nat}
    (at_ : a + 2 + args.length = l.fp + k) (h : k < args.length + 2 + locals.length) :
    image words l args locals checked a =
      (args ++ [Felt.ofNat' l.saved, Felt.ofNat' l.halt] ++ locals)[k]? := by
  have := legal.above
  have len : (args ++ [Felt.ofNat' l.saved, Felt.ofNat' l.halt] ++ locals).length =
    args.length + 2 + locals.length := by simp; omega
  simp only [image]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
    show a - (l.fp - 2 - args.length) = k by omega, List.getElem?_eq_getElem (by omega)]
  rfl

/-- A range-check cell. -/
theorem image_checked (legal : l.Legal words.length args.length room)
    (fits : locals.length ≤ room) (k : Nat) :
    image words l args locals checked (l.cursor + k) = some (checked[k]?.getD 0) := by
  have := legal.above
  have := legal.stack
  simp only [image]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

/-- An operand in the frame. `k` counts from the first argument, as in `image_frame`. -/
theorem image_read (legal : l.Legal words.length args.length room) {o d : Nat} {c : CellRef}
    (k : Nat) (h : k < args.length + 2 + locals.length)
    (at_ : (match c.register with | .ap => (d : Int) | .fp => 0) + c.offset + 2 + args.length = k) :
    c.read (image words l args locals checked) ⟨l.base + o, l.fp + d, l.fp⟩ =
      (args ++ [Felt.ofNat' l.saved, Felt.ofNat' l.halt] ++ locals)[k]? := by
  have := legal.above
  obtain ⟨r, off⟩ := c
  cases r <;> simp only [CellRef.read, CellRef.addr, Registers.base] at at_ ⊢ <;>
    rw [addr_eq (by omega), Option.bind_some] <;>
    exact image_frame legal (by omega) h

end Image

/-- A run through the body, with the last `ret`, in the honest memory is accepted. -/
theorem image_accepts {locals checked : List Felt}
    (legal : l.Legal b.words.length (e.args i).length (e.room i)) (size : f.size ≤ b.words.length)
    {o d : Nat} (body : RunS (image b.words l (e.cells i l) locals checked)
      (f.Inside l.base l.fp) n (e.start b i l) ⟨l.base + o, l.fp + d, l.fp⟩)
    (last : o < b.words.length ∧ b.words[o]? = retInstr.words[0]?)
    (rule : RangeRule (image b.words l (e.cells i l) locals checked) (e.pointer i) (e.start b i l)
      ⟨l.halt, l.fp + d, l.saved⟩) :
    Accepts (direct e) b i l (image b.words l (e.cells i l) locals checked) (n + 1)
      ⟨l.halt, l.fp + d, l.saved⟩ := by
  have len : (e.cells i l).length = (e.args i).length := List.length_map _
  rw [← len] at legal
  have := legal.above
  have load := image_code (l := l) (args := e.cells i l) (locals := locals) (checked := checked)
    (words := b.words)
  have cell : ∀ {a k : Nat} (_ : a + 2 + (e.cells i l).length = l.fp + k)
      (_ : k < (e.cells i l).length + 2), image b.words l (e.cells i l) locals checked a =
        ((e.cells i l) ++ [Felt.ofNat' l.saved, Felt.ofNat' l.halt])[k]? := by
    intro a k h lt
    rw [image_frame legal h (by omega), List.getElem?_append_left (by simp; omega)]
  have fpCell : image b.words l (e.cells i l) locals checked (l.fp - 2) =
      some (Felt.ofNat' l.saved) := by
    rw [cell (k := (e.cells i l).length) (by omega) (by omega)]
    simp
  have pcCell : image b.words l (e.cells i l) locals checked (l.fp - 1) =
      some (Felt.ofNat' l.halt) := by
    rw [cell (k := (e.cells i l).length + 1) (by omega) (by omega)]
    simp
  have outside : ∀ x : Registers, InRange l.base b.words.length x.pc → x.pc ≠ l.halt := by
    intro x h
    have := legal.outside
    simp only [InRange] at h
    omega
  refine ⟨fun _ => rfl, ?_, ?_, rfl, rule⟩
  · intro c hc
    simp only [direct, List.append_assoc, List.mem_append] at hc
    rcases hc with hc | hc | hc
    · obtain ⟨k, lt, rfl⟩ := block_mem hc
      simp only [List.length_map] at lt
      simpa using load k lt
    · obtain ⟨k, lt, rfl⟩ := block_mem hc
      rw [cell (k := k) (by simp only; omega) (by omega), List.getElem?_append_left lt,
        List.getElem?_eq_getElem lt]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact fpCell
      · exact pcCell
  · refine (body.mono fun x h => ?_).append (.step ?_ ?_ (.done _))
    · exact outside x ⟨h.1.1, Nat.lt_of_lt_of_le h.1.2 (Nat.add_le_add_left size _)⟩
    · exact outside _ ⟨Nat.le_add_right _ _, by simp only; omega⟩
    · have word : Loaded (image b.words l (e.cells i l) locals checked) (l.base + o)
          retInstr.words := by
        intro j hj
        have j0 : j = 0 := by have : retInstr.words.length = 1 := rfl; omega
        subst j0
        obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp
          (last.2.trans (List.getElem?_eq_getElem hj))
        rw [← eq]
        exact load o lt
      refine Instr.step_of_sem (ins := retInstr) rfl word rfl (fun _ => rfl) (by simp only; omega)
        ⟨Felt.ofNat' l.halt, Felt.ofNat' l.saved, ?_, ?_, (address legal.small.1).symm, rfl,
          (address legal.small.2.1).symm⟩ <;>
      · simp only [CellRef.read, CellRef.addr, Registers.base]
        rw [addr_eq (by omega), Option.bind_some]
        first
          | exact (congrArg _ (by omega)).trans pcCell
          | exact (congrArg _ (by omega)).trans fpCell

/-! ## From local facts to the claim -/

/-- Steps may be fewer than printed. Range checks are exact. -/
def allowance {I : Type} (_ : I) : Counter → Allowance
  | .steps => .atMost
  | .rangeChecks => .exact

/-- What must be shown about an artifact and a source for calls on `direct`. -/
structure Calls (e : Entry I) (s : Semantics P I Outcome) (a : P) (b : Artifact)
    (price : I → Usage Counter) : Prop where
  /-- The artifact is not too large. -/
  legal : b.words.length < 2 ^ 32
  /-- Arguments and stack fit into the address range. -/
  room : ∀ i, (e.args i).length + e.room i < 2 ^ 62
  /-- The source is defined. -/
  defined : Defined s a
  /-- It prescribes a settled outcome. -/
  settled : ∀ i o, s.possible a i o → o.Settled
  /-- The source refuses what the artifact has no entry point for. -/
  missing : ∀ i, b.entry (e.index i) = none →
    s.possible a i ⟨.refused [], 0⟩ ∧ price i .rangeChecks = 0
  /-- Every accepted run ends with cells that the source allows, within the price. -/
  sound : ∀ {i l mem n t}, (b.entry (e.index i)).isSome →
    l.Legal b.words.length (e.args i).length (e.room i) → Accepts (direct e) b i l mem n t →
    n ≤ price i .steps ∧ ∃ v, (stackRef (e.width i)).eval mem t = some v ∧
      s.possible a i (e.finish i v) ∧ e.used i l.cursor v = price i .rangeChecks
  /-- At every legal placement one accepted run exists. -/
  real : ∀ i l, (b.entry (e.index i)).isSome →
    l.Legal b.words.length (e.args i).length (e.room i) →
    ∃ mem n t, Accepts (direct e) b i l mem n t

/-- The readable claim. -/
theorem Calls.correct {s : Semantics P I Outcome} {a : P} {price : I → Usage Counter}
    (c : Calls e s a b price) (A : Interface I Request Reply) :
    Correct A (within allowance) Outcome.Settled (tariff s fun i _ => price i) (direct e) a b := by
  refine ⟨⟨c.defined.legal, c.legal, c.defined.inhabited, fun i => legal_exists c.legal (c.room i)⟩,
    ?_, ?_⟩
  · intro i l mem tr o k _ fits run
    cases run with
    | refused no =>
      simp only [direct] at no
      split at no
      · cases no
      · rename_i out
        cases no
        obtain ⟨p, zero⟩ := c.missing i (Option.not_isSome_iff_eq_none.mp out)
        refine ⟨trivial, _, ⟨⟨rfl, p⟩, rfl⟩, ?_⟩
        intro x
        cases x
        · exact Nat.zero_le _
        · exact zero.symm
    | ran known acc eq =>
      have known : (b.entry (e.index i)).isSome := by
        simp only [direct] at known
        split at known
        · assumption
        · cases known
      obtain ⟨le, v, cells, p, checks⟩ := c.sound known fits acc
      simp only [direct, cells] at eq
      cases eq
      refine ⟨c.settled _ _ p, _, ⟨⟨rfl, p⟩, rfl⟩, ?_⟩
      intro x
      cases x
      · exact le
      · exact checks
  · intro i l e' _ fits
    by_cases known : (b.entry (e.index i)).isSome
    · obtain ⟨mem, n, t, acc⟩ := c.real i l known fits
      obtain ⟨-, v, cells, -⟩ := c.sound known fits acc
      exact ⟨mem, [], e.finish i v, (e.show i l.cursor n (some v)).2.2,
        .ran (by simp [direct, known]) acc (by simp only [direct, cells]; rfl), trivial⟩
    · exact ⟨fun _ => none, [], _, _, .refused (by simp only [direct, known]; rfl),
        trivial⟩

/-- The composable form, when the source has one outcome per invocation. -/
theorem Calls.receipt {s : Semantics P I Outcome} {a : P} {price : I → Usage Counter}
    (c : Calls e s a b price) (A : Interface I Request Reply)
    (one : ∀ i v w, s.possible a i v → s.possible a i w → v = w) :
    EndToEnd A (within allowance) Outcome.Settled (tariff s fun i _ => price i) (direct e) a b := by
  refine (c.correct A).endToEnd ?_ ?_
  · refine ⟨c.defined.inhabited.elim fun i => ⟨⟨(i, A.answer i), A.answer_ok i⟩⟩, c.defined.legal,
      ?_, fun x => c.defined.safe x.1.1⟩
    intro x
    obtain ⟨v, run⟩ := c.defined.total x.1.1
    exact ⟨([], v), rfl, run⟩
  · rintro x ⟨_, _⟩ ⟨_, _⟩ ⟨⟨rfl, hv⟩, -⟩ ⟨⟨rfl, hw⟩, -⟩
    exact congrArg _ (one _ _ _ hv hw)

end HairyCairoSpec.EndToEnd
