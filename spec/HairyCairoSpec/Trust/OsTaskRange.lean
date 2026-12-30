import HairyCairoSpec.Trust.OsLoader
import HairyCairoSpec.Trust.OsValidate

/-! # From the outer range-check segment to a direct task

The 1,182-word loader uses the same validator as the OS at a different
address, with **eleven** rows. The range-check pointer is at index 2.
Each direct task may also have cost the loader some range checks before
validation, e.g. while hashing a program. The outer program can use more
checks after the simple loader returns.

We assume the matching frames, slot identities and pointer handoffs in one
memory. We derive the validator equations, count locations and task order.
The proof does not infer the direct tasks from the unpacked output, or
establish that the runs are cuts of one particular execution. -/

namespace HairyCairoSpec.Trust.OsTaskRange

open HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- The loader's own range checks per task, including its validation. -/
def cost (gap : Nat → Nat) (i : Nat) : Nat := gap i + 11

/-- Pointers to the arrays passed to the eleven-row validator. -/
structure Vectors where
  /-- Start of the pre-execution builtin pointers. -/
  before : Felt
  /-- Start of the builtin pointers after the task returns. -/
  after : Felt
  /-- Start of the instance widths, in cells. -/
  sizes : Felt

/-- A validator invocation in the simple loader, including the identification
of its returned pointer with the next cursor pointer. -/
def Check (m : Memory) (b : Nat) (rc next x y : Felt) (v : Vectors) : Prop :=
  ∃ f old ret k u,
    f+7+15*11 < PRIME ∧
    OsValidate.Frame m f rc v.before v.after v.sizes 11 old ret ∧
    m (v.before + Felt.ofNat' 2).val = some x ∧ m (v.after + Felt.ofNat' 2).val = some y ∧
    m (v.sizes + Felt.ofNat' 2).val = some 1 ∧ m (f+7+15*11) = some next ∧
    RunIn m (InRange (b+58) 27) k ⟨b+64,f+7,f+7⟩ u ∧ ¬InRange (b+58) 27 u.pc

/-- The base and stop refer to the full public interval. Received and
returned refer to the simple loader. The cursor is the loader's own
range-check pointer before each program load. -/
structure Frames (m : Memory) (b n : Nat) (r : OsRange) (cursor : Nat → Felt)
    (gap : Nat → Nat) (pre post : Nat) (vectors : Nat → Vectors) : Prop where
  /-- Public range-check guarantee, including the absolute stop bound. -/
  outer : RcSegment m r.base.val r.stop.val
  /-- The complete code region fits. -/
  addr : b + 1182 < 2^64
  /-- Range checks used before entering the simple loader. -/
  enter : r.received = r.base + Felt.ofNat' pre
  /-- Further checks during output processing. -/
  leave : r.stop = r.returned + Felt.ofNat' post
  /-- A budget for non-task usage. This can be much looser than an address bound.
  It must be justified independently of the values in the count cells. -/
  budget : r.base.val + pre + total (cost gap) n + 2^64 + post ≤ PRIME
  /-- The loader's own checks start at the received pointer. -/
  start : cursor 0 = r.received
  /-- Relocation identifies the task base with the end of the loader's own checks. -/
  split : cursor n = r.split
  /-- The relocated task base goes to the first task. -/
  first : r.before 0 = r.split
  /-- The next task receives the previous task's result. -/
  next : ∀ i, i < n → r.before (i+1) = r.after i
  /-- The simple loader returns the final task pointer. -/
  last : r.returned = r.before n
  /-- The same 27 words as the OS validator. -/
  code : Loaded m (b+58) OsValidate.words
  /-- Each validation starts after that task's loader overhead. -/
  check : ∀ i, i < n → Check m b (cursor i + Felt.ofNat' (gap i)) (cursor (i+1)) (r.before i) (r.after i) (vectors i)
  /-- The call site of the 64-bit check in the same image. -/
  site : Loaded m (b+752) OsLoader.beginWords
  /-- The recursive check at word 769. -/
  test : Loaded m (b+769) OsLoader.testWords
  /-- The two slots at entry and a run through the check. -/
  finish : ∃ a f k u, (7 ≤ a ∧ a + 452 < PRIME) ∧
    m (a-7) = some r.split ∧ m (a-1) = some r.returned ∧
    RunIn m (InRange (b+752) 33) k ⟨b+752,a,f⟩ u ∧ ¬InRange (b+752) 33 u.pc

variable {m : Memory} {b n : Nat} {r : OsRange} {cursor : Nat → Felt}
  {gap : Nat → Nat} {pre post : Nat} {vectors : Nat → Vectors}

private theorem checked {rc next x y : Felt} {v : Vectors} (addr : b + 1182 < 2^64)
    (code : Loaded m (b+58) OsValidate.words) (h : Check m b rc next x y v) :
    next = rc + Felt.ofNat' 11 ∧ m (rc + Felt.ofNat' 2).val = some (y-x) ∧
      OsValidate.Rows m rc v.before v.after v.sizes 11 := by
  obtain ⟨f,old,ret,k,u,stack,frame,hx,hy,hw,back,run,out⟩ := h
  have := two_pow_251_lt_PRIME
  obtain ⟨rows,retVal,_⟩ := OsValidate.validation code
    (fun j hj => ⟨by omega, by omega⟩) (by omega) stack (by decide) frame run out
  obtain ⟨x',y',z,c,ex,ey,ez,hc,eq⟩ := rows 2 (by decide)
  rw [hx] at ex
  rw [hy] at ey
  rw [hw] at ez
  cases ex; cases ey; cases ez
  rw [Fin.mul_one] at eq
  exact ⟨Option.some.inj (back.symm.trans retVal), by rw [eq]; exact hc, rows⟩

/-- Actual count address in the loader's validation array. -/
def cell (cursor : Nat → Felt) (gap : Nat → Nat) (j i : Nat) : Nat :=
  (cursor i + Felt.ofNat' (gap i) + Felt.ofNat' j).val

private theorem min_cost (gap : Nat → Nat) (n : Nat) : 11*n ≤ total (cost gap) n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, cost, Nat.mul_succ]; omega

private theorem add_le {x y : Felt} {k : Nat} (eq : y = x + Felt.ofNat' k)
    (room : x.val + k < PRIME) : y.val = x.val + k := by
  rw [eq, Felt.val_add, Felt.val_ofNat', Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt room]

/-- Consequences of the loader and validator runs in a single memory. -/
structure Schedule (m : Memory) (n : Nat) (r : OsRange) (cursor : Nat → Felt)
    (gap : Nat → Nat) (pre post : Nat) : Prop where
  /-- Input for restricting segments to tasks, using the actual count cells. -/
  tasks : TaskChecks m n {r with cell := cell cursor gap 2}
  /-- Exact accounting of all four parts of the public segment. -/
  balance : r.stop.val =
    r.base.val + pre + total (cost gap) n + (r.returned - r.split).val + post
  /-- Every validator cell lies in the loader's own part. -/
  fits : ∀ i, i < n → ∀ j, j < 11 →
    r.received.val ≤ cell cursor gap j i ∧ cell cursor gap j i < r.split.val
  /-- The eleven-cell reservations of different tasks cannot overlap. -/
  separated : ∀ i k, i < k → k < n → cell cursor gap 0 i + 11 ≤ cell cursor gap 0 k

/-- The loader and direct tasks are ordered inside the public segment.
No order, count-cell inclusion, task-count bound or 64-bit bound on the
loader's own use is needed as a separate input. -/
theorem schedule (h : Frames m b n r cursor gap pre post vectors) :
    Schedule m n r cursor gap pre post := by
  obtain ⟨a,f,k,u,room,start,stop,run,out⟩ := h.finish
  have bits := OsLoader.additional h.test h.site h.addr room start stop run out
  have len := bits.small (Nat.le_refl _)
  have checks := fun i hi => checked h.addr h.code (h.check i hi)
  have step : ∀ i, i < n → cursor (i+1) = cursor i + Felt.ofNat' (cost gap i) := by
    intro i hi
    rw [(checks i hi).1, Felt.add_assoc', ← Felt.ofNat'_add, cost]
  have offsets := walk (b := r.received.val) (by rw [h.start, Felt.ofNat'_val]) step
  have budget := h.budget
  have B := add_le h.enter (by omega)
  have T : r.split = r.received + Felt.ofNat' (total (cost gap) n) := by
    rw [← h.split, offsets n (Nat.le_refl _), Felt.ofNat'_add, Felt.ofNat'_val]
  have split := add_le T (by omega)
  have E : r.returned = r.split + (r.returned - r.split) := by grind
  have end_ := congrArg Fin.val E
  rw [Felt.val_add_of_lt (by omega)] at end_
  have last := add_le h.leave (by omega)
  have bound := h.outer.bound
  have := min_cost gap n
  have location : ∀ i, i < n → ∀ j, j < 11 →
      cell cursor gap j i = r.received.val + total (cost gap) i + gap i + j := by
    intro i hi j hj
    have mx := total_mono (d := cost gap) (i := i+1) hi
    rw [total, cost] at mx
    simp only [cell, offsets i (Nat.le_of_lt hi), ← Felt.ofNat'_add, Felt.val_ofNat',
      Nat.mod_eq_of_lt (show r.received.val + total (cost gap) i + gap i + j < PRIME by omega)]
  have fits : ∀ i, i < n → ∀ j, j < 11 →
      r.received.val ≤ cell cursor gap j i ∧ cell cursor gap j i < r.split.val := by
    intro i hi j hj
    have mx := total_mono (d := cost gap) (i := i+1) hi
    rw [total, cost] at mx
    rw [location i hi j hj]
    omega
  have apart : ∀ i k, i < k → k < n → cell cursor gap 0 i + 11 ≤ cell cursor gap 0 k := by
    intro i k lt hi
    have mx := total_mono (d := cost gap) (i := i+1) lt
    rw [total, cost] at mx
    rw [location i (by omega) 0 (by decide), location k hi 0 (by decide)]
    omega
  refine ⟨?_, by omega, fits, apart⟩
  refine ⟨h.outer.sub (start' := r.received.val) (stop' := r.returned.val) (by omega) (by omega) (by omega),
    ⟨total (cost gap) n, by omega, T⟩, bits, h.first, h.next, h.last, ?_, by omega⟩
  intro i hi
  obtain ⟨lo, hi'⟩ := fits i hi 2 (by decide)
  exact ⟨lo, hi', (checks i hi).2.1⟩

/-- Public capacity bounds the number of direct invocations, independently
of how many leaf outputs are exposed after recursive unpacking. -/
theorem count_le (h : Frames m b n r cursor gap pre post vectors) :
    n ≤ (r.stop.val - r.base.val) / 11 := by
  have := (schedule h).balance
  have := min_cost gap n
  omega

/-- A direct task's range-check segment, including both address and order
facts needed by OsChain once the OS endpoints are identified. -/
theorem task_range (h : Frames m b n r cursor gap pre post vectors) {i : Nat} (lt : i < n) :
    RcSegment m (r.before i).val (r.after i).val :=
  (schedule h).tasks.task_range lt

/-- Positions in BuiltinData, with output first and Keccak at index 6.
The two modular positions identify headers only. -/
def index : Kind → Nat
  | .pedersen => 1
  | .bitwise => 4
  | .ecOp => 5
  | .poseidon => 7
  | .rc96 => 8
  | .addMod => 9
  | .mulMod => 10

/-- Row identities for a selected builtin and its width. -/
def Slot (m : Memory) (K : Kind) (v : Vectors) (x y : Felt) : Prop :=
  m (v.before + Felt.ofNat' (index K)).val = some x ∧
  m (v.after + Felt.ofNat' (index K)).val = some y ∧
  m (v.sizes + Felt.ofNat' (index K)).val = some (Felt.ofNat' K.width)

/-- Restrict a public builtin to its task. Here the loader's own instance
counts include uses before and after the simple loader, such as output
unpacking. The vector and port bindings, these instance counts, both
address bounds and the public AIR semantics remain explicit. In particular,
no modular batch contract follows from checking a header advance. -/
theorem task_builtin (h : Frames m b n r cursor gap pre post vectors)
    {K : Kind} {F : AirFns} {s : OsSegment} {call : Nat → OsCall}
    (base : s.base.val < 2^64) (stop : s.stop.val < 2^64)
    (whole : ∀ c, s.base.val + c * K.width ≤ s.stop.val → AirContract F K m s.base c)
    (ports : ∀ i, i < n → ∀ c, (call i).segment K = some c →
        c.given.read m (call i).start = some (s.before i) ∧ c.back.read m (call i).stop = some (s.after i))
    (slots : ∀ i, i < n → Slot m K (vectors i) (s.before i) (s.after i))
    (first : s.before 0 = s.base + Felt.ofNat' (s.own 0 * K.width))
    (next : ∀ i, i < n → s.before (i+1) = s.after i + Felt.ofNat' (s.own (i+1) * K.width))
    (last : s.stop = s.before n)
    (short : ∀ i, i ≤ n → s.own i < 2^64) {i : Nat} (lt : i < n) :
    (s.before i).val < 2^64 ∧
    ∀ c, (s.before i).val + c * K.width ≤ (s.after i).val → AirContract F K m (s.before i) c := by
  obtain ⟨tasks, _, fits, _⟩ := schedule h
  have pos : index K < 11 := by cases K <;> decide
  have chain : OsSegmentChain F K m n call {r with cell := cell cursor gap 2}
      {s with received := s.base, returned := s.stop, cell := cell cursor gap (index K)} := by
    refine ⟨base, whole, rfl, rfl, ports, ?_, first, next, last, short, fun j hj => fits j hj _ pos⟩
    intro j hj
    have rows := (checked h.addr h.code (h.check j hj)).2.2
    obtain ⟨x,y,z,c,hx,hy,hz,hc,eq⟩ := rows (index K) pos
    obtain ⟨before,after,width⟩ := slots j hj
    rw [before] at hx
    rw [after] at hy
    rw [width] at hz
    cases hx; cases hy; cases hz
    exact ⟨c,hc,eq⟩
  exact tasks.task_builtin chain stop lt

end HairyCairoSpec.Trust.OsTaskRange
