import HairyCairoSpec.Trust.OsExit
import HairyCairoSpec.Trust.OsValidate
import HairyCairoSpec.Trust.OsTaskRange

/-! # From a sequence of compiled updates to the OS chain

All witnesses refer to one memory and program base. A schedule gives the
number of other OS range checks before, between and after the ten-row
updates. We require one bound on the final offset. The placement of every
row, disjoint reservations, and the call bound then follow. Vector reads
link the updates to a single sequence of contract results. The remaining
trace obligation is to extract this schedule and the actual port bindings
for all calls in program order, including across syscalls and reverts.
-/

namespace HairyCairoSpec.Trust.OsComposition

open HairyCairoSpec.Casm HairyCairoSpec.Refine OsValidate

/-- Start of each update, relative to B. Cell zero holds the closing length.
At the last index the result is the offset of T. -/
def offset (gap : Nat → Nat) : Nat → Nat
  | 0 => 1 + gap 0
  | i+1 => offset gap i + 10 + gap (i+1)

variable {gap : Nat → Nat} {i j n b : Nat} {m : Memory} {B E : Felt}

private theorem increasing (h : i ≤ j) : offset gap i ≤ offset gap j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [offset]; omega

private theorem bound : i < offset gap i := by
  induction i with
  | zero => rw [offset]; omega
  | succ _ ih => rw [offset]; omega

/-- A pointer in the OS part of the range-check segment. -/
def cursor (B : Felt) (gap : Nat → Nat) (i : Nat) := B + Felt.ofNat' (offset gap i)

private theorem address (base : B.val < 2^64) (budget : offset gap n < 2^64) (h : i ≤ n) :
    (cursor B gap i).val = B.val + offset gap i := by
  have := increasing (gap := gap) h
  have big := two_pow_251_lt_PRIME
  rw [cursor, Felt.val_add, Felt.val_ofNat', Nat.mod_eq_of_lt (a := offset gap i) (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- The reservations lie strictly past B and are disjoint in validation order.
The right endpoint may itself be the split. -/
theorem separated (base : B.val < 2^64) (budget : offset gap n < 2^64) (lt : i < j) (le : j ≤ n) :
    B.val < (cursor B gap i).val ∧ (cursor B gap i).val + 10 ≤ (cursor B gap j).val := by
  have step := increasing (gap := gap) (i := i+1) (j := j) lt
  rw [offset] at step
  have := bound (i := i) (gap := gap)
  rw [address base budget (show i ≤ n by omega), address base budget le]
  omega

/-- The carried contract pointer before any OS use in a gap. -/
def prior (first : Felt) (post : Nat → Felt) : Nat → Felt
  | 0 => first
  | i+1 => post i

/-- All range-check handoffs share a single sequence of post-call pointers. -/
def ranges (B E : Felt) (gap : Nat → Nat) (n : Nat) (post : Nat → Felt) : OsRange :=
  ⟨B,E,B,E,cursor B gap n,prior (cursor B gap n) post,post,fun i => (cursor B gap i).val+1⟩

/-- Actual end-of-main frame and control flow. The split is the final cursor,
and the last pointer in the frame is the result of the last call or T when
there are no calls. The output slot is bound to the assigned endpoint. -/
def Closes (m : Memory) (b : Nat) (B E : Felt) (gap : Nat → Nat) (n : Nat) (post : Nat → Felt)
    (a f : Nat) (u : Registers) : Prop :=
  ∃ (k : Nat) (caller : Felt),
    OsExit.Image m b ∧ b+16376 < 2^64 ∧ f < 2^64 ∧ 13 ≤ f ∧ 3 ≤ a ∧
    RunIn m (InRange b 16376) k ⟨b+16148,a,f⟩ u ∧ ¬InRange b 16376 u.pc ∧
    m (f-1) = some caller ∧ ¬InRange b 16376 caller.val ∧
    m (f-11) = some B ∧ m (f+5) = some (cursor B gap n) ∧
    m (f+8) = some (prior (cursor B gap n) post n) ∧ m (u.ap-9) = some E

variable {a f : Nat} {u : Registers} {post p q : Nat → Felt} {w : Felt} {call : Nat → OsCall}

private theorem closing (h : Closes m b B E gap n post a f u) :
    E = prior (cursor B gap n) post n ∧ B ≠ E ∧ m B.val = some (E - cursor B gap n) ∧
      OsExit.Outputs m a f u.ap := by
  obtain ⟨k,c,im,addr,fp,lo,ap,run,out,ret,ext,first,split,last,stop⟩ := h
  obtain ⟨x,t,y,hx,ht,_,hy,_,hz,_,outputs,ne,len⟩ := OsExit.exit_sound im addr fp (by omega) ap run out ret ext
  rw [first] at hx
  rw [split] at ht
  rw [stop] at hz
  rw [last] at hy
  cases hx; cases ht; cases hz
  exact ⟨(Option.some.inj hy).symm, ne, len, outputs⟩


/-- The executed initializer and exact address of its table. -/
def Initialized (m : Memory) (b : Nat) (w : Felt) : Prop :=
  ∃ (a f k : Nat) (u : Registers), Loaded m (b+1474) widthWords ∧ f+20 < PRIME ∧
    RunIn m (InRange b 16376) k ⟨b+1474,a,f⟩ u ∧ ¬InRange b 16376 u.pc ∧ w = Felt.ofNat' (f+11)

/-- One executed suffix of update_builtin_ptrs with the given frame values. -/
def Checked (m : Memory) (b : Nat) (rc p q w : Felt) : Prop :=
  ∃ (a f k : Nat) (u : Registers) (params old ret : Felt),
    a+157 < PRIME ∧ f+8 < PRIME ∧
    m f = some rc ∧ m (f+1) = some params ∧ m (f+2) = some p ∧ m (f+8) = some q ∧
    m (params.val+1) = some w ∧ m (f+6) = some old ∧ m (f+7) = some ret ∧
    RunIn m (InRange b 16376) k ⟨b+1512,a,f+8⟩ u ∧ ¬InRange b 16376 u.pc

/-- Common code, initialized widths, ordered update frames and one budget. -/
structure Updates (m : Memory) (b : Nat) (B : Felt) (n : Nat) (gap : Nat → Nat)
    (w : Felt) (p q : Nat → Felt) : Prop where
  /-- Program address bound. -/
  code : b+16376 < 2^64
  /-- Steps that write the table. -/
  init : Initialized m b w
  /-- The common validator code. -/
  validate : Loaded m (b+1382) words
  /-- The common update suffix. -/
  suffix : Loaded m (b+1512) updateWords
  /-- Offset of T, including the last gap. -/
  budget : offset gap n < 2^64
  /-- The frame for each update uses the same table and the scheduled cursor. -/
  runs : ∀ i, i < n → Checked m b (cursor B gap i) (p i) (q i) w

private theorem sizes (h : Initialized m b w) : Widths m w := by
  obtain ⟨a,f,k,u,code,room,run,out,rfl⟩ := h
  exact width_table code room (fun j hj => ⟨by omega, by omega⟩) run out

private theorem rows (h : Updates m b B n gap w p q) (lt : i < n) :
    Rows m (cursor B gap i) (p i) (q i) w 10 := by
  obtain ⟨a,f,k,u,params,old,ret,ap,fp,start,table,before,candidate,widths,save,resume,run,out⟩ :=
    h.runs i lt
  have := h.code
  have big := two_pow_251_lt_PRIME
  exact (update h.validate h.suffix (fun j hj => ⟨by omega, by omega⟩)
    (fun j lo hi => ⟨by omega, by omega⟩) (by omega) ap fp start table before candidate widths
    save resume run out).1

/-- Port reads and the vector entries agree. This is the remaining link to
the ABI, including the choice of slot. Absent ports require no slot read. -/
def PortsAgree (m : Memory) (c : OsCall) (ports : Option Ports) (x y : Felt) : Prop :=
  ∀ t, ports = some t → t.given.read m c.start = m x.val ∧ t.back.read m c.stop = m y.val

/-- Derive the entire range chain from the task interval, compiled runs and
observed handoffs. No separate cell, count, O6 or call bound premise. -/
theorem range_chain (task : RcSegment m B.val E.val) (checks : Updates m b B n gap w p q)
    (exit : Closes m b B E gap n post a f u)
    (handoff : ∀ i, i < n → m (p i + 1).val = some (prior (cursor B gap n) post i) ∧
      m (q i + 1).val = some (post i))
    (ports : ∀ i, i < n → PortsAgree m (call i) (call i).range (p i+1) (q i+1)) :
    OsChain m n call (ranges B E gap n post) := by
  obtain ⟨last,ne,len,_⟩ := closing exit
  have base := Nat.lt_of_le_of_lt task.le task.bound
  have atRow (i : Nat) (lt : i < n) := by
    have d := separated base checks.budget lt (Nat.le_refl _)
    have res : Reserved (ranges B E gap n post) (cursor B gap i) := ⟨Nat.le_of_lt d.1,d.2⟩
    exact range_at (rows checks lt) (sizes checks.init) res (handoff i lt).1 (handoff i lt).2
  refine ⟨task.bound,task.valid,rfl,rfl,task.le,?_,fun i lt => (atRow i lt).1,rfl,
    fun _ _ => rfl,last,⟨_,checks.budget,rfl⟩,fun i lt => (atRow i lt).2,ne,len,?_⟩
  · intro i lt t ht
    obtain ⟨x,y⟩ := ports i lt t ht
    exact ⟨x.trans (handoff i lt).1, y.trans (handoff i lt).2⟩
  · exact Nat.le_of_lt (Nat.lt_trans bound checks.budget)


/-- A gap is an ordered list of OS uses. Each entry counts whole instances
of the given kind. The empty gap leaves the pointer unchanged. -/
def consume (K : Kind) (x : Felt) : List Nat → Felt
  | [] => x
  | a :: as => consume K (x + Felt.ofNat' (a * K.width)) as

private theorem consumed (K : Kind) (x : Felt) (xs : List Nat) :
    consume K x xs = x + Felt.ofNat' (xs.sum * K.width) := by
  induction xs generalizing x with
  | nil => simp only [consume,List.sum_nil,Nat.zero_mul,show Felt.ofNat' 0 = 0 by rfl,Fin.add_zero]
  | cons a as ih =>
    rw [consume, ih, List.sum_cons, Nat.add_mul, Felt.ofNat'_add, Felt.add_assoc']

/-- Build a segment from the ordered returns and OS uses, including the last gap. -/
def segment (K : Kind) (B : Felt) (gap : Nat → Nat) (start stop : Felt)
    (uses : Nat → List Nat) (out : Nat → Felt) : OsSegment :=
  ⟨start,stop,start,stop,fun i => consume K (prior start out i) (uses i),out,
   fun i => (cursor B gap i).val + index K, fun i => (uses i).sum⟩

variable {K : Kind} {F : AirFns} {start stop : Felt} {uses : Nat → List Nat} {out : Nat → Felt}

/-- One aggregate bound suffices even for the last gap. -/
private theorem short (budget : total (fun j => (uses j).sum) (n+1) < 2^64) (le : i ≤ n) :
    (uses i).sum < 2^64 := by
  have h := total_mono (d := fun j => (uses j).sum) (Nat.succ_le_succ le)
  have hlt := Nat.lt_of_le_of_lt h budget
  rw [total] at hlt
  exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt

/-- Positions in the OS main frame. Its eleven slots include output and
Keccak. They differ from the indices in the ten-row validation. -/
def argument (f : Nat) (K : Kind) := f - (13 - OsTaskRange.index K)

/-- Source of a final builtin pointer just before main returns. -/
def source (a f : Nat) : Kind → Nat
  | .pedersen => f+9
  | .bitwise => f+11
  | .ecOp => a-2
  | .poseidon => a-1
  | .rc96 => f+13
  | .addMod => f+14
  | .mulMod => f+15

/-- Every non-range pointer is copied to the corresponding task slot. -/
theorem delivered (exit : Closes m b B E gap n post a f u) (K : Kind) :
    m (u.ap - (11 - OsTaskRange.index K)) = m (source a f K) := by
  have h := (closing exit).2.2.2
  cases K with
  | pedersen => exact h.pedersen
  | bitwise => exact h.bitwise
  | ecOp => exact h.ecOp
  | poseidon => exact h.poseidon
  | rc96 => exact h.rc96
  | addMod => exact h.addMod
  | mulMod => exact h.mulMod

/-- The other chain shares these exact range reservations. The supplied
whole-instance contract still has to come from the proof system. This
construction gives no semantics for a modular batch. -/
theorem segment_chain (range : OsChain m n call (ranges B E gap n post))
    (checks : Updates m b B n gap w p q)
    (exit : Closes m b B E gap n post a f u)
    (input : m (argument f K) = some start)
    (output : m (u.ap - (11 - OsTaskRange.index K)) = some stop)
    (base : start.val < 2^64)
    (whole : ∀ c, start.val + c * K.width ≤ stop.val → AirContract F K m start c)
    (budget : total (fun j => (uses j).sum) (n+1) < 2^64)
    (handoff : ∀ i, i < n →
      m (p i + Felt.ofNat' (index K)).val =
        (m (argument f K)).map (fun x => consume K (prior x out i) (uses i)) ∧
      m (q i + Felt.ofNat' (index K)).val = some (out i))
    (finalUse : m (source a f K) = some (consume K (prior start out n) (uses n)))
    (ports : ∀ i, i < n → PortsAgree m (call i) ((call i).segment K)
      (p i + Felt.ofNat' (index K)) (q i + Felt.ofNat' (index K))) :
    OsSegmentChain F K m n call (ranges B E gap n post) (segment K B gap start stop uses out) := by
  simp only [input, Option.map_some] at handoff
  have last := Option.some.inj (output.symm.trans ((delivered exit K).trans finalUse))
  have addr : B.val < 2^64 := Nat.lt_of_le_of_lt range.O1_order range.whole_address
  have atRow (i : Nat) (lt : i < n) := by
    have d := separated addr checks.budget lt (Nat.le_refl _)
    have res : Reserved (ranges B E gap n post) (cursor B gap i) := ⟨Nat.le_of_lt d.1,d.2⟩
    exact other_at K (rows checks lt) (sizes checks.init) res (handoff i lt).1 (handoff i lt).2
  refine ⟨base,whole,rfl,rfl,?_,fun i lt => (atRow i lt).1,consumed K start (uses 0),
    fun i _ => consumed K (out i) (uses (i+1)),last,fun _ le => short budget le,
    fun i lt => (atRow i lt).2⟩
  intro i lt t ht
  obtain ⟨x,y⟩ := ports i lt t ht
  exact ⟨x.trans (handoff i lt).1,y.trans (handoff i lt).2⟩

end HairyCairoSpec.Trust.OsComposition
