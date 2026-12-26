import Std.Data.TreeMap
import HairyCairoSpec.Casm.Access
import HairyCairoChecker.SierraCasm.AutomaticRun

/-! # Relocated observations of a concrete, checked CASM execution -/

namespace HairyCairoChecker.V1.Automatic

open HairyCairoSpec HairyCairoSpec.Casm

/-- A signed immediate in the accepted interval has a nonzero representative.
The witness contains the actual cell at the relocated address. Extending a
short image by zero could never have supplied this word. -/
theorem checkRun_signedWord {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {f : SFunc}
    {image : Array Felt} {steps : Nat} {args vs : List Sierra.Value}
    (accepted : checkRun p c cert md f image steps args = .ok vs)
    {k : Nat} {n : Int} (word : c.bytecode[k]? = some n)
    (lo : -(PRIME : Int) < n) (neg : n < 0) :
    image[1 + k]?.map Fin.val = some (PRIME + n).toNat := by
  obtain ⟨_, _, _, execution⟩ := checkRun_sound accepted
  obtain ⟨size,eq⟩ := Array.getElem?_eq_some_iff.mp word
  have loadedWord := execution.machine.loaded k (by simpa using size)
  simp only [Array.getElem_toList, eq, memoryAt, Option.some.injEq] at loadedWord
  have value := congrArg Fin.val loadedWord
  rw [Felt.val_ofInt_of_neg neg (Int.le_of_lt lo)] at value
  cases cell : image[1 + k]? with
  | some x =>
    rw [cell] at value
    exact congrArg some value
  | none =>
    rw [cell] at value
    change 0 = (PRIME + n).toNat at value
    omega

/-- A pre-step register triple and the ordered operand addresses. Each
address is relocated, including the instruction address in `before.pc`. -/
structure TraceRow where
  /-- Registers just before executing this instruction. -/
  before : Registers
  /-- Cell constrained as the destination. -/
  dst : Nat
  /-- Cell supplying the first operand. -/
  op0 : Nat
  /-- Cell supplying the second operand, after any indirection. -/
  op1 : Nat
  deriving DecidableEq

namespace TraceRow

/-- A cell can play several roles in the same step. -/
def addresses (row : TraceRow) : List Nat := [row.before.pc, row.dst, row.op0, row.op1]

/-- The four addresses come from the decoded instruction. This profile
excludes extensions with extra reads outside the CPU operands. -/
def Bound (m : Memory) (row : TraceRow) : Prop :=
  ∃ w i y, m row.before.pc = some w ∧ Casm.decode w.val = some i ∧ i.opcodeExtension = .stone ∧
    addr (row.before.base i.dstRegister) i.off0.val = some row.dst ∧
    addr (row.before.base i.op0Register) i.off1.val = some row.op0 ∧
    m row.op0 = some y ∧ op1Address i row.before y = some row.op1

/-- Recover the addresses from the execution memory, never from a candidate row. -/
def read (m : Memory) (s : Registers) : Option {r : TraceRow // r.before = s ∧ r.Bound m} := do
  let ⟨w, fetched⟩ ← (m s.pc).attach
  let ⟨i, decoded⟩ ← (Casm.decode w.val).attach
  if base : i.opcodeExtension = .stone then
    let ⟨d, dst⟩ ← (addr (s.base i.dstRegister) i.off0.val).attach
    let ⟨a, lhs⟩ ← (addr (s.base i.op0Register) i.off1.val).attach
    let ⟨y, loaded⟩ ← (m a).attach
    let ⟨b, rhs⟩ ← (op1Address i s y).attach
    return ⟨⟨s,d,a,b⟩,rfl,w,i,y,fetched,decoded,base,dst,lhs,loaded,rhs⟩
  else none

variable {m m' : Memory} {r : TraceRow}

/-- The address list includes exactly the cells in the CASM access relation. -/
theorem Bound.accesses (h : r.Bound m) (k : Nat) :
    k ∈ r.addresses ↔ Accesses m r.before k := by
  obtain ⟨w,i,y,fetched,decoded,_,dst,lhs,loaded,rhs⟩ := h
  constructor
  · simp only [addresses,List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl | rfl | rfl | rfl)
    · exact .fetch
    · exact .dst fetched decoded dst
    · exact .op0 fetched decoded lhs
    · exact .op1 fetched decoded lhs loaded rhs
  · intro touched
    cases touched with
    | fetch => simp [addresses]
    | dst word op d =>
      rw [fetched] at word
      cases word
      rw [decoded] at op
      cases op
      rw [dst] at d
      cases d
      simp [addresses]
    | op0 word op a =>
      rw [fetched] at word
      cases word
      rw [decoded] at op
      cases op
      rw [lhs] at a
      cases a
      simp [addresses]
    | op1 word op a first b =>
      rw [fetched] at word
      cases word
      rw [decoded] at op
      cases op
      rw [lhs] at a
      cases a
      rw [loaded] at first
      cases first
      rw [rhs] at b
      cases b
      simp [addresses]

private theorem Bound.restrict (h : r.Bound m)
    (keep : ∀ a ∈ r.addresses, m' a = m a) : r.Bound m' := by
  obtain ⟨w,i,y,fetched,decoded,base,dst,lhs,loaded,rhs⟩ := h
  exact ⟨w,i,y,(keep _ (by simp [addresses])).trans fetched,decoded,base,dst,lhs,
    (keep _ (by simp [addresses])).trans loaded,rhs⟩

private theorem Bound.move {t : Registers} (h : r.Bound m) (step : Step m r.before t)
    (keep : ∀ a ∈ r.addresses, m' a = m a) : Step m' r.before t := by
  have same (a : Nat) (touched : Accesses m r.before a) := keep a ((h.accesses a).mpr touched)
  obtain ⟨_,_,_,fetched,decoded,base,_⟩ := h
  cases step with
  | mk word op _ d a hd ha b hb res eq pc ap fp =>
    rw [fetched] at word
    cases word
    rw [decoded] at op
    cases op
    exact .mk ((same _ .fetch).trans fetched) decoded (by simp [extensionHolds,base]) d a
      ((same _ (.dst fetched decoded d)).trans hd)
      ((same _ (.op0 fetched decoded a)).trans ha) b
      ((same _ (.op1 fetched decoded a ha b)).trans hb) res eq pc ap fp

end TraceRow

/-- The rows follow one actual path in order. The terminal registers are
after the last instruction, so the terminal has no row of its own. -/
inductive Follows (m : Memory) : Registers → List TraceRow → Registers → Prop where
  /-- A zero-step suffix leaves the current registers unchanged. -/
  | done (s : Registers) : Follows m s [] s
  /-- Bind the operand addresses, execute the step and continue at its successor. -/
  | next {row : TraceRow} {s t : Registers} {rows : List TraceRow} :
      row.Bound m → Step m row.before s → Follows m s rows t →
      Follows m row.before (row :: rows) t

namespace Follows
variable {m m' : Memory} {s t u : Registers} {rows : List TraceRow}

/-- Forgetting the per-step observations gives the ordinary VM run. -/
theorem run (h : Follows m s rows t) : Casm.Run m rows.length s t := by
  induction h with
  | done => exact .refl _
  | next _ step _ ih => exact .step step ih

/-- A fixed initial state and step count determine the terminal registers. -/
theorem terminal (h : Follows m s rows t) (g : Casm.Run m rows.length s u) : t = u := by
  induction h generalizing u with
  | done => cases g; rfl
  | next _ step _ ih =>
    cases g with
    | step other rest =>
      cases uniqueStep step other
      exact ih rest

/-- It suffices to preserve the touched cells for every recorded step,
even with indirect addressing. The new memory can be partial. -/
theorem restrict (h : Follows m s rows t)
    (keep : ∀ a ∈ rows.flatMap TraceRow.addresses, m' a = m a) :
    Follows m' s rows t := by
  induction h with
  | done => exact .done _
  | next bound step _ ih =>
    simp only [List.flatMap_cons,List.mem_append] at keep
    have here := fun a ha => keep a (.inl ha)
    exact .next (bound.restrict here) (bound.move step here) (ih fun a ha => keep a (.inr ha))

/-- Equivalence with a touch somewhere in the ordered run. -/
theorem accesses (h : Follows m s rows t) (a : Nat) :
    a ∈ rows.flatMap TraceRow.addresses ↔ ∃ r ∈ rows, Accesses m r.before a := by
  induction h with
  | done => simp
  | next bound _ _ ih =>
    simp [bound.accesses,ih]

end Follows

/-- Observe exactly `n` verified base steps from the given registers. -/
def readRows (m : Memory) :
    (n : Nat) → (s : Registers) → Option {result : List TraceRow × Registers //
      result.1.length = n ∧ Follows m s result.1 result.2}
  | 0, s => some ⟨([],s),rfl,.done _⟩
  | n + 1, s => do
    let ⟨row,hr,bound⟩ ← TraceRow.read m s
    let ⟨next,step⟩ ← hop m s
    let ⟨(rows,t),length,rest⟩ ← readRows m n next
    return ⟨(row :: rows,t),congrArg Nat.succ length,by rw [← hr]; exact .next bound (hr ▸ step) rest⟩

/-- A projection separates the final registers from the pre-step rows. -/
structure Projection where
  /-- In execution order, including the final return. -/
  rows : List TraceRow
  /-- After the final return. -/
  terminal : Registers
  deriving DecidableEq

namespace Projection

private def insert (image : Array Felt) (acc : Std.TreeMap Nat Felt) (a : Nat) :=
  acc.insert a (image[a]?.getD 0)

/-- One entry per touched CPU cell, in ascending order by relocated address. -/
def table (tr : Projection) (image : Array Felt) : Std.TreeMap Nat Felt :=
  (tr.rows.flatMap TraceRow.addresses).foldl (insert image) ∅

/-- Sparse CPU memory. Untouched cells are absent, even when the total image
provides a nonzero value for them. -/
def sparse (tr : Projection) (image : Array Felt) : Memory := fun a => (tr.table image)[a]?

private theorem lookup (image : Array Felt) (xs : List Nat) (a : Nat) (acc : Std.TreeMap Nat Felt) :
    (xs.foldl (insert image) acc)[a]? =
      if a ∈ xs then memoryAt image a else acc[a]? := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,insert,Std.TreeMap.getElem?_insert]
    by_cases eq : a = x
    · subst x; simp [memoryAt]
    · simp [eq,Ne.symm eq]

/-- The sparse image is the restriction of the total memory to the
addresses used in the trace. -/
theorem sparse_eq (tr : Projection) (image : Array Felt) (a : Nat) :
    tr.sparse image a = if a ∈ tr.rows.flatMap TraceRow.addresses then memoryAt image a else none := by
  simp [sparse,table,lookup]

/-- A projection of a concrete backend execution with its exact length and
its ordered steps. The execution includes the computation of the return. -/
structure Checked (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (f : SFunc)
    (args : List Sierra.Value) (image : Array Felt) (steps : Nat) (vs : List Sierra.Value)
    (tr : Projection) : Prop where
  /-- Open witness counts exclude the final RET. -/
  length : tr.rows.length = steps+1
  /-- The same certified entry and machine return support both the observation and the result. -/
  bound : ∃ r e t, Execution p c cert md f args image steps vs r e t ∧
    Follows (memoryAt image) (start c e args) tr.rows tr.terminal ∧ tr.terminal = exit t

variable {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {f : SFunc} {image : Array Felt}
    {steps : Nat} {args vs : List Sierra.Value} {tr : Projection}

/-- The table contains exactly the cells touched during the checked execution,
including touched cells with value zero. -/
theorem Checked.cell (h : Checked p c cert md f args image steps vs tr) (a : Nat) (x : Felt) :
    (a,x) ∈ (tr.table image).toList ↔
      memoryAt image a = some x ∧ ∃ row ∈ tr.rows, Accesses (memoryAt image) row.before a := by
  obtain ⟨_,_,_,_,path,_⟩ := h.bound
  rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some,← path.accesses]
  change tr.sparse image a = some x ↔ _
  rw [sparse_eq]
  split <;> simp_all

/-- The ordered execution still holds in the sparse memory itself. The
backend theorem continues to use the full loaded code and total image. -/
theorem Checked.replay (h : Checked p c cert md f args image steps vs tr) :
    ∃ r e t, Execution p c cert md f args image steps vs r e t ∧
      Follows (tr.sparse image) (start c e args) tr.rows tr.terminal ∧ tr.terminal = exit t := by
  obtain ⟨r,e,t,exec,path,last⟩ := h.bound
  refine ⟨r,e,t,exec,path.restrict ?_,last⟩
  intro a used
  rw [sparse_eq,ite_eq_left used]

/-- Attach observations to an accepted open run. Resolve the unique entry
and require the fresh trace to end at the same return as the backend. -/
def record (ok : checkRun p c cert md f image steps args = .ok vs) :
    Except String {result : Projection // Checked p c cert md f args image steps vs result} := do
  let some ⟨e,_⟩ := entryOf p cert f | throw "OBL-AUTO-TRACE: missing function entry"
  if unique : (p.funcs.zip cert.entries).all (fun q => q.1.id != f.id || q.2 == some e) then
    let some ⟨(rows,last),count,path⟩ := readRows (memoryAt image) (steps+1) (start c e args)
      | throw "OBL-AUTO-TRACE: base step or operand lookup failed"
    return ⟨⟨rows,last⟩,count,by
      obtain ⟨report,k,t,exec⟩ := checkRun_sound ok
      have eq : k = e := by simpa using (List.all_eq_true.mp unique _ exec.entry)
      subst k
      refine ⟨report,e,t,exec,path,path.terminal ?_⟩
      rw [count]
      exact finish exec.stepsToReturn exec.last⟩
  else throw "OBL-AUTO-TRACE: conflicting entries for the requested function"

end Projection
end HairyCairoChecker.V1.Automatic
