import MeteredCounterRange

/-! Bind the first actual syscall to both the CPU's system segment and
the public initial storage. A proposed receipt cannot select a different
read result, even if it uses a private trace and different hints. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter
set_option maxRecDepth 8192

/-- The storage address assigned to the counter in this exact image. -/
def key : Nat := 223925651276572801467025322450506123433664924558092583619131301620304795732

/-- The caller selects the address, caller, initial world and testing gas. -/
def request (caller owner : Nat) (s : World) (budget : Nat) : Request :=
  ⟨.cairoTesting222,contract,.external,⟨caller,owner,entry.selector,false⟩,#[],budget,s,4096⟩

/-- A successful read has one attempted operation, the exact u128 payload,
a 1,640-gas refund after the storage charge, and no writes or events. -/
def success (s : World) (budget : Nat) : Receipt :=
  ⟨⟨false,[s.get key]⟩,budget-17840,[.read (budget-14480) key (s.get key)],s,28,[2]⟩

variable {caller owner budget limit : Nat} {s : World} {m : Store} {r : Receipt} {w : Witness}
local notation "q" => request caller owner s budget

/-- Admission of this specific target has no precondition on an execution. -/
theorem valid_iff : (q).valid entry ↔
    caller < 2^251 ∧ owner < 2^251 ∧ budget < 2^64 ∧
      ∀ kv ∈ s.cells, kv.1 < 2^251 ∧ kv.2 < feltModulus := by
  have sel : entry.selector < 2^250 := by decide
  have inside : entry.offset < contract.code.size := by decide
  have ports : entry.ports.Nodup := by decide
  have rc : entry.ports.contains .rc := by decide
  have validSites : contract.sites.all (fun t => t.pc < contract.code.size) := by decide
  simp only [Request.valid,request,Bool.and_eq_true,decide_eq_true_eq,sel,inside,ports,rc,
    validSites,List.all_eq_true]
  simp [and_assoc]

/-- Instruction-facing observations, before checking the return frame. -/
structure Start (m : Store) (gas : Nat) : Prop where
  program : Program m (image contract)
  rc : Read m 0 (ptr 2 0)
  fuel : Read m 1 (word gas)
  system : Read m 2 (ptr 3 0)
  lo : Read m 3 (ptr 4 0)
  hi : Read m 4 (ptr 4 0)
  frame : Read m 5 (ptr 1 0)
  returnPc : Read m 6 (ptr 5 0)
  bound : gas < 2^64
  checked : Ranges m

/-- Obtain every port obligation, including assigned offsets beyond the
first comparison, from the actual accepted builtin contract. -/
theorem initialState (c : Certified {(q) with stepLimit := limit} entry r w m)
    (budgetFits : budget < 2^64) :
    Start m (budget-10000) ∧ Walk m w.fixture.final.ap r.steps (reg 0 7 7) ∧
      ∃ u, r.used = [u] ∧ Read m (w.fixture.final.ap-5-1) (ptr 2 u) := by
  have cpu := c.execution
  have head : ∀ b ∈ block 1 0 #[ptr 2 0,word (budget-10000),ptr 3 0,ptr 4 0,ptr 4 0,
      ptr 1 0,ptr 5 0], m.read b.address = some b.value := by
    intro b member
    exact cpu.inputs b (Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl
      (Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inl member))))))))
  have arity : r.used.length = 1 := c.arity
  obtain ⟨u,used⟩ := List.length_eq_one_iff.mp arity
  let alloc : Builtin.Allocation := ⟨2,u,u,some ⟨1,w.fixture.final.ap-5-1⟩⟩
  have port : (Builtin.RangeCheck.binding .standard alloc).Valid m.read := by
    apply cpu.builtins
    change _ ∈ (bindings entry r w.fixture.final.ap).map Prod.snd
    unfold bindings
    rw [used]
    exact .head _
  refine ⟨⟨?_,block_read head ⟨0,by simp⟩,c.entry,block_read head ⟨2,by simp⟩,
      block_read head ⟨3,by simp⟩,block_read head ⟨4,by simp⟩,
      block_read head ⟨5,by simp⟩,block_read head ⟨6,by simp⟩,
      (Nat.sub_le ..).trans_lt budgetFits,?_⟩,
    ⟨_,_,rfl,rfl,cpu.steps,by simpa using c.count.1.symm⟩,u,used,?_⟩
  · intro i
    have h := cpu.code i
    change m.read ⟨0,0+i.val⟩ = _ at h
    rw [Nat.zero_add] at h
    exact h
  · intro i v cell
    have pos : i < u := port.2.1.1 cell rfl
    have atSlot : Builtin.RangeCheck.Accepts .standard (m.read ⟨2,i⟩) :=
      ((Builtin.RangeCheck.validate_iff .standard alloc m).mp
        ((Builtin.Binding.validate_iff _ _).mpr port)).2.2.2 i pos
    rw [cell] at atSlot
    obtain ⟨f,eq,bound⟩ := atSlot
    exact ⟨f,Option.some.inj eq,bound⟩
  · have stop := port.2.2.1
    simpa [Builtin.Binding.StopMatches,Builtin.RangeCheck.stop,alloc,Builtin.Allocation.addr,
      Read,ptr] using stop

/-- If the syscall selector has been assigned, the checked host boundary
requires a nonempty journal. The VM aligns its first record at offset zero. -/
theorem firstRecord {req : Request} {e : Entry} (ok : frame req e r w)
    (cert : Certified req e r w m) {v : Value} (cell : m.read ⟨3,0⟩ = some v) :
    ∃ op rest, r.ops = op :: rest ∧ record m req.ctx 0 = some op := by
  obtain ⟨mem,cpu,extra⟩ := checkWith_sound (Bool.and_eq_true_iff.mp ok).2
  have inStore : mem.read ⟨3,0⟩ = some v :=
    (cpu.witness _ _).mpr ((cert.execution.witness _ _).mp cell)
  simp only [boundary,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at extra
  have active := extra.1.1.2 _ (Store.mem_bindings_iff.mpr inStore)
  have pos : 0 < r.stop := by simpa using active.2
  have first {ctx stop sites ops} (h : Transcript m ctx stop 0 sites ops) (positive : 0 < stop) :
      ∃ op rest, ops = op :: rest ∧ record m ctx 0 = some op := by
    cases h with
    | nil => exact False.elim (by omega)
    | cons _ _ rec _ => exact ⟨_,_,rfl,rec⟩
  exact first cert.journal pos

/-- Four words constrained by the CPU before the host processes the read. -/
structure GetterRead (m : Store) (g : Nat) : Prop where
  kind : m.read ⟨3,0⟩ = some (word (ascii "StorageRead"))
  gas : m.read ⟨3,1⟩ = some (word g)
  domain : m.read ⟨3,2⟩ = some (word 0)
  address : m.read ⟨3,3⟩ = some (word key)

theorem scalarWord {a : Address} {v : Nat} (cell : m.read a = some (word v))
    (bound : v < feltModulus) : scalar m a = some v := by
  simp [scalar,cell,word,Felt.ofNat,Nat.mod_eq_of_lt bound]

theorem wordScalar {a : Address} {v : Nat} (cell : scalar m a = some v) :
    m.read a = some (word v) := by
  cases eq : m.read a with
  | none => simp [scalar,eq] at cell
  | some x =>
    cases x with
    | relocatable => simp [scalar,eq] at cell
    | felt f =>
      have h : f.val = v := by simpa [scalar,eq] using cell
      rw [← h]
      exact congrArg some (congrArg Value.felt (Fin.ext (Nat.mod_eq_of_lt f.isLt).symm))

/-- For an adequately funded checked request, only the three response
words remain to determine a well-formed journal record. -/
theorem getterRecord {ctx : Context} {g : Nat} (cpu : GetterRead m g)
    (funds : 5000 ≤ g) (bound : g < 2^64) :
    record m ctx 0 = do
      guard ((← scalar m ⟨3,4⟩) == g - 5000 && (← scalar m ⟨3,5⟩) == 0)
      return .read g key (← scalar m ⟨3,6⟩) := by
  have h : g < feltModulus := bound.trans (by decide)
  simp only [record,Nat.zero_add,scalarWord cpu.kind (by decide),scalarWord cpu.gas h,
    scalarWord cpu.domain (by decide), scalarWord cpu.address (by decide)]
  have a : ascii "StorageRead" ≠ ascii "LibraryCall" := by decide
  have b : ascii "StorageRead" ≠ ascii "CallContract" := by decide
  have c : ascii "StorageRead" ≠ ascii "GetExecutionInfo" := by decide
  have d : ascii "StorageRead" ≠ ascii "EmitEvent" := by decide
  have e : key < 3618502788666131106986593281521497120414687020801267626233049500247285301248 := by decide
  have h64 : g < 18446744073709551616 := bound
  simp [h64,Nat.not_lt.mpr funds,a,b,c,d,e]

/-- The checked first record reads the initial cell. Its value and gas
are recovered from the accepted store, not taken from a hint oracle. -/
theorem readResult {req : Request} {e : Entry} {g : Nat}
    (ok : frame req e r w) (cert : Certified req e r w m)
    (cpu : GetterRead m g) (funds : 5000 ≤ g) (bound : g < 2^64) :
    (∃ rest, r.ops = .read g key (req.before.get key) :: rest) ∧
    m.read ⟨3,4⟩ = some (word (g-5000)) ∧ m.read ⟨3,5⟩ = some (word 0) ∧
    m.read ⟨3,6⟩ = some (word (req.before.get key)) := by
  obtain ⟨op,rest,ops,seen⟩ := firstRecord ok cert cpu.kind
  rw [getterRecord cpu funds bound] at seen
  cases amount : scalar m ⟨3,4⟩ with
  | none => simp [amount] at seen
  | some amount' =>
    cases tag : scalar m ⟨3,5⟩ with
    | none => simp [amount,tag] at seen
    | some tag' =>
      cases payload : scalar m ⟨3,6⟩ with
      | none => simp [amount,tag,payload] at seen
      | some v =>
        have fields : amount' = g-5000 ∧ tag' = 0 ∧ Op.read g key v = op := by
          by_cases valid : amount' = g-5000 ∧ tag' = 0
          · exact ⟨valid.1,valid.2,by simpa [amount,tag,payload,valid.1,valid.2] using seen⟩
          · simp [amount,tag,payload,valid] at seen; contradiction
        rw [fields.1] at amount
        rw [fields.2.1] at tag
        rw [← fields.2.2] at ops
        have applied := cert.applied
        rw [ops] at applied
        have eq : req.before.get key = v := by
          by_contra ne
          simp [close,replay,ne] at applied
        rw [← eq] at ops payload
        exact ⟨⟨rest,ops⟩, wordScalar amount, wordScalar tag, wordScalar payload⟩

#print axioms valid_iff
#print axioms initialState
#print axioms firstRecord
#print axioms scalarWord
#print axioms wordScalar
#print axioms getterRecord
#print axioms readResult
end MeteredCounter
