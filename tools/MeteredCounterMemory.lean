import MeteredCounterFailure

/-! Common finite memory for constructive counter executions on the
cairo-lang 2.22.0 testing profile. The systematic choice of allocation
segments is local to progress proofs. Uniqueness does not assume it. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter
set_option maxRecDepth 8192

/-- A constructive plan supplies the full stack, range-check values, system
stream, private event payloads and the complete successor sequence. -/
structure Route where
  stack : Array Value
  checks : Array Nat
  sys : Array Value
  path : List Registers
  keys : Array Nat := #[]
  data : Array Nat := #[]

namespace Route

def memory (t : Route) (q : Request) (r : Receipt) (s : Int) : Array Value :=
  if s = 0 then ((image contract).toList.map Value.felt ++ [ptr 6 0]).toArray
  else if s = 1 then t.stack
  else if s = 2 then t.checks.map word
  else if s = 3 then t.sys
  else if s = 4 then q.args.map Value.felt
  else if s = 6 then q.profile.costs.map word
  else if s = 32 then r.outcome.words.toArray.map word
  else if s = 33 then t.keys.map word
  else if s = 34 then t.data.map word
  else #[]

def ids : List Int := [0,1,2,3,4,6,32,33,34]

def view (t : Route) (q : Request) (r : Receipt) : MemoryView :=
  Segments.view (t.memory q r)

def fixture (t : Route) (q : Request) (e : Entry) (r : Receipt) : Witness :=
  let f : Fixture := ⟨⟨"starknet",by decide⟩,#[Port.rc.name],.base,⟨0,0⟩,
    image contract,initial e,t.path.toArray,Segments.cells (t.memory q r)
      ids,inputs q e,#[],.executed⟩
  let w : Witness := ⟨f,⟨32,0⟩,⟨32,r.outcome.words.length⟩⟩
  {w with fixture := {f with publicOutput := outputs e r w}}

/-- Keep size and pointer checks separate from numeric correctness. -/
structure Finite (t : Route) (q : Request) (r : Receipt) : Prop where
  stackSize : t.stack.size < 2^64
  rcSize : t.checks.size < 2^64
  sysSize : t.sys.size < 2^64
  argsSize : q.args.size < 2^64
  resultSize : r.outcome.words.length < 2^64
  keysSize : t.keys.size < 2^64
  dataSize : t.data.size < 2^64
  stackPtrs : ∀ x ∈ t.stack, x.Valid64
  sysPtrs : ∀ x ∈ t.sys, x.Valid64

variable {t : Route} {m : Store} {q : Request} {r : Receipt}

theorem fits (small : t.Finite q r) : Segments.Fits (t.memory q r) ids := by
  constructor
  · intro s absent
    simp [ids] at absent
    simp [memory,absent]
  · simp [ids]
  · intro s hs
    simp [ids] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [memory,show (image contract).size = 1173 from rfl]
    · exact small.stackSize
    · simpa [memory] using small.rcSize
    · exact small.sysSize
    · simpa [memory] using small.argsSize
    · cases q.profile; simp [memory,Profile.costs]
    · simpa [memory] using small.resultSize
    · simpa [memory] using small.keysSize
    · simpa [memory] using small.dataSize
  · intro s hs x hx
    simp [ids] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [memory] at hx
      rcases hx with ⟨_,_,rfl⟩ | rfl
      · trivial
      · exact show Address.Valid64 ⟨6,0⟩ from by decide
    · exact small.stackPtrs x hx
    · revert x; simp [memory,word,Value.Valid64]
    · exact small.sysPtrs x hx
    all_goals revert x; simp [memory,word,Value.Valid64]

/-- The readback at every program location binds all unvisited branches. -/
theorem full (read : m.read = t.view q r) (c : Statement)
    (base : c.programBase = ⟨0,0⟩) (prog : c.program = image contract) :
    c.codeMatches m := by
  have all : ∀ i : Fin c.program.size, m.read (c.programAddress i) = some (.felt c.program[i]) := by
    rw [prog]
    rintro ⟨i,hi⟩
    simp [Statement.programAddress,base,read,view,Segments.view,memory,List.getElem?_append_left,hi]
  simpa [Statement.codeMatches,Nat.all_eq_finRange_all,List.all_eq_true,List.finRange,
    List.mem_ofFn] using all

/-- Every assigned range-check is covered by the returned stop. -/
theorem range {pos : Nat} (read : m.read = t.view q r)
    (small : t.checks.size < 2^64)
    (rc : ∀ x ∈ t.checks, x < 2^128)
    (stop : t.stack[pos]? = some (ptr 2 t.checks.size)) :
    Builtin.validateAll [Port.rc.binding t.checks.size pos] m := by
  let a : Builtin.Allocation := ⟨2,t.checks.size,t.checks.size,some ⟨1,pos⟩⟩
  have ok : (Builtin.RangeCheck.binding .standard a).validate m := by
    rw [Builtin.RangeCheck.validate_iff,read]
    refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
    · refine ⟨?_,Nat.zero_le _,le_rfl,?_⟩
      change Address.Valid64 ⟨2,t.checks.size⟩
      exact ⟨show -(2^63 : Int) ≤ 2 by decide,show (2 : Int) < 2^63 by decide,small⟩
      rw [Builtin.RangeCheck.stop]
      exact le_rfl
    · rintro ⟨s,i⟩ x h hs
      change s = 2 at hs
      subst s
      have := (Array.getElem?_eq_some_iff.mp h).choose
      simpa [memory] using this
    · by_cases h : t.checks.size = 0
      · exact .inl h
      have hi : t.checks.size - 1 < t.checks.size := by omega
      apply Or.inr
      change (t.checks.map word)[t.checks.size-1]?.isSome
      simp [hi]
    · unfold Builtin.Binding.StopMatches
      rw [Builtin.RangeCheck.stop]
      exact stop
    · intro i hi
      change i < t.checks.size at hi
      refine ⟨Felt.ofNat t.checks[i],?_,(Nat.mod_le ..).trans_lt (rc _ (Array.getElem_mem hi))⟩
      change (t.checks.map word)[i]? = some (word t.checks[i])
      simp [hi]
  rw [Builtin.validateAll_iff]
  exact ⟨by simp,fun b hb => (List.mem_singleton.mp hb).symm ▸ (Builtin.Binding.validate_iff _ _).mp ok⟩

private theorem bound (read : m.read = t.view q r) {s : Int} {i : Nat} {x : Value}
    (h : (⟨s,i⟩,x) ∈ m.bindings) : i < (t.memory q r s).size := by
  have found := Store.mem_bindings_iff.mp h
  rw [read] at found
  exact (Array.getElem?_eq_some_iff.mp found).choose

/-- Cover every mapped input and each observable system-cell up to the
returned stop. The ordered journal must still be supplied separately. -/
theorem host {e : Entry} (read : m.read = t.view q r) (target : q.cls = contract)
    (sys : t.sys.size = r.stop) (bounds : ∀ v ∈ r.outcome.words, v < feltModulus)
    (journal : issued m q.ctx r.stop 0 (visits q.cls.sites (t.fixture q e r).fixture) r.ops) :
    boundary q r (t.fixture q e r) m := by
  simp only [boundary,within,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,journal⟩
  · rintro ⟨⟨seg,i⟩,x⟩ mem hs
    change seg = 6 at hs
    subst seg
    simpa [memory] using bound read mem
  · rintro ⟨⟨seg,i⟩,x⟩ mem
    have hi := bound read mem
    simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq]
    refine ⟨⟨or_iff_not_imp_left.mpr ?_,or_iff_not_imp_left.mpr ?_⟩,or_iff_not_imp_left.mpr ?_⟩
    · intro hs
      change ¬seg ≠ 0 at hs
      rw [not_not.mp hs] at hi
      rw [target]
      exact hi
    · intro hs
      change ¬seg ≠ 4 at hs
      rw [not_not.mp hs] at hi
      simpa [memory] using hi
    · intro hs
      change ¬seg ≠ 3 at hs
      rw [not_not.mp hs] at hi
      rw [← sys]
      exact hi
  · refine words_iff.mpr ⟨rfl,?_⟩
    intro j
    apply scalarWord _ (bounds _ (List.getElem_mem j.isLt))
    change m.read ⟨32,0+j.val⟩ = _
    simp [read,view,Segments.view,memory,j.isLt]

#print axioms fits
#print axioms full
#print axioms range
#print axioms host
end Route
end MeteredCounter
