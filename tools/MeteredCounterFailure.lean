import MeteredCounter

/-! Two distinct reasons why an admitted get_counter() with well-formed
calldata can fail. A failed withdrawal never reaches storage. The later
failure has one checked, unsuccessful storage syscall in the journal. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter
set_option maxRecDepth 8192

/-- Gas has already paid the admission fee on both of these routes. -/
inductive Refusal where
  | withdrawal
  | storage
  deriving DecidableEq

def Refusal.word : Refusal → Nat
  | .withdrawal => ascii "Out of gas"
  | .storage => ascii "Syscall out of gas"

def Refusal.cost : Refusal → Nat
  | .withdrawal => 10000
  | .storage => 14480

def Refusal.limit : Refusal → Nat
  | .withdrawal => 4480
  | .storage => 5000

def Refusal.count : Refusal → Nat
  | .withdrawal => 20
  | .storage => 22

def Refusal.stop : Refusal → Nat
  | .withdrawal => 0
  | .storage => 8

def Refusal.ops (mode : Refusal) (left : Nat) : List Op :=
  match mode with
  | .withdrawal => []
  | .storage => [.storageFailure left key none]

/-- Public failure result as a function of budget and prestate alone. -/
def refused (mode : Refusal) (s : World) (budget : Nat) : Receipt :=
  let left := budget - mode.cost
  ⟨⟨true,[mode.word]⟩,left,mode.ops left,s,mode.count,[1]⟩

/-- Each route is specified by its own half-open budget interval. -/
def Refusal.Applies (mode : Refusal) (budget : Nat) : Prop :=
  mode.cost ≤ budget ∧ budget < mode.cost + mode.limit

/-- The actual stack cells before the panic wrapper's RET. -/
structure FailureCells (m : Store) (ap left : Nat) (mode : Refusal) : Prop where
  rc : Read m (ap-6) (ptr 2 1)
  gas : Read m (ap-5) (word left)
  system : Read m (ap-4) (ptr 3 mode.stop)
  tag : Read m (ap-3) (word 1)
  payload : ∃ a, Read m (ap-2) (.relocatable a) ∧ Read m (ap-1) (ptr a.segment (a.offset+1)) ∧
    m.read a = some (word mode.word)

variable {m : Store} {s : World} {r : Receipt} {w : Witness} {budget : Nat}

private theorem noJournal (h : r.stop = 0) : r.ops = [] := by
  unfold Receipt.stop at h
  cases eq : r.ops with
  | nil => rfl
  | cons a xs =>
    have pos : 0 < a.size := by cases a <;> simp [Op.size]; split <;> decide
    rw [eq,List.map_cons,List.sum_cons] at h
    omega

/-- Recover the entire public obligation. A receiver cannot claim a
different price, panic word, trace count, attempt or committed world. -/
theorem finalizeFailure {req : Request} {mode : Refusal}
    (cert : Certified req entry r w m) (prior : req.before = s)
    (upper : r.remaining < feltModulus) (bound : budget < 2^64)
    (count : r.steps = mode.count)
    (read : mode = .storage →
      ∃ rest, r.ops = .storageFailure (budget-mode.cost) key none :: rest)
    (slot : ∃ u, r.used = [u] ∧ Read m (w.fixture.final.ap-5-1) (ptr 2 u))
    (a : FailureCells m w.fixture.final.ap (budget-mode.cost) mode) :
    r = refused mode s budget := by
  obtain ⟨u,used,atStop⟩ := slot
  rw [Nat.sub_sub] at atStop
  have one : u = 1 := congrArg Address.offset (Value.relocatable.inj (stack atStop a.rc))
  rw [one] at used
  have left := val upper ((Nat.sub_le ..).trans_lt (bound.trans (by decide)))
    (fixed cert.gas a.gas)
  have tag : r.outcome.panic = true := by
    have h := fixed cert.tag a.tag
    generalize r.outcome.panic = b at h ⊢
    revert h; cases b <;> decide
  have stop : r.stop = mode.stop :=
    congrArg Address.offset (Value.relocatable.inj (fixed cert.system a.system))
  have ops : r.ops = mode.ops (budget-mode.cost) := by
    cases mode with
    | withdrawal => exact noJournal stop
    | storage => exact singleOp (read rfl) stop
  obtain ⟨addr,lo,hi,wordAt⟩ := a.payload
  have data := oneWord cert (Value.relocatable.inj (fixed cert.start lo))
    (Value.relocatable.inj (fixed cert.finish hi)) wordAt (by cases mode <;> decide)
  have same := (cert.onPanic tag).1.trans prior
  rcases r with ⟨⟨_,_⟩,_,_,_,_,_⟩
  simp only [refused,Receipt.mk.injEq,Outcome.mk.injEq]
  exact ⟨⟨tag,data⟩,left,ops,same,count,used⟩

private theorem catchError {g : Nat} {ctx : Context} (cpu : GetterRead m g) (small : g < 5000) :
    record m ctx 0 = if storageError m 4 g then some (.storageFailure g key none) else none := by
  have h : g < feltModulus := small.trans (by decide)
  simp only [record,Nat.zero_add,scalarWord cpu.kind (by decide),scalarWord cpu.gas h,
    scalarWord cpu.domain (by decide),scalarWord cpu.address (by decide)]
  have a : ascii "StorageRead" ≠ ascii "LibraryCall" := by decide
  have b : ascii "StorageRead" ≠ ascii "CallContract" := by decide
  have c : ascii "StorageRead" ≠ ascii "GetExecutionInfo" := by decide
  have d : ascii "StorageRead" ≠ ascii "EmitEvent" := by decide
  have e : key < 3618502788666131106986593281521497120414687020801267626233049500247285301248 := by decide
  have h64 : g < 18446744073709551616 := small.trans (by decide)
  cases h' : storageError m 4 g <;> simp [h64,small,a,b,c,d,e,h']

theorem storageFailure {g : Nat} {ctx : Context} (cpu : GetterRead m g) (small : g < 5000)
    (error : storageError m 4 g) :
    record m ctx 0 = some (.storageFailure g key none) := by
  rw [catchError cpu small,if_pos error]

private theorem spanAt {i v : Nat} {segment : Int} (check : span m segment i = some [v]) :
    ∃ a, m.read ⟨segment,i⟩ = some (.relocatable a) ∧
      m.read ⟨segment,i+1⟩ = some (ptr a.segment (a.offset+1)) ∧
      m.read a = some (word v) := by
  obtain ⟨lo,hlo,rest⟩ := Option.bind_eq_some_iff.mp check
  obtain ⟨hi,hhi,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,valid,values⟩ := Option.bind_eq_some_iff.mp rest
  have ok : (lo.segment = hi.segment ∧ lo.offset ≤ hi.offset) ∧
      hi.offset-lo.offset ≤ 4096 := by
    by_contra bad
    simp only [guard, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bad, if_false] at valid
    contradiction
  obtain ⟨len,cells⟩ := words_iff.mp values
  have count : hi.offset - lo.offset = 1 := len.symm
  have aligned : hi = ⟨lo.segment,lo.offset+1⟩ := by
    obtain ⟨⟨same,bound⟩,_⟩ := ok
    cases hi
    congr
    · exact same.symm
    · simp only at bound count
      omega
  have payload := cells ⟨0,by exact Nat.zero_lt_one⟩
  have readPtr {u a} (h : pointer m u = some a) : m.read u = some (.relocatable a) := by
    cases eq : m.read u with
    | none => simp [pointer,eq] at h
    | some x => cases x <;> simp [pointer,eq] at h; rw [h]
  rw [aligned] at hhi
  exact ⟨lo,readPtr hlo,readPtr hhi,wordScalar payload⟩

/-- The failed syscall returns its own error span and unchanged residual
gas. The sparse host permits a content-equivalent allocation. -/
theorem failedReply {req : Request} {g : Nat} (ok : frame req entry r w)
    (c : Certified req entry r w m) (cpu : GetterRead m g) (small : g < 5000) :
    (∃ rest, r.ops = .storageFailure g key none :: rest) ∧
    m.read ⟨3,4⟩ = some (word g) ∧ m.read ⟨3,5⟩ = some (word 1) ∧
    ∃ a, m.read ⟨3,6⟩ = some (.relocatable a) ∧
      m.read ⟨3,7⟩ = some (ptr a.segment (a.offset+1)) ∧
      m.read a = some (word Refusal.storage.word) := by
  obtain ⟨op,rest,ops,seen⟩ := firstRecord ok c cpu.kind
  rw [catchError cpu small] at seen
  split at seen
  · rename_i err
    rw [← Option.some.inj seen] at ops
    obtain ⟨_,gas,tag,span⟩ := storageError_iff.mp err
    exact ⟨⟨rest,ops⟩,wordScalar gas,wordScalar tag,spanAt span⟩
  · contradiction

#print axioms finalizeFailure
#print axioms storageFailure
#print axioms failedReply
end MeteredCounter
