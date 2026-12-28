import HairyCairoSpec.Felt

/-! # An executable host

An executable host for finite contract scripts. Code and class bindings are inputs.
World changes are transactional. Diagnostics retain attempted calls and consumed gas.
Version 1 models the local success-path syscall prices used in the Ekubo workload.
It does not implement guest instructions, deployment or protocol fee settlement.
-/

namespace HairyCairoSpec.Host.V1

/-- An externally fixed deployment. The tag can identify a pinned class artifact. -/
abbrev Registry := Felt → Option Nat

/-- A call target, its expected class, entry identity and ABI data. -/
structure Target where
  /-- Storage owner. -/
  address : Felt
  /-- Deployment identity, kept distinct from the storage address. -/
  classTag : Nat
  /-- Identity of the entry within that class. -/
  entry : Nat
  /-- Exact arguments. -/
  args : List Felt
  deriving DecidableEq

/-- Caller is supplied at the root and derived from the parent for every inner call. -/
structure Frame where
  /-- Immediate caller address. -/
  caller : Felt
  /-- Called entry. -/
  target : Target
  deriving DecidableEq

/-- Successful host operations supported by this fragment. -/
inductive Request where
  /-- Read the current contract's storage. -/
  | read (key : Felt)
  /-- Write the current contract's storage. -/
  | write (key value : Felt)
  /-- Emit an event with independently ordered keys and data. -/
  | emit (keys data : List Felt)
  /-- Send an L1 message. -/
  | message (recipient : Fin (2 ^ 160)) (payload : List Felt)
  /-- Observe caller and callee context. -/
  | info
  deriving DecidableEq

/-- Local fixture schedule in gas units. The model reserves a separate charge for guest work. -/
def Request.price : Request → Nat
  | .read _ | .write .. | .message .. => 5000
  | .emit .. | .info => 1000

/-- Local call-contract charge, including entry, before the guest body runs. -/
def callPrice : Nat := 61000

/-- Revert data of a system call that costs more than the caller has left, `Syscall out of gas` in
ASCII. Cairo 2.22.0 hands it to the guest as an ordinary failed reply. -/
def outOfGas : Felt := Felt.ofNat' 0x53797363616c6c206f7574206f6620676173

/-- Receipt of a completed or attempted entry. Invalid input is a harness rejection. -/
inductive Exit where
  /-- Successful ABI return. -/
  | returned (data : List Felt)
  /-- Contract panic with exact payload. -/
  | panic (data : List Felt)
  /-- The script asks for a reservation that it cannot pay. This is a fault of the script and not a
  Cairo panic: a guest that sees too little gas ends in `Code.revert`. A system call without enough
  gas is a `panic` with `outOfGas`. -/
  | exhausted
  /-- Invalid deployment identity or an unbacked gas credit. -/
  | invalid
  deriving DecidableEq

/-- A rollback discards *both* storage changes and pending publications. -/
structure World where
  /-- Newest binding first, scoped by the storage owner. -/
  cells : List ((Felt × Felt) × Felt) := []
  /-- Events and messages, combined in their original order. -/
  published : List (Felt × Request) := []
  deriving DecidableEq

/-- Unwritten cells have value zero. -/
def World.read (w : World) (address key : Felt) : Felt :=
  (w.cells.lookup (address, key)).getD 0

/-- Set the cell without changing the interpretation of any other address or key. -/
def World.write (w : World) (address key value : Felt) : World :=
  { w with cells := ((address, key), value) :: w.cells }

/-- The new version is visible to the current frame and calls it makes. -/
theorem World.read_write (w : World) (a k v : Felt) :
    (w.write a k v).read a k = v := by simp [write, read]

/-- Storage is isolated by the entire address and key pair. -/
theorem World.read_other (w : World) {a b k j : Felt} (v : Felt)
    (different : (a, k) ≠ (b, j)) : (w.write a k v).read b j = w.read b j := by
  have neq : ((b, j) == (a, k)) = false := by simpa using Ne.symm different
  simp [write, read, List.lookup, neq]

/-- Compute host results from the caller and current state. A read never takes a
proposed result as an input. -/
def World.service (w : World) (f : Frame) (r : Request) : World × List Felt :=
  let addr := f.target.address
  match r with
  | .read key => (w, [w.read addr key])
  | .write key value => (w.write addr key value, [])
  | .emit .. | .message .. => ({w with published := w.published ++ [(addr, r)]}, [])
  | .info => (w, [f.caller, addr])

/-- Relational postcondition of one successful syscall. In particular a write
specifies the resulting value of every address and key, independent of the
storage representation. -/
def Serviced (w : World) (f : Frame) (r : Request) (next : World) (reply : List Felt) : Prop :=
  let a := f.target.address
  match r with
  | .read k => next = w ∧ reply = [w.read a k]
  | .write k v => reply = [] ∧ next.published = w.published ∧
      ∀ b j, next.read b j = if (a,k) = (b,j) then v else w.read b j
  | .emit .. | .message .. => reply = [] ∧ next.cells = w.cells ∧
      next.published = w.published ++ [(a,r)]
  | .info => next = w ∧ reply = [f.caller, a]

/-- The local service interpreter meets its postcondition at any storage contents. -/
theorem World.service_sound (w : World) (f : Frame) (r : Request) :
    Serviced w f r (w.service f r).1 (w.service f r).2 := by
  cases r <;> simp [Serviced, service]
  refine ⟨rfl, ?_⟩
  intro b j
  split
  · rename_i eq
    rcases eq with ⟨rfl,rfl⟩
    exact read_write ..
  · rename_i ne
    exact read_other _ _ (by simpa using ne)

/-- The available wallet, outstanding reservation and irreversible expenditure. -/
structure Meter where
  /-- Usable now. -/
  available : Nat
  /-- Temporarily unavailable. -/
  held : Nat := 0
  /-- Paid for successful charges. -/
  spent : Nat := 0
  deriving DecidableEq

/-- Guest gas movements between host operations. -/
inductive Charge where
  /-- A permanent charge, including every successful host service. -/
  | burn (amount : Nat)
  /-- Withdraw a reservation. -/
  | reserve (amount : Nat)
  /-- Redeposit from an existing reservation. -/
  | release (amount : Nat)
  deriving DecidableEq

/-- An attempted reservation or charge can fail. A refund can never mint funds. -/
def Meter.adjust (m : Meter) : Charge → Option Meter
  | .burn n => if n ≤ m.available then
      some {m with available := m.available - n, spent := m.spent + n} else none
  | .reserve n => if n ≤ m.available then
      some {m with available := m.available - n, held := m.held + n} else none
  | .release n => if n ≤ m.held then
      some {m with available := m.available + n, held := m.held - n} else none

/-- All three accounts together reconstruct the original budget. -/
def Meter.total (m : Meter) : Nat := m.available + m.held + m.spent

/-- Arbitrary successful gas movements preserve the budget and never unspend gas. -/
theorem Meter.adjust_accounted {m n : Meter} {c : Charge} (h : m.adjust c = some n) :
    n.total = m.total ∧ m.spent ≤ n.spent := by
  cases c <;> simp only [adjust] at h <;> split at h <;> cases h <;> simp [total] <;> omega

/-- The program contains the actual method body at each call site. Proof that these
are the selected guest bodies belongs at the compiler and deployment boundary. -/
inductive Code where
  /-- End this frame with the given return values. -/
  | ret (data : List Felt)
  /-- Abort with revert data. -/
  | revert (data : List Felt)
  /-- A guest gas movement. -/
  | meter (change : Charge) (next : Code)
  /-- Service an operation and continue. -/
  | perform (request : Request) (next : Code)
  /-- Call with a new frame and an explicit policy on contract panic. -/
  | call (target : Target) (catchPanic : Bool) (child next : Code)

/-- Ordered trace of attempted execution, distinct from committed publications. -/
inductive Record where
  /-- A frame was entered with these exact arguments. -/
  | enter (frame : Frame)
  /-- A completed operation, response and both observed gas counters. -/
  | effect (frame : Frame) (request : Request) (reply : List Felt) (before after : Nat)
  /-- The child outcome remains visible even when a parent catches it. -/
  | leave (frame : Frame) (result : Exit)
  deriving DecidableEq

/-- Intermediate host state. -/
structure State where
  /-- Includes tentative writes in the active frame. -/
  world : World
  /-- Gas is shared across the call tree. -/
  gas : Meter
  /-- Chronological observations. -/
  trace : List Record := []
  deriving DecidableEq

/-- Complete result of a script. -/
structure Result where
  /-- Terminal case. -/
  status : Exit
  /-- Includes the host state, counters and attempted trace. -/
  state : State
  deriving DecidableEq

/-- A failed frame always restores the world at *its own* entry. -/
def Result.close (r : Result) (f : Frame) (prior : World) : Result :=
  let w := match r.status with | .returned _ => r.state.world | _ => prior
  {r with state := {r.state with world := w, trace := r.state.trace ++ [.leave f r.status]}}

/-- Enter a frame, including the caller derived by the interpreter. -/
def State.enter (s : State) (f : Frame) : State :=
  {s with trace := s.trace ++ [.enter f]}

/-- Only an ordinary contract panic may be caught. -/
def Exit.resume (status : Exit) (handle : Bool) : Bool :=
  match status with | .returned _ => true | .panic _ => handle | _ => false

/-- The tree is finite. A system call that cannot be paid changes nothing and costs nothing. The
scripts describe success paths, so a guest unwraps the failed reply and panics with its data. The
caller of that guest may catch the panic. An unpaid call may be caught by the frame that makes it.
Malformed evidence and an unpaid reservation cannot be caught. -/
def execute (deployed : Registry) (p : Code) (f : Frame) (s : State) : Result :=
  match p with
  | .ret data => ⟨.returned data, s⟩
  | .revert data => ⟨.panic data, s⟩
  | .meter change next =>
    match s.gas.adjust change with
    | none => ⟨match change with | .release _ => .invalid | _ => .exhausted, s⟩
    | some m => execute deployed next f {s with gas := m}
  | .perform op next =>
    match s.gas.adjust (.burn op.price) with
    | none => ⟨.panic [outOfGas], s⟩
    | some m =>
      let (w, data) := s.world.service f op
      let obs := Record.effect f op data s.gas.available m.available
      execute deployed next f ⟨w, m, s.trace ++ [obs]⟩
  | .call target handle child next =>
    if deployed target.address ≠ some target.classTag then ⟨.invalid, s⟩ else
    match s.gas.adjust (.burn callPrice) with
    | none => if handle then execute deployed next f s else ⟨.panic [outOfGas], s⟩
    | some m =>
      let inner : Frame := ⟨f.target.address, target⟩
      let body := execute deployed child inner ({s with gas := m}.enter inner)
      let done := body.close inner s.world
      if done.status.resume handle then execute deployed next f done.state else done

/-- An unpaid system call is an ordinary panic with the reason the 2.22.0 runner gives. No gas is
spent and no state changes. -/
theorem execute_unpaid (d : Registry) (op : Request) (next : Code) (f : Frame) (s : State)
    (short : s.gas.available < op.price) :
    execute d (.perform op next) f s = ⟨.panic [outOfGas], s⟩ := by
  simp [execute, Meter.adjust, Nat.not_le.mpr short]

/-- An unpaid call that the frame catches: it goes on with its state and gas unchanged. -/
theorem execute_unpaid_call (d : Registry) (t : Target) (child next : Code) (f : Frame) (s : State)
    (known : d t.address = some t.classTag) (short : s.gas.available < callPrice) :
    execute d (.call t true child next) f s = execute d next f s := by
  simp [execute, known, Meter.adjust, Nat.not_le.mpr short]

/-- Execute a complete transaction with a caller-supplied initial world and budget. -/
def run (deployed : Registry) (p : Code) (f : Frame) (w : World) (budget : Nat) : Result :=
  let s : State := ⟨w, ⟨budget, 0, 0⟩, []⟩
  if deployed f.target.address ≠ some f.target.classTag then ⟨.invalid, s⟩ else
  (execute deployed p f (s.enter f)).close f w

/-- Program-independent rollback, including publications and any successful descendants. -/
theorem Result.close_rollback (r : Result) (f : Frame) (w : World)
    (failed : ∀ data, r.status ≠ .returned data) : (r.close f w).state.world = w := by
  cases r with | mk status state => cases status <;> simp_all [close]

/-- Every unsuccessful transaction restores the input world exactly. -/
theorem rollback (d : Registry) (p : Code) (f : Frame) (w : World) (g : Nat)
    (failed : ∀ data, (run d p f w g).status ≠ .returned data) :
    (run d p f w g).state.world = w := by
  by_cases valid : d f.target.address = some f.target.classTag
  · simp only [run, valid, ne_eq, not_true_eq_false, ite_false] at *
    exact Result.close_rollback _ _ _ failed
  · simp [run, valid]

/-- Even nested execution, a caught panic or an early exit cannot fabricate
funds or reverse a permanent charge. -/
theorem execute_accounted (d : Registry) (p : Code) (f : Frame) (s : State) :
    (execute d p f s).state.gas.total = s.gas.total ∧
    s.gas.spent ≤ (execute d p f s).state.gas.spent := by
  induction p generalizing f s with
  | ret | revert => simp [execute]
  | meter change next ih =>
    simp only [execute]
    cases h : s.gas.adjust change with
    | none => exact ⟨rfl, Nat.le_refl _⟩
    | some m =>
      have first := Meter.adjust_accounted h
      have rest := ih f {s with gas := m}
      exact ⟨rest.1.trans first.1, Nat.le_trans first.2 rest.2⟩
  | perform op next ih =>
    simp only [execute]
    cases h : s.gas.adjust (.burn op.price) with
    | none => exact ⟨rfl, Nat.le_refl _⟩
    | some m =>
      have first := Meter.adjust_accounted h
      let (w, data) := s.world.service f op
      let obs := Record.effect f op data s.gas.available m.available
      have rest := ih f ⟨w, m, s.trace ++ [obs]⟩
      exact ⟨rest.1.trans first.1, Nat.le_trans first.2 rest.2⟩
  | call target handle child next inside rest =>
    simp only [execute]
    split
    · exact ⟨rfl, Nat.le_refl _⟩
    · cases h : s.gas.adjust (.burn callPrice) with
      | none =>
        dsimp only
        split
        · exact rest f s
        · exact ⟨rfl, Nat.le_refl _⟩
      | some m =>
        let inner : Frame := ⟨f.target.address, target⟩
        let paid := {s with gas := m}.enter inner
        let done := (execute d child inner paid).close inner s.world
        have fee := Meter.adjust_accounted h
        have first := inside inner paid
        have last := rest f done.state
        have total := first.1.trans fee.1
        have spent := Nat.le_trans fee.2 first.2
        dsimp only
        split
        · exact ⟨last.1.trans total, Nat.le_trans spent last.2⟩
        · exact ⟨total, spent⟩

/-- For every transaction and outcome, remaining, reserved and spent gas reconstruct the input. -/
theorem run_budget (d : Registry) (p : Code) (f : Frame) (w : World) (g : Nat) :
    (run d p f w g).state.gas.total = g := by
  unfold run
  split
  · rfl
  · exact (execute_accounted d p f (({ world := w, gas := ⟨g, 0, 0⟩ } : State).enter f)).1

/-- Entering a frame with the wrong class is a rejection at the root. -/
theorem class_binding (d : Registry) (p : Code) (f : Frame) (w : World) (g : Nat)
    (accepted : (run d p f w g).status ≠ .invalid) :
    d f.target.address = some f.target.classTag := by
  by_cases valid : d f.target.address = some f.target.classTag
  · exact valid
  · simp [run, valid] at accepted

/-- Committing a descendant preserves the publications at its entry.
Aborting that descendant removes exactly the tentative suffix. -/
theorem Result.close_preserves (r : Result) (f : Frame) (w : World)
    (ordered : w.published <+: r.state.world.published) :
    w.published <+: (r.close f w).state.world.published := by
  cases r with
  | mk status state =>
    cases status <;> first | exact ordered | exact List.prefix_refl _

/-- Arbitrarily nested execution never reorders or drops a preexisting event or message. -/
theorem execute_preserves (d : Registry) (p : Code) (f : Frame) (s : State) :
    s.world.published <+: (execute d p f s).state.world.published := by
  induction p generalizing f s with
  | ret | revert => exact List.prefix_refl _
  | meter change next ih =>
    simp only [execute]
    cases s.gas.adjust change with
    | none => exact List.prefix_refl _
    | some m => exact ih f {s with gas := m}
  | perform op next ih =>
    simp only [execute]
    cases s.gas.adjust (.burn op.price) with
    | none => exact List.prefix_refl _
    | some m =>
      let obs := Record.effect f op (s.world.service f op).2 s.gas.available m.available
      have ordered : s.world.published <+: (s.world.service f op).1.published := by
        cases op <;> simp [World.service, World.write]
      exact ordered.trans (ih f ⟨(s.world.service f op).1, m, s.trace ++ [obs]⟩)
  | call target handle child next inside rest =>
    simp only [execute]
    split
    · exact List.prefix_refl _
    · cases s.gas.adjust (.burn callPrice) with
      | none =>
        dsimp only
        split
        · exact rest f s
        · exact List.prefix_refl _
      | some m =>
        let inner : Frame := ⟨f.target.address, target⟩
        let paid := {s with gas := m}.enter inner
        let body := execute d child inner paid
        have first := body.close_preserves inner s.world (inside inner paid)
        dsimp only
        split
        · exact first.trans (rest f (body.close inner s.world).state)
        · exact first

/-- A transaction appends to the ordered publication stream or leaves it untouched. -/
theorem run_preserves (d : Registry) (p : Code) (f : Frame) (w : World) (g : Nat) :
    w.published <+: (run d p f w g).state.world.published := by
  unfold run
  split
  · exact List.prefix_refl _
  · let start := ({world := w, gas := ⟨g,0,0⟩} : State).enter f
    exact Result.close_preserves _ _ _ (execute_preserves d p f start)

end HairyCairoSpec.Host.V1
