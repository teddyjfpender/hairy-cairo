import HairyCairoSpec.Host.Supply

/-!
# Two-cell token storage

A layout supplies the storage base addresses for a bounded working set.
Only accessed keys need be present. Separation is local to a contract and
the listed paths. There is no global assumption about a hash function.
-/
namespace HairyCairoSpec.Host.Token.Cells

/-- A logical key before resolving an address in the contract. -/
inductive Slot where
  /-- Two limbs belonging to a holder. -/
  | balance (holder : Nat)
  /-- Two limbs indexed by owner and spender. -/
  | allowance (owner spender : Nat)
  deriving DecidableEq, Repr

/-- Storage base addresses restricted to the selected working set. -/
structure Layout where
  /-- Location of the low limb, scoped by the asset. -/
  base : Nat → Slot → Nat
  /-- Whether this path belongs to the working set. -/
  listed : Nat → Slot → Bool

/-- Distinct live paths must share neither the low nor the high cell. -/
def Layout.Separate (l : Layout) : Prop :=
  ∀ t a b, l.listed t a → l.listed t b → a ≠ b →
    l.base t a + 1 < l.base t b ∨ l.base t b + 1 < l.base t a

/-- Cell-level state and committed events. -/
structure State where
  /-- Memory by contract address and storage key. -/
  mem : Nat → Nat → Nat
  /-- Transfer and approval events in order. -/
  events : List Event

/-- Read both limbs from consecutive addresses. Unlisted paths project to zero. -/
def read (l : Layout) (s : State) (t : Nat) (k : Slot) : Nat :=
  let p := l.base t k
  if l.listed t k then s.mem t p + s.mem t (p + 1) * 2^128 else 0

/-- Project contract storage into the domain of the action semantics. -/
def view (l : Layout) (s : State) : Ledger :=
  ⟨fun t x => read l s t (.balance x), fun t x y => read l s t (.allowance x y), s.events⟩

/-- A single physical storage write. -/
def put (s : State) (t p n : Nat) : State :=
  {s with mem := fun u q => if u = t ∧ q = p then n else s.mem u q}

/-- Write the low limb first, then the high limb. -/
def write (l : Layout) (s : State) (t : Nat) (k : Slot) (n : Nat) : State :=
  let p := l.base t k
  put (put s t p (n % 2^128)) t (p + 1) (n / 2^128)

theorem frame (l : Layout) (s : State) (t : Nat) (k : Slot) (n u p : Nat)
    (far : u ≠ t ∨ (p ≠ l.base t k ∧ p ≠ l.base t k + 1)) :
    (write l s t k n).mem u p = s.mem u p := by
  simp only [write, put]
  split <;> first | rfl | omega | skip
  split <;> first | rfl | omega

theorem read_write {l : Layout} (sep : l.Separate) (s : State)
    (t : Nat) (k : Slot) (live : l.listed t k) (n u : Nat) (j : Slot) :
    read l (write l s t k n) u j = if u = t ∧ j = k then n else read l s u j := by
  by_cases et : u = t
  · subst u
    by_cases ej : j = k
    · subst j
      simp [read, write, put, live]
      <;> omega
    by_cases ok : l.listed t j
    · have far := sep t j k ok live ej
      simp only [read, ok, ite_true, ej, and_false, ite_false]
      rw [frame l s t k n t _ (Or.inr (by constructor <;> omega)),
          frame l s t k n t _ (Or.inr (by constructor <;> omega))]
    · simp [read,ok,ej]
  · simp [read, et, frame l s t k n u _ (.inl et)]

/-- Update both allowance cells before publishing the event. -/
def allow (l : Layout) (s : State) (t a c n : Nat) : State :=
  {write l s t (.allowance a c) n with events := s.events ++ [.approval t a c n]}

/-- The instruction stream is interpreted directly over pairs of cells. -/
def run (l : Layout) (s : State) : List Instr → Except Fault State
  | [] => .ok s
  | .check a b :: k => if a = 0 ∨ b = 0 then .error .zero else run l s k
  | .debit t a n :: k =>
    let old := read l s t (.balance a)
    if n > old then .error .funds else run l (write l s t (.balance a) (old - n)) k
  | .credit t b n :: k =>
    let next := read l s t (.balance b) + n
    if next < 2^256 then run l (write l s t (.balance b) next) k else .error .overflow
  | .set t a c n :: k => run l (allow l s t a c n) k
  | .spend t a c n :: k =>
    let old := read l s t (.allowance a c)
    if n > old then .error .denied else if old = unlimited then run l s k
    else run l (allow l s t a c (old - n)) k
  | .log t a b n :: k => run l {s with events := s.events ++ [.transfer t a b n]} k

/-- The key required to execute an instruction is present. -/
def live (l : Layout) : Instr → Prop
  | .debit t a _ | .credit t a _ => l.listed t (.balance a)
  | .set t a c _ | .spend t a c _ => l.listed t (.allowance a c)
  | _ => True

/-- Keep faults exact when projecting a machine result. -/
def project (l : Layout) : Except Fault State → Except Fault Ledger
  | .error f => .error f
  | .ok s => .ok (view l s)

private theorem balance_write {l : Layout} (sep : l.Separate) (s : State)
    (t x n : Nat) (h : l.listed t (.balance x)) :
    view l (write l s t (.balance x) n) = store (view l s) t x n := by
  simp only [view, store, Ledger.mk.injEq]
  refine ⟨?_, ?_, rfl⟩
  · funext u a
    simp [read_write sep s t _ h]
  · funext u a b
    simp [read_write sep s t _ h]

private theorem allowance_write {l : Layout} (sep : l.Separate) (s : State)
    (t x y n : Nat) (h : l.listed t (.allowance x y)) :
    view l (allow l s t x y n) = setAllowance (view l s) t x y n := by
  change {view l (write l s t (.allowance x y) n) with
           events := s.events ++ [Event.approval t x y n]} = _
  simp only [view, setAllowance, Ledger.mk.injEq]
  refine ⟨?_, ?_, trivial⟩
  · funext u a
    simp [read_write sep s t _ h]
  · funext u a b
    simp [read_write sep s t _ h]

/-- Every intermediate read sees the preceding writes, including aliased accounts. -/
theorem run_correct {l : Layout} (sep : l.Separate) (s : State) (code : List Instr)
    (cover : ∀ i ∈ code, live l i) :
    project l (run l s code) = exec (view l s) code := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih =>
    have h := cover i (.head _)
    have tail := fun j (mem : j ∈ rest) => cover j (.tail _ mem)
    cases i with
    | check =>
      simp only [exec, run]
      split
      · rfl
      · exact ih _ tail
    | debit t a n =>
      simp only [exec, run, show (view l s).balance t a = read l s t (.balance a) from rfl]
      split
      · rfl
      · rw [ih _ tail, balance_write sep _ _ _ _ h]
    | credit t b n =>
      simp only [exec, run, show (view l s).balance t b = read l s t (.balance b) from rfl]
      split
      · rw [ih _ tail, balance_write sep _ _ _ _ h]
      · rfl
    | set =>
      simp only [exec, run]
      rw [ih _ tail, allowance_write sep _ _ _ _ _ h]
    | spend t a c n =>
      simp only [exec, run, show (view l s).allowance t a c = read l s t (.allowance a c) from rfl]
      split
      · rfl
      · split
        · exact ih _ tail
        · rw [ih _ tail, allowance_write sep _ _ _ _ _ h]
    | log =>
      simp only [exec, run]
      rw [ih _ tail]
      rfl

/-- Link the cell machine to the independent simultaneous update law. -/
theorem call_correct {l : Layout} (sep : l.Separate) (s : State) (a : Action)
    (v : (view l s).Valid) (cover : ∀ i ∈ lower a, live l i) :
    project l (run l s (lower a)) = step (view l s) a :=
  (run_correct sep s _ cover).trans (lower_correct _ v a)

/-- Failure restores raw cells as well as the event prefix. -/
structure Result where
  /-- Committed storage and events. -/
  world : State
  /-- First failure of the batch. -/
  failure : Option Fault
  /-- Remaining budget. -/
  gas : Nat

/-- Apply the same fee schedule at block boundaries. -/
def execute (l : Layout) (prior : State) : List (Nat × List Instr) → State → Nat → Result
  | [], s, g => ⟨s, none, g⟩
  | (fee, code) :: rest, s, g =>
    if fee ≤ g then
      match run l s code with
      | .error f => ⟨prior, some f, g - fee⟩
      | .ok next => execute l prior rest next (g - fee)
    else ⟨prior, some .exhausted, g⟩

/-- The storage theorem requires explicit addresses for every possible call. -/
def Covers (l : Layout) (p : List (Nat × Action)) : Prop :=
  ∀ a ∈ p, ∀ i ∈ lower a.2, live l i

/-- Preserve the gas counter and exact failure, including at an interior call. -/
def observe (l : Layout) (r : Result) : Receipt := ⟨view l r.world, r.failure, r.gas⟩

theorem execute_correct {l : Layout} (sep : l.Separate) (prior s : State)
    (p : List (Nat × Action)) (g : Nat) (valid : (view l s).Valid) (cover : Covers l p) :
    observe l (execute l prior (compile p) s g) =
      batch step (view l prior) p (view l s) g := by
  induction p generalizing s g with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨fee,a⟩
    have eq := call_correct sep s a valid (cover _ (.head _))
    simp only [compile, List.map_cons, execute, batch]
    split
    · cases h : run l s (lower a) with
      | error f =>
        rw [h, project] at eq
        rw [← eq]
        rfl
      | ok next =>
        rw [h, project] at eq
        rw [← eq]
        exact ih next _ (valid_step valid _ eq.symm) (fun b hb => cover b (.tail _ hb))
    · rfl

theorem raw_rollback (l : Layout) (prior s : State) (p : List (Nat × List Instr)) (g : Nat)
    (h : (execute l prior p s g).failure ≠ none) :
    (execute l prior p s g).world = prior := by
  induction p generalizing s g with
  | nil => exact (h rfl).elim
  | cons a rest ih =>
    simp only [execute] at *
    split at h
    · rename_i ok
      rw [ite_eq_left ok]
      split at h
      · rfl
      · exact ih _ _ h
    · rename_i err
      rw [ite_eq_right err]

/-- Any fixed supply survives the sequence, for each asset separately.
This also applies to the two legs of every generated exchange. -/
theorem supply {l : Layout} (sep : l.Separate) (s : State) (p : List (Nat × Action))
    (g t total : Nat) (v : (view l s).Valid) (cover : Covers l p)
    (initial : Supply (view l s) t total) :
    Supply (observe l (execute l s (compile p) s g)).world t total := by
  rw [execute_correct sep s s p g v cover, ← batch_correct p _ _ v]
  exact supply_compiled v initial p g

/-- A wallet refusal has no storage side effects or charges. -/
def wallet (l : Layout) (s : State) (w : Wallet) (votes : List Nat)
    (calls : List (Nat × Request)) (g : Nat) : Result :=
  if w.allows votes then execute l s (compile (account w.address calls)) s g
  else ⟨s, some .denied, g⟩

theorem wallet_correct {l : Layout} (sep : l.Separate) (s : State) (w : Wallet)
    (votes : List Nat) (calls : List (Nat × Request)) (g : Nat) (v : (view l s).Valid)
    (cover : Covers l (account w.address calls)) :
    observe l (wallet l s w votes calls g) = invoke w votes calls (view l s) g := by
  rw [invoke_correct _ _ _ _ v, wallet]
  split
  · exact execute_correct sep _ _ _ _ v cover
  · rfl

end HairyCairoSpec.Host.Token.Cells
