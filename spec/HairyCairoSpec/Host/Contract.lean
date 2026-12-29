import HairyCairoSpec.Source.Contract
import HairyCairoSpec.Host.Semantics

/-! # A law of a contract, along a history

A consumer supplies the application law separately from the program.
The history result includes failed calls. Progress is an obligation on the
meaning of the code, independent of the law or witness provider.
-/

namespace HairyCairoSpec.Host.Contract
open Source V1

/-- A property about a stateful dispatcher, with explicit initialization.
A request may include a caller, selector, raw calldata, gas and host policy. -/
structure Law (S Q R : Type) where
  /-- Public identifier of this property. -/
  name : String
  /-- Initial states, including the constructor result. -/
  initial : S → Prop
  /-- Property required between calls. -/
  invariant : S → Prop
  /-- Domain of the named postcondition only. -/
  requires : S → Q → Prop
  /-- Includes all observed effects and failure results. -/
  ensures : S → Q → R → Prop
  /-- Next state, after any rollback and transaction accounting. -/
  commit : R → S

variable {S Q R A B C : Type} {law : Law S Q R}
  {src : Semantics A (S × Q) R} {mid : Semantics B (S × Q) R}
  {dst : Semantics C (S × Q) R} {a : A} {b : B} {c : C}

/-- Invariant preservation applies to every request even outside the
precondition. The domain must include a reachable starting example. -/
structure Verified (l : Law S Q R) (sem : Semantics A (S × Q) R) (p : A) : Prop where
  /-- Every request has an honest outcome and no stuck honest execution. -/
  progress : Defined sem p
  /-- At least one application of the specification is possible. -/
  witness : ∃ s q, l.initial s ∧ l.requires s q
  /-- Constructor establishes the invariant. -/
  init : ∀ s, l.initial s → l.invariant s
  /-- Every witness, including one chosen by the prover, satisfies the law. -/
  step : ∀ s q r, l.invariant s → sem.possible p (s,q) r →
    l.invariant (l.commit r) ∧ (l.requires s q → l.ensures s q r)

/-- Only matching translations can be composed. No assumption that a
successful compiler run is a proof of either translation. -/
theorem Verified.compile (h : Verified law src a)
    (front : Preserves src mid a b) (back : Preserves mid dst b c) :
    Verified law dst c :=
  ⟨back.target, h.witness, h.init,
   fun s q r inv ok => h.step s q r inv ((front.trans back).reflect _ _ ok)⟩

/-- A history retains intermediate results, including panics. -/
inductive History (l : Law S Q R) (sem : Semantics A (S × Q) R) (p : A) :
    S → List (Q × R) → S → Prop where
  /-- Empty sequence. -/
  | nil (s) : History l sem p s [] s
  /-- Thread the committed state only. -/
  | cons {s q r rest t} (run : sem.possible p (s,q) r)
      (later : History l sem p (l.commit r) rest t) :
      History l sem p s ((q,r) :: rest) t

/-- Check a postcondition in the correct prestate for each entry. -/
def AllSteps (l : Law S Q R) (s : S) : List (Q × R) → Prop
  | [] => True
  | (q,r) :: rest => (l.requires s q → l.ensures s q r) ∧ AllSteps l (l.commit r) rest

/-- Preservation and postconditions along every finite history. -/
theorem Verified.history (h : Verified law src a) {s t : S} {calls : List (Q × R)}
    (ok : History law src a s calls t) (inv : law.invariant s) :
    law.invariant t ∧ AllSteps law s calls := by
  induction ok with
  | nil => exact ⟨inv, trivial⟩
  | cons run _ ih =>
    obtain ⟨next, post⟩ := h.step _ _ _ inv run
    obtain ⟨last, rest⟩ := ih next
    exact ⟨last, post, rest⟩

/-- Any sequence of requests has an honest history, without first supplying
the desired final state or assuming a successful return. -/
theorem Verified.exists_history (h : Verified law src a) (s : S) (requests : List Q) :
    ∃ calls t, History law src a s calls t ∧ calls.map Prod.fst = requests := by
  induction requests generalizing s with
  | nil => exact ⟨[], s, .nil s, rfl⟩
  | cons q rest ih =>
    obtain ⟨r, ok⟩ := h.progress.total (s,q)
    obtain ⟨calls, t, steps, names⟩ := ih (law.commit r)
    exact ⟨(q,r) :: calls, t, .cons (src.honest_possible ok) steps, by simp [names]⟩

/-- Turn a total executable dispatcher into semantics with no stuck paths. -/
def executable (run : A → S → Q → R) : Semantics A (S × Q) R where
  admissible _ := True
  possible p i r := run p i.1 i.2 = r
  honest p i r := some (run p i.1 i.2) = r
  honest_possible h := Option.some.inj h

/-- Complete hot-path observations for a local call. -/
structure Request where
  /-- Includes class, caller, entry and calldata. -/
  frame : Frame
  /-- Initial budget. -/
  gas : Nat

/-- A local dispatcher may vary with both calldata and the initial world. -/
abbrev Dispatcher := World → Frame → Code

/-- The finite V1 host has independent gas and rollback laws for every dispatcher. -/
def localLaw : Law World Request Result where
  name := "atomic-call"
  initial _ := True
  invariant _ := True
  requires _ _ := True
  ensures s q r := r.state.gas.total = q.gas ∧
    ((∀ data, r.status ≠ .returned data) → r.state.world = s)
  commit r := r.state.world

/-- Use the actual local interpreter, including caught and propagated failures. -/
def localRun (d : Registry) (p : Dispatcher) (s : World) (q : Request) :=
  V1.run d (p s q.frame) q.frame s q.gas

/-- An unconditional instance of the history theorem for all local V1 call trees. -/
theorem atomic (d : Registry) (p : Dispatcher) : Verified localLaw (executable (localRun d)) p := by
  let q : Request := ⟨⟨0,⟨0,0,0,[]⟩⟩,0⟩
  refine ⟨⟨⟨({},q)⟩, trivial, fun _ => ⟨_,rfl⟩, fun _ h => ?_⟩,
    ⟨{},q,trivial,trivial⟩, fun _ _ => trivial, ?_⟩
  · cases h
  · intro s x r _ hr
    change localRun d p s x = r at hr
    subst r
    exact ⟨trivial, fun _ => ⟨run_budget .., rollback d (p s x.frame) x.frame s x.gas⟩⟩

/-- No instruction in this finite call tree, including any callback, is
authorised to write a selected storage cell. The owner changes at each call. -/
def Protects (a k owner : Felt) : Code → Prop
  | .ret _ | .revert _ => True
  | .meter _ next => Protects a k owner next
  | .perform op next =>
    (∀ v, op = .write k v → owner ≠ a) ∧ Protects a k owner next
  | .call target _ body next =>
    Protects a k target.address body ∧ Protects a k owner next

private theorem closed_read (r : Result) (f : Frame) (w : World) (a k : Felt)
    (eq : r.state.world.read a k = w.read a k) :
    (r.close f w).state.world.read a k = w.read a k := by
  cases r with
  | mk status state => cases status <;> first | rfl | exact eq

private theorem execute_read (d : Registry) (p : Code) (f : Frame) (s : State)
    (a k : Felt) (safe : Protects a k f.target.address p) :
    (execute d p f s).state.world.read a k = s.world.read a k := by
  induction p generalizing f s with
  | ret | revert => rfl
  | meter delta next ih =>
    simp only [execute]
    cases s.gas.adjust delta with
    | none => rfl
    | some m => exact ih f {s with gas := m} safe
  | perform op next ih =>
    obtain ⟨outside,later⟩ := safe
    simp only [execute]
    cases s.gas.adjust (.burn op.price) with
    | none => rfl
    | some m =>
      let obs := Record.effect f op (s.world.service f op).2 s.gas.available m.available
      have same : (s.world.service f op).1.read a k = s.world.read a k := by
        cases op with
        | write j v =>
          apply World.read_other
          intro eq
          have own := congrArg Prod.fst eq
          have key : j = k := congrArg Prod.snd eq
          subst j
          exact outside v rfl own
        | _ => rfl
      exact (ih f ⟨(s.world.service f op).1,m,s.trace ++ [obs]⟩ later).trans same
  | call target handle child next inside rest =>
    obtain ⟨innerSafe,outerSafe⟩ := safe
    simp only [execute]
    split
    · rfl
    · cases s.gas.adjust (.burn callPrice) with
      | none =>
        -- Nothing changed yet. A frame that handles the failure goes on.
        dsimp only
        split
        · exact rest f s outerSafe
        · rfl
      | some m =>
        let inner : Frame := ⟨f.target.address,target⟩
        let paid := {s with gas := m}.enter inner
        let body := execute d child inner paid
        have first := closed_read body inner s.world a k (inside inner paid innerSafe)
        dsimp only
        split
        · exact (rest f (body.close inner s.world).state outerSafe).trans first
        · exact first

/-- Frame rule for every cell outside the write set of the entire call
tree. Holds on success, caught failure, propagated failure and exhaustion. -/
theorem untouched (d : Registry) (p : Code) (f : Frame) (w : World) (g : Nat)
    (a k : Felt) (safe : Protects a k f.target.address p) :
    (run d p f w g).state.world.read a k = w.read a k := by
  unfold run
  split
  · rfl
  · let start := ({world := w, gas := ⟨g,0,0⟩} : State).enter f
    exact closed_read _ _ _ _ _ (execute_read d p f start a k safe)

end HairyCairoSpec.Host.Contract
