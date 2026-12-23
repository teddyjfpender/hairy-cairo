import HairyCairoSpec.EndToEnd.Open
import HairyCairoSpec.Felt

/-!
# What a Cairo program shows

Requests, replies and outcomes of one invocation, by content. Pointers never appear: a reader
follows them first. Gas occurs in each request, in each reply and in the outcome, so it is
always compared exactly. Resources that a program cannot read are related per invocation and
per counter. See docs/spec/19-end-to-end.md, sections 19.2 to 19.4.
-/

namespace HairyCairoSpec.EndToEnd

variable {I C : Type}

/-! ## Outcomes -/

/-- How an invocation ended. Each case stays distinct in every theorem. -/
inductive Ending where
  /-- Normal return with exactly this data. -/
  | returned (data : List Felt)
  /-- Panic with exactly this data. -/
  | panicked (data : List Felt)
  /-- The host stopped the run for lack of gas. A failed `withdraw_gas` is not this case: the
  program sees it and goes on. -/
  | exhausted
  /-- The host turned the invocation away before its first step. -/
  | refused (reason : List Felt)
  /-- The source runs for ever. No accepted run can show it. -/
  | diverged
  /-- The final memory does not hold a result of the declared shape. -/
  | malformed
  deriving DecidableEq, Repr

/-- Endings that a proof can show and a block can include. -/
def Ending.Settled : Ending → Prop
  | .returned _ | .panicked _ | .exhausted | .refused _ => True
  | .diverged | .malformed => False

instance (e : Ending) : Decidable e.Settled := by
  cases e <;> unfold Ending.Settled <;> infer_instance

/-- An ending with the gas that is left. -/
structure Outcome where
  /-- How the invocation ended. -/
  ending : Ending
  /-- Gas returned to the caller. -/
  gas : Nat
  deriving DecidableEq, Repr

/-- The outcomes a certified program may have. -/
def Outcome.Settled (o : Outcome) : Prop := o.ending.Settled

/-! ## Requests and replies -/

/-- A Starknet system call. The selector is data, so a new system call needs no new case. -/
structure Request where
  /-- The selector word. -/
  selector : Felt
  /-- Gas handed to the host. For a contract call it bounds the budget of the callee. -/
  gas : Nat
  /-- Arguments, each as its list of cells. A span is given by its contents. -/
  args : List (List Felt)
  deriving DecidableEq, Repr

/-- The body of a reply. -/
inductive Answer where
  /-- Success, with each result as its list of cells. -/
  | done (data : List (List Felt))
  /-- Failure with revert data. The caller goes on. Cairo 2.22.0 reports a system call that
  runs out of gas in this way. -/
  | failed (reason : List Felt)
  /-- The record does not hold a reply: the flag is neither 0 nor 1, or a span is unreadable.
  Only the host contract rules this out. -/
  | garbled
  deriving DecidableEq, Repr

/-- A reply. -/
structure Reply where
  /-- Gas handed back. -/
  gas : Nat
  /-- Result. -/
  answer : Answer
  deriving DecidableEq, Repr

/-- What the host promises. `shape` describes the data of a successful reply after a history, and
`limit` bounds the length of revert data. Three clauses are fixed and cannot be relaxed or
strengthened by a profile: a reply never holds more gas than its request, a garbled reply never
occurs, and every request may fail. Without the first a metered loop need not end
(`Controls.endless`). Without a limit no memory could hold some replies
(`Controls.unlimited`). -/
def hosted (shape : I → Trace Request Reply → Request → List (List Felt) → Prop) (limit : Nat) :
    Interface I Request Reply where
  ok i h q r := r.gas ≤ q.gas ∧ match r.answer with
    | .done data => shape i h q data
    | .failed reason => reason.length ≤ limit
    | .garbled => False
  answer _ _ q := ⟨q.gas, .failed []⟩
  answer_ok _ _ q := ⟨Nat.le_refl q.gas, Nat.zero_le limit⟩

section Hosted

variable {shape : I → Trace Request Reply → Request → List (List Felt) → Prop} {limit : Nat}

/-- No profile can assume that a call succeeds. -/
theorem hosted_may_fail {i : I} {h : Trace Request Reply} {q : Request} {g : Nat}
    {reason : List Felt} (gas : g ≤ q.gas) (short : reason.length ≤ limit) :
    (hosted shape limit).ok i h q ⟨g, .failed reason⟩ := ⟨gas, short⟩

/-- In an allowed trace the host never creates gas. -/
theorem hosted_gas {i : I} : ∀ {t h : Trace Request Reply}, (hosted shape limit).Conforms i h t →
    ∀ x ∈ t, x.response.gas ≤ x.request.gas
  | [], _, _, _, m => (List.not_mem_nil m).elim
  | x :: t, _, c, y, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact c.1.1
    · exact hosted_gas c.2 y m

end Hosted

/-! ## Resources a program cannot read -/

/-- Uses of each counter, such as steps or one builtin. -/
abbrev Usage (C : Type) := C → Nat

/-- How a target counter relates to the source counter at the same invocation. -/
inductive Allowance where
  /-- Equal. -/
  | exact
  /-- At most the source count. A bound with slack is a larger printed source count. -/
  | atMost
  deriving DecidableEq, Repr

/-- The relation on one counter, target first. -/
def Allowance.Holds : Allowance → Nat → Nat → Prop
  | .exact, target, source => target = source
  | .atMost, target, source => target ≤ source

/-- The relation on all counters, target first. The verifier chooses `mode` for each entry point
through the invocation. -/
def within (mode : I → C → Allowance) (i : I) (target source : Usage C) : Prop :=
  ∀ c, (mode i c).Holds (target c) (source c)

theorem within_refl (mode : I → C → Allowance) (i : I) (u : Usage C) : within mode i u u := by
  intro c
  unfold Allowance.Holds
  split
  · rfl
  · exact Nat.le_refl _

/-- Needed to compose passes. -/
theorem within_trans {mode : I → C → Allowance} {i : I} {u v w : Usage C}
    (h : within mode i u v) (g : within mode i v w) : within mode i u w := by
  intro c
  have x := h c
  have y := g c
  cases eq : mode i c <;> simp only [eq, Allowance.Holds] at x y ⊢
  · exact x.trans y
  · exact Nat.le_trans x y

end HairyCairoSpec.EndToEnd
