import HairyCairoSpec.Air.Bridge
import HairyCairoSpec.Refine.Dynamic

/-!
# From one step to a run

`Casm.RunS` over field elements, and its lift to `Casm.Step`. The lift needs an invariant that gives
the conditions of `Step.to_casm` at every state. The invariant only has to be kept by `Casm.Step`,
because every earlier step is already known to be one (`RunS.to_casm`). `Air/Code.lean` supplies it for
checked code.
-/

namespace HairyCairoSpec.Air

open HairyCairoSpec.Casm (Registers decode)

/-- `n` allowed transitions, each from a state where `inside` holds. -/
inductive RunS (m : Memory) (inside : State → Prop) : Nat → State → State → Prop where
  /-- Stop here. -/
  | done (s : State) : RunS m inside 0 s s
  /-- One transition, then a run. -/
  | step {n : Nat} {s t u : State} : inside s → Step m s t → RunS m inside n t u →
      RunS m inside (n + 1) s u

variable {m : Memory}

/-- A trace meets an address, and then has a first arrival there, or it never does. -/
theorem RunS.meets {P : State → Prop} (halt : Felt) {n : Nat} {s t : State} (run : RunS m P n s t) :
    (∃ k u, k ≤ n ∧ u.pc = halt ∧ RunS m (fun x => x.pc ≠ halt) k s u ∧ RunS m P (n - k) u t) ∨
      (t.pc ≠ halt ∧ RunS m (fun x => x.pc ≠ halt) n s t) := by
  induction run with
  | done s =>
    by_cases here : s.pc = halt
    · exact .inl ⟨0, s, Nat.le_refl _, here, .done s, .done s⟩
    · exact .inr ⟨here, .done s⟩
  | @step n s v t p st rest ih =>
    by_cases here : s.pc = halt
    · exact .inl ⟨0, s, Nat.zero_le _, here, .done s, .step p st rest⟩
    · rcases ih with ⟨k, u, le, pc, first, tail⟩ | ⟨last, all⟩
      · exact .inl ⟨k + 1, u, Nat.succ_le_succ le, pc, .step here st first, by
          rwa [Nat.add_sub_add_right]⟩
      · exact .inr ⟨last, .step here st all⟩

/-- **First arrival.** The proof system gives a trace of fixed length. If it ends at `halt`, a part of it
is a run up to the first arrival there. What follows, such as padding or the code of a caller, does not
matter. -/
theorem RunS.arrives {P : State → Prop} {halt : Felt} {n : Nat} {s t : State}
    (run : RunS m P n s t) (last : t.pc = halt) :
    ∃ k u, k ≤ n ∧ u.pc = halt ∧ RunS m (fun x => x.pc ≠ halt) k s u ∧ RunS m P (n - k) u t :=
  (run.meets halt).resolve_right fun h => h.1 last

/-- A shorter prefix of a run. -/
theorem RunS.prefix {P : State → Prop} {n : Nat} {s t : State} (run : RunS m P n s t) :
    ∀ k, k ≤ n → ∃ u, RunS m P k s u ∧ RunS m P (n - k) u t := by
  induction run with
  | done s => intro k le; cases Nat.le_zero.mp le; exact ⟨s, .done s, .done s⟩
  | @step n s v t p st rest ih =>
    intro k le
    cases k with
    | zero => exact ⟨s, .done s, .step p st rest⟩
    | succ k =>
      obtain ⟨u, a, b⟩ := ih k (Nat.le_of_succ_le_succ le)
      exact ⟨u, .step p st a, by rwa [Nat.add_sub_add_right]⟩

/-- **The lift.** `Inv k` holds after `k` steps. If it gives the conditions of `Step.to_casm`, and
`Casm.Step` keeps it, then every allowed run of at most `N` steps is a run of `Casm.Step`. -/
theorem RunS.to_casm {allowed : State → Prop} {inside : Registers → Prop} {N : Nat}
    {Inv : Nat → Registers → Prop}
    (enter : ∀ {k s}, Inv k s → allowed (.of s) → inside s)
    (ready : ∀ {k s}, Inv k s → inside s →
      ∃ i, decode (m (State.of s).pc).val = some i ∧ Determined i ∧ Above m i s ∧ Near i s)
    (keep : ∀ {k s t}, k < N → Inv k s → inside s → Casm.Step m.lower s t → Inv (k + 1) t)
    {n : Nat} {a b : State} (run : RunS m allowed n a b) :
    ∀ {k : Nat} {s : Registers}, k + n ≤ N → State.of s = a → Inv k s →
      ∃ t, Casm.RunS m.lower inside n s t ∧ State.of t = b ∧ Inv (k + n) t := by
  induction run with
  | done a => exact fun {_ s} _ eq inv => ⟨s, .done s, eq, inv⟩
  | @step n a c b ok st _ ih =>
    intro k s le eq inv
    subst eq
    have here := enter inv ok
    obtain ⟨i, dec, det, above, near⟩ := ready inv here
    obtain ⟨u, cst, rfl⟩ := st.to_casm dec det above near
    obtain ⟨t, rest, eq, last⟩ := ih (k := k + 1) (by omega) rfl (keep (by omega) inv here cst)
    exact ⟨t, .step here cst rest, eq, by rwa [Nat.add_right_comm, Nat.add_assoc] at last⟩

/-- Every run of `Casm.Step` is allowed, without conditions. -/
theorem RunS.of_casm {mem : Casm.Memory} (le : mem.Le m.lower) {inside : Registers → Prop}
    {allowed : State → Prop} (enter : ∀ s, inside s → allowed (.of s)) {n : Nat} {s t : Registers}
    (run : Casm.RunS mem inside n s t) : RunS m allowed n (.of s) (.of t) := by
  induction run with
  | done s => exact .done _
  | step ok st _ ih => exact .step (enter _ ok) (.of_casm le st) ih

end HairyCairoSpec.Air
