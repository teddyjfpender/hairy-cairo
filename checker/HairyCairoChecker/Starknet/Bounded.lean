import HairyCairoChecker.Starknet.Thread
import HairyCairoSpec.Refine.RcExits
import HairyCairoSpec.Starknet.Reader

/-! # A bounded run makes few system calls

Pointers are field elements, so a chain of enough records comes back to its start, and a reader could
stop too early. No premise about the segment is needed to exclude this. Every logged call was
performed at some step of the machine, that step fixes the pointer, and the pointers of a short chain
are all different. So a run of `N` steps makes at most `(N + 1) * n` calls, for `n` statements
(`Linked.few`). -/

namespace HairyCairoChecker.V1.Starknet

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.Sierra (RunContext ExecSem)
open HairyCairoChecker.V1.Host (Traced Guard Inst)

/-- Sierra values. -/
local notation "Value" => HairyCairoSpec.Sierra.Value

/-! ## Logs under a change of the relations -/

section Logs

variable {P Q : Nat → Option PStmt} {g : Nat → Option Guard} {H : RunContext} {i : Nat}
  {V : Refine.Env Value} {vs : List Value} {L : List Inst}

/-- A logged execution is an execution. -/
theorem _root_.HairyCairoChecker.V1.Host.Traced.returns (t : Traced P g H i V vs L) : Returns P H i V vs := by
  induction t with
  | ret a b => exact .ret a b
  | invoke a b c d e f _ ih => exact .invoke a b c d e f ih
  | call a b _ d _ ih ih' => exact .call a b ih d ih'

/-- A strengthening of the program keeps the log. -/
theorem _root_.HairyCairoChecker.V1.Host.Traced.strengthen (ok : Strengthens P Q)
    (t : Traced P g H i V vs L) : Traced Q g H i V vs L := by
  induction t with
  | ret stmt args =>
    rcases ok _ with same | ⟨_, _, _, _, contra, _⟩
    · exact .ret (same.symm.trans stmt) args
    · rw [stmt] at contra; cases contra
  | invoke stmt args typed rel target len tail ih =>
    rcases ok _ with same | ⟨weak, strong, _, _, hw, hs, pre, proof⟩
    · exact .invoke (same.symm.trans stmt) args typed rel target len ih
    · rw [stmt] at hw
      cases hw
      exact .invoke hs args (by rw [← pre]; exact typed)
        (proof _ _ _ _ _ _ _ typed rel target len (.inl ⟨_, tail.returns⟩)) target len ih
  | call stmt args _ len _ first rest =>
    rcases ok _ with same | ⟨_, _, _, _, contra, _⟩
    · exact .call (same.symm.trans stmt) args first len rest
    · rw [stmt] at contra; cases contra

variable {A : Annot} {mem : Memory} {enabled : Bool} {base : Nat} {s₀ : Registers}

/-- Without the notes on where the run performs each invocation, the log is the same. -/
theorem _root_.HairyCairoChecker.V1.Host.Traced.unseen (t : Traced (A.seen mem enabled base s₀) g H i V vs L) :
    Traced A.stmt g H i V vs L := by
  induction t with
  | ret a b => exact .ret (Annot.seen_ret a) b
  | invoke stmt args typed rel target len _ ih =>
    obtain ⟨_, hs, rfl⟩ := Annot.seen_invoke stmt
    obtain ⟨m, u, _, _, _, _, _, _, _, _, _, arrives, -⟩ := rel.2
    exact .invoke hs args (typed.resolve_right fun no => no ⟨m, u, arrives⟩) rel.1 target len ih
  | call a b _ d _ ih ih' => exact .call (Annot.seen_call a) b ih d ih'

/-- Every logged invocation is performed at some step of the run. -/
theorem _root_.HairyCairoChecker.V1.Host.Traced.arrives (t : Traced (A.seen mem enabled base s₀) g H i V vs L) :
    ∀ x ∈ L, ∃ m u, A.Arrives mem enabled base s₀ x.1 m u x.2.2.1 := by
  intro x m
  obtain ⟨_, _, _, _, stmt, _, rel⟩ := t.logged x m
  obtain ⟨_, _, rfl⟩ := Annot.seen_invoke stmt
  obtain ⟨m, u, _, _, _, _, _, _, _, _, _, arrives, -⟩ := rel.2
  exact ⟨m, u, arrives⟩

end Logs

/-! ## Counting -/

/-- At most `B` different things have names below `B`. -/
private theorem pigeonhole {α : Type} {names : α → Nat → Prop} {xs : List α} {B : Nat} (nodup : xs.Nodup)
    (named : ∀ x ∈ xs, ∃ c < B, names x c) (one : ∀ x y c, names x c → names y c → x = y) :
    xs.length ≤ B := by
  classical
  let code : α → Nat := fun x => if h : ∃ c < B, names x c then h.choose else 0
  have spec : ∀ x ∈ xs, code x < B ∧ names x (code x) := by
    intro x m
    have h := named x m
    simp only [code, h, dite_true]
    exact h.choose_spec
  have distinct : (xs.map code).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (List.Pairwise.and_mem.mp nodup).imp fun ⟨a, b, ne⟩ same =>
      ne (one _ _ _ (spec _ a).2 (same ▸ (spec _ b).2))
  have := distinct.length_le_of_subset (l₂ := List.range B) fun c m => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp m
    exact List.mem_range.mpr (spec x hx).1
  simpa using this

variable {port : Port} {p q : Felt} {L : List Inst}

/-- The uses of the pointer in a log. -/
def uses (port : Port) (L : List Inst) : List Inst := L.filter fun x => (port x.1).isSome

/-- A use at the pointer `p`. -/
private def At (port : Port) (x : Inst) (p : Felt) : Prop := ∃ k, port x.1 = some k ∧ x.2.2.1[k]? = some [p]

/-- Each use advances the pointer by a few cells. -/
def Advances (port : Port) (L : List Inst) : Prop :=
  ∀ x ∈ L, ∀ k p q, port x.1 = some k → x.2.2.1[k]? = some [p] → x.2.2.2[k]? = some [q] →
    ∃ d, 0 < d ∧ d ≤ 2 ^ 6 ∧ q = p + Felt.ofNat' d

/-- The first `n` pointers of a chain, as distances from its start. -/
private theorem Linked.starts (h : Linked port p L q) : Advances port L → ∀ n ≤ (uses port L).length,
    ∃ ds : List Nat, ds.length = n ∧ ds.Pairwise (· < ·) ∧
      ∀ d ∈ ds, d ≤ 2 ^ 6 * n ∧ ∃ x ∈ L, At port x (p + Felt.ofNat' d) := by
  induction h with
  | nil => intro _ n le; exact ⟨[], by simpa [uses, eq_comm] using le, .nil, by simp⟩
  | @skip p q x L no _ ih =>
    intro adv n le
    obtain ⟨ds, len, order, all⟩ := ih (fun y m => adv y (List.mem_cons_of_mem _ m)) n
      (by simpa [uses, no] using le)
    exact ⟨ds, len, order, fun d m =>
      let ⟨a, y, hy, at_⟩ := all d m; ⟨a, y, List.mem_cons_of_mem _ hy, at_⟩⟩
  | @step p q r k x L on hp hq _ ih =>
    intro adv n le
    cases n with
    | zero => exact ⟨[], rfl, .nil, by simp⟩
    | succ n =>
      obtain ⟨c, pos, small, rfl⟩ := adv x List.mem_cons_self k p q on hp hq
      obtain ⟨ds, len, order, all⟩ := ih (fun y m => adv y (List.mem_cons_of_mem _ m)) n
        (by simpa [uses, on] using le)
      refine ⟨0 :: ds.map (c + ·), by simp [len], ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨?_, ?_⟩
        · intro d m
          obtain ⟨e, _, rfl⟩ := List.mem_map.mp m
          omega
        · rw [List.pairwise_map]
          exact order.imp fun h => Nat.add_lt_add_left h c
      · intro d m
        rcases List.mem_cons.mp m with rfl | m
        · refine ⟨Nat.zero_le _, x, List.mem_cons_self, k, on, ?_⟩
          rw [hp]
          congr 2
          apply Fin.ext
          rw [Felt.val_add, Felt.val_ofNat', Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt p.val_lt]
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp m
          obtain ⟨a, y, hy, at_⟩ := all e he
          refine ⟨by omega, y, List.mem_cons_of_mem _ hy, ?_⟩
          rwa [HairyCairoSpec.Starknet.add_offset] at at_

/-- **Few calls.** If every use in the chain is performed at one of the first `N` steps of a run, and
the program has `n` statements, there are at most `(N + 1) * n` uses. -/
theorem Linked.few {A : Annot} {mem : Memory} {enabled : Bool} {base N : Nat} {s₀ t : Registers}
    (h : Linked port p L q) (adv : Advances port L)
    (run : RunS mem (A.Live mem enabled base s₀.fp) N s₀ t) (stop : ¬ A.Live mem enabled base s₀.fp t)
    (arrives : ∀ x ∈ L, ∃ m u, A.Arrives mem enabled base s₀ x.1 m u x.2.2.1)
    (small : (N + 1) * A.n < 2 ^ 128) : (uses port L).length ≤ (N + 1) * A.n := by
  refine Nat.le_of_not_lt fun many => ?_
  obtain ⟨ds, len, order, all⟩ := h.starts adv ((N + 1) * A.n + 1) many
  have room : (2 : Nat) ^ 6 * 2 ^ 128 < PRIME := by rw [PRIME_eq]; decide
  let names : Nat → Nat → Prop := fun d c => d < PRIME ∧ ∃ x m u, At port x (p + Felt.ofNat' d) ∧
    A.Arrives mem enabled base s₀ x.1 m u x.2.2.1 ∧ c = m * A.n + x.1
  have := pigeonhole (names := names) (xs := ds) (B := (N + 1) * A.n)
    (order.imp fun lt => Nat.ne_of_lt lt) ?_ ?_
  · omega
  · intro d m
    obtain ⟨le, x, hx, at_⟩ := all d m
    obtain ⟨m, u, there⟩ := arrives x hx
    have before := run.live_stop stop there.1
    have lt := there.2.1
    refine ⟨m * A.n + x.1, ?_, by omega, x, m, u, at_, there, rfl⟩
    calc m * A.n + x.1 < m * A.n + A.n := by omega
      _ = (m + 1) * A.n := (Nat.succ_mul _ _).symm
      _ ≤ (N + 1) * A.n := Nat.mul_le_mul_right _ (by omega)
  · rintro d e c ⟨sd, x, m, u, ⟨k, on, hp⟩, ⟨r, lt, _, E, sem, args, brs, ins, hE, stmt, get, vals⟩, rfl⟩
      ⟨se, y, m', u', ⟨k', on', hp'⟩, ⟨r', lt', _, E', sem', args', brs', ins', hE', stmt', get', vals'⟩, eq⟩
    have pos : 0 < A.n := Nat.lt_of_le_of_lt (Nat.zero_le _) lt
    have site : x.1 = y.1 := by
      have := congrArg (· % A.n) eq
      simpa [Nat.mul_add_mod_of_lt, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt lt', Nat.add_comm] using this
    have step : m = m' := by
      rw [site] at eq
      exact Nat.eq_of_mul_eq_mul_right pos (Nat.add_right_cancel eq)
    subst step
    cases Run.det r.toRun r'.toRun
    rw [← site] at hE' stmt' on'
    cases hE.symm.trans hE'
    cases stmt.symm.trans stmt'
    cases get.symm.trans get'
    cases on.symm.trans on'
    rw [vals] at vals'
    rw [← Option.some.inj vals', hp] at hp'
    simp only [Option.some.injEq, List.cons.injEq, and_true] at hp'
    have := congrArg (fun z => (z - p).val) hp'
    simpa only [HairyCairoSpec.Starknet.add_distance sd, HairyCairoSpec.Starknet.add_distance se] using this

end HairyCairoChecker.V1.Starknet
