import HairyCairoChecker.Trust.Provenance
import HairyCairoChecker.SierraCasm.RcSound
import HairyCairoSpec.Trust.Host
import HairyCairoSpec.Trust.Runtime

/-! # Runner and host contracts for the checked Sierra program

Opt-in contracts of `HairyCairoSpec.Trust.Host` and
`HairyCairoSpec.Trust.Runtime` close the indexed obligations
`runtime_return`, `external_system`, `external_cheatcode`, `external_random`,
`external_arena`, `external_squash`, `runtime_table`,
and, at exported word producers, `deferred` and `external_boxed_guarantee`. As for the AIR contracts, rows are computed by
evaluating Boolean tests over the accepted report, no per-site proof term is
produced, and the release gate counts a row only under the explicit
`--assume` policy. `external_dictionary` has **no** contract row: a
per-access history premise does not imply consistency across accesses of
one dictionary (each access could pick its own history), so the scope stays
open until each access is linked to the arena segment later squashed.

* `starknet_os.program_tail` (`program_tail_discharged`). The certified
  image does **not** bind the runtime RET: `Automatic.Run.loaded` loads only
  `c.bytecode`, and a runtime helper is placed exactly at the end of it
  (`RetSite.placed … .runtime`, `k = ws.length`). Under `ProgramTail`, the
  helper's return address is an admitted program counter of a run with
  helpers enabled (`programPc mem true …`) and holds the loaded RET, which is
  what the backend theorem (`check_sound`, whose trace is `∃ enabled`) and
  the helper proof (`helperPc`) need there.
* `starknet_os.syscall_io`, `host.cheatcode` (`host_discharged`).
  `guard_lift` proves, by induction on `Returns`, that every returning
  execution of `strictMeaning` (the semantics of `check_sound`) records a
  finite log of the host invocations it performed, each with its actual
  inputs and outputs, and is an execution of `hostMeaning` once those logged
  invocations are answered by the host. The contracts therefore only ever
  constrain requests the run made. In `hostMeaning` each syscall site
  additionally satisfies `SyscallIo`, and each cheatcode site
  `CheatcodeAnswered`.
* `runtime.ec_init_alloc` (`host_discharged`, `EcHolds`). The contract is
  about all boxes of a run together, so it is not a per-site guard. `Traced`
  records the **exact** log of a run's `ec_state_init` invocations (none
  omitted, in execution order); `ec_init_holds` proves each logged
  invocation returned an on-curve point stored at its box and that, under
  `EcInitAlloc` for exactly those boxes (`ecBoxes`), any two different
  invocations returned disjoint boxes below `2^64`.
* `runtime.segment_arena`, `runtime.dict_squash`, `runtime.builtin_costs`
  (`host_discharged`, `HairyCairoSpec.Trust.Runtime`). The same guarded lift
  strengthens each `felt252_dict_new`, `felt252_dict_squash` and
  `get_builtin_costs` site with its contract on that record's actual inputs
  and outputs. The per-site consequences are `guarded_dict_new`
  (`Allocation.fresh`), `guarded_squash` (`dict_squash_correct`, given the
  range-check interval and the counter bound, which stay in their own
  scopes) and `guarded_prices`.
* `host.returned_block` (`returned_discharged`). At an exported word
  producer, the `deferred` and `external_boxed_guarantee` obligations are
  closed by `check_settles`: a returning run whose direct recipient checks
  the returned block (`ReturnedBlock`, needed only from a tracked entry) is
  an execution of `arithmeticMeaning`, where the producer has the canonical
  word relation.

Executions that end at an ill-typed invocation are not lifted. Syscall gas,
squash gas, priced withdrawals and refunds are not part of any contract
here: the gas composition (`Gas/Compose.lean`) names its own contracts.
-/

namespace HairyCairoChecker.V1.Host

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Trust
open HairyCairoSpec.Sierra (Heap RunContext LibfuncSem ExecSem SystemCall syscallFrame)
open HairyCairoChecker.V1

/-- Sierra values. -/
local notation "Value" => HairyCairoSpec.Sierra.Value

/-! ## Identifiers -/

/-- A runner or host contract. -/
inductive HostId where
  /-- The runner's RET after the bytecode. -/
  | program_tail
  /-- Syscall flag and data, gas free. -/
  | syscall_io
  /-- Freshness of `ec_state_init` boxes. -/
  | ec_init_alloc
  /-- The test host's cheatcode replies. -/
  | cheatcode
  /-- Arena counters, and shared starts only for empty segments, at a dictionary allocation. -/
  | segment_arena
  /-- Registered segment and canonical pointers at a squash. -/
  | dict_squash
  /-- The runner's price table and its bound. -/
  | builtin_costs
  /-- The external recipient checks a returned word block. -/
  | returned_block
  deriving DecidableEq, Repr

/-- Public identifier of a host contract. -/
def HostId.label : HostId → String
  | .program_tail => "starknet_os.program_tail"
  | .syscall_io => "starknet_os.syscall_io"
  | .ec_init_alloc => "runtime.ec_init_alloc"
  | .cheatcode => "host.cheatcode"
  | .segment_arena => "runtime.segment_arena"
  | .dict_squash => "runtime.dict_squash"
  | .builtin_costs => "runtime.builtin_costs"
  | .returned_block => "host.returned_block"

theorem HostId.label_injective {a b : HostId} (h : a.label = b.label) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [HostId.label] at h)

/-- The obligation each guard identifier may close. `returned_block` also
closes `deferred` at the same statement (`returnedAt`). -/
def HostId.scope : HostId → ProofScope
  | .program_tail => .runtime_return
  | .syscall_io => .external_system
  | .ec_init_alloc => .external_random
  | .cheatcode => .external_cheatcode
  | .segment_arena => .external_arena
  | .dict_squash => .external_squash
  | .builtin_costs => .runtime_table
  | .returned_block => .external_boxed_guarantee

/-- The theorem cited for the rows of each identifier. -/
def HostId.theoremName : HostId → String
  | .program_tail => "HairyCairoChecker.V1.Host.program_tail_discharged"
  | .returned_block => "HairyCairoChecker.V1.Host.returned_discharged"
  | _ => "HairyCairoChecker.V1.Host.host_discharged"

/-- Every identifier, in report order. -/
def HostId.all : List HostId :=
  [.program_tail, .syscall_io, .ec_init_alloc, .cheatcode, .segment_arena, .dict_squash,
    .builtin_costs, .returned_block]

/-! ## `starknet_os.program_tail` -/

/-- Evaluated test: statement `i` calls a runtime helper placed exactly at
the end of the loaded bytecode. -/
def footerB (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (i : Nat) : Bool :=
  match instAt p c cert md i with
  | some (op, _, _) =>
    match op.helper with
    | some site => site.kind == .runtime && site.placed cert.codeSize (pcOfCert cert i) c.bytecode.toList
    | none => false
  | none => false

/-- What a `starknet_os.program_tail` row asserts at statement `i`. -/
def FooterHolds (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (i : Nat) : Prop :=
  ∃ op args brs site, instAt p c cert md i = some (op, args, brs) ∧ op.helper = some site ∧
    site.kind = .runtime ∧ pcOfCert cert i + site.delta = c.bytecode.toList.length ∧
    ∀ (mem : Casm.Memory) (base n : Nat), n ≤ c.bytecode.toList.length →
      ProgramTail mem base c.bytecode.toList →
      programPc mem true base n (base + c.bytecode.toList.length) (base + pcOfCert cert i + site.delta) ∧
      Casm.Loaded mem (base + pcOfCert cert i + site.delta) retInstr.words

theorem footerB_sound {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {i : Nat}
    (h : footerB p c cert md i = true) : FooterHolds p c cert md i := by
  unfold footerB at h
  split at h
  · rename_i op args brs inst
    split at h
    · rename_i site hs
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨kind, placed⟩ := h
      obtain ⟨k, kd⟩ := site
      obtain rfl : kd = .runtime := kind
      simp only [RetSite.placed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at placed
      obtain ⟨⟨-, -⟩, at_end⟩ := placed
      refine ⟨op, args, brs, ⟨k, .runtime⟩, inst, hs, rfl, at_end, ?_⟩
      intro mem base n le tail
      have addr : base + pcOfCert cert i + k = base + c.bytecode.toList.length := by
        omega
      rw [addr]
      exact ⟨Or.inr ⟨rfl, by omega, Nat.le_refl _, tail⟩, tail⟩
    · cases h
  · cases h

/-- **`program_tail_discharged`.** A `runtime_return` obligation whose
helper is the runtime footer: under `ProgramTail`, the helper's RET address
is an admitted program counter with helpers enabled and holds the RET. -/
theorem program_tail_discharged {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    {i : Nat} (used : (i, ProofScope.runtime_return) ∈ r.uses) (h : footerB p c cert md i = true) :
    (i, ProofScope.runtime_return) ∈ r.uses ∧ FooterHolds p c cert md i :=
  ⟨used, footerB_sound h⟩

/-- **One premise, two scopes.** The id `starknet_os.program_tail` closes `runtime_return`
rows from `ProgramTail` and, together with `air.range_check`, `range_check` rows from
`RcTail` (`check_rc`). For an artifact that calls the word after its bytecode the two
statements are equivalent, so the second scope adds no assumption. -/
theorem rcTail_iff_programTail {r : Report} {c : Casm} {mem : Casm.Memory} {base : Nat}
    (need : r.rcTail = true) : RcTail r c mem base ↔ ProgramTail mem base c.bytecode.toList := by
  simp [RcTail, ProgramTail, need]

/-- `ProgramTail` gives the premise of `check_rc` for every artifact. -/
theorem rcTail_of_programTail {r : Report} {c : Casm} {mem : Casm.Memory} {base : Nat}
    (tail : ProgramTail mem base c.bytecode.toList) : RcTail r c mem base := fun need =>
  (rcTail_iff_programTail need).mpr tail need

/-! ## A generic guarded lift -/

/-- A site guard: a Prop over the run context, branch, inputs and outputs. -/
abbrev Guard := RunContext → Nat → List Value → List Value → Prop

/-- A relation strengthened by a guard; branches and typing unchanged. -/
def guardSem (sem : ExecSem) (G : Guard) : ExecSem := fun ctx =>
  { branches := (sem ctx).branches
    pre := (sem ctx).pre
    rel := fun b vs ws => (sem ctx).rel b vs ws ∧ G ctx b vs ws }

/-- `P` with every guarded invocation strengthened. -/
def guardP (P : Nat → Option PStmt) (g : Nat → Option Guard) (i : Nat) : Option PStmt :=
  match P i, g i with
  | some (.invoke sem args brs), some G => some (.invoke (guardSem sem G) args brs)
  | q, _ => q

/-- A logged invocation: statement, branch, inputs, outputs. -/
abbrev Inst := Nat × Nat × List Value × List Value

/-- A log entry is a real guarded invocation of `P` with its actual relation. -/
def Logged (P : Nat → Option PStmt) (g : Nat → Option Guard) (H : RunContext) (x : Inst) : Prop :=
  ∃ sem args brs G, P x.1 = some (.invoke sem args brs) ∧ g x.1 = some G ∧
    (sem H).rel x.2.1 x.2.2.1 x.2.2.2

/-- Every logged invocation satisfies its guard. -/
def Answered (g : Nat → Option Guard) (H : RunContext) (L : List Inst) : Prop :=
  ∀ x ∈ L, ∀ G, g x.1 = some G → G H x.2.1 x.2.2.1 x.2.2.2

private theorem guardP_invoke {P : Nat → Option PStmt} {g : Nat → Option Guard} {i : Nat}
    {sem : ExecSem} {args : List Nat} {brs : List (Nat × List Nat)} {G : Guard}
    (h : P i = some (.invoke sem args brs)) (hg : g i = some G) :
    guardP P g i = some (.invoke (guardSem sem G) args brs) := by
  simp [guardP, h, hg]

private theorem guardP_none {P : Nat → Option PStmt} {g : Nat → Option Guard} {i : Nat}
    (hg : g i = none) : guardP P g i = P i := by
  unfold guardP
  split <;> simp_all

private theorem guardP_ret {P : Nat → Option PStmt} {g : Nat → Option Guard} {i : Nat}
    {args : List Nat} (h : P i = some (.ret args)) : guardP P g i = P i := by
  unfold guardP
  split <;> simp_all

private theorem guardP_call {P : Nat → Option PStmt} {g : Nat → Option Guard} {i : Nat}
    {e : Nat} {ps args xs : List Nat} (h : P i = some (.call e ps args xs)) : guardP P g i = P i := by
  unfold guardP
  split <;> simp_all

/-- **Guarded lift.** Every returning execution records the guarded
invocations it performed and is an execution of `guardP P g` once they are
answered. -/
theorem guard_lift {P : Nat → Option PStmt} {g : Nat → Option Guard} {H : RunContext} {i : Nat}
    {V : Refine.Env Value} {vs : List Value} (run : Returns P H i V vs) :
    ∃ L : List Inst, (∀ x ∈ L, Logged P g H x) ∧ (Answered g H L → Returns (guardP P g) H i V vs) := by
  induction run with
  | ret stmt get =>
    exact ⟨[], by simp, fun _ => .ret (by rw [guardP_ret stmt]; exact stmt) get⟩
  | @invoke i V sem args brs b vals outs t xs vs stmt get typed rel target len tail ih =>
    obtain ⟨L, logged, run⟩ := ih
    cases hg : g i with
    | none =>
      exact ⟨L, logged, fun ans => .invoke (by rw [guardP_none hg]; exact stmt) get typed rel target len
        (run ans)⟩
    | some G =>
      refine ⟨(i, b, vals, outs) :: L, ?_, fun ans => ?_⟩
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨sem, args, brs, G, stmt, hg, rel⟩
        · exact logged x mem
      · have here := ans (i, b, vals, outs) List.mem_cons_self G hg
        exact .invoke (sem := guardSem sem G) (guardP_invoke stmt hg) get typed ⟨rel, here⟩ target len
          (run fun x m => ans x (List.mem_cons_of_mem _ m))
  | @call i V e ps args xs vals rets vs stmt get first len rest ih₁ ih₂ =>
    obtain ⟨L₁, l₁, r₁⟩ := ih₁
    obtain ⟨L₂, l₂, r₂⟩ := ih₂
    refine ⟨L₁ ++ L₂, fun x m => ?_, fun ans => ?_⟩
    · rcases List.mem_append.mp m with m | m
      · exact l₁ x m
      · exact l₂ x m
    · exact .call (by rw [guardP_call stmt]; exact stmt) get
        (r₁ fun x m => ans x (List.mem_append_left _ m)) len
        (r₂ fun x m => ans x (List.mem_append_right _ m))

/-! ## Exact invocation logs -/

/-- An execution together with the **exact** list of its guarded
invocations, in execution order: an invocation at statement `i` enters the
log iff `g i` is a guard, with its actual branch, inputs and outputs. -/
inductive Traced (P : Nat → Option PStmt) (g : Nat → Option Guard) (H : RunContext) :
    Nat → Refine.Env Value → List Value → List Inst → Prop where
  /-- `return(args)`: nothing is logged. -/
  | ret {i : Nat} {V : Refine.Env Value} {args : List Nat} {vs : List Value} :
      P i = some (.ret args) → V.get args = some vs → Traced P g H i V vs []
  /-- An invocation, logged iff its statement is guarded, then the rest. -/
  | invoke {i : Nat} {V : Refine.Env Value} {sem : ExecSem} {args : List Nat}
      {brs : List (Nat × List Nat)} {b : Nat} {vals outs : List Value} {t : Nat}
      {xs : List Nat} {vs : List Value} {L : List Inst} :
      P i = some (.invoke sem args brs) → V.get args = some vals → (sem H).pre vals →
      (sem H).rel b vals outs → brs[b]? = some (t, xs) → outs.length = xs.length →
      Traced P g H t ((V.drop args).setAll xs outs) vs L →
      Traced P g H i V vs ((if (g i).isSome then [(i, b, vals, outs)] else []) ++ L)
  /-- A call: the callee's log, then the caller's. -/
  | call {i : Nat} {V : Refine.Env Value} {entry : Nat} {ps args xs : List Nat}
      {vals rets : List Value} {vs : List Value} {L₁ L₂ : List Inst} :
      P i = some (.call entry ps args xs) → V.get args = some vals →
      Traced P g H entry (Refine.Env.ofList ps vals) rets L₁ → rets.length = xs.length →
      Traced P g H (i + 1) ((V.drop args).setAll xs rets) vs L₂ → Traced P g H i V vs (L₁ ++ L₂)

/-- Every returning execution has its exact log. -/
theorem traced_of_returns {P : Nat → Option PStmt} {g : Nat → Option Guard} {H : RunContext}
    {i : Nat} {V : Refine.Env Value} {vs : List Value} (run : Returns P H i V vs) :
    ∃ L, Traced P g H i V vs L := by
  induction run with
  | ret stmt get => exact ⟨[], .ret stmt get⟩
  | invoke stmt get typed rel target len _ ih =>
    obtain ⟨L, t⟩ := ih
    exact ⟨_, .invoke stmt get typed rel target len t⟩
  | call stmt get _ len _ ih₁ ih₂ =>
    obtain ⟨L₁, t₁⟩ := ih₁
    obtain ⟨L₂, t₂⟩ := ih₂
    exact ⟨_, .call stmt get t₁ len t₂⟩

/-- Every entry of an exact log is a real guarded invocation. -/
theorem Traced.logged {P : Nat → Option PStmt} {g : Nat → Option Guard} {H : RunContext}
    {i : Nat} {V : Refine.Env Value} {vs : List Value} {L : List Inst}
    (t : Traced P g H i V vs L) : ∀ x ∈ L, Logged P g H x := by
  induction t with
  | ret => simp
  | @invoke i V sem args brs b vals outs t xs vs L stmt _ _ rel _ _ _ ih =>
    intro x mem
    rcases List.mem_append.mp mem with m | m
    · cases hg : g i with
      | none => simp [hg] at m
      | some G =>
        simp only [hg, Option.isSome_some, ite_true, List.mem_singleton] at m
        subst m
        exact ⟨sem, args, brs, G, stmt, hg, rel⟩
    · exact ih x m
  | call _ _ _ _ _ ih₁ ih₂ =>
    intro x mem
    rcases List.mem_append.mp mem with m | m
    · exact ih₁ x m
    · exact ih₂ x m

/-- An exact log whose entries are answered gives the guarded execution. -/
theorem Traced.guarded {P : Nat → Option PStmt} {g : Nat → Option Guard} {H : RunContext}
    {i : Nat} {V : Refine.Env Value} {vs : List Value} {L : List Inst}
    (t : Traced P g H i V vs L) (ans : Answered g H L) : Returns (guardP P g) H i V vs := by
  induction t with
  | ret stmt get => exact .ret (by rw [guardP_ret stmt]; exact stmt) get
  | @invoke i V sem args brs b vals outs t xs vs L stmt get typed rel target len _ ih =>
    have rest : Answered g H L := fun x m => ans x (List.mem_append_right _ m)
    cases hg : g i with
    | none =>
      exact .invoke (by rw [guardP_none hg]; exact stmt) get typed rel target len (ih rest)
    | some G =>
      have here := ans (i, b, vals, outs) (List.mem_append_left _ (by simp [hg])) G hg
      exact .invoke (sem := guardSem sem G) (guardP_invoke stmt hg) get typed ⟨rel, here⟩ target len
        (ih rest)
  | call stmt get _ len _ ih₁ ih₂ =>
    exact .call (by rw [guardP_call stmt]; exact stmt) get
      (ih₁ fun x m => ans x (List.mem_append_left _ m)) len
      (ih₂ fun x m => ans x (List.mem_append_right _ m))

/-! ## Host guards -/

/-- The per-site host premise of each site kind. `ec_state_init` has no
per-site premise: its contract is about the run's boxes together and is
applied over an exact log (`EcHolds`). Dictionary entry accesses carry no
guard: no per-access contract is declared (see `docs/spec/02-trust-base.md`). -/
def hostGuard (A : HostAnswers) : Impl → Option Guard
  | .syscallFrame op => some fun ctx _ vs _ =>
      ∀ gas ptr args, vs = [gas] :: [ptr] :: args → SyscallIo op ctx.heap ptr A.io
  | .cheatcode selector => some fun ctx _ vs ws => CheatcodeAnswered A.cheat ctx.heap selector vs ws
  | .dictNew => some fun ctx _ vs _ => ArenaFresh ctx.heap vs
  | .dictSquash => some fun ctx _ vs ws => SquashRuntime ctx.heap vs ws
  | .getBuiltinCosts _ => some fun ctx _ _ _ => BuiltinCosts ctx
  | _ => none

/-- The host guard of statement `i`. -/
def guardAt (p : Sierra) (md : Meta) (A : HostAnswers) (i : Nat) : Option Guard :=
  match sourceAt p md i with
  | some (impl, _, _) => hostGuard A impl
  | none => none

/-- `strictMeaning` with every host site strengthened by its contract. -/
def hostMeaning (p : Sierra) (md : Meta) (A : HostAnswers) : Nat → Option PStmt :=
  guardP (strictMeaning p md) (guardAt p md A)

/-- **Contract-conditional semantics.** Every returning execution of the
semantics of `check_sound` logs its host invocations and is an execution of
`hostMeaning` once they are answered. -/
def HostLifted (p : Sierra) (md : Meta) : Prop :=
  ∀ (A : HostAnswers) (ctx : RunContext) (e : Nat) (V : Refine.Env Value) (vs : List Value),
    Returns (strictMeaning p md) ctx e V vs →
    ∃ L : List Inst, (∀ x ∈ L, Logged (strictMeaning p md) (guardAt p md A) ctx x) ∧
      (Answered (guardAt p md A) ctx L → Returns (hostMeaning p md A) ctx e V vs)

theorem host_lift (p : Sierra) (md : Meta) : HostLifted p md :=
  fun _ _ _ _ _ run => guard_lift run

/-! ## `runtime.ec_init_alloc` over the exact log -/

/-- Logging-only guard at exactly the `ec_state_init` statements. -/
def ecGuard (p : Sierra) (md : Meta) (i : Nat) : Option Guard :=
  match sourceAt p md i with
  | some (.ecInit, _, _) => some fun _ _ _ _ => True
  | _ => none

/-- The box an `ec_state_init` record returned (its third output cell). -/
def boxOf (x : Inst) : Felt :=
  match x.2.2.2 with
  | [[_, _, q]] => q
  | _ => 0

/-- The boxes of a log, in execution order. -/
def ecBoxes (L : List Inst) : List Felt := L.map boxOf

/-- What a `runtime.ec_init_alloc` row asserts at statement `i`: `i` is an
`ec_state_init` site, and every returning execution of the semantics of
`check_sound` has an exact log of its `ec_state_init` invocations (`Traced`,
so none is omitted) in which each returned an on-curve point stored at its
box, and, under `EcInitAlloc` for exactly those boxes, any two different
invocations of the run returned disjoint boxes below `2^64`. -/
def EcHolds (p : Sierra) (md : Meta) (i : Nat) : Prop :=
  (∃ args brs, sourceAt p md i = some (.ecInit, args, brs)) ∧
  ∀ (ctx : RunContext) (e : Nat) (V : Refine.Env Value) (vs : List Value),
    Returns (strictMeaning p md) ctx e V vs →
    ∃ L : List Inst, Traced (strictMeaning p md) (ecGuard p md) ctx e V vs L ∧
      (∀ x ∈ L, ∃ a b q : Felt, x.2.2.2 = [[a, b, q]] ∧ Sierra.Curve.On a b ∧
        ctx.heap.Cells q.val [a, b]) ∧
      (EcInitAlloc (ecBoxes L) →
        ∀ (j k : Nat) (lt : j < k) (hk : k < L.length),
          (boxOf (L[j]'(Nat.lt_trans lt hk))).val + 2 ≤ 2 ^ 64 ∧
          BoxesApart (boxOf (L[j]'(Nat.lt_trans lt hk))) (boxOf L[k]))

private theorem ec_plain : Provenance.Plain .ecInit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/-- An `ec_state_init` site satisfies `EcHolds`. The contract is used only
for the boxes of the run's own invocations. -/
theorem ec_init_holds {p : Sierra} {md : Meta} {i : Nat} {args : List Nat} {brs : List SBranch}
    (src : sourceAt p md i = some (.ecInit, args, brs)) : EcHolds p md i := by
  refine ⟨⟨args, brs, src⟩, fun ctx e V vs run => ?_⟩
  obtain ⟨L, t⟩ := traced_of_returns (g := ecGuard p md) run
  refine ⟨L, t, fun x mem => ?_, fun fresh j k lt hk => ?_⟩
  · obtain ⟨sem, args', brs', G, stmt, hg, rel⟩ := t.logged x mem
    unfold ecGuard at hg
    split at hg
    · rename_i a' b' src'
      obtain ⟨sem', strict, same⟩ := Provenance.strict_inv src'
      rw [stmt] at strict
      cases strict
      cases same ec_plain
      obtain ⟨-, -, a, b, q, hw, on, cells⟩ := rel
      exact ⟨a, b, q, hw, on, cells⟩
    · cases hg
  · have hj : j < L.length := Nat.lt_trans lt hk
    have hjm : j < (ecBoxes L).length := by simpa [ecBoxes] using hj
    have hkm : k < (ecBoxes L).length := by simpa [ecBoxes] using hk
    have bound := fresh.1 _ (List.getElem_mem hjm)
    have apart := List.pairwise_iff_getElem.mp fresh.2 j k hjm hkm lt
    simp only [ecBoxes, List.getElem_map] at bound apart
    exact ⟨bound, apart⟩

/-! ## Rows -/

/-- Whether an implementation is a host site of the given identifier. -/
def hostIdOf : Impl → Option HostId
  | .syscallFrame _ => some .syscall_io
  | .cheatcode _ => some .cheatcode
  | .ecInit => some .ec_init_alloc
  | .dictNew => some .segment_arena
  | .dictSquash => some .dict_squash
  | .getBuiltinCosts _ => some .builtin_costs
  | _ => none

theorem hostGuard_of_id {impl : Impl} {d : HostId} (h : hostIdOf impl = some d)
    (ne : d ≠ .ec_init_alloc) (A : HostAnswers) : ∃ G, hostGuard A impl = some G := by
  cases impl <;> simp [hostIdOf] at h <;> (try subst h) <;> simp_all [hostGuard]

/-- Select the host contract for one indexed obligation, if any. -/
def hostAt (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) : Nat × ProofScope → Option HostId
  | (i, .runtime_return) => if footerB p c cert md i then some .program_tail else none
  | (i, s) =>
    match sourceAt p md i with
    | some (impl, _, _) =>
      match hostIdOf impl with
      | some d => if ProofScope.classify impl == some s && d.scope == s then some d else none
      | none => none
    | none => none

/-- Host contract rows: statement, scope and identifier, in `r.uses` order. -/
def hostRows (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report) :
    List (Nat × ProofScope × HostId) :=
  r.uses.filterMap fun u => (hostAt p c cert md u).map fun d => (u.1, u.2, d)

/-- What a host row asserts at its statement. -/
def SiteHolds (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (i : Nat) (s : ProofScope)
    (d : HostId) : Prop :=
  s = d.scope ∧
  match d with
  | .program_tail => FooterHolds p c cert md i
  | .ec_init_alloc => EcHolds p md i
  | _ => HostLifted p md ∧ ∃ impl args brs, sourceAt p md i = some (impl, args, brs) ∧
      ProofScope.classify impl = some s ∧ hostIdOf impl = some d ∧
      ∀ A, ∃ G, hostGuard A impl = some G ∧
        hostMeaning p md A i = some (.invoke (guardSem impl.sem G) args (branchTargets i brs))

private theorem plain_of_host {impl : Impl} {d : HostId} (h : hostIdOf impl = some d) :
    Provenance.Plain impl := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [hostIdOf] at h

theorem hostMeaning_at {p : Sierra} {md : Meta} {i : Nat} {impl : Impl} {args : List Nat}
    {brs : List SBranch} {d : HostId} (src : sourceAt p md i = some (impl, args, brs))
    (hid : hostIdOf impl = some d) (ne : d ≠ .ec_init_alloc) (A : HostAnswers) :
    ∃ G, hostGuard A impl = some G ∧
      hostMeaning p md A i = some (.invoke (guardSem impl.sem G) args (branchTargets i brs)) := by
  obtain ⟨G, hG⟩ := hostGuard_of_id hid ne A
  obtain ⟨sem, strict, same⟩ := Provenance.strict_inv src
  cases same (plain_of_host hid)
  refine ⟨G, hG, ?_⟩
  have ga : guardAt p md A i = some G := by simp [guardAt, src, hG]
  exact guardP_invoke strict ga

/-! ## What `ec_state_init` proves without a contract -/

/-- `ec_state_init` has no per-site host premise. -/
theorem ec_init_unguarded (A : HostAnswers) : hostGuard A .ecInit = none := rfl

/-- **`ec_init_discharged`.** At an `ec_state_init` statement the checked
semantics of `check_sound` (`strictMeaning`) is the registry relation, and
`hostMeaning` is the same statement for every host answer. No premise about
the host is used. This covers one invocation at a time: that the boxes of
different invocations are disjoint is the conditional part of `EcHolds`, and
only `EcInitAlloc` gives it. -/
theorem ec_init_discharged {p : Sierra} {md : Meta} {i : Nat} {args : List Nat}
    {brs : List SBranch} (src : sourceAt p md i = some (.ecInit, args, brs)) :
    strictMeaning p md i = some (.invoke Impl.ecInit.sem args (branchTargets i brs)) ∧
    ∀ A, hostMeaning p md A i = strictMeaning p md i := by
  obtain ⟨sem, strict, same⟩ := Provenance.strict_inv src
  cases same ec_plain
  refine ⟨strict, fun A => ?_⟩
  exact guardP_none (by simp [guardAt, src, ec_init_unguarded])

/-- **`host_discharged`.** Each host row names an obligation the kernel
reported, the scope its identifier covers, and either the footer fact or
the lifted, guarded semantics at that statement. -/
theorem host_discharged {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report} {i : Nat}
    {s : ProofScope} {d : HostId} (mem : (i, s, d) ∈ hostRows p c cert md r) :
    (i, s) ∈ r.uses ∧ SiteHolds p c cert md i s d := by
  obtain ⟨⟨j, t⟩, used, h⟩ := List.mem_filterMap.mp mem
  obtain ⟨e, sel, same⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  refine ⟨used, ?_⟩
  by_cases rr : t = .runtime_return
  · subst rr
    simp only [hostAt] at sel
    split at sel
    · rename_i foot
      cases sel
      exact ⟨rfl, footerB_sound foot⟩
    · cases sel
  · have sel' : (match sourceAt p md j with
        | some (impl, _, _) =>
          match hostIdOf impl with
          | some d => if ProofScope.classify impl == some t && d.scope == t then some d else none
          | none => none
        | none => none) = some e := by
      cases t <;> first | exact absurd rfl rr | exact sel
    split at sel'
    · rename_i impl args brs src
      split at sel'
      · rename_i d hid
        split at sel'
        · rename_i cond
          cases sel'
          simp only [Bool.and_eq_true, beq_iff_eq] at cond
          obtain ⟨cls, sc⟩ := cond
          have body : e ≠ .ec_init_alloc → HostLifted p md ∧ ∃ impl args brs,
              sourceAt p md j = some (impl, args, brs) ∧
              ProofScope.classify impl = some t ∧ hostIdOf impl = some e ∧
              ∀ A, ∃ G, hostGuard A impl = some G ∧
                hostMeaning p md A j = some (.invoke (guardSem impl.sem G) args (branchTargets j brs)) :=
            fun ne => ⟨host_lift p md, impl, args, brs, src, cls, hid, fun A => hostMeaning_at src hid ne A⟩
          refine ⟨sc.symm, ?_⟩
          cases e with
          | program_tail => simp [hostIdOf] at hid; split at hid <;> simp_all
          | returned_block => simp [hostIdOf] at hid; split at hid <;> simp_all
          | ec_init_alloc =>
            obtain rfl : impl = .ecInit := by cases impl <;> simp_all [hostIdOf]
            exact ec_init_holds src
          | syscall_io => exact body (by decide)
          | cheatcode => exact body (by decide)
          | segment_arena => exact body (by decide)
          | dict_squash => exact body (by decide)
          | builtin_costs => exact body (by decide)
        · cases sel'
      · cases sel'
    · cases sel'

/-! ## The guarded sites give the host's answers -/

/-- In `hostMeaning`, a syscall site returns the transcript's flag and data
for its own pointer, gas and arguments. The returned gas stays free. -/
theorem guarded_syscall {op : SystemCall} {A : HostAnswers} {G : Guard}
    (hG : hostGuard A (.syscallFrame op) = some G) {ctx : RunContext} {br : Nat} {gas ptr : Felt}
    {args ws : List Value}
    (h : (guardSem (Impl.syscallFrame op).sem G ctx).rel br ([gas] :: [ptr] :: args) ws) :
    ∃ r : SystemCall.Reply, ws = op.results ptr r ∧ br = r.branch ∧
      r.flag = (A.io op ptr gas args).1 ∧ r.data = (A.io op ptr gas args).2 := by
  simp only [hostGuard, Option.some.injEq] at hG
  subst hG
  obtain ⟨rel, io⟩ := h
  obtain ⟨g, p', xs, a, r, he, addr, input, output, hbr, hws⟩ := rel
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨hg, hp, hx⟩ := he
  subst hg hp hx hbr hws
  obtain ⟨r', out', flag, data⟩ := io gas ptr args rfl a gas args addr input
  cases output.unique out'
  exact ⟨r, rfl, rfl, flag, data⟩

/-- With `SyscallGas` as well, a guarded syscall site is
exactly the composed handler's answer (`syscall_contract`, `syscall_result`). -/
theorem guarded_syscall_gas {op : SystemCall} {A : HostAnswers} {G : Guard}
    (hG : hostGuard A (.syscallFrame op) = some G) {ctx : RunContext} {br : Nat} {gas ptr : Felt}
    {args ws : List Value} {charge : SyscallCharge}
    (hgas : SyscallGas op ctx.heap ptr charge)
    (h : (guardSem (Impl.syscallFrame op).sem G ctx).rel br ([gas] :: [ptr] :: args) ws) :
    br = (syscallHandler op ptr A.io charge gas args).branch ∧
      ws = op.results ptr (syscallHandler op ptr A.io charge gas args) := by
  simp only [hostGuard, Option.some.injEq] at hG
  subst hG
  obtain ⟨rel, io⟩ := h
  exact HairyCairoSpec.Sierra.syscall_result (syscall_contract (io gas ptr args rfl) hgas) rel

/-- In `hostMeaning`, a cheatcode site exposes the host result on its actual input. -/
theorem guarded_cheatcode {selector : Int} {A : HostAnswers} {G : Guard}
    (hG : hostGuard A (.cheatcode selector) = some G) {ctx : RunContext} {br : Nat}
    {vs ws : List Value}
    (h : (guardSem (Impl.cheatcode selector).sem G ctx).rel br vs ws) :
    ∃ (start answer : Sierra.Cheatcode.Span) (input output : Value),
      vs = start.values ∧ ws = answer.values ∧ start.Contains ctx.heap input ∧
      answer.Contains ctx.heap output ∧ A.cheat selector input output := by
  simp only [hostGuard, Option.some.injEq] at hG
  subst hG
  obtain ⟨⟨-, req, rec⟩, ans⟩ := h
  exact rec.handled (ans req rec)

/-! ## The guarded dictionary, squash and price sites -/

/-- In `hostMeaning`, an allocation record has exact natural counters, and an
earlier info slot with the new start is an empty segment (`Allocation.fresh`). -/
theorem guarded_dict_new {A : HostAnswers} {G : Guard} (hG : hostGuard A .dictNew = some G)
    {ctx : RunContext} {br : Nat} {vs ws : List Value}
    (h : (guardSem Impl.dictNew.sem G ctx).rel br vs ws) :
    ∃ (p info count finalized start : Felt), vs = [[p]] ∧ ws = [[p + Felt.ofNat' 3], [start]] ∧
      ctx.heap (info.val + count.val * 3) = some start ∧
      (count + Felt.ofInt 1).val = count.val + 1 ∧ finalized.val ≤ count.val ∧
      ∀ j, j < count.val → ctx.heap (info.val + j * 3) = some start →
        ctx.heap (info.val + j * 3 + 1) = some start := by
  simp only [hostGuard, Option.some.injEq] at hG
  subst hG
  obtain ⟨⟨-, p, a, info, count, finalized, start, rfl, addr, alloc, rfl⟩, fresh⟩ := h
  exact ⟨p, info, count, finalized, start, rfl, rfl,
    Sierra.Dictionary.Allocation.fresh alloc (fresh p a info count finalized start rfl addr alloc)⟩

/-- In `hostMeaning`, a squash with its range-check interval and a
representable counter has the map-level result (`dict_squash_correct`) on the
segment of the info slot whose index it stored. By `Squash.Indexed`, another
nonempty segment ends at `last` only if that one is empty. -/
theorem guarded_squash {A : HostAnswers} {G : Guard} (hG : hostGuard A .dictSquash = some G)
    {ctx : RunContext} {rc gas arena last endRc endGas endArena out stop : Felt}
    (h : (guardSem Impl.dictSquash.sem G ctx).rel 0 [[rc], [gas], [arena], [last]]
      [[endRc], [endGas], [endArena], [out, stop]])
    (valid : Refine.Squash.Checked ctx.heap rc.val endRc.val) (gasBound : gas.val < 2 ^ 128) :
    ∃ start u, Sierra.Dictionary.Trace ctx.heap rc gas arena last endRc endGas endArena out stop u ∧
      Refine.Squash.Indexed ctx.heap rc arena last start ∧ endArena.val = arena.val + 3 ∧
      Refine.Squash.Correct ctx.heap start last out stop u := by
  simp only [hostGuard, Option.some.injEq] at hG
  subst hG
  obtain ⟨rel, ok⟩ := h
  obtain ⟨start, cond⟩ := SquashRuntime.conditions ok valid gasBound
  obtain ⟨u, trace, idx, -, arenaEq, -, correct⟩ := Refine.Squash.dict_squash_correct rel cond
  exact ⟨start, u, trace, idx, arenaEq, correct⟩

/-- In `hostMeaning`, the price pointer is the runner's table and every
price slot is below the cap the gas composition checks against. -/
theorem guarded_prices {d : Nat} {A : HostAnswers} {G : Guard}
    (hG : hostGuard A (.getBuiltinCosts d) = some G) {ctx : RunContext} {br : Nat}
    {vs ws : List Value} (h : (guardSem (Impl.getBuiltinCosts d).sem G ctx).rel br vs ws) :
    ws = [[ctx.priceTable]] ∧ ∀ s ∈ Sierra.Price.slots, (Sierra.Price.read ctx.heap ctx.priceTable s).val < Sierra.Price.cap := by
  simp only [hostGuard, Option.some.injEq] at hG
  subst hG
  obtain ⟨⟨-, -, rfl⟩, ok⟩ := h
  exact ⟨rfl, fun s hs => (ok.read hs).2⟩

/-! ## `host.returned_block` -/

/-- Evaluated test: statement `i` produces a word group that leaves its
frame (`exportsAt`), so its words are checked only by the box's recipient. -/
def returnedB (p : Sierra) (md : Meta) (i : Nat) : Bool :=
  match sourceAt p md i with
  | some (.wordWitness, _, _) => exportsAt p md i
  | _ => false

/-- What a `host.returned_block` row asserts at statement `i`: every
returning execution of the semantics of `check_sound` whose direct recipient
checks the returned block (only needed from a tracked entry) is an execution
of `arithmeticMeaning`, where statement `i` has the canonical word relation. -/
def ReturnedHolds (p : Sierra) (md : Meta) (i : Nat) : Prop :=
  (∀ (ctx : RunContext) (e : Nat) (V : Refine.Env Value) (vs : List Value),
    Returns (strictMeaning p md) ctx e V vs →
    (Messages.tracked p md e = true → ReturnedBlock ctx vs) →
    Returns (arithmeticMeaning p md) ctx e V vs) ∧
  ∃ args brs, sourceAt p md i = some (.wordWitness, args, brs) ∧
    arithmeticMeaning p md i = some (.invoke (fun _ => wordDeferred.strong) args (branchTargets i brs))

/-- Select `host.returned_block` for one indexed obligation, if any. -/
def returnedAt (p : Sierra) (md : Meta) : Nat × ProofScope → Option HostId
  | (i, .deferred) | (i, .external_boxed_guarantee) =>
    if returnedB p md i then some .returned_block else none
  | _ => none

/-- Returned-block rows: statement, scope and identifier, in `r.uses` order. -/
def returnedRows (p : Sierra) (md : Meta) (r : Report) : List (Nat × ProofScope × HostId) :=
  r.uses.filterMap fun u => (returnedAt p md u).map fun d => (u.1, u.2, d)

/-- **`returned_discharged`.** On complete acceptance, each returned-block
row names an obligation the kernel reported, at an exported word producer,
and the settlement under the recipient's check (`check_settles`). -/
theorem returned_discharged {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    {i : Nat} {s : ProofScope} {d : HostId}
    (accepted : checkComplete p c cert md = .ok r) (mem : (i, s, d) ∈ returnedRows p md r) :
    (i, s) ∈ r.uses ∧ d = .returned_block ∧ (s = .deferred ∨ s = .external_boxed_guarantee) ∧
      ReturnedHolds p md i := by
  obtain ⟨⟨j, t⟩, used, h⟩ := List.mem_filterMap.mp mem
  obtain ⟨e, sel, same⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  obtain ⟨ok, full⟩ := checkComplete_ok accepted
  have site : ∀ {k}, returnedB p md k = true → ∃ args brs,
      sourceAt p md k = some (.wordWitness, args, brs) ∧
      arithmeticMeaning p md k = some (.invoke (fun _ => wordDeferred.strong) args (branchTargets k brs)) := by
    intro k hk
    unfold returnedB at hk
    split at hk
    · rename_i args brs src
      exact ⟨args, brs, src, by simp [arithmeticMeaning, deferredAt, src]⟩
    · cases hk
  have settle : ∀ (ctx : RunContext) (e : Nat) (V : Refine.Env Value) (vs : List Value),
      Returns (strictMeaning p md) ctx e V vs →
      (Messages.tracked p md e = true → ReturnedBlock ctx vs) →
      Returns (arithmeticMeaning p md) ctx e V vs :=
    fun _ _ _ _ run rcv => check_settles ok full run rcv
  cases t <;> simp only [returnedAt] at sel <;> (try cases sel) <;> split at sel <;>
    (try cases sel) <;> rename_i hb <;> exact ⟨used, rfl, by simp, settle, site hb⟩

end HairyCairoChecker.V1.Host
