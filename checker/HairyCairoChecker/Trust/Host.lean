import HairyCairoChecker.Trust.Provenance
import HairyCairoSpec.Trust.Host
import HairyCairoSpec.Trust.Runtime

/-! # Runner and host contracts for the checked Sierra program

Opt-in contracts of `HairyCairoSpec.Trust.Host` and
`HairyCairoSpec.Trust.Runtime` close the indexed obligations
`runtime_return`, `external_system`, `external_cheatcode`, `external_random`,
`external_arena`, `external_dictionary`, `external_squash`, `runtime_table`,
and, at exported word producers, `deferred` and `external_boxed_guarantee`. As for the AIR contracts, rows are computed by
evaluating Boolean tests over the accepted report, no per-site proof term is
produced, and the release gate counts a row only under the explicit
`--assume` policy.

* `starknet_os.program_tail` (`program_tail_discharged`). The certified
  image does **not** bind the runtime RET: `Automatic.Run.loaded` loads only
  `c.bytecode`, and a runtime helper is placed exactly at the end of it
  (`RetSite.placed … .runtime`, `k = ws.length`). Under `ProgramTail`, the
  helper's return address is an admitted program counter of a run with
  helpers enabled (`programPc mem true …`) and holds the loaded RET, which is
  what the backend theorem (`check_sound`, whose trace is `∃ enabled`) and
  the helper proof (`helperPc`) need there.
* `starknet_os.syscall_io`, `host.cheatcode`, `runtime.ec_init_alloc`
  (`host_discharged`). `guard_lift` proves, by induction on `Returns`, that
  every returning execution of `strictMeaning` (the semantics of
  `check_sound`) records a finite log of exactly the host invocations it
  performed, each with its actual inputs and outputs, and is an execution of
  `hostMeaning` once those logged invocations are answered by the host. The
  contracts therefore only ever constrain requests the run made. In
  `hostMeaning` each syscall site additionally satisfies `SyscallIo`, and
  each cheatcode site `CheatcodeAnswered`; `ecBoxes` lists the boxes the
  logged `ec_state_init` invocations returned, which `EcInitAlloc` is about.

* `runtime.segment_arena`, `runtime.dict_access`, `runtime.dict_squash`,
  `runtime.builtin_costs` (`host_discharged`, `HairyCairoSpec.Trust.Runtime`).
  The same guarded lift strengthens each `felt252_dict_new`,
  `felt252_dict_entry_get`/`_finalize`, `felt252_dict_squash` and
  `get_builtin_costs` site with its contract on that record's actual inputs
  and outputs. The per-site consequences are `guarded_dict_new`
  (`Allocation.fresh`), `guarded_dict_get` and `guarded_dict_finalize`
  (`Contract.lookup`), `guarded_squash` (`dict_squash_correct`, given the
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
here (`SyscallGas` and the ledger are owned by the gas branch).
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
  /-- Arena counters and distinct starts at a dictionary allocation. -/
  | segment_arena
  /-- A consistent access history at a dictionary entry access. -/
  | dict_access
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
  | .dict_access => "runtime.dict_access"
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
  | .dict_access => .external_dictionary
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
  [.program_tail, .syscall_io, .ec_init_alloc, .cheatcode, .segment_arena, .dict_access,
    .dict_squash, .builtin_costs, .returned_block]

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

/-! ## Host guards -/

/-- The host premise of each site kind. `ec_state_init` is logged with no
local premise: its contract is about the run's boxes together. -/
def hostGuard (A : HostAnswers) : Impl → Option Guard
  | .syscallFrame op => some fun ctx _ vs _ =>
      ∀ gas ptr args, vs = [gas] :: [ptr] :: args → SyscallIo op ctx.heap ptr A.io
  | .cheatcode selector => some fun ctx _ vs ws => CheatcodeAnswered A.cheat ctx.heap selector vs ws
  | .ecInit => some fun _ _ _ _ => True
  | .dictNew => some fun ctx _ vs _ => ArenaFresh ctx.heap vs
  | .dictGet => some fun ctx _ vs _ => DictAccessGet ctx.heap vs
  | .dictFinalize => some fun ctx _ vs _ => DictAccessFinalize ctx.heap vs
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

/-- The boxes the logged `ec_state_init` invocations returned, in order. -/
def ecBoxes (p : Sierra) (md : Meta) (L : List Inst) : List Felt :=
  L.filterMap fun x =>
    match sourceAt p md x.1, x.2.2.2 with
    | some (.ecInit, _, _), [[_, _, b]] => some b
    | _, _ => none

/-- Under `runtime.ec_init_alloc`, the boxes of two different logged
`ec_state_init` positions share no cell. -/
theorem ec_boxes_apart {p : Sierra} {md : Meta} {L : List Inst}
    (fresh : EcInitAlloc (ecBoxes p md L)) {j k : Nat} (lt : j < k)
    (hk : k < (ecBoxes p md L).length) :
    BoxesApart ((ecBoxes p md L)[j]'(Nat.lt_trans lt hk)) ((ecBoxes p md L)[k]'hk) :=
  List.pairwise_iff_getElem.mp fresh.2 j k (Nat.lt_trans lt hk) hk lt

/-! ## Rows -/

/-- Whether an implementation is a host site of the given identifier. -/
def hostIdOf : Impl → Option HostId
  | .syscallFrame _ => some .syscall_io
  | .cheatcode _ => some .cheatcode
  | .ecInit => some .ec_init_alloc
  | .dictNew => some .segment_arena
  | .dictGet | .dictFinalize => some .dict_access
  | .dictSquash => some .dict_squash
  | .getBuiltinCosts _ => some .builtin_costs
  | _ => none

theorem hostGuard_of_id {impl : Impl} {d : HostId} (h : hostIdOf impl = some d) (A : HostAnswers) :
    ∃ G, hostGuard A impl = some G := by
  cases impl <;> simp [hostIdOf] at h <;> simp [hostGuard]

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
  | _ => HostLifted p md ∧ ∃ impl args brs, sourceAt p md i = some (impl, args, brs) ∧
      ProofScope.classify impl = some s ∧ hostIdOf impl = some d ∧
      ∀ A, ∃ G, hostGuard A impl = some G ∧
        hostMeaning p md A i = some (.invoke (guardSem impl.sem G) args (branchTargets i brs))

private theorem plain_of_host {impl : Impl} {d : HostId} (h : hostIdOf impl = some d) :
    Provenance.Plain impl := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [hostIdOf] at h

theorem hostMeaning_at {p : Sierra} {md : Meta} {i : Nat} {impl : Impl} {args : List Nat}
    {brs : List SBranch} {d : HostId} (src : sourceAt p md i = some (impl, args, brs))
    (hid : hostIdOf impl = some d) (A : HostAnswers) :
    ∃ G, hostGuard A impl = some G ∧
      hostMeaning p md A i = some (.invoke (guardSem impl.sem G) args (branchTargets i brs)) := by
  obtain ⟨G, hG⟩ := hostGuard_of_id hid A
  obtain ⟨sem, strict, same⟩ := Provenance.strict_inv src
  cases same (plain_of_host hid)
  refine ⟨G, hG, ?_⟩
  have ga : guardAt p md A i = some G := by simp [guardAt, src, hG]
  exact guardP_invoke strict ga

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
          have body : HostLifted p md ∧ ∃ impl args brs, sourceAt p md j = some (impl, args, brs) ∧
              ProofScope.classify impl = some t ∧ hostIdOf impl = some e ∧
              ∀ A, ∃ G, hostGuard A impl = some G ∧
                hostMeaning p md A j = some (.invoke (guardSem impl.sem G) args (branchTargets j brs)) :=
            ⟨host_lift p md, impl, args, brs, src, cls, hid, fun A => hostMeaning_at src hid A⟩
          refine ⟨sc.symm, ?_⟩
          cases e with
          | program_tail => simp [hostIdOf] at hid; split at hid <;> simp_all
          | returned_block => simp [hostIdOf] at hid; split at hid <;> simp_all
          | syscall_io => exact body
          | ec_init_alloc => exact body
          | cheatcode => exact body
          | segment_arena => exact body
          | dict_access => exact body
          | dict_squash => exact body
          | builtin_costs => exact body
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

/-- With the gas branch's `SyscallGas` as well, a guarded syscall site is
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

/-- In `hostMeaning`, an allocation record has exact natural counters and a
start no earlier info slot holds (`Allocation.fresh`). -/
theorem guarded_dict_new {A : HostAnswers} {G : Guard} (hG : hostGuard A .dictNew = some G)
    {ctx : RunContext} {br : Nat} {vs ws : List Value}
    (h : (guardSem Impl.dictNew.sem G ctx).rel br vs ws) :
    ∃ (p info count finalized start : Felt), vs = [[p]] ∧ ws = [[p + Felt.ofNat' 3], [start]] ∧
      ctx.heap (info.val + count.val * 3) = some start ∧
      (count + Felt.ofInt 1).val = count.val + 1 ∧ finalized.val ≤ count.val ∧
      ∀ j, j < count.val → ctx.heap (info.val + j * 3) ≠ some start := by
  simp only [hostGuard, Option.some.injEq] at hG
  subst hG
  obtain ⟨⟨-, p, a, info, count, finalized, start, rfl, addr, alloc, rfl⟩, fresh⟩ := h
  exact ⟨p, info, count, finalized, start, rfl, rfl,
    Sierra.Dictionary.Allocation.fresh alloc (fresh p a info count finalized start rfl addr alloc)⟩

/-- In `hostMeaning`, an entry get returns the most recent value at its key
in a consistent history ending at its own record. -/
theorem guarded_dict_get {A : HostAnswers} {G : Guard} (hG : hostGuard A .dictGet = some G)
    {ctx : RunContext} {br : Nat} {vs ws : List Value}
    (h : (guardSem Impl.dictGet.sem G ctx).rel br vs ws) :
    ∃ (p key : Felt) (a : Nat) (previous : Felt) (before after : Sierra.Dictionary.State), vs = [[p], [key]] ∧ ws = [[p + Felt.ofNat' 3], [previous]] ∧
      Sierra.Dictionary.Contract ctx.heap a (a + 3) before after ∧ previous = before key := by
  simp only [hostGuard, Option.some.injEq] at hG
  subst hG
  obtain ⟨⟨-, p, key, a, previous, rfl, addr, opened, rfl⟩, ok⟩ := h
  obtain ⟨before, after, ctr⟩ := ok p key a previous rfl addr opened
  refine ⟨p, key, a, previous, before, after, rfl, rfl, ctr, ?_⟩
  obtain ⟨start, j, ha, -, prior, nxt⟩ := ctr
  cases nxt with
  | next prior' opened' _ =>
    rw [← ha] at opened'
    have k := Option.some.inj (opened.1.symm.trans opened'.1)
    have x := Option.some.inj (opened.2.symm.trans opened'.2)
    rw [x, k, prior.unique prior']

/-- In `hostMeaning`, an entry finalize closes a step of a consistent
history: the next state is the update at the opened key. -/
theorem guarded_dict_finalize {A : HostAnswers} {G : Guard} (hG : hostGuard A .dictFinalize = some G)
    {ctx : RunContext} {br : Nat} {vs ws : List Value}
    (h : (guardSem Impl.dictFinalize.sem G ctx).rel br vs ws) :
    ∃ (p value : Felt) (b : Nat) (before after : Sierra.Dictionary.State), vs = [[p], [value]] ∧ ws = [[p]] ∧ 3 ≤ b ∧
      Sierra.Dictionary.Contract ctx.heap (b - 3) b before after ∧
      ∀ key previous, Sierra.Dictionary.Open ctx.heap (b - 3) key previous →
        previous = before key ∧ after = Sierra.Dictionary.update before key value := by
  simp only [hostGuard, Option.some.injEq] at hG
  subst hG
  obtain ⟨⟨-, p, value, b, rfl, addr, closed, rfl⟩, ok⟩ := h
  obtain ⟨le, before, after, ctr⟩ := ok p value b rfl addr closed
  exact ⟨p, value, b, before, after, rfl, rfl, le, ctr, fun _ _ opened => ctr.lookup opened closed⟩

/-- In `hostMeaning`, a squash with its range-check interval and a
representable counter has the map-level result (`dict_squash_correct`). -/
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
price slot is below the cap shared with the gas branch. -/
theorem guarded_prices {d : Nat} {A : HostAnswers} {G : Guard}
    (hG : hostGuard A (.getBuiltinCosts d) = some G) {ctx : RunContext} {br : Nat}
    {vs ws : List Value} (h : (guardSem (Impl.getBuiltinCosts d).sem G ctx).rel br vs ws) :
    ws = [[ctx.priceTable]] ∧ ∀ s ∈ Sierra.Price.slots, (Sierra.Price.read ctx.heap ctx.priceTable s).val < priceCap := by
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
