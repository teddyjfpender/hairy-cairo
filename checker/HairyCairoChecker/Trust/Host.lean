import HairyCairoChecker.Trust.Provenance
import HairyCairoSpec.Trust.Host

/-! # Runner and host contracts for the checked Sierra program

Four opt-in contracts of `HairyCairoSpec.Trust.Host` close the indexed
obligations `runtime_return`, `external_system`, `external_cheatcode` and
`external_random`. As for the AIR contracts, rows are computed by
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

Executions that end at an ill-typed invocation are not lifted. Syscall gas
is not part of any contract here (`SyscallGas`, owned by the gas branch).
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
  deriving DecidableEq, Repr

/-- Public identifier of a host contract. -/
def HostId.label : HostId → String
  | .program_tail => "starknet_os.program_tail"
  | .syscall_io => "starknet_os.syscall_io"
  | .ec_init_alloc => "runtime.ec_init_alloc"
  | .cheatcode => "host.cheatcode"

theorem HostId.label_injective {a b : HostId} (h : a.label = b.label) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [HostId.label] at h)

/-- The only obligation each identifier may close. -/
def HostId.scope : HostId → ProofScope
  | .program_tail => .runtime_return
  | .syscall_io => .external_system
  | .ec_init_alloc => .external_random
  | .cheatcode => .external_cheatcode

/-- The theorem cited for the rows of each identifier. -/
def HostId.theoremName : HostId → String
  | .program_tail => "HairyCairoChecker.V1.Host.program_tail_discharged"
  | _ => "HairyCairoChecker.V1.Host.host_discharged"

/-- Every identifier, in report order. -/
def HostId.all : List HostId := [.program_tail, .syscall_io, .ec_init_alloc, .cheatcode]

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
`ec_state_init` positions share no cell.

Minimisation finding (issue #44): no discharge calls this theorem, and no
theorem uses the `< 2^64` conjunct of `EcInitAlloc`. The `external_random`
rows rest on `ec_init_discharged`, which needs no contract at all. Both are
kept, and documented in `docs/spec/02-trust-base.md` §2.4, until the
maintainer decides the fate of the opt-in id. -/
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

/-! ## `ec_state_init` needs no contract -/

/-- The `ec_state_init` guard holds of every invocation. -/
theorem ec_init_answered {A : HostAnswers} {G : Guard} (h : hostGuard A .ecInit = some G)
    (ctx : RunContext) (b : Nat) (vs ws : List Value) : G ctx b vs ws := by
  simp only [hostGuard, Option.some.injEq] at h
  subst h
  trivial

/-- **Trivial guard.** Strengthening any relation by the `ec_state_init`
guard changes nothing. -/
theorem ec_init_guard_trivial (A : HostAnswers) :
    ∃ G, hostGuard A .ecInit = some G ∧
      ∀ (sem : ExecSem) ctx b vs ws, (guardSem sem G ctx).rel b vs ws ↔ (sem ctx).rel b vs ws :=
  ⟨_, rfl, fun _ _ _ _ _ => and_iff_left trivial⟩

/-- **`ec_init_discharged`.** At an `ec_state_init` statement the checked
semantics of `check_sound` (`strictMeaning`) is the registry relation, and
for every host answer the guarded semantics `hostMeaning` there is the same
relation, cell for cell. No premise about the host is used: in particular
neither conjunct of `EcInitAlloc`. A row this theorem justifies is
therefore not conditional on `runtime.ec_init_alloc`; whether to move such
rows out of `contract_discharges` is left to the maintainer (issue #44). -/
theorem ec_init_discharged {p : Sierra} {md : Meta} {i : Nat} {args : List Nat}
    {brs : List SBranch} (src : sourceAt p md i = some (.ecInit, args, brs)) :
    strictMeaning p md i = some (.invoke Impl.ecInit.sem args (branchTargets i brs)) ∧
    ∀ A, ∃ G, hostMeaning p md A i = some (.invoke (guardSem Impl.ecInit.sem G) args (branchTargets i brs)) ∧
      ∀ ctx b vs ws, (guardSem Impl.ecInit.sem G ctx).rel b vs ws ↔ (Impl.ecInit.sem ctx).rel b vs ws := by
  have hid : hostIdOf .ecInit = some .ec_init_alloc := rfl
  obtain ⟨sem, strict, same⟩ := Provenance.strict_inv src
  cases same (plain_of_host hid)
  refine ⟨strict, fun A => ?_⟩
  obtain ⟨G, hG, hm⟩ := hostMeaning_at src hid A
  exact ⟨G, hm, fun ctx b vs ws => and_iff_left (ec_init_answered hG ctx b vs ws)⟩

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
          | syscall_io => exact body
          | ec_init_alloc => exact body
          | cheatcode => exact body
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

end HairyCairoChecker.V1.Host
