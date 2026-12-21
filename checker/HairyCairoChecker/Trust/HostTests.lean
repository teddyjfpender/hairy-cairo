import HairyCairoChecker.Trust.Host

/-! # Non-vacuity and refusal tests for the runner and host contracts

Kernel-checked regression tests, built with the library and covered by the
axiom audit.

* **Program tail.** A memory with the RET after a three-word image satisfies
  `ProgramTail`; a memory without it does not.
* **EC allocation.** Two disjoint boxes satisfy `EcInitAlloc`; two
  overlapping boxes do not, and the `ec_state_init` guard holds regardless.
* **Syscall I/O.** The existing per-pointer premise `SystemCall.Contract`
  implies `SyscallIo` for the handler's flag and data, so the contract is
  satisfiable whenever that premise is. An actual reply whose flag differs
  from the transcript refutes it.
* **Cheatcode.** An actual record whose host relation fails refutes
  `CheatcodeAnswered`.
* **Scope.** Only syscall, cheatcode and `ec_state_init` sites are guarded,
  and the guarded lift logs only invocations of the run.
-/

namespace HairyCairoChecker.V1.HostTests

open HairyCairoSpec HairyCairoSpec.Trust HairyCairoSpec.Sierra
open HairyCairoChecker.V1 HairyCairoChecker.V1.Host

/-- The RET word. -/
def retWord : Felt := Felt.ofInt (Refine.retInstr.words[0]'(by decide))

/-- A memory with the RET at address 3 and zero elsewhere. -/
def tailMem : Casm.Memory := fun a => if a = 3 then some retWord else some 0

theorem retInstr_length : Refine.retInstr.words.length = 1 := by decide

/-- **Satisfiable.** -/
theorem tail_satisfiable : ProgramTail tailMem 0 [5, 6, 7] := by
  intro k hk
  rw [retInstr_length] at hk
  obtain rfl : k = 0 := by omega
  rfl

theorem retWord_ne_zero : retWord ≠ 0 := by decide

/-- **Refutable.** -/
theorem tail_refutable : ¬ ProgramTail (fun _ => some 0) 0 [5, 6, 7] := by
  intro h
  have := h 0 (by rw [retInstr_length]; decide)
  exact retWord_ne_zero (Option.some.inj this).symm

/-- **Satisfiable.** -/
theorem ec_alloc_satisfiable : EcInitAlloc [0, 2] := by
  refine ⟨?_, ?_⟩
  · intro p mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> decide
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true, BoxesApart]
    exact ⟨Or.inl (Nat.le_of_eq (show (0 : Felt).val + 2 = (2 : Felt).val by rfl)), fun _ f => f.elim⟩

/-- **Refutable.** -/
theorem ec_alloc_refutable : ¬ EcInitAlloc [0, 1] := by
  rintro ⟨-, pw⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
    List.Pairwise.nil, and_true, BoxesApart] at pw
  revert pw
  decide

/-- **Unused contract.** The `ec_state_init` guard holds even for a run whose
boxes overlap, where `EcInitAlloc` fails (`ec_alloc_refutable`): the
`external_random` rows do not depend on it (`ec_init_discharged`). -/
theorem ec_guard_without_alloc (A : HostAnswers) :
    ¬ EcInitAlloc [0, 1] ∧ ∃ G, hostGuard A .ecInit = some G ∧ ∀ ctx b vs ws, G ctx b vs ws := by
  refine ⟨ec_alloc_refutable, ?_⟩
  obtain ⟨G, hG, -⟩ := ec_init_guard_trivial A
  exact ⟨G, hG, ec_init_answered hG⟩

/-- **Satisfiable** wherever the established per-pointer premise is. -/
theorem syscall_io_of_contract {op : SystemCall} {H : Heap} {ptr : Felt}
    {handler : Felt → List Value → SystemCall.Reply} (h : op.Contract H ptr handler) :
    SyscallIo op H ptr (fun _ _ g as => ((handler g as).flag, (handler g as).data)) :=
  fun a gas args addr input => ⟨handler gas args, h a gas args addr input, rfl, rfl⟩

/-- **Refutable** by an actual reply with a different flag. -/
theorem syscall_io_refutable {op : SystemCall} {H : Heap} {ptr : Felt} {io : SyscallTranscript}
    {a : Nat} {gas : Felt} {args : List Value} {r : SystemCall.Reply}
    (addr : op.Address ptr a) (input : op.InputAt H a gas args) (output : op.OutputAt H a r)
    (differs : r.flag ≠ (io op ptr gas args).1) : ¬ SyscallIo op H ptr io := by
  intro h
  obtain ⟨r', out, flag, -⟩ := h a gas args addr input
  cases output.unique out
  exact differs flag

/-- **Refutable** by an actual record the host relation rejects. -/
theorem cheatcode_refutable {host : Cheatcode.Handler} {H : Heap} {selector : Int}
    {vs ws : List Value} {req : Cheatcode.Request} (rec : Cheatcode.Record H selector vs ws req)
    (reject : ∀ input output, ¬ host selector input output) :
    ¬ CheatcodeAnswered host H selector vs ws := by
  intro h
  obtain ⟨i, o, a, _, _, _, ok⟩ := h req rec
  rw [rec.1] at ok
  exact reject i a ok

/-- **Scope.** A non-host site carries no guard. -/
theorem rename_unguarded (A : HostAnswers) : hostGuard A .rename = none := rfl

/-- **Scope.** Every log entry is an actual guarded invocation with its relation. -/
theorem logged_is_invocation {P : Nat → Option Refine.PStmt} {g : Nat → Option Guard}
    {H : RunContext} {x : Inst} (h : Logged P g H x) :
    ∃ sem args brs, P x.1 = some (.invoke sem args brs) ∧ (sem H).rel x.2.1 x.2.2.1 x.2.2.2 := by
  obtain ⟨sem, args, brs, -, hp, -, rel⟩ := h
  exact ⟨sem, args, brs, hp, rel⟩

end HairyCairoChecker.V1.HostTests
