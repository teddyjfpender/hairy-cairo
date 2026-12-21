import HairyCairoChecker.Trust.Host

/-! # Non-vacuity and refusal tests for the runner and host contracts

Kernel-checked regression tests, built with the library and covered by the
axiom audit.

* **Program tail.** A memory with the RET after a three-word image satisfies
  `ProgramTail`; a memory without it does not.
* **EC allocation.** Two disjoint boxes satisfy `EcInitAlloc`; two
  overlapping boxes do not.
* **Syscall I/O.** The existing per-pointer premise `SystemCall.Contract`
  implies `SyscallIo` for the handler's flag and data, so the contract is
  satisfiable whenever that premise is. An actual reply whose flag differs
  from the transcript refutes it.
* **Cheatcode.** An actual record whose host relation fails refutes
  `CheatcodeAnswered`.
* **Runtime contracts.** `BuiltinCosts` and `ReturnedBlock` hold in a
  concrete zero memory and fail in a memory of large values. `DictAccessGet`
  holds for a concrete one-access history, and an access record with no
  closing cell refutes it. `ArenaFresh` holds for a concrete first
  allocation, and an actual allocation with disordered counters refutes it.
  `SquashRuntime` holds wherever the spec's squash `Conditions` do, and a
  non-canonical arena pointer refutes it.
* **Scope.** Only syscall, cheatcode, `ec_state_init`, dictionary and price
  sites are guarded, and the guarded lift logs only invocations of the run.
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

/-! ## Runtime contracts -/

/-- A heap below `11`, so that a pointer's effective address is canonical. -/
theorem canonical_of_small {H : Heap} {p : Felt} {a : Nat} {x : Felt}
    (addr : Sierra.Dictionary.Address p a) (some_ : H a = some x) (small : ∀ n, 10 < n → H n = none) :
    a = p.val := by
  have prime := PRIME_eq
  by_cases lt : a < PRIME
  · rw [addr.1, Nat.mod_eq_of_lt lt]
  · rw [small a (by omega)] at some_
    cases some_

/-- **Satisfiable.** A zero memory has every price slot below the cap. -/
theorem builtin_costs_satisfiable : BuiltinCosts ⟨fun _ => some 0, 0⟩ :=
  ⟨⟨0, rfl⟩, fun _ _ => ⟨0, rfl, by decide⟩⟩

/-- **Refutable.** A memory of `2^32` values breaks the bound. -/
theorem builtin_costs_refutable : ¬ BuiltinCosts ⟨fun _ => some (Felt.ofNat' (2 ^ 32)), 0⟩ := by
  rintro ⟨-, h⟩
  obtain ⟨v, hv, lt⟩ := h 0 (by decide)
  cases Option.some.inj hv
  revert lt
  decide

/-- **Satisfiable.** Sixteen zero words are below `2^32`. -/
theorem returned_block_satisfiable : ReturnedBlock ⟨fun _ => some 0, 0⟩ [[0]] := by
  intro p _
  refine ⟨List.replicate 16 0, rfl, fun w hw => ?_⟩
  rw [(List.mem_replicate.mp hw).2]
  decide

/-- **Refutable.** A block of `2^32` words is not checked. -/
theorem returned_block_refutable : ¬ ReturnedBlock ⟨fun _ => some (Felt.ofNat' (2 ^ 32)), 0⟩ [[0]] := by
  intro h
  obtain ⟨block, read, small⟩ := h 0 rfl
  have whole : Heap.read (fun _ => some (Felt.ofNat' (2 ^ 32))) (0 : Felt) 16 =
      some (List.replicate 16 (Felt.ofNat' (2 ^ 32))) := rfl
  have e := Option.some.inj (read.symm.trans whole)
  have big := small (Felt.ofNat' (2 ^ 32)) (by rw [e]; simp)
  revert big
  decide

/-- One access to key `7`, from zero to `5`, at addresses `0..2`. -/
def accessHeap : Heap := fun n => if n = 0 then some 7 else if n = 1 then some 0 else
  if n = 2 then some 5 else none

theorem accessHeap_small : ∀ n, 10 < n → accessHeap n = none := by
  intro n h
  simp only [accessHeap]
  split <;> (try omega)
  split <;> (try omega)
  split <;> (try omega)
  rfl

/-- **Satisfiable** by a real record of a one-access history. -/
theorem dict_access_satisfiable : DictAccessGet accessHeap [[0], [7]] := by
  intro p key a previous hv addr opened
  simp only [List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  have ha := canonical_of_small addr opened.1 accessHeap_small
  obtain rfl : a = 0 := ha
  have prev : previous = 0 := Option.some.inj (opened.2.symm.trans rfl)
  subst prev
  refine ⟨fun _ => 0, Sierra.Dictionary.update (fun _ => 0) 7 5, 0, 0, rfl, rfl, .empty, ?_⟩
  exact .next .empty ⟨rfl, rfl⟩ ⟨by decide, rfl⟩

/-- **Refutable.** An access whose closing cell is absent is no history step. -/
theorem dict_access_refutable {H : Heap} {p key previous : Felt} {a : Nat}
    (addr : Sierra.Dictionary.Address p a) (opened : Sierra.Dictionary.Open H a key previous)
    (open_end : H (a + 2) = none) : ¬ DictAccessGet H [[p], [key]] := by
  intro h
  obtain ⟨_, _, start, j, rfl, -, -, nxt⟩ := h p key a previous rfl addr opened
  cases nxt with
  | next _ _ closed =>
    obtain ⟨-, last⟩ := closed
    have e : start + j * 3 + 3 - 1 = start + j * 3 + 2 := by omega
    rw [e, open_end] at last
    cases last

/-- A first allocation: the arena triple `(10, 0, 0)` at `0..2`, its
successor at `3..5`, and the start `100` in info slot `10`. -/
def arenaHeap : Heap := fun n =>
  if n = 0 then some 10 else if n = 1 then some 0 else if n = 2 then some 0 else
  if n = 3 then some 10 else if n = 4 then some 1 else if n = 5 then some 0 else
  if n = 10 then some 100 else none

theorem arenaHeap_small : ∀ n, 10 < n → arenaHeap n = none := by
  intro n h
  simp only [arenaHeap]
  repeat (split <;> (try omega))
  rfl

/-- **Satisfiable** by a real first allocation. -/
theorem arena_satisfiable : ArenaFresh arenaHeap [[3]] := by
  intro p a info count finalized start hv addr alloc
  simp only [List.cons.injEq, and_true] at hv
  subst hv
  obtain ⟨le, h0, h1, h2, h3, -, -, -⟩ := alloc
  have ha := canonical_of_small addr h3 arenaHeap_small
  obtain rfl : a = 3 := ha
  have e0 : info = 10 := Option.some.inj (h0.symm.trans rfl)
  have e1 : count = 0 := Option.some.inj (h1.symm.trans rfl)
  have e2 : finalized = 0 := Option.some.inj (h2.symm.trans rfl)
  subst e0 e1 e2
  refine ⟨by decide, by decide, by decide, fun i j x hi hj _ _ => ?_⟩
  have z : (0 : Felt).val = 0 := rfl
  omega

/-- **Refutable.** An actual allocation whose finalization count exceeds
its allocation count breaks the arena conditions. -/
theorem arena_refutable {H : Heap} {p info count finalized start : Felt} {a : Nat}
    (addr : Sierra.Dictionary.Address p a)
    (alloc : Sierra.Dictionary.Allocation H a info count finalized start)
    (bad : count.val < finalized.val) : ¬ ArenaFresh H [[p]] := by
  intro h
  have := (h p a info count finalized start rfl addr alloc).ordered
  omega

/-- **Satisfiable** wherever the spec's squash premises are. -/
theorem squash_of_conditions {H : Heap} {rc gas arena last start endRc endGas endArena out stop : Felt}
    (ok : Refine.Squash.Conditions H rc gas arena last start endRc out) :
    SquashRuntime H [[rc], [gas], [arena], [last]] [[endRc], [endGas], [endArena], [out, stop]] := by
  intro rc' gas' arena' last' endRc' endGas' endArena' out' stop' hv hw
  simp only [List.cons.injEq, and_true] at hv hw
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hw
  exact ⟨ok.rcBound, ok.arenaBound, ok.outputBound, start, ok.inputBound, ok.registered⟩

/-- **Refutable** by a non-canonical arena pointer. -/
theorem squash_refutable {H : Heap} {rc gas arena last endRc endGas endArena out stop : Felt}
    (bad : 2 ^ 64 ≤ arena.val) :
    ¬ SquashRuntime H [[rc], [gas], [arena], [last]] [[endRc], [endGas], [endArena], [out, stop]] := by
  intro h
  have := (h rc gas arena last endRc endGas endArena out stop rfl rfl).2.1
  omega

/-- **Scope.** A plain store is not a runtime site either. -/
theorem storeTemp_unguarded (A : HostAnswers) : hostGuard A .storeTemp = none := rfl

end HairyCairoChecker.V1.HostTests
