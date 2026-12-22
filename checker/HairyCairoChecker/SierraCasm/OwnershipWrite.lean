import HairyCairoChecker.SierraCasm.OwnershipFlow
import HairyCairoChecker.SierraCasm.OwnershipFresh
import HairyCairoSpec.Refine.OwnershipCell

/-! # Write freshness at every write site, under the allocator contract

`Fresh.box_fresh` proves the stores of `into_box` fresh when the trace
reaches the statement's first word. A run could still execute a later store
of the block without its first word, by jumping, calling or returning into
the middle of it. This file excludes that and states freshness at every
step that executes a store.

* `Guards`: pairs `(a, b)`. Offset `a` is guarded and may be entered only by
  falling through from offset `b`. `guardsOf` guards every instruction of an
  `into_box` block but the first, with the previous instruction as `b`.
* `guardOk` is decidable. Every guarded offset is an entry and has one
  predecessor; no function entry is guarded; no jump, `jnz` or `call` target
  and no `call` return site is guarded; and an instruction falls through to a
  guarded offset only when it is that offset's predecessor.
* `back_step`: in the invariant of `Flow`, whose frame chain holds only
  return sites of `call` entries, a step that lands on a guarded offset was at
  its predecessor. `chain` follows a block back to its first word.
* `program_write_fresh`: for a program that passes `verifyWrite`, in every
  run of the backend theorem, under `AllocatorContract` with the artifact's
  sites and the layout derived from the relocation:
  - every step at the `j`-th store of a nonempty `into_box` is `j` steps after
    a step at its first word, and the cell `P + j` it stores is its first
    access, where `P` is the hint's pointer;
  - every step at an `array_new` allocates, at that step, a fresh segment
    disjoint from every other allocation;
  - every step at a `blake2s` fixes eight owned cells, those of its hint's
    segment (`blakeOk`, `AllocatorContract.blake_owned`).
* `write_fresh` is the same statement for any `LiveTrace`, so that
  `OwnershipMemory` can state all write sites of one trace together.

The ledger of `Own.program_sound` does not list the reads and writes of the
`blake2s` opcode extension, because `Accesses` does not. `noBlake` says that a
program has none; the append check still requires it.

`array_append` stores stay open: they need `AppendProvenance`, which is not
part of the contract.
-/

namespace HairyCairoChecker.V1.Write

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoSpec.Trust HairyCairoChecker.V1.Own HairyCairoChecker.V1.Flow

/-! ## Guarded offsets -/

/-- Guarded offsets, each with the one offset that may fall through to it. -/
abbrev Guards := List (Nat × Nat)

/-- Offset `a` is guarded. -/
def prot (g : Guards) (a : Nat) : Bool := g.any fun e => e.1 == a

/-- Falling through from `o` reaches a guarded offset only from its predecessor. -/
def fallOk (g : Guards) (o : Nat) (ins : Instr) : Bool :=
  !prot g (o + ins.size) || g.contains (o + ins.size, o)

/-- A relative target of `o` is not guarded. -/
def farOk (g : Guards) (o : Nat) (v : Int) : Bool := (target o v).all fun x => !prot g x

/-- An immediate target is not guarded. Other targets are refused by `flowOk`. -/
def tgtOk (g : Guards) (o : Nat) : DerefOrImm → Bool
  | .imm v => farOk g o v
  | _ => true

/-- The transfers of the entry at `o` respect the guards. -/
def transferOk (g : Guards) (o : Nat) (ins : Instr) : Bool :=
  match ins.body with
  | .assertEq .. | .qm31 .. | .blake .. | .addAp _ => fallOk g o ins
  | .jump tg _ => tgtOk g o tg
  | .jnz tg _ => fallOk g o ins && tgtOk g o tg
  | .call tg _ => !prot g (o + ins.size) && tgtOk g o tg
  | .ret => true

/-- **The guard check.** -/
def guardOk (t : Table) (g : Guards) (entries : List Nat) : Bool :=
  g.all (fun e => t.start e.1 && g.all fun e' => e.1 != e'.1 || e.2 == e'.2) &&
    entries.all (fun e => !prot g e) &&
    (List.range t.size).all fun o =>
      match t.at o with
      | some (ins, _) => transferOk g o ins
      | none => true

theorem prot_of_mem {g : Guards} {a b : Nat} (h : (a, b) ∈ g) : prot g a = true :=
  List.any_eq_true.mpr ⟨_, h, by simp⟩

theorem guard_start {t : Table} {g : Guards} {entries : List Nat} (gk : guardOk t g entries = true)
    {a : Nat} (pa : prot g a = true) : t.start a = true := by
  simp only [guardOk, Bool.and_eq_true, List.all_eq_true] at gk
  obtain ⟨e, mem, ea⟩ := List.any_eq_true.mp pa
  simp only [beq_iff_eq] at ea
  exact ea ▸ (gk.1.1 e mem).1

theorem guard_func {t : Table} {g : Guards} {entries : List Nat} (gk : guardOk t g entries = true)
    {a b b' : Nat} (h : (a, b) ∈ g) (h' : (a, b') ∈ g) : b = b' := by
  simp only [guardOk, Bool.and_eq_true, List.all_eq_true] at gk
  have := (gk.1.1 _ h).2 _ h'
  simpa using this

theorem guard_entry {t : Table} {g : Guards} {entries : List Nat} (gk : guardOk t g entries = true)
    {e : Nat} (he : e ∈ entries) : prot g e = false := by
  simp only [guardOk, Bool.and_eq_true, List.all_eq_true] at gk
  simpa using gk.1.2 e he

theorem transfer_at {t : Table} {g : Guards} {entries : List Nat} (gk : guardOk t g entries = true)
    {o : Nat} {ins : Instr} {f : Option Footprint} (e : t.at o = some (ins, f)) :
    transferOk g o ins = true := by
  simp only [guardOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at gk
  have := gk.2 o (Table.at_lt e)
  simpa [e] using this

theorem transfer_call {g : Guards} {o : Nat} {ins : Instr} (h : transferOk g o ins = true)
    (ic : isCall ins = true) : prot g (o + ins.size) = false := by
  rcases ins with ⟨body, inc⟩
  cases body <;> simp_all [transferOk, isCall]

theorem fall_back {g : Guards} {o : Nat} {ins : Instr} (h : fallOk g o ins = true) {a : Nat}
    (e : a = o + ins.size) (pa : prot g a = true) : (a, o) ∈ g := by
  subst e
  simp only [fallOk, pa, Bool.not_true, Bool.false_or] at h
  exact List.contains_iff_mem.mp h

theorem far_not {g : Guards} {o : Nat} {v : Int} (h : farOk g o v = true) (h0 : 0 ≤ (o : Int) + v) :
    prot g ((o : Int) + v).toNat = false := by
  simpa [farOk, target, h0] using h

/-! ## Backward steps -/

/-- **A step onto a guarded offset comes from its predecessor.** -/
theorem back_step {ws : List Int} {t : Table} {rets : Nat → Bool} {entries : List Nat}
    (ok : flowOk ws t rets entries = true) {g : Guards} (gk : guardOk t g entries = true)
    {m : Memory} {base : Nat} (hl : Loaded m base ws) (hb : base + ws.length < 2 ^ 64) {F₀ : Nat}
    {x y : Registers} (retPc : ∀ o, rets o = true → x.pc = base + o → x.fp ≠ F₀)
    (runtime : base + ws.length ≤ x.pc → Loaded m x.pc retInstr.words)
    (inv : Inv m base ws t F₀ x) (step : Step m x y) {a : Nat} (hy : y.pc = base + a)
    (pa : prot g a = true) : ∃ b, (a, b) ∈ g ∧ x.pc = base + b := by
  have alt : a < ws.length := flowOk_lt ok (guard_start gk pa)
  have viaRet : ∀ {r : Felt}, Good base t r.val → y.pc = r.val → False := by
    intro r good e
    obtain ⟨o₁, ho, _, rs⟩ := good
    obtain ⟨o', ins', f', e', ic, so⟩ := Table.retSite_call rs
    have np := transfer_call (transfer_at gk e') ic
    have : a = o₁ := by omega
    rw [this, ← so, np] at pa
    contradiction
  rcases inv.pc with ⟨o, pc, st⟩ | ⟨rt, cal⟩
  · obtain ⟨⟨ins, f⟩, e⟩ := Table.start_iff.mp st
    obtain ⟨sl, hv, so⟩ := flowOk_entry ok e
    have tk := transfer_at gk e
    have hlo : o < ws.length := flowOk_lt ok st
    have hl' : Loaded m x.pc ins.words := pc ▸ loaded_slice hl sl
    have sem := Instr.sem_of_step hv hl' step
    have fall : ∀ (ins : Instr), fallOk g o ins = true → y.pc = x.pc + ins.size →
        ∃ b, (a, b) ∈ g ∧ x.pc = base + b :=
      fun ins fk hpc => ⟨o, fall_back fk (by omega) pa, pc⟩
    have big := prime_big
    rcases ins with ⟨body, inc⟩
    cases body with
    | assertEq a' r =>
      obtain ⟨_, hpc, _, _⟩ := sem
      exact fall _ tk hpc
    | qm31 d op a' b' =>
      obtain ⟨_, hpc, _, _⟩ := sem
      exact fall _ tk hpc
    | blake s c b' l =>
      obtain ⟨_, hpc, _, _⟩ := sem
      exact fall _ tk hpc
    | addAp r =>
      obtain ⟨_, _, hpc, _, _⟩ := sem
      exact fall _ tk hpc
    | jump tg rel =>
      cases tg with
      | deref _ => simp [succOk] at so
      | imm v =>
        cases rel
        · simp [succOk] at so
        · obtain ⟨w, hw, hpc, _, _⟩ := sem
          simp only [DerefOrImm.eval, Option.some.injEq] at hw
          subst hw
          simp only [transferOk, tgtOk] at tk
          simp only [succOk, target] at so
          split at so
          · next h0 =>
            simp only [Option.any_some] at so
            have lt := flowOk_lt ok so
            have e2 : y.pc = base + ((o : Int) + v).toNat := by
              rw [hpc]; simp only [jumpTarget, ↓reduceIte]; rw [rel_target (by omega) (by omega), pc]
              omega
            have : a = ((o : Int) + v).toNat := by omega
            rw [this, far_not tk h0] at pa
            contradiction
          · simp at so
    | jnz tg c =>
      cases tg with
      | deref _ => simp [succOk] at so
      | imm v =>
        obtain ⟨xv, _, z, nz, _, _⟩ := sem
        simp only [transferOk, tgtOk, Bool.and_eq_true] at tk
        simp only [succOk, target, Bool.and_eq_true] at so
        obtain ⟨_, s2⟩ := so
        by_cases h : xv = 0
        · exact fall _ tk.1 (z h)
        · obtain ⟨w, hw, hpc⟩ := nz h
          simp only [DerefOrImm.eval, Option.some.injEq] at hw
          subst hw
          split at s2
          · next h0 =>
            simp only [Option.any_some] at s2
            have lt := flowOk_lt ok s2
            have e2 : y.pc = base + ((o : Int) + v).toNat := by
              rw [hpc, rel_target (by omega) (by omega), pc]
              omega
            have : a = ((o : Int) + v).toNat := by omega
            rw [this, far_not tk.2 h0] at pa
            contradiction
          · simp at s2
    | call tg rel =>
      cases tg with
      | deref _ => simp [succOk] at so
      | imm v =>
        cases rel
        · simp [succOk] at so
        · obtain ⟨w, hw, _, _, hpc, _, _⟩ := sem
          simp only [DerefOrImm.eval, Option.some.injEq] at hw
          subst hw
          simp only [transferOk, tgtOk, Bool.and_eq_true] at tk
          simp only [succOk, target, Bool.and_eq_true] at so
          obtain ⟨_, s2⟩ := so
          split at s2
          · next h0 =>
            simp only [Option.any_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at s2
            rcases s2 with s2 | ⟨s3, _⟩
            · have lt := flowOk_lt ok s2
              have e2 : y.pc = base + ((o : Int) + v).toNat := by
                rw [hpc]; simp only [jumpTarget, ↓reduceIte]; rw [rel_target (by omega) (by omega), pc]
                omega
              have : a = ((o : Int) + v).toNat := by omega
              rw [this, far_not tk.2 h0] at pa
              contradiction
            · have e2 : y.pc = base + ((o : Int) + v).toNat := by
                rw [hpc]; simp only [jumpTarget, ↓reduceIte]; rw [rel_target (by omega) (by omega), pc]
                omega
              omega
          · simp at s2
    | ret =>
      have hr : rets o = true := by simpa [succOk] using so
      have ne := retPc o hr pc
      have hi : (⟨.ret, inc⟩ : Instr) = retInstr := by
        cases inc
        · rfl
        · simp [Instr.valid, Instr.rawOffsets] at hv
      rw [hi] at sem
      obtain ⟨r, g', h1, good, _, _⟩ := inv.frame.callee ne
      obtain ⟨r', g'', e1, _, hpc, _, _⟩ := sem
      rw [read_fp, h1] at e1
      cases e1
      exact (viaRet good hpc).elim
  · obtain ⟨r, g', h1, good, _, _⟩ := cal
    obtain ⟨r', g'', e1, _, hpc, _, _⟩ := Instr.sem_of_step (by decide) (runtime rt) step
    rw [read_fp, h1] at e1
    cases e1
    exact (viaRet good hpc).elim

/-! ## Following a block back to its first word -/

/-- The offset of the `j`-th instruction of a block at `s`. -/
def posOf (s : Nat) (code : List Instr) (j : Nat) : Nat := s + codeSize (code.take j)

/-- Every instruction of a block but the first is guarded by the previous one. -/
def blockGuards (s : Nat) (code : List Instr) : Guards :=
  (List.range code.length).filterMap fun j =>
    if j = 0 then none else some (posOf s code j, posOf s code (j - 1))

theorem blockGuards_mem {s : Nat} {code : List Instr} {j : Nat} (h0 : 0 < j) (hj : j < code.length) :
    (posOf s code j, posOf s code (j - 1)) ∈ blockGuards s code := by
  simp only [blockGuards, List.mem_filterMap, List.mem_range]
  exact ⟨j, hj, by simp [Nat.pos_iff_ne_zero.mp h0]⟩

/-- **Back to the first word.** If every step onto a guarded offset comes from
its predecessor, no initial state is guarded and a block's offsets are
guarded in order, then a state at the block's `j`-th instruction is `j` steps
after a state at its first word. -/
theorem chain {tr : Nat → Registers} {N base : Nat} {g : Guards}
    (back : ∀ k, k < N → ∀ a, (tr (k + 1)).pc = base + a → prot g a = true →
      ∃ b, (a, b) ∈ g ∧ (tr k).pc = base + b)
    (init : ∀ a, (tr 0).pc = base + a → prot g a = false)
    (func : ∀ {a b b'}, (a, b) ∈ g → (a, b') ∈ g → b = b')
    {s : Nat} {code : List Instr}
    (cov : ∀ j, 0 < j → j < code.length → (posOf s code j, posOf s code (j - 1)) ∈ g) :
    ∀ j, j < code.length → ∀ k, k ≤ N → (tr k).pc = base + posOf s code j →
      j ≤ k ∧ (tr (k - j)).pc = base + s
  | 0, _, k, _, pc => ⟨Nat.zero_le _, by simpa [posOf, codeSize] using pc⟩
  | j + 1, hj, 0, _, pc => by
    have := init _ pc
    rw [prot_of_mem (cov (j + 1) (by omega) hj)] at this
    contradiction
  | j + 1, hj, k + 1, hk, pc => by
    have mem := cov (j + 1) (by omega) hj
    obtain ⟨b, mb, pb⟩ := back k (by omega) _ pc (prot_of_mem mem)
    have eb := func mem mb
    simp only [Nat.add_sub_cancel] at eb
    obtain ⟨le, e⟩ := chain back init func cov j (by omega) k (by omega) (eb ▸ pb)
    exact ⟨by omega, by simpa using e⟩

/-! ## The checks of a program -/

/-- The code of statement `i` when it is an `into_box`. -/
def boxCode (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) (i : Nat) :
    Option (List Instr) :=
  match instAt p c cert md i, compAt p c cert md envs i with
  | some (.intoBox _, _, _), some comp => some comp.code
  | _, _ => none

/-- The guards of every `into_box` block of a program. -/
def guardsOf (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) : Guards :=
  (List.range p.stmts.size).flatMap fun i =>
    match boxCode p c cert md envs i with
    | some code => blockGuards (pcOfCert cert i) code
    | none => []

theorem guardsOf_cov {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}
    {i nc : Nat} {as : List Nat} {brs : List SBranch} {comp : Compiled} (hi : i < p.stmts.size)
    (inst : instAt p c cert md i = some (.intoBox nc, as, brs))
    (hcomp : compAt p c cert md envs i = some comp) :
    ∀ j, 0 < j → j < comp.code.length →
      (posOf (pcOfCert cert i) comp.code j, posOf (pcOfCert cert i) comp.code (j - 1)) ∈
        guardsOf p c cert md envs := by
  intro j h0 hj
  simp only [guardsOf, List.mem_flatMap, List.mem_range]
  refine ⟨i, hi, ?_⟩
  simp only [boxCode, inst, hcomp]
  exact blockGuards_mem h0 hj

/-- Every `array_new` statement carries the artifact's `AllocSegment { dst: [ap + 0] }` site. -/
def newOk (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (sites : List AllocSite) : Bool :=
  (List.range p.stmts.size).all fun i =>
    match instAt p c cert md i with
    | some (.arrayNew, _, _) => sites.contains ⟨pcOfCert cert i, tmp 0, none⟩
    | _ => true

/-- The instruction uses the `blake2s` opcode extension. -/
def isBlake (ins : Instr) : Bool :=
  match ins.body with
  | .blake .. => true
  | _ => false

/-- No entry of the table is a `blake2s` instruction. -/
def noBlake (t : Table) : Bool :=
  (List.range t.size).all fun o =>
    match t.at o with
    | some (ins, _) => !isBlake ins
    | none => true

/-- The code is one valid `blake2s` instruction. -/
def blakeCode (code : List Instr) : Bool :=
  match code with
  | [ins] => isBlake ins && ins.valid
  | _ => false

/-- Every `blake2s` statement is one instruction at its word, which carries the
artifact's `AllocConstantSize { size: 8, dst: [ap + 0] }` site. -/
def blakeOk (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (sites : List AllocSite) : Bool :=
  (List.range p.stmts.size).all fun i =>
    match instAt p c cert md i, compAt p c cert md envs i with
    | some (.blake _, _, _), some comp =>
      sites.contains ⟨pcOfCert cert i, tmp 0, some 8⟩ && blakeCode comp.code &&
        Fresh.slice c.bytecode.toList (pcOfCert cert i) (wordsOf comp.code)
    | some (.blake _, _, _), none => false
    | _, _ => true

/-- **The write-freshness check of a program**, for the artifact's allocation sites. -/
def verifyWrite (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (sites : List AllocSite) : Bool :=
  verifyFlow p c cert md envs && guardOk (table p c cert md envs) (guardsOf p c cert md envs) (entriesOf cert) &&
    Fresh.boxOk p c cert md envs sites && newOk p c cert md sites && blakeOk p c cert md envs sites

/-- The statements whose write obligation `program_write_fresh` covers: every
`into_box`, `array_new` and `blake2s`. `array_append` is not listed. -/
def freshStatements (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) : List Nat :=
  (List.range p.stmts.size).filter fun i =>
    match instAt p c cert md i with
    | some (.intoBox _, _, _) | some (.arrayNew, _, _) | some (.blake _, _, _) => true
    | _ => false

/-- The receipt's verdict: the artifact's sites derive, and the program passes
`verifyWrite` for them. -/
def contractOk (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) : Bool :=
  match Alloc.allocSites c with
  | some sites => verifyWrite p c cert md envs sites
  | none => false

/-! ## Freshness at every write site -/

/-- What `verifyWrite` proves of a run under the allocator contract. -/
structure WriteFresh (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (R : Relocation) (allocs : List Allocation) (m : Memory) (base : Nat) (tr : Nat → Registers)
    (N : Nat) : Prop where
  /-- Every step at the `j`-th store of a nonempty `into_box` is `j` steps after
  a step at its first word, whose `[ap]` holds the hint's pointer `P`, and the
  cell `P + j` it stores is its first access. -/
  box : ∀ i nc as brs comp, i < p.stmts.size → instAt p c cert md i = some (.intoBox nc, as, brs) →
    compAt p c cert md envs i = some comp → 0 < nc →
    ∀ j, j < comp.code.length → ∀ k, k < N → (tr k).pc = base + posOf (pcOfCert cert i) comp.code j →
      j ≤ k ∧ (tr (k - j)).pc = base + pcOfCert cert i ∧
        ∃ P : Felt, (tmp 0).read m (tr (k - j)) = some P ∧
          HeapFirst m tr N (R.layout c.bytecode.toList (tr 0).fp) (P.val + j) k
  /-- An `into_box` of a zero-size value reads no heap cell. -/
  empty : ∀ i as brs comp, i < p.stmts.size → instAt p c cert md i = some (.intoBox 0, as, brs) →
    compAt p c cert md envs i = some comp →
    ∀ j, j < comp.code.length → ∀ k, k < N → (tr k).pc = base + posOf (pcOfCert cert i) comp.code j →
      ∀ cell, Accesses m (tr k) cell → cell < R.floor
  /-- Every step at an `array_new` allocates a segment at that step. -/
  new : ∀ i as brs, i < p.stmts.size → instAt p c cert md i = some (.arrayNew, as, brs) →
    ∀ k, k < N → (tr k).pc = base + pcOfCert cert i →
      ∃ a ∈ allocs, a.step = k ∧ AllocSite.Hit base m (tr k) ⟨pcOfCert cert i, tmp 0, none⟩ a
  /-- Every step at a `blake2s` fixes the eight cells at the hint's pointer `P`,
  and it is the first step to read or fix any of them. -/
  hash : ∀ i last as brs, i < p.stmts.size → instAt p c cert md i = some (.blake last, as, brs) →
    ∀ k, k < N → (tr k).pc = base + pcOfCert cert i →
      ∃ P : Felt, (tmp 0).read m (tr k) = some P ∧
        ∀ j, j < 8 → OwnedCell R.floor allocs m tr N (P.val + j) k

/-- `verifyWrite` proves `WriteFresh` for every live trace. -/
theorem write_fresh {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}
    {sites : List AllocSite} (ok : verifyWrite p c cert md envs sites = true) {m : Memory} {base : Nat}
    {tr : Nat → Registers} {N : Nat}
    (live : LiveTrace p c cert md envs (innerAt p c cert md envs) m base tr N) {R : Relocation}
    {makers : List Nat} {allocs : List Allocation}
    (hc : AllocatorContract R base c.bytecode.toList sites makers m tr N allocs) :
    WriteFresh p c cert md envs R allocs m base tr N := by
  simp only [verifyWrite, verifyFlow, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨ctl, _⟩, gk⟩, box⟩, nw⟩, bl⟩ := ok
  have flow := controlOk_flow ctl
  have back : ∀ k, k < N → ∀ a, (tr (k + 1)).pc = base + a → prot (guardsOf p c cert md envs) a = true →
      ∃ b, (a, b) ∈ guardsOf p c cert md envs ∧ (tr k).pc = base + b :=
    fun k hk a hy pa => back_step flow gk live.code live.bound (live.rets k hk) (live.runtime k hk)
      (live.inv k (by omega)) (live.trace k hk) hy pa
  have init : ∀ a, (tr 0).pc = base + a → prot (guardsOf p c cert md envs) a = false := by
    intro a pc
    obtain ⟨e, emem, epc⟩ := live.entry
    have : a = e := by omega
    exact this ▸ guard_entry gk emem
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i nc as brs comp hi inst hcomp pos j hj k hk pc
    obtain ⟨le, pc0⟩ := chain back init (guard_func gk) (guardsOf_cov hi inst hcomp) j hj k (by omega) pc
    obtain ⟨rb, built⟩ := Fresh.compAt_intoBox inst hcomp
    have len := (intoBox_code (m := m) built pos).1
    obtain ⟨P, hP, fr⟩ := Fresh.box_fresh box live.image hc live.trace hi inst hcomp pos (k₀ := k - j)
      (by omega) pc0
    refine ⟨le, pc0, P, hP, ?_⟩
    have := fr j (by omega) (by omega)
    rwa [Nat.sub_add_cancel le] at this
  · intro i as brs comp hi inst hcomp j hj k hk pc cell acc
    exact Fresh.box_empty box live.image hc.seg hi inst hcomp hj hk pc acc
  · intro i as brs hi inst k hk pc
    have row := List.all_eq_true.mp nw i (List.mem_range.mpr hi)
    simp only [inst, List.contains_iff_mem] at row
    exact hc.complete k hk _ row pc
  · intro i last as brs hi inst k hk pc
    have row := List.all_eq_true.mp bl i (List.mem_range.mpr hi)
    cases hcomp : compAt p c cert md envs i with
    | none => simp [inst, hcomp] at row
    | some comp =>
      simp only [inst, hcomp, Bool.and_eq_true, List.contains_iff_mem] at row
      obtain ⟨⟨site, code⟩, sl⟩ := row
      have hl := Fresh.loaded_slice live.image sl
      unfold blakeCode at code
      split at code
      · next ins e =>
        simp only [Bool.and_eq_true] at code
        obtain ⟨isB, valid⟩ := code
        have hl' : Loaded m (tr k).pc ins.words := by
          rw [pc]; simpa [e, wordsOf] using hl
        rcases ins with ⟨body, inc⟩
        cases body <;> simp [isBlake] at isB
        exact hc.blake_owned live.trace valid site hk pc hl'
      · contradiction

/-- **Write freshness under the allocator contract.** For a program that
passes `verifyWrite` with the artifact's sites, the live run of the backend
theorem satisfies `WriteFresh` for every relocation and every list of
allocations that satisfy `AllocatorContract`, with the layout derived from the
relocation. -/
theorem program_write_fresh {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    {sites : List AllocSite} (ok : verifyWrite p c cert md r.envs sites = true) {f : SFunc}
    {args : List Sierra.Value} {m : Memory} {base : Nat} {s₀ t : Registers}
    (run : Automatic.Run p c cert md r f args m base s₀ t) :
    ∃ N, ∃ tr : Nat → Registers, tr 0 = s₀ ∧ tr N = t ∧ Trace m N tr ∧
      ∀ R makers allocs, AllocatorContract R base c.bytecode.toList sites makers m tr N allocs →
        WriteFresh p c cert md r.envs R allocs m base tr N := by
  have ctl := ok
  simp only [verifyWrite, verifyFlow, Bool.and_eq_true] at ctl
  obtain ⟨N, tr, h0, hn, live⟩ := live_trace ctl.1.1.1.1.1 run
  exact ⟨N, tr, h0, hn, live.trace, fun _ _ _ hc => write_fresh ok live hc⟩

/-! ## Non-vacuity and negative controls -/

/-- A two-store block at 0 (`demoAppend`'s stores) and a `ret` at 2, with the second store guarded. -/
def demoGuards : Guards := blockGuards 0 demoAppend.code

/-- **Non-vacuity.** The demo table passes the guard check with its block guarded. -/
theorem demo_guard : demoGuards = [(1, 0)] ∧ guardOk demoTable demoGuards [0] = true := by
  decide

/-- A jump into the second store of the block. -/
def jumpTable : Table :=
  #[some (⟨.jump (.imm 2) true, false⟩, none), none, some (demoStore 0, some .extend),
    some (demoStore 1, some .extend), some (retInstr, none)]

/-- **Negative control.** A jump onto a guarded store is refused, and so is a
function entry at it. -/
theorem demo_guard_jump :
    guardOk jumpTable [(3, 2)] [0] = true ∧ guardOk jumpTable [(2, 0)] [0] = false ∧
      guardOk demoTable demoGuards [1] = false := by
  decide

/-- **Negative control.** A `blake2s` entry fails `noBlake`. -/
theorem demo_blake :
    noBlake #[some (⟨.blake ⟨.fp, 0⟩ ⟨.fp, 1⟩ ⟨.fp, 2⟩ false, true⟩, none)] = false ∧
      noBlake demoTable = true := by
  decide

/-- The trust-policy contracts about memory (`tools/trust-policy.json`, default off).
`program_write_fresh` assumes only the first. -/
inductive AllocatorId where
  /-- The Cairo VM segment model after relocation, `HairyCairoSpec.Trust.AllocatorContract`. -/
  | segments
  /-- Pointers stay in the segment they were made for, `HairyCairoSpec.Trust.SegmentProvenance`. -/
  | provenance
  /-- What a caller hands to the entry function, `HairyCairoSpec.Trust.EntryContract`. -/
  | entry
  /-- What a caller checks about dictionaries, `HairyCairoSpec.Trust.ArenaCondition`. -/
  | arena
  deriving DecidableEq, Repr

/-- Public identifier of each memory contract, as `tools/trust-policy.json` declares it. -/
def AllocatorId.label : AllocatorId → String
  | .segments => "alloc.segments"
  | .provenance => "alloc.provenance"
  | .entry => "alloc.entry"
  | .arena => "arena.validated"

end HairyCairoChecker.V1.Write
