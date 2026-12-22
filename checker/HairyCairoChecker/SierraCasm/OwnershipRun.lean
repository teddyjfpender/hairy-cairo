import HairyCairoChecker.SierraCasm.OwnershipSites
import HairyCairoChecker.SierraCasm.Automatic
import HairyCairoSpec.Refine.OwnershipRun

/-! # A static ownership check and its soundness for every run

`HairyCairoSpec.Refine.OwnershipRun` gives every trace described by a layout
a placed ledger of its first heap accesses (`realize_placed`). This file adds
a decidable static check on the program image, `Own.verify`, that says which
instruction words may make those claims. `Own.sound` proves that for every
run that stays in the program, every claim of the realized ledger is made at
a word the check allowed.

* `deref ws k`: word `k` of the image decodes to an instruction whose second
  operand is `[op0 + off2]`. Only such a step can read a heap cell
  (`Accesses.direct_or_deref` together with `SegHyp`).
* `verify ws allowed`: every such word is allowed.
* `sound`: if `verify` accepts and a run stays in the loaded image (or at the
  runtime `ret`), then for every layout of the run's trace the realized
  ledger is placed, it claims exactly the first heap accesses, and each
  claim is made at an allowed word.

`sitesOf` computes the allowed words from the checked program. For each
statement `i` and each instruction `j` of the code the registry builds for
it, at word `pcOfCert cert i + codeSize (code.take j)`:

* a `[[c] + k]` instruction is listed with the statement's
  `Footprint.classify` class;
* the immediate slot after a two-word instruction is listed as `imm`.

A statement the registry does not build (a function call) lists the slot
after its first word as `imm` when that word decodes with an immediate.

`owned` allows the `through` sites of every class except `unmodeled`, plus
the immediate slots. `verifyProgram` also checks that the statements fit in
the bytecode. `program_sound` applies `sound` to the live runs of
`Automatic.Run`: a program that passes `verifyProgram` has, in every run the
backend theorem covers, a placed ledger of first heap accesses whose claims
are all at listed sites of modeled statements, or at immediate slots.

**What this does not prove.**
- An immediate slot is allowed because a small immediate decodes as an
  `[op0 + off2]` instruction. `verifyProgram` does not rule out a jump into
  one; `HairyCairoChecker.V1.Flow.verifyFlow` does, with a control-flow
  check and a frame-chain invariant (`Flow.program_flow_sound`).
- The realized ledger is the ledger of the run, fresh by construction. That
  each write site's store is a first access is proved separately, at the
  write site, in `HeapFirst`-form (`HairyCairoSpec.Refine.OwnershipFresh`,
  `HairyCairoChecker.V1.Fresh`).
- `SegHyp` and `Bounded` remain premises about the run's layout.

`demo_sound` is the non-vacuity witness on the real `array_append` code of
`OwnershipSites`. `demo_unlisted` is the negative control: the same image is
rejected when its pointer-operand words are not listed.
-/

namespace HairyCairoChecker.V1.Own

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership

/-- Word `k` of the image decodes to an instruction with an `[op0 + off2]` operand. -/
def deref (ws : List Int) (k : Nat) : Bool :=
  match ws[k]? with
  | some x =>
    match decode (Felt.ofInt x).val with
    | some i => decide (i.op1Addr = .op0)
    | none => false
  | none => false

/-- **The static check.** Every `[op0 + off2]` word of the image is allowed. -/
def verify (ws : List Int) (allowed : Nat → Bool) : Bool :=
  (List.range ws.length).all fun k => !deref ws k || allowed k

theorem verify_allowed {ws : List Int} {allowed : Nat → Bool} (ok : verify ws allowed = true)
    {k : Nat} (d : deref ws k = true) : allowed k = true := by
  have hk : k < ws.length := by
    unfold deref at d
    cases h : ws[k]? with
    | none => rw [h] at d; contradiction
    | some _ => exact (List.getElem?_eq_some_iff.mp h).1
  have := List.all_eq_true.mp ok k (List.mem_range.mpr hk)
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this with e | e
  · rw [d] at e; contradiction
  · exact e

/-- A run stays in the loaded image, or at the runtime `ret`. -/
def InImage (m : Memory) (base : Nat) (ws : List Int) (x : Registers) : Prop :=
  (base ≤ x.pc ∧ x.pc < base + ws.length) ∨ Loaded m x.pc retInstr.words

/-- A heap claim is made by a step reading through `[op0 + off2]`, at a word
of the image that `deref` marks. -/
theorem claim_deref_word {m : Memory} {tr : Nat → Registers} {N : Nat} {Lay : Layout}
    (seg : SegHyp m tr N Lay) {base : Nat} {ws : List Int} (hl : Loaded m base ws) {c k : Nat}
    (hf : HeapFirst m tr N Lay c k) (img : InImage m base ws (tr k)) :
    base ≤ (tr k).pc ∧ deref ws ((tr k).pc - base) = true := by
  obtain ⟨hk, lo, acc, _⟩ := hf
  rcases acc.direct_or_deref with d | ⟨w, i, a, y, hw, hi, e, _⟩
  · exact absurd (seg.ordered.below (seg.direct_runner hk d)) (Nat.not_lt.mpr lo)
  · rcases img with ⟨b1, b2⟩ | ret
    · have idx : (tr k).pc - base < ws.length := by omega
      have word := hl _ idx
      rw [Nat.add_sub_cancel' b1, hw] at word
      cases word
      refine ⟨b1, ?_⟩
      unfold deref
      simp only [List.getElem?_eq_getElem idx, hi, e, decide_true]
    · have := fetch_decode ret hw hi
      subst this
      exact absurd e (Ownership.Instr.op1Addr_ne (ins := retInstr) rfl)

/-- **Soundness for every run.** If the image passes `verify`, every run that
stays in it has, for every layout of its trace, a placed ledger that claims
exactly the run's first heap accesses, each at an allowed word. -/
theorem sound {ws : List Int} {allowed : Nat → Bool} (ok : verify ws allowed = true)
    {m : Memory} {base : Nat} (hl : Loaded m base ws) {live : Registers → Prop}
    (inImage : ∀ x, live x → InImage m base ws x) {N : Nat} {s t : Registers}
    (run : RunS m live N s t) :
    ∃ tr : Nat → Registers, tr 0 = s ∧ tr N = t ∧ Trace m N tr ∧
      ∀ Lay, SegHyp m tr N Lay → Bounded m tr N →
        (realize m tr N Lay).Placed m tr N Lay ∧
          (∀ c k, (∃ i j, (realize m tr N Lay).Claims i j c k) ↔ HeapFirst m tr N Lay c k) ∧
          ∀ {i j c k}, (realize m tr N Lay).Claims i j c k →
            base ≤ (tr k).pc ∧ allowed ((tr k).pc - base) = true := by
  obtain ⟨tr, h0, hn, ht, hlive, real⟩ := RunS.realize run
  refine ⟨tr, h0, hn, ht, fun Lay seg bd => ?_⟩
  obtain ⟨placed, iff⟩ := real Lay seg bd
  refine ⟨placed, iff, fun {i j c k} cl => ?_⟩
  have hf := (iff c k).mp ⟨i, j, cl⟩
  obtain ⟨b, d⟩ := claim_deref_word seg hl hf (inImage _ (hlive k hf.1))
  exact ⟨b, verify_allowed ok d⟩

/-! ## The allowed words of a checked program -/

/-- Why a word may read through `[op0 + off2]`. -/
inductive Origin where
  /-- A `[[c] + k]` instruction of a statement with this footprint. -/
  | through (f : Footprint)
  /-- The immediate slot of a two-word instruction. -/
  | imm
  deriving DecidableEq, Repr

/-- The origins the check accepts: every footprint but `unmodeled`, and immediates. -/
def Origin.modeled : Origin → Bool
  | .through f => f != .unmodeled
  | .imm => true

/-- The listed words of one compiled statement starting at `pc`. -/
def codeSites (pc : Nat) (f : Footprint) (code : List Instr) : List (Nat × Origin) :=
  (List.range code.length).flatMap fun j =>
    match code[j]? with
    | some ins =>
      let o := pc + codeSize (code.take j)
      (if ins.through.isSome then [(o, .through f)] else []) ++
        (if ins.size = 2 then [(o + 1, .imm)] else [])
    | none => []

/-- The immediate slot of a statement the registry does not build (a function
call), when its first word decodes to an instruction with an immediate. -/
def glueSites (ws : List Int) (pc : Nat) : List (Nat × Origin) :=
  match ws[pc]? with
  | some x =>
    match decode (Felt.ofInt x).val with
    | some i => if i.op1Addr = .imm then [(pc + 1, .imm)] else []
    | none => []
  | none => []

/-- The listed words of every statement of the program. -/
def sitesOf (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) :
    List (Nat × Origin) :=
  (List.range p.stmts.size).flatMap fun i =>
    match instAt p c cert md i, compAt p c cert md envs i with
    | some (impl, _, _), some comp => codeSites (pcOfCert cert i) (Footprint.classify impl) comp.code
    | _, _ => glueSites c.bytecode.toList (pcOfCert cert i)

/-- A word is allowed when it is listed with a modeled origin. -/
def owned (sites : List (Nat × Origin)) (k : Nat) : Bool :=
  sites.any fun (o, g) => o == k && g.modeled

theorem owned_iff {sites : List (Nat × Origin)} {k : Nat} :
    owned sites k = true ↔ ∃ g, (k, g) ∈ sites ∧ g.modeled = true := by
  simp only [owned, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists]
  constructor
  · rintro ⟨o, g, mem, rfl, hg⟩; exact ⟨g, mem, hg⟩
  · rintro ⟨g, mem, hg⟩; exact ⟨k, g, mem, rfl, hg⟩

/-- The code of the program: the image up to the end of its last statement.
The constant segments a program loads after its code are not included, so the
`ret` that starts one counts as runtime code. -/
def codeWords (p : Sierra) (c : Casm) (cert : Cert) : List Int :=
  c.bytecode.toList.take (pcOfCert cert p.stmts.size)

theorem loaded_take {m : Memory} {base : Nat} {ws : List Int} (hl : Loaded m base ws) (n : Nat) :
    Loaded m base (ws.take n) := by
  intro k hk
  have hk' : k < ws.length := by simp at hk; omega
  rw [List.getElem_take]
  exact hl k hk'

/-- The statements of the program fill `codeWords`. -/
theorem codeWords_length {p : Sierra} {c : Casm} {cert : Cert}
    (fits : pcOfCert cert p.stmts.size ≤ c.bytecode.size) :
    (codeWords p c cert).length = pcOfCert cert p.stmts.size := by
  simp only [codeWords, List.length_take, Array.length_toList]; omega

/-- **The static check of a program.** Its statements fit in the bytecode, and
every `[op0 + off2]` word of the code is a listed site of a modeled statement or an
immediate slot. -/
def verifyProgram (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env)) : Bool :=
  decide (pcOfCert cert p.stmts.size ≤ c.bytecode.size) &&
    verify (codeWords p c cert) (owned (sitesOf p c cert md envs))

theorem live_inImage {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}
    (fits : pcOfCert cert p.stmts.size ≤ c.bytecode.size) {m : Memory} {enabled : Bool}
    {base F : Nat} {x : Registers} (live : (annotOf p c cert md envs).Live m enabled base F x) :
    InImage m base (codeWords p c cert) x := by
  rcases live.1 with ⟨b1, b2⟩ | ⟨_, _, _, ret⟩
  · left
    refine ⟨b1, ?_⟩
    have : (annotOf p c cert md envs).pcOf (annotOf p c cert md envs).n = pcOfCert cert p.stmts.size :=
      rfl
    rw [codeWords_length fits]
    omega
  · exact .inr ret

/-- **Soundness for every run of the backend theorem.** For a program that
passes `verifyProgram`, the live run of `Automatic.Run` has, for every layout
of its trace, a placed ledger of its first heap accesses, and each claim is
made at a listed site of a modeled statement or at an immediate slot. -/
theorem program_sound {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (ok : verifyProgram p c cert md r.envs = true) {f : SFunc} {args : List Sierra.Value}
    {m : Memory} {base : Nat} {s₀ t : Registers}
    (run : Automatic.Run p c cert md r f args m base s₀ t) :
    ∃ N, ∃ tr : Nat → Registers, tr 0 = s₀ ∧ tr N = t ∧ Trace m N tr ∧
      ∀ Lay, SegHyp m tr N Lay → Bounded m tr N →
        (realize m tr N Lay).Placed m tr N Lay ∧
          (∀ c k, (∃ i j, (realize m tr N Lay).Claims i j c k) ↔ HeapFirst m tr N Lay c k) ∧
          ∀ {i j cell k}, (realize m tr N Lay).Claims i j cell k →
            base ≤ (tr k).pc ∧ ∃ g, ((tr k).pc - base, g) ∈ sitesOf p c cert md r.envs ∧
              g.modeled = true := by
  simp only [verifyProgram, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨fits, ver⟩ := ok
  obtain ⟨enabled, N, hr, _, _⟩ := run.trace
  obtain ⟨tr, h0, hn, ht, rest⟩ := sound ver (loaded_take run.loaded _) (fun x lx => live_inImage fits lx) hr
  refine ⟨N, tr, h0, hn, ht, fun Lay seg bd => ?_⟩
  obtain ⟨placed, iff, at_site⟩ := rest Lay seg bd
  exact ⟨placed, iff, fun cl => ⟨(at_site cl).1, owned_iff.mp (at_site cl).2⟩⟩

/-! ## Deciding `Bounded` -/

/-- The cell a step reads through `[op0 + off2]`, if its second operand is one. -/
def derefCell (m : Memory) (s : Registers) : Option Nat := do
  let w ← m s.pc
  let i ← decode w.val
  let a ← addr (s.base i.op0Register) i.off1.val
  let y ← m a
  if i.op1Addr = .op0 then addr y.val i.off2.val else none

/-- Every cell a step reads is a direct cell or its `[op0 + off2]` cell. -/
def accessCells (m : Memory) (s : Registers) : List Nat := directCells m s ++ (derefCell m s).toList

theorem accessCells_complete {m : Memory} {s : Registers} {c : Nat} (h : Accesses m s c) :
    c ∈ accessCells m s := by
  unfold accessCells
  rcases h.direct_or_deref with d | ⟨w, i, a, y, hw, hi, e, ha, hy, hc⟩
  · exact List.mem_append_left _ (directCells_complete d)
  · refine List.mem_append_right _ ?_
    simp [derefCell, hw, hi, ha, hy, hc, e]

/-- Every cell the first `n` states read, and the cell after it, is below `2^64`. -/
def boundedB (m : Memory) (tr : Nat → Registers) (n : Nat) : Bool :=
  (List.range n).all fun k => (accessCells m (tr k)).all fun c => decide (c + 1 < 2^64)

theorem boundedB_sound {m : Memory} {tr : Nat → Registers} {n : Nat} (h : boundedB m tr n = true) :
    Bounded m tr n := by
  intro k hk c acc
  have row := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  have := List.all_eq_true.mp row c (accessCells_complete acc)
  simpa using this

/-! ## Non-vacuity and a negative control -/

/-- The image of the demo `array_append` code: two `[[fp+1]+j]` stores. -/
def demoImage : List Int := wordsOf demoAppend.code

/-- Both words of the image read through `[op0 + off2]`. -/
theorem demo_deref : deref demoImage 0 = true ∧ deref demoImage 1 = true := by decide

/-- The listed sites of the demo code, as `sitesOf` lists one statement at word 0. -/
theorem demo_sites :
    codeSites 0 (Footprint.classify .arrayAppend) demoAppend.code =
      [(0, .through .extend), (1, .through .extend)] := by decide

theorem demo_verify : verify demoImage (owned (codeSites 0 (Footprint.classify .arrayAppend) demoAppend.code)) = true := by
  decide

/-- **Negative control.** With no listed sites, the image is rejected; with
the stores listed as `unmodeled`, it is rejected too. -/
theorem demo_unlisted :
    verify demoImage (owned []) = false ∧
      verify demoImage (owned (codeSites 0 .unmodeled demoAppend.code)) = false := by decide

/-- **Non-vacuity of `sound`.** On the certified two-step `array_append`
trace, the realized ledger is placed, it claims cell 101 at step 1, and every
claim is at a listed `extend` site. -/
theorem demo_sound :
    let tr := traceOf demoAppendStates
    (realize demoAppendMemory tr 2 demoAppendLayout).Placed demoAppendMemory tr 2 demoAppendLayout ∧
      (∃ i j, (realize demoAppendMemory tr 2 demoAppendLayout).Claims i j 101 1) ∧
      ∀ {i j c k}, (realize demoAppendMemory tr 2 demoAppendLayout).Claims i j c k →
        owned (codeSites 0 (Footprint.classify .arrayAppend) demoAppend.code) (tr k).pc = true := by
  intro tr
  have v := check_sound demo_append_check
  have seg := v.seg
  have ht := v.valid.trace
  have bd : Bounded demoAppendMemory tr 2 := boundedB_sound (by decide)
  have hl : Loaded demoAppendMemory 0 demoImage := by
    unfold Loaded demoImage; decide
  have img : ∀ k, k < 2 → InImage demoAppendMemory 0 demoImage (tr k) := by
    intro k hk
    left
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> decide
  have placed := realize_placed ht seg bd
  refine ⟨placed, ?_, fun {i j c k} cl => ?_⟩
  · have acc : Accesses demoAppendMemory (tr 1) 101 := accessesB_sound (by decide)
    refine realize_write seg (by decide) (by decide) acc ?_
    intro j hj
    have : j = 0 := by omega
    subst this
    exact stepB_sound (by decide)
  · have hf := (realize_claims seg).mp ⟨i, j, cl⟩
    obtain ⟨b, d⟩ := claim_deref_word seg hl hf (img k hf.1)
    have := verify_allowed demo_verify d
    simpa using this

/-! ## The per-artifact ownership receipt

`hc-check --operations` reports, for an accepted program, whether
`verifyProgram` accepts it and which statements write heap cells. The writes
are listed so that a reader can compare them with the Sierra statements
independently. The receipt names `program_sound` as the theorem it applies.
It does not discharge `allocation` or array ownership: write freshness
(`HeapFirst` at each write site) is not proved. -/

/-- The footprint of statement `i`, when the registry builds it. -/
def footprintAt (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (i : Nat) : Option Footprint :=
  (instAt p c cert md i).map fun (impl, _, _) => Footprint.classify impl

/-- Statements whose footprint writes heap cells, in order. -/
def writeStatements (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) : List Nat :=
  (List.range p.stmts.size).filter fun i => ((footprintAt p c cert md i).map Footprint.writes) == some true

/-- The listed statements are exactly the registry's `array_new`, `into_box`
and `array_append` invocations. -/
theorem mem_writeStatements {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {i : Nat} :
    i ∈ writeStatements p c cert md ↔ i < p.stmts.size ∧ ∃ impl args brs,
      instAt p c cert md i = some (impl, args, brs) ∧
        (impl = .arrayNew ∨ (∃ n, impl = .intoBox n) ∨ impl = .arrayAppend) := by
  simp only [writeStatements, footprintAt, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨hi, ?_⟩
    cases e : instAt p c cert md i with
    | none => simp [e] at h
    | some x =>
      obtain ⟨impl, args, brs⟩ := x
      simp only [e, Option.map_some, beq_iff_eq, Option.some.injEq] at h
      exact ⟨impl, args, brs, rfl, (classify_writes impl).mp h⟩
  · rintro ⟨hi, impl, args, brs, e, w⟩
    refine ⟨hi, ?_⟩
    simp [e, (classify_writes impl).mpr w]

end HairyCairoChecker.V1.Own
