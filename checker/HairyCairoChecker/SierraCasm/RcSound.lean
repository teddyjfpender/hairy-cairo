import HairyCairoChecker.SierraCasm.Kernel

/-! # The range-check premise of whole programs, discharged

`check_sound` (`Kernel.lean`) assumes the range-check premise `RcHyp` at every invocation the run
reaches (its `hrc` hypothesis), and the checker reports every compiled site that reads
range-checked cells as a `range_check` obligation. When the kernel's range-check segment check
passes (`rcSegmentB`, reported as `Report.rcSegment`), this file replaces that per-site premise
by one explicit premise about the AIR's range-check builtin (`RcAir`) and a bound on the run's
length:

* `check_rc`: acceptance with `r.rcSegment = true` gives the `hrc` hypothesis of `check_sound`
  for every run from every function's entry, from `RcAir`, `RcTail` and `N < 2^64`
  (`Annot.rc_of_segment`, `Annot.rc_of_none`, `Refine/RcFlow.lean`);
* `check_sound_rc` (`CheckSoundRc`): `CheckSound` with `hrc` replaced by those premises;
* `check_range_open`: the receipt's open premises (`Report.openUses`) contain a `range_check`
  row exactly when the segment check failed and the site uses range-checked cells.

**Trusted assumption (opt-in policy `air.range_check`, default off).** `RcAir` is the AIR's
range-check builtin contract, stated on the function's ABI cells (`rcAbi`). It assumes all of:
the `RangeCheck` parameter cell holds a pointer `P` with `P < 2^64`; the pointer `Q` read from the
`RangeCheck` return slot satisfies `P ≤ Q` (the pointer did not move backwards) and `Q < 2^64` (it is
a real address); and every cell of `[P, Q)` holds a value below `2^128` (`RcSegment`, fields `le`,
`bound` and `valid`). The theorem takes these as one hypothesis; nothing here proves any of them. In
particular `P ≤ Q` is not a consequence of the code: a program that returned a smaller pointer
would make `RcAir` false, not `check_rc` wrong.

*Scope of the justification.* The AIR constrains only the range-check builtin segment of the whole
execution: every cell from the segment's base up to the public `stop_ptr` is below `2^128`. That
justifies `RcAir` for `f` in two settings only. *Program entry*: `f` is the **top-level entry
function** of the execution and the runner or bootloader (a) passes the segment base as the received
pointer `P` and (b) ties the pointer `f` returns in its `RangeCheck` slot to the public `stop_ptr`
(the runner's final builtin-pointer check). *Contract entry point*: the Starknet OS calls `f` with a
pointer in the middle of the segment. The AIR alone does not cover this. It needs the OS to check
that each returned pointer did not move backwards, by range checks that do not themselves depend on
contract code, and to tie the last pointer to `stop_ptr`. `Trust.OsChain` states these conditions, and
`Starknet.rcAir_of_chain` proves `RcAir` for every call from them. The conditions themselves are not proved
for the deployed OS and are **pending human review** (`docs/spec/02-trust-base.md`, "Contract entry points
receive a mid-segment pointer"). Instantiating `RcAir` for a function the program itself calls, or for a run whose returned
pointer has neither binding, is outside this assumption. `check_rc` itself is stated for every
function entry; only these instantiations are justified.

*The runner's return word (separate policy `starknet_os.program_tail`, default off).* `redeposit_gas`,
`withdraw_gas` and `get_builtin_costs` with runtime prices and `local_into_box` call the word right
after the bytecode, which the runner or the Starknet OS fills with `ret`. The pointer's path through
such a call depends on that word. `RcTail` states it, only for programs that have such a call
(`Report.rcTail`, the receipt's `range_segment.runtime_return.required`). It is not part of
`air.range_check`: the release gate drops the `range_check` rows of those programs only when both
policies are assumed. The same policy closes the `runtime_return` rows from
`Trust.ProgramTail`, by another theorem; `Host.rcTail_iff_programTail` proves that the two
premises agree. `const_as_box` calls a
`ret` inside the bytecode, which the check reads from the artifact, so it needs no premise.

*Companion premises of `air.range_check`.* `check_rc` also assumes (`hN`) a run of fewer than
`2^64` steps, justified by the prover's trace bound (a proved Cairo trace is far shorter than
`2^64` steps), and (`hbase`) code loaded so that `base + |bytecode| + 2^32 < 2^64`, a placement
fact the loader must supply. It further takes memory to be total (`htotal`), which `check_sound`
already assumes, so no theorem that uses `check_rc` gains a hypothesis. `tools/trusted-sources.txt`, `docs/spec/02-trust-base.md` and
`tools/trust-policy.json` record all three; the release gate counts the rows they discharge only
under `--assume air.range_check` (`HC_ASSUME`).
-/

namespace HairyCairoChecker.V1

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-- **The AIR range-check builtin contract (trusted assumption, opt-in policy `air.range_check`,
default off).** For a run of function `f` from `s₀` to its `return` at `t`: if `f` has a
range-check pointer at the ABI cells `rcAbi p f`, its parameter cell holds a pointer `P` below
`2^64`, and the pointer `Q` returned in its return slot satisfies `RcSegment mem P Q`: `P ≤ Q`,
`Q < 2^64`, and every cell of `[P, Q)` is below `2^128`. The AIR justifies this only for a function
the runner, bootloader or Starknet OS calls: either `P` is the segment base and `Q` is bound to the
public `stop_ptr`, or the OS checks `P ≤ Q` and chains `Q` to `stop_ptr` (the module docstring).
The second case, a contract entry point, follows from the conditions O1 to O6 of `Trust.OsChain` on the OS
(`Starknet.rcAir_of_chain`). They are hypotheses, not proved for the deployed OS, and **pending human review**.
Any other instantiation is not covered. -/
def RcAir (p : Sierra) (f : SFunc) (mem : Memory) (s₀ t : Registers) : Prop :=
  ∀ cell q, rcAbi p f = some (cell, q) → ∃ P : Felt, cell.read mem s₀ = some P ∧ P.val < 2 ^ 64 ∧
    ∀ Q : Felt, CellRef.read mem t ⟨.ap, -(q : Int)⟩ = some Q → RcSegment mem P.val Q.val

/-- **The runner's return word (trusted assumption, opt-in policy `starknet_os.program_tail`, default
off).** If the program calls the word right after its bytecode (`Report.rcTail`: the receipt has a
`runtime_return` row), that word holds `ret`. Programs without such a call need nothing. The run
predicate `Live` admits a program counter outside the code only where `ret` is loaded, so a complete
run that takes such a call already shows the word. The premise is stated on its own so that the
dependency is visible where the range checks are discharged. -/
def RcTail (r : Report) (c : Casm) (mem : Memory) (base : Nat) : Prop :=
  r.rcTail = true → Loaded mem (base + c.bytecode.size) retInstr.words

/-- `RcTail` asks for the runner's word exactly when the receipt has a `runtime_return` row. -/
theorem rcTail_iff {r : Report} : r.rcTail = true ↔ ∃ i, (i, .runtime_return) ∈ r.uses := by
  simp [Report.rcTail]

/-- A program without a `runtime_return` row needs no premise about the runner's word. -/
theorem RcTail.of_none {r : Report} {c : Casm} {mem : Memory} {base : Nat}
    (h : ∀ i, (i, .runtime_return) ∉ r.uses) : RcTail r c mem base := fun ht =>
  absurd (rcTail_iff.mp ht) fun ⟨i, hi⟩ => h i hi

theorem rcSegmentB_parts {p : Sierra} {c : Casm} {cert : Cert} {md : Meta}
    {envs : Array (Option Env)} {tail : Bool} (h : rcSegmentB p c cert md envs tail = true) :
    rcValidB (annotOfF p c cert md envs (frmsOf p c cert md envs))
        (rcCertOf p c cert md envs tail) = true ∧
      ∀ f ∈ p.funcs, rcEntryOkB p (rcCertOf p c cert md envs tail) f = true := by
  simp only [rcSegmentB, Bool.and_eq_true, List.all_eq_true] at h
  exact h

theorem rcEntryOkB_parts {p : Sierra} {R : RcCert} {f : SFunc} (h : rcEntryOkB p R f = true) :
    R.owner f.entry = f.entry ∧ (∀ a, R.off f.entry = some a → a = 0) ∧
      (R.car f.entry = none ∨ ∃ cell q, R.car f.entry = some (cell, 0) ∧
        rcAbi p f = some (cell, q) ∧ R.slot f.entry = some q) := by
  simp only [rcEntryOkB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun a ha => ?_, ?_⟩
  · rcases h2 with h2 | h2 <;> rw [h2] at ha <;> cases ha; rfl
  · split at h3
    · rename_i hc; exact .inl hc
    · rename_i cell k cell' q hc ha
      simp only [Bool.and_eq_true, beq_iff_eq] at h3
      obtain ⟨⟨rfl, rfl⟩, hs⟩ := h3
      exact .inr ⟨cell, q, hc, ha, hs⟩
    · cases h3

/-- The entry statement of a function whose entry the certificate gives is a statement. -/
theorem check_entry_lt {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (hcheck : check p c cert md = .ok r) (hcomplete : cert.complete = true) {f : SFunc}
    (hf : f ∈ p.funcs) : f.entry < p.stmts.size := by
  have hk := (check_kernelC hcheck hcomplete).1
  simp only [kernelC, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨-, hlen⟩, hentries⟩ := hk
  have hl : (p.funcs.zip cert.params).map Prod.fst = p.funcs :=
    List.map_fst_zip (Nat.le_of_eq hlen)
  rw [← hl] at hf
  obtain ⟨⟨f', refs⟩, paired, rfl⟩ := List.mem_map.mp hf
  have he := hentries _ paired
  simp only [entryOkCB, entryOkB, Bool.and_eq_true] at he
  exact of_decide_eq_true he.1.1.1.1

/-- The segment check with proven first-jump selectors. All function entry,
pointer-carrier, return-slot and path-window checks still apply. -/
def rcSegmentWith (tags : RcTags) (p : Sierra) (c : Casm) (cert : Cert) (md : Meta)
    (envs : Array (Option Env)) (tail : Bool) : Bool :=
  let R := rcCertOf p c cert md envs tail
  rcValidWith tags (annotOfF p c cert md envs (frmsOf p c cert md envs)) R &&
    p.funcs.all (rcEntryOkB p R)

/-- A proved displacement at each reachable prefix allows the range-check walk to
include the first jump of a long enum match. The generic checker uses no tags. -/
theorem check_rc_with {tags : RcTags} {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (hcheck : check p c cert md = .ok r) (hcomplete : cert.complete = true)
    (hseg : rcSegmentWith tags p c cert md r.envs r.rcTail = true)
    {f : SFunc} {e : Nat} (hfe : (f, some e) ∈ p.funcs.zip cert.entries)
    {mem : Memory} {base : Nat} {s₀ t : Registers} {N : Nat} {enabled : Bool}
    (hload : Loaded mem base c.bytecode.toList) (hbase : base + c.bytecode.size + 2 ^ 32 < 2 ^ 64)
    (htotal : ∀ a, (mem a).isSome)
    (hpc₀ : s₀.pc = base + e) (hap₀ : s₀.ap = s₀.fp)
    (hrun : RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) N s₀ t)
    (hfinal : (annotOf p c cert md r.envs).RetPc base t.pc) (htfp : t.fp = s₀.fp)
    (hap : ∀ m u, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u →
      u.ap < 2 ^ 64)
    (htags : RcTags.Hold tags (annotOf p c cert md r.envs) mem enabled base s₀)
    (hN : N < 2 ^ 64) (hair : RcAir p f mem s₀ t) (htail : RcTail r c mem base) :
    ∀ m u i comp, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u →
      u.pc = base + pcOfCert cert i → i < p.stmts.size →
      compAt p c cert md r.envs i = some comp → RcHyp mem u comp := by
  obtain ⟨hk, hent⟩ := check_kernelC hcheck hcomplete
  have hv := kernelC_valid hk
  have hf : f ∈ p.funcs := (List.of_mem_zip hfe).1
  rw [entry_pc hent hfe] at hpc₀
  have hentry := check_entry_lt hcheck hcomplete hf
  simp only [rcSegmentWith, Bool.and_eq_true, List.all_eq_true] at hseg
  obtain ⟨hR, hents⟩ := hseg
  obtain ⟨howner, hoff₀, hcar⟩ := rcEntryOkB_parts (hents f hf)
  have hbase' : base + (annotOfF p c cert md r.envs (frmsOf p c cert md r.envs)).words.length +
      2 ^ 32 < 2 ^ 64 := by
    simpa [annotOfF, annotOf] using hbase
  have htail' : (rcCertOf p c cert md r.envs r.rcTail).tail = true →
      Loaded mem (base + (annotOfF p c cert md r.envs (frmsOf p c cert md r.envs)).words.length)
        retInstr.words := by
    simpa [RcTail, rcCertOf, RcPlan.certOf, annotOfF, annotOf] using htail
  have hPRIME : (2 : Nat) ^ 64 + (2 ^ 64 + 1) * rcStep < PRIME := by
    rw [PRIME_eq]; simp only [rcStep]; decide
  have hstep : (N + 1) * rcStep ≤ (2 ^ 64 + 1) * rcStep := Nat.mul_le_mul_right _ (by omega)
  rcases hcar with hnone | ⟨cell, q, hsome, habi, hslot⟩
  · exact Annot.rc_of_none_with (A := annotOfF p c cert md r.envs (frmsOf p c cert md r.envs))
      hv hR hbase' hload htail' htotal hap htags hentry hpc₀ hap₀ howner hoff₀ hrun hfinal htfp hnone (by omega)
  · obtain ⟨P, hP, hP64, hsegQ⟩ := hair cell q habi
    exact Annot.rc_of_segment_with (A := annotOfF p c cert md r.envs (frmsOf p c cert md r.envs))
      hv hR hbase' hload htail' htotal hap htags hentry hpc₀ hap₀ howner hoff₀ hrun hfinal htfp hsome hP (by omega)
      (fun sl Q hsl hQ => by
        rw [hslot] at hsl
        cases hsl
        exact hsegQ Q hQ)

/-- **The range-check premise of `check_sound`, discharged.** If the checker accepts a complete
certificate and its range-check segment check passed (`r.rcSegment`), then for every run from a
function's entry (as `check_sound` takes it) of fewer than `2^64` steps, in code loaded at least
`2^32` below `2^64`, the AIR builtin contract `RcAir` gives `RcHyp` at every invocation the run
reaches: the `hrc` hypothesis of `check_sound`. A program that calls the runner's `ret` after the
bytecode also needs that word (`RcTail`). Memory is total, as `check_sound` already asks:
the pointer law of a dictionary squash (`squash_pointer`) reads its loops off the run. -/
theorem check_rc {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (hcheck : check p c cert md = .ok r) (hcomplete : cert.complete = true)
    (hseg : r.rcSegment = true) {f : SFunc} {e : Nat} (hfe : (f, some e) ∈ p.funcs.zip cert.entries)
    {mem : Memory} {base : Nat} {s₀ t : Registers} {N : Nat} {enabled : Bool}
    (hload : Loaded mem base c.bytecode.toList) (hbase : base + c.bytecode.size + 2 ^ 32 < 2 ^ 64)
    (htotal : ∀ a, (mem a).isSome)
    (hpc₀ : s₀.pc = base + e) (hap₀ : s₀.ap = s₀.fp)
    (hrun : RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) N s₀ t)
    (hfinal : (annotOf p c cert md r.envs).RetPc base t.pc) (htfp : t.fp = s₀.fp)
    (hap : ∀ m u, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u →
      u.ap < 2 ^ 64)
    (hN : N < 2 ^ 64) (hair : RcAir p f mem s₀ t) (htail : RcTail r c mem base) :
    ∀ m u i comp, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u →
      u.pc = base + pcOfCert cert i → i < p.stmts.size →
      compAt p c cert md r.envs i = some comp → RcHyp mem u comp := by
  rw [check_rcSegment hcheck hcomplete] at hseg
  exact check_rc_with (tags := fun _ => none) hcheck hcomplete hseg hfe hload hbase htotal
    hpc₀ hap₀ hrun hfinal htfp hap (fun _ _ _ _ _ _ _ h => by cases h) hN hair htail

/-- **`CheckSound` with the range-check premise discharged** (for an accepted certificate whose
range-check segment check passed): the execution hypotheses of `CheckSound` except `hrc`, which
is replaced by code loaded at least `2^32` below `2^64`, a run shorter than `2^64` steps, the
AIR range-check builtin contract `RcAir`, and the runner's return word `RcTail` for programs that
call it. -/
def CheckSoundRc : Prop :=
  ∀ (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report), check p c cert md = .ok r →
    cert.complete = true → r.rcSegment = true →
    ∀ (f : SFunc) (e : Nat), (f, some e) ∈ p.funcs.zip cert.entries → ∀ (args : List Refine.Value),
      p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length) →
    ∀ (mem : Memory) (base : Nat) (s₀ t : Registers) (N : Nat),
      Loaded mem base c.bytecode.toList → base + c.bytecode.size + 2 ^ 32 < 2 ^ 64 →
      (∀ a, (mem a).isSome) → s₀.pc = base + e → s₀.ap = s₀.fp →
      RefExpr.eval mem s₀ (paramCells args.flatten.length) = some args.flatten →
      ∀ enabled : Bool, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) N s₀ t →
      (annotOf p c cert md r.envs).RetPc base t.pc → t.fp = s₀.fp →
      (∀ m u, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u → u.ap < 2 ^ 64) →
      N < 2 ^ 64 → RcAir p f mem s₀ t → RcTail r c mem base →
      (∃ vs, Returns (strictMeaning p md) ⟨mem, base + c.bytecode.toList.length⟩ f.entry (Refine.Env.ofList (f.params.map (·.1)) args) vs ∧
        (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp) ∨
      IllTyped (strictMeaning p md) ⟨mem, base + c.bytecode.toList.length⟩ f.entry (Refine.Env.ofList (f.params.map (·.1)) args)

theorem check_sound_rc : CheckSoundRc := by
  intro p c cert md r hcheck hcomplete hseg f e hfe args hsizes mem base s₀ t N hload hbase htotal
    hpc₀ hap₀ hparams enabled hrun hfinal htfp hap hN hair htail
  exact check_sound p c cert md r hcheck hcomplete f e hfe args hsizes mem base s₀ t N hload
    (by omega) htotal hpc₀ hap₀ hparams enabled hrun hfinal htfp hap
    (check_rc hcheck hcomplete hseg hfe hload hbase htotal hpc₀ hap₀ hrun hfinal htfp hap hN hair htail)

/-- **The receipt's open range premises.** A complete acceptance leaves a `range_check` row in
`Report.openUses` at statement `i` exactly when the range-check segment check failed and the
code compiled at `i` uses range-checked cells. When it passed, `check_rc` discharges every such
premise and no `range_check` row remains. -/
theorem check_range_open {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (h : check p c cert md = .ok r) (full : cert.complete = true) (i : Nat) :
    (i, .range_check) ∈ r.openUses ↔ r.rcSegment = false ∧ i < p.stmts.size ∧
      ∃ comp, compAt p c cert md r.envs i = some comp ∧ 0 < comp.rcUses.upper := by
  unfold Report.openUses
  cases hs : r.rcSegment with
  | true => simp
  | false => simpa using check_range_site h full i

/-- With the segment check passed, the open premises are the indexed premises without the range
rows. -/
theorem check_open_uses {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (h : check p c cert md = .ok r) (full : cert.complete = true) :
    r.openUses = if rcSegmentB p c cert md r.envs r.rcTail then
      (obligationsFor p c cert md r.envs).filter (·.2 != .range_check)
    else obligationsFor p c cert md r.envs := by
  unfold Report.openUses
  rw [check_rcSegment h full, check_obligations h full]

/-- The trust-policy contract whose premises `check_rc` assumes: `RcAir`, a run shorter than
`2^64` steps and code loaded `2^32` below `2^64` (`tools/trust-policy.json`, default off). -/
inductive RangeContractId where
  /-- The AIR range-check builtin contract `RcAir` with its two companion premises. -/
  | range_check
  deriving DecidableEq, Repr

/-- Public identifier of the range-check contract, as `tools/trust-policy.json` declares it. -/
def RangeContractId.label : RangeContractId → String
  | .range_check => "air.range_check"

end HairyCairoChecker.V1
