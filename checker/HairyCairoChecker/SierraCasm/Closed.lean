import HairyCairoChecker.SierraCasm.RcSound
import HairyCairoSpec.Core.Lower

/-! # Complete artifacts only

A separate entry point that never accepts partial certificates.
Type invariants and Core evidence are additional Lean witnesses, not CLI flags. -/

namespace HairyCairoChecker.V1

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-- Whole-program mode. Only the parsed certificate determines scope. -/
def checkComplete (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) : Except String Report :=
  if cert.complete then check p c cert md
  else .error "OBL-COMPLETE: whole-program verification requires a complete certificate"

theorem checkComplete_ok {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (h : checkComplete p c cert md = .ok r) :
    check p c cert md = .ok r ∧ cert.complete = true := by
  unfold checkComplete at h
  split at h
  · exact ⟨h, by assumption⟩
  · cases h

/-- With preservation and typed entry values, only a matching return is possible. -/
theorem check_sound_typed :
  ∀ (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report), checkComplete p c cert md = .ok r →
    ∀ (f : SFunc) (e : Nat), (f, some e) ∈ p.funcs.zip cert.entries → ∀ (args : List Refine.Value),
      p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length) →
    ∀ (mem : Memory) (base : Nat) (s₀ t : Registers) (N : Nat),
      Loaded mem base c.bytecode.toList → base + c.bytecode.size < 2 ^ 64 →
      (∀ a, (mem a).isSome) → s₀.pc = base + e → s₀.ap = s₀.fp →
      RefExpr.eval mem s₀ (paramCells args.flatten.length) = some args.flatten →
      ∀ enabled : Bool, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) N s₀ t →
      (annotOf p c cert md r.envs).RetPc base t.pc → t.fp = s₀.fp →
      (∀ m u, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u → u.ap < 2 ^ 64) →
      (∀ m u i comp, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u →
        u.pc = base + pcOfCert cert i → i < p.stmts.size →
        compAt p c cert md r.envs i = some comp → RcHyp mem u comp) →
      ∀ τ : Typing (strictMeaning p md) ⟨mem, base + c.bytecode.toList.length⟩,
      τ.holds f.entry (Refine.Env.ofList (f.params.map (·.1)) args) →
      ∃ vs, Returns (strictMeaning p md) ⟨mem, base + c.bytecode.toList.length⟩ f.entry (Refine.Env.ofList (f.params.map (·.1)) args) vs ∧
        (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp := by
  intro p c cert md r accepted f e hfe args hsizes mem base s₀ t N hload hbase htotal
    hpc₀ hap₀ hparams enabled hrun hfinal htfp hap hrc
  obtain ⟨hcheck, hcomplete⟩ := checkComplete_ok accepted
  have result := check_sound p c cert md r hcheck hcomplete f e hfe args hsizes mem base s₀ t N
    hload hbase htotal hpc₀ hap₀ hparams enabled hrun hfinal htfp hap hrc
  intro τ initial
  exact result.resolve_right (τ.safe initial)

/-- End-to-end return value for Core field paths witnessed against the actual checked Sierra. -/
theorem check_sound_core :
  ∀ (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report), checkComplete p c cert md = .ok r →
    ∀ (f : SFunc) (e : Nat), (f, some e) ∈ p.funcs.zip cert.entries → ∀ (args : List Refine.Value),
      p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length) →
    ∀ (mem : Memory) (base : Nat) (s₀ t : Registers) (N : Nat),
      Loaded mem base c.bytecode.toList → base + c.bytecode.size < 2 ^ 64 →
      (∀ a, (mem a).isSome) → s₀.pc = base + e → s₀.ap = s₀.fp →
      RefExpr.eval mem s₀ (paramCells args.flatten.length) = some args.flatten →
      ∀ enabled : Bool, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) N s₀ t →
      (annotOf p c cert md r.envs).RetPc base t.pc → t.fp = s₀.fp →
      (∀ m u, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u → u.ap < 2 ^ 64) →
      (∀ m u i comp, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u →
        u.pc = base + pcOfCert cert i → i < p.stmts.size →
        compAt p c cert md r.envs i = some comp → RcHyp mem u comp) →
      ∀ (env : List Felt) (source : Core.Expr),
      Core.Lowered (strictMeaning p md) f.entry (Refine.Env.ofList (f.params.map (·.1)) args) env source →
      ∃ v, Core.evalFelt env source = some v ∧ (stackRef 1).eval mem t = some [v] := by
  intro p c cert md r accepted f e hfe args hsizes mem base s₀ t N hload hbase htotal
    hpc₀ hap₀ hparams enabled hrun hfinal htfp hap hrc
  obtain ⟨hcheck, hcomplete⟩ := checkComplete_ok accepted
  have result := check_sound p c cert md r hcheck hcomplete f e hfe args hsizes mem base s₀ t N
    hload hbase htotal hpc₀ hap₀ hparams enabled hrun hfinal htfp hap hrc
  intro env source lower
  have core := lower.sound (H := ⟨mem, base + c.bytecode.toList.length⟩)
  obtain ⟨vs, returned, stack, _⟩ := result.resolve_right core.1
  obtain ⟨v, he, rfl⟩ := core.2 vs returned
  exact ⟨v, he, stack⟩

/-! ## Range-check premise discharged

When the range-check segment check passed (`Report.rcSegment`), `check_rc` replaces the per-site
range-check hypothesis by the AIR builtin contract `RcAir` (a trusted assumption), a run shorter
than `2^64` steps, code loaded at least `2^32` below `2^64` and, for a program that calls it, the
runner's return word `RcTail` (a separate trusted assumption). -/

/-- `check_sound_typed` with the range-check premise discharged by `check_rc`. -/
theorem check_sound_typed_segment {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (accepted : checkComplete p c cert md = .ok r) (hseg : r.rcSegment = true)
    {f : SFunc} {e : Nat} (hfe : (f, some e) ∈ p.funcs.zip cert.entries) {args : List Refine.Value}
    (hsizes : p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    {mem : Memory} {base : Nat} {s₀ t : Registers} {N : Nat}
    (hload : Loaded mem base c.bytecode.toList) (hbase : base + c.bytecode.size + 2 ^ 32 < 2 ^ 64)
    (htotal : ∀ a, (mem a).isSome) (hpc₀ : s₀.pc = base + e) (hap₀ : s₀.ap = s₀.fp)
    (hparams : RefExpr.eval mem s₀ (paramCells args.flatten.length) = some args.flatten)
    {enabled : Bool} (hrun : RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) N s₀ t)
    (hfinal : (annotOf p c cert md r.envs).RetPc base t.pc) (htfp : t.fp = s₀.fp)
    (hap : ∀ m u, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u →
      u.ap < 2 ^ 64)
    (hN : N < 2 ^ 64) (hair : RcAir p f mem s₀ t) (htail : RcTail r c mem base)
    (τ : Typing (strictMeaning p md) ⟨mem, base + c.bytecode.toList.length⟩)
    (initial : τ.holds f.entry (Refine.Env.ofList (f.params.map (·.1)) args)) :
    ∃ vs, Returns (strictMeaning p md) ⟨mem, base + c.bytecode.toList.length⟩ f.entry (Refine.Env.ofList (f.params.map (·.1)) args) vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp := by
  obtain ⟨hcheck, hcomplete⟩ := checkComplete_ok accepted
  exact check_sound_typed p c cert md r accepted f e hfe args hsizes mem base s₀ t N hload (by omega)
    htotal hpc₀ hap₀ hparams enabled hrun hfinal htfp hap
    (check_rc hcheck hcomplete hseg hfe hload hbase htotal hpc₀ hap₀ hrun hfinal htfp hap hN hair htail) τ initial

/-- `check_sound_core` with the range-check premise discharged by `check_rc`. -/
theorem check_sound_core_segment {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (accepted : checkComplete p c cert md = .ok r) (hseg : r.rcSegment = true)
    {f : SFunc} {e : Nat} (hfe : (f, some e) ∈ p.funcs.zip cert.entries) {args : List Refine.Value}
    (hsizes : p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    {mem : Memory} {base : Nat} {s₀ t : Registers} {N : Nat}
    (hload : Loaded mem base c.bytecode.toList) (hbase : base + c.bytecode.size + 2 ^ 32 < 2 ^ 64)
    (htotal : ∀ a, (mem a).isSome) (hpc₀ : s₀.pc = base + e) (hap₀ : s₀.ap = s₀.fp)
    (hparams : RefExpr.eval mem s₀ (paramCells args.flatten.length) = some args.flatten)
    {enabled : Bool} (hrun : RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) N s₀ t)
    (hfinal : (annotOf p c cert md r.envs).RetPc base t.pc) (htfp : t.fp = s₀.fp)
    (hap : ∀ m u, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u →
      u.ap < 2 ^ 64)
    (hN : N < 2 ^ 64) (hair : RcAir p f mem s₀ t) (htail : RcTail r c mem base) (env : List Felt) (source : Core.Expr)
    (lower : Core.Lowered (strictMeaning p md) f.entry (Refine.Env.ofList (f.params.map (·.1)) args) env source) :
    ∃ v, Core.evalFelt env source = some v ∧ (stackRef 1).eval mem t = some [v] := by
  obtain ⟨hcheck, hcomplete⟩ := checkComplete_ok accepted
  exact check_sound_core p c cert md r accepted f e hfe args hsizes mem base s₀ t N hload (by omega)
    htotal hpc₀ hap₀ hparams enabled hrun hfinal htfp hap
    (check_rc hcheck hcomplete hseg hfe hload hbase htotal hpc₀ hap₀ hrun hfinal htfp hap hN hair htail)
    env source lower

end HairyCairoChecker.V1
