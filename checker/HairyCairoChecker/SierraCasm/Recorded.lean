import HairyCairoChecker.SierraCasm.Kernel
import HairyCairoSpec.Refine.Recorded

/-! # Accepted artifacts record what their appends stored

`V1.check_sound` gives an execution of the Sierra meaning, whose `array_append`
relates pointers only. `check_sound_recorded` gives, for the same accepted
artifacts and the same runs, an execution of `recordedStrict`: the same
meaning, in which each `array_append` also says that its element is stored at
the end of the array it extends. `recorded_strict` leads back to
`V1.strictMeaning`. The premises are those of `check_sound`. The checker, the
receipts and the gate are unchanged.

`check_sound_placed` says more: the element is in the cells that the end pointer
names (`placedStrict`). It needs one check of the artifact, `fixedAppends`: at each
append the end pointer is a cell without an offset. It needs no premise about memory.
-/

namespace HairyCairoChecker.V1

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- The `array_append` statements, by their Sierra declarations. -/
def appendsAt (p : Sierra) (i : Nat) : Bool :=
  match p.stmts[i]? with
  | some (.invoke lf _ _) => (p.libfuncs.lookup lf).any fun d => d.generic == "array_append"
  | _ => false

/-- The local meaning of a program, with the elements its appends stored. -/
def recordedMeaning (p : Sierra) (md : Meta) : Nat → Option PStmt := recordedProgram (appendsAt p) (meaning p md)

/-- The strict meaning of a program, with the elements its appends stored. -/
def recordedStrict (p : Sierra) (md : Meta) : Nat → Option PStmt :=
  recordedProgram (appendsAt p) (strictMeaning p md)

variable {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {envs : Array (Option Env)}

private theorem append_at {i : Nat} (h : appendsAt p i = true) :
    ∃ args brs, meaning p md i = some (.invoke (fun _ => HairyCairoSpec.Sierra.arrayAppend) args (branchTargets i brs)) ∧
      ∀ cert, instAt p c cert md i = some (.arrayAppend, args, brs) := by
  unfold appendsAt at h
  split at h
  · next lf args brs hs =>
    obtain ⟨d, hd⟩ : ∃ d, p.libfuncs.lookup lf = some d := by
      cases hd : p.libfuncs.lookup lf with
      | none => rw [hd] at h; cases h
      | some d => exact ⟨d, rfl⟩
    have gen : d.generic = "array_append" := by simpa [hd] using h
    refine ⟨args, brs, ?_, fun cert => ?_⟩
    · simp only [meaning, hs, hd, Sierra.implFor_append p _ gen]
      rfl
    · simp only [instAt, hs, hd, Sierra.implFor_append p _ gen, Option.map_some]
  · cases h

/-- The appends of an annotated artifact have the registry's code. -/
theorem annot_appends {frms : Array (Option Frm)} :
    (annotOfF p c cert md envs frms).Appends (appendsAt p) := by
  intro i on sem args brs hs
  obtain ⟨args', brs', hm, inst⟩ := append_at (c := c) (md := md) on
  have hs : meaning p md i = some (.invoke sem args brs) := hs
  cases hm.symm.trans hs
  refine ⟨rfl, fun E comp ins hE hc hins => ⟨?_, fun built set run out => append_stored built set run out⟩⟩
  have hc : compAt p c cert md envs i = some comp := hc
  have hE : envAt envs i = some E := hE
  simp only [compAt, inst cert, hE, hins, Option.bind_eq_bind, Option.bind_some] at hc
  exact hc

/-- At every append the analysis reaches, the end pointer of the array is a cell without an offset. -/
def fixedAppends (p : Sierra) (envs : Array (Option Env)) : Bool :=
  (List.range p.stmts.size).all fun i => !appendsAt p i ||
    match p.stmts[i]?, envAt envs i with
    | some (.invoke _ args _), some E => (Refine.Env.get E args).any fixedEnd
    | _, _ => true

/-- So each element is in the cells that the end pointer names. -/
theorem annot_placed (ok : fixedAppends p envs = true) {frms : Array (Option Frm)} :
    (annotOfF p c cert md envs frms).Appends (appendsAt p) AppendPlaced := by
  intro i on sem args brs hs
  obtain ⟨same, code⟩ := annot_appends i on sem args brs hs
  refine ⟨same, fun E comp ins hE hc hins => ⟨(code E comp ins hE hc hins).1, ?_⟩⟩
  obtain ⟨args', brs', hm, inst⟩ := append_at (c := c) (md := md) on
  have hs : meaning p md i = some (.invoke sem args brs) := hs
  cases hm.symm.trans hs
  have hE : envAt envs i = some E := hE
  have small : i < p.stmts.size := Nat.lt_of_not_le fun out => by
    simp [meaning, Array.getElem?_eq_none out] at hm
  have row := List.all_eq_true.mp ok i (List.mem_range.mpr small)
  have own := inst cert
  unfold instAt at own
  split at own
  · next lf as bs stmt =>
    split at own
    case h_2 => cases own
    obtain ⟨_, _, own⟩ := Option.map_eq_some_iff.mp own
    cases own
    simp only [on, stmt, hE, hins, Bool.not_true, Bool.false_or, Option.any_some] at row
    exact @append_placed _ row
  · cases own

/-- What `CheckSoundFor` says of one accepted artifact, about the statements `P`. -/
def SoundAs (P : Nat → Option PStmt) (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report) : Prop :=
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
    (∃ vs, Returns P ⟨mem, base + c.bytecode.toList.length⟩ f.entry (Refine.Env.ofList (f.params.map (·.1)) args) vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp) ∨
    IllTyped P ⟨mem, base + c.bytecode.toList.length⟩ f.entry (Refine.Env.ofList (f.params.map (·.1)) args)

/-- Every run of an accepted artifact is an execution that records what its appends give. -/
private theorem recorded_local {r : Report} {R : Record} (hcheck : check p c cert md = .ok r)
    (hcomplete : cert.complete = true)
    (appends : ∀ frms, (annotOfF p c cert md r.envs frms).Appends (appendsAt p) R) :
    SoundAs (recordedProgram (appendsAt p) (meaning p md) R) p c cert md r := by
  intro f e hfe args hsizes mem base s₀ t N hload hbase htotal
    hpc₀ hap₀ hparams enabled hrun hfinal htfp hap hrc
  obtain ⟨hk, hent⟩ := check_kernelC hcheck hcomplete
  have hf : f ∈ p.funcs := (List.of_mem_zip hfe).1
  rw [entry_pc hent hfe] at hpc₀
  have hv := kernelC_valid hk
  simp only [kernelC, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
  obtain ⟨⟨⟨-, -⟩, hlen⟩, hentries⟩ := hk
  obtain ⟨hentry, E, hE, hag⟩ := entry_agree_of (md := md) (c := c) (envs := r.envs) hlen
    (fun x hx => by
      have := hentries x hx
      simp only [entryOkCB, Bool.and_eq_true] at this
      exact this.1) hf hsizes hparams
  obtain ⟨fe, hfe', hoff⟩ := entry_frame hlen hentries hf
  have live : ((annotOfF p c cert md r.envs (frmsOf p c cert md r.envs)).recorded (appendsAt p) R).Live =
      (annotOf p c cert md r.envs).Live := Annot.recorded_live _
  have retPc : ((annotOfF p c cert md r.envs (frmsOf p c cert md r.envs)).recorded (appendsAt p) R).RetPc =
      (annotOf p c cert md r.envs).RetPc := Annot.recorded_retPc _
  exact Annot.soundC (A := (annotOfF p c cert md r.envs (frmsOf p c cert md r.envs)).recorded (appendsAt p) R)
    (hv.recorded (appends _)) hload (by simpa [Annot.recorded, annotOfF, annotOf] using hbase) htotal hentry
    hpc₀ hap₀ ⟨E, hE, hag⟩ hfe' hoff (by rw [live]; exact hrun) (by rw [retPc]; exact hfinal) htfp
    (by rw [live]; exact hap) (by rw [live]; exact hrc)

/-- Every run of an accepted artifact is an execution of the recorded meaning. -/
theorem check_sound_recorded_local : CheckSoundFor recordedMeaning :=
  fun _ _ _ _ _ hcheck hcomplete => recorded_local hcheck hcomplete fun _ => annot_appends

/-- The strict meaning of a program, with the elements its appends put at their end pointers. -/
def placedStrict (p : Sierra) (md : Meta) : Nat → Option PStmt :=
  recordedProgram (appendsAt p) (strictMeaning p md) AppendPlaced

/-- **Accepted artifacts put each element where the end pointer says**, in every memory, if no
append in the code has an offset. -/
theorem check_sound_placed {r : Report} (hcheck : check p c cert md = .ok r) (hcomplete : cert.complete = true)
    (fixed : fixedAppends p r.envs = true) : SoundAs (placedStrict p md) p c cert md r := by
  intro f e hfe args hsizes mem base s₀ t N hload hbase htotal
    hpc₀ hap₀ hparams enabled hrun hfinal htfp hap hrc
  have ok := (kernelC_strengthens (check_kernelC hcheck hcomplete).1).recorded (append := appendsAt p)
    (R := AppendPlaced)
  rcases recorded_local hcheck hcomplete (fun _ => annot_placed fixed) f e hfe args hsizes mem base s₀ t N
      hload hbase htotal hpc₀ hap₀ hparams enabled hrun hfinal htfp hap hrc with
    ⟨vs, h, rest⟩ | bad
  · exact Or.inl ⟨vs, ok.returns h, rest⟩
  · exact Or.inr (ok.illTyped bad)

/-- **Accepted artifacts store what they append.** The statement of
`check_sound`, about the strict meaning with recorded appends. -/
theorem check_sound_recorded : CheckSoundFor recordedStrict := by
  intro p c cert md r hcheck hcomplete f e hfe args hsizes mem base s₀ t N hload hbase htotal
    hpc₀ hap₀ hparams enabled hrun hfinal htfp hap hrc
  have ok := (kernelC_strengthens (check_kernelC hcheck hcomplete).1).recorded (append := appendsAt p)
    (R := AppendStored)
  rcases check_sound_recorded_local p c cert md r hcheck hcomplete f e hfe args hsizes mem base s₀ t N
      hload hbase htotal hpc₀ hap₀ hparams enabled hrun hfinal htfp hap hrc with
    ⟨vs, h, rest⟩ | bad
  · exact Or.inl ⟨vs, ok.returns h, rest⟩
  · exact Or.inr (ok.illTyped bad)

/-- **The recorded meaning refines the meaning the receipts speak of.** An
execution of one, or an ill-typed one, is an execution of the other. -/
theorem recorded_strict {H : HairyCairoSpec.Sierra.RunContext} {i : Nat} {V : Refine.Env Refine.Value} :
    (∀ vs, Returns (recordedStrict p md) H i V vs → Returns (strictMeaning p md) H i V vs) ∧
      (IllTyped (recordedStrict p md) H i V → IllTyped (strictMeaning p md) H i V) :=
  ⟨fun _ h => h.unrecorded, fun h => h.unrecorded⟩

end HairyCairoChecker.V1
