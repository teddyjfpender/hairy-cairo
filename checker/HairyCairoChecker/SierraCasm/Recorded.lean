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
  refine ⟨rfl, fun E comp ins hE hc hins => ?_⟩
  have hc : compAt p c cert md envs i = some comp := hc
  have hE : envAt envs i = some E := hE
  simp only [compAt, inst cert, hE, hins, Option.bind_eq_bind, Option.bind_some] at hc
  exact hc

/-- Every run of an accepted artifact is an execution of the recorded meaning. -/
theorem check_sound_recorded_local : CheckSoundFor recordedMeaning := by
  intro p c cert md r hcheck hcomplete f e hfe args hsizes mem base s₀ t N hload hbase htotal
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
  have live : ((annotOfF p c cert md r.envs (frmsOf p c cert md r.envs)).recorded (appendsAt p)).Live =
      (annotOf p c cert md r.envs).Live := Annot.recorded_live _
  have retPc : ((annotOfF p c cert md r.envs (frmsOf p c cert md r.envs)).recorded (appendsAt p)).RetPc =
      (annotOf p c cert md r.envs).RetPc := Annot.recorded_retPc _
  exact Annot.soundC (A := (annotOfF p c cert md r.envs (frmsOf p c cert md r.envs)).recorded (appendsAt p))
    (hv.recorded annot_appends) hload (by simpa [Annot.recorded, annotOfF, annotOf] using hbase) htotal hentry
    hpc₀ hap₀ ⟨E, hE, hag⟩ hfe' hoff (by rw [live]; exact hrun) (by rw [retPc]; exact hfinal) htfp
    (by rw [live]; exact hap) (by rw [live]; exact hrc)

/-- **Accepted artifacts store what they append.** The statement of
`check_sound`, about the strict meaning with recorded appends. -/
theorem check_sound_recorded : CheckSoundFor recordedStrict := by
  intro p c cert md r hcheck hcomplete f e hfe args hsizes mem base s₀ t N hload hbase htotal
    hpc₀ hap₀ hparams enabled hrun hfinal htfp hap hrc
  have ok := (kernelC_strengthens (check_kernelC hcheck hcomplete).1).recorded (append := appendsAt p)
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
