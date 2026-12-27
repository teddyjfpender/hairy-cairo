import HairyCairoSpec.Refine.Watched
import HairyCairoChecker.SierraCasm.Recorded

/-! # The invocations of an accepted run

`check_sound_recorded` says that a run of an accepted artifact is an execution of the strict meaning with
recorded appends. `check_sound_performed` adds where the run performs each invocation of that execution:
at one state it has the arguments, and at a later state the results (`Annot.Visit`). If the execution breaks
at an ill-typed operation, then the run arrives at that operation with those arguments (`Annot.Arrives`).
-/

namespace HairyCairoChecker.V1

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine

variable {p : Sierra} {c : Casm} {cert : Cert} {md : Meta}

/-- The run from `s` arrives at statement `i` with these arguments. -/
def Arrived (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report) (mem : Memory) (enabled : Bool)
    (base : Nat) (s : Registers) (i : Nat) (vals : List Refine.Value) : Prop :=
  ∃ m u, (annotOf p c cert md r.envs).Arrives mem enabled base s i m u vals

/-- The run from `s` performs statement `i` with these arguments, takes branch `b` and has these results. -/
def Performed (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report) (mem : Memory) (enabled : Bool)
    (base : Nat) (s : Registers) (i b : Nat) (vals outs : List Refine.Value) : Prop :=
  (annotOf p c cert md r.envs).Visit mem enabled base s i b vals outs

theorem brought {r : Report} {mem : Memory} {enabled : Bool} {base : Nat} {s : Registers} :
    Brought (Arrived p c cert md r mem enabled base s) (Performed p c cert md r mem enabled base s) :=
  Annot.brought

/-- **An accepted run is an execution whose invocations are those of the run.** -/
theorem check_sound_performed {r : Report} (hcheck : check p c cert md = .ok r) (hcomplete : cert.complete = true)
    {f : SFunc} {e : Nat} (hfe : (f, some e) ∈ p.funcs.zip cert.entries) {args : List Refine.Value}
    (hsizes : p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    {mem : Memory} {base : Nat} {s₀ t : Registers} {N : Nat}
    (hload : Loaded mem base c.bytecode.toList) (hbase : base + c.bytecode.size < 2 ^ 64)
    (htotal : ∀ a, (mem a).isSome) (hpc₀ : s₀.pc = base + e) (hap₀ : s₀.ap = s₀.fp)
    (hparams : RefExpr.eval mem s₀ (paramCells args.flatten.length) = some args.flatten) {enabled : Bool}
    (hrun : RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) N s₀ t)
    (hfinal : (annotOf p c cert md r.envs).RetPc base t.pc) (htfp : t.fp = s₀.fp)
    (hap : ∀ m u, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u → u.ap < 2 ^ 64)
    (hrc : ∀ m u i comp, RunS mem ((annotOf p c cert md r.envs).Live mem enabled base s₀.fp) m s₀ u →
      u.pc = base + pcOfCert cert i → i < p.stmts.size →
      compAt p c cert md r.envs i = some comp → RcHyp mem u comp) :
    let P := watched (Arrived p c cert md r mem enabled base s₀) (Performed p c cert md r mem enabled base s₀)
      (recordedStrict p md)
    let R : HairyCairoSpec.Sierra.RunContext := ⟨mem, base + c.bytecode.toList.length⟩
    let V := Refine.Env.ofList (f.params.map (·.1)) args
    (∃ vs, Returns P R f.entry V vs ∧ (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp) ∨
      IllTyped P R f.entry V := by
  obtain ⟨hk, hent⟩ := check_kernelC hcheck hcomplete
  have ok := ((kernelC_strengthens hk).recorded (append := appendsAt p) (R := AppendStored)).watched
    (brought (p := p) (c := c) (cert := cert) (md := md) (r := r) (mem := mem) (enabled := enabled) (base := base) (s := s₀))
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
  have live : ((annotOfF p c cert md r.envs (frmsOf p c cert md r.envs)).recorded (appendsAt p) AppendStored).Live =
      (annotOf p c cert md r.envs).Live := Annot.recorded_live _
  have retPc : ((annotOfF p c cert md r.envs (frmsOf p c cert md r.envs)).recorded (appendsAt p) AppendStored).RetPc =
      (annotOf p c cert md r.envs).RetPc := Annot.recorded_retPc _
  have sound := Annot.soundSeen
    (A := (annotOfF p c cert md r.envs (frmsOf p c cert md r.envs)).recorded (appendsAt p) AppendStored)
    (hv.recorded annot_appends) hload (by simpa [Annot.recorded, annotOfF, annotOf] using hbase) htotal hentry
    hpc₀ hap₀ ⟨E, hE, hag⟩ hfe' hoff (by rw [live]; exact hrun) (by rw [retPc]; exact hfinal) htfp
    (by rw [live]; exact hap) (by rw [live]; exact hrc)
  rw [Annot.recorded_seen] at sound
  exact sound.imp (fun ⟨vs, h, rest⟩ => ⟨vs, ok.returns h, rest⟩) ok.illTyped

end HairyCairoChecker.V1
