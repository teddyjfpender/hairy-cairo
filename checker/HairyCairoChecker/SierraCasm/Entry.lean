import HairyCairoChecker.SierraCasm.Kernel

/-! # Where a run of an accepted artifact starts

`V1.check_sound` and its variants (recorded appends, performed invocations, dictionaries and array
contents) start their induction from the same facts about the called function. `entry_state` gets
them from the accepted check.
-/

namespace HairyCairoChecker.V1

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- At a state whose stack holds arguments of the declared sizes, the references of the entry
statement read those arguments, and its frame facts hold with `ap = fp`. -/
theorem entry_state {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report}
    (hcheck : check p c cert md = .ok r) (hcomplete : cert.complete = true) {f : SFunc} (hf : f ∈ p.funcs)
    {args : List Refine.Value} (hsizes : p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    {mem : Memory} {s : Registers}
    (hparams : RefExpr.eval mem s (paramCells args.flatten.length) = some args.flatten) :
    f.entry < p.stmts.size ∧
      (∃ E, envAt r.envs f.entry = some E ∧ Agree mem s E (Refine.Env.ofList (f.params.map (·.1)) args)) ∧
      ∃ fe, frmAt (frmsOf p c cert md r.envs) f.entry = some fe ∧ (fe.apOff = none ∨ fe.apOff = some 0) := by
  have hk := (check_kernelC hcheck hcomplete).1
  simp only [kernelC, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
  obtain ⟨⟨-, hlen⟩, hentries⟩ := hk
  obtain ⟨hentry, agree⟩ := entry_agree_of (md := md) (c := c) (envs := r.envs) hlen
    (fun x hx => by
      have := hentries x hx
      simp only [entryOkCB, Bool.and_eq_true] at this
      exact this.1) hf hsizes hparams
  exact ⟨hentry, agree, entry_frame hlen hentries hf⟩

end HairyCairoChecker.V1
