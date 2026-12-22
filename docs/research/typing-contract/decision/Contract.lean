import Contents
import HairyCairoChecker.SierraCasm.ArrayContents
import HairyCairoChecker.Target.Reflect
namespace HairyCairoChecker.V1.ArrayContents
open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoChecker.V1
variable {p : Sierra} {c : Casm} {cert : Cert} {md : Meta}

/-- `run_sound` with the ill-typed alternative kept at the recorded meaning. -/
theorem run_recorded {r : Report} {f : SFunc} {args : List Refine.Value} {mem : Memory} {base : Nat} {s₀ t : Registers}
    (accepted : V1.check p c cert md = .ok r) (complete : cert.complete = true) (member : f ∈ p.funcs)
    (sizes : p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    (run : Automatic.Run p c cert md r f args mem base s₀ t) :
    (∃ vs, Returns (program p c cert md r.envs) ⟨mem, base + c.bytecode.toList.length⟩ f.entry
        (Refine.Env.ofList (f.params.map (·.1)) args) vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten) ∨
    IllTyped (program p c cert md r.envs) ⟨mem, base + c.bytecode.toList.length⟩ f.entry
      (Refine.Env.ofList (f.params.map (·.1)) args) := by
  obtain ⟨e, hfe, hpc⟩ := run.entry
  obtain ⟨enabled, N, hrun, hap, hrc⟩ := run.trace
  obtain ⟨hk, hent⟩ := check_kernelC accepted complete
  rw [entry_pc hent hfe] at hpc
  have hv := kernelC_valid hk
  simp only [kernelC, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
  obtain ⟨⟨⟨-, -⟩, hlen⟩, hentries⟩ := hk
  obtain ⟨hentry, E, hE, hag⟩ := entry_agree_of (md := md) (c := c) (envs := r.envs) hlen
    (fun x hx => by
      have := hentries x hx
      simp only [entryOkCB, Bool.and_eq_true] at this
      exact this.1) member sizes run.params
  obtain ⟨fe, hfe', hoff⟩ := entry_frame hlen hentries member
  let A := ((annotOfF p c cert md r.envs (frmsOf p c cert md r.envs)).recorded (appendsAt p)).sized
  have live : A.Live = (annotOf p c cert md r.envs).Live :=
    (Annot.sized_live _).trans (Annot.recorded_live _)
  have retPc : A.RetPc = (annotOf p c cert md r.envs).RetPc :=
    (Annot.sized_retPc _).trans (Annot.recorded_retPc _)
  have base' := Annot.soundC (A := A) (hv.recorded annot_appends).sized
    run.loaded (by simpa [A, Annot.sized, Annot.recorded, annotOfF, annotOf] using run.bound) run.total hentry hpc
    run.frame ⟨E, hE, hag⟩ hfe' hoff (by rw [live]; exact hrun) (by rw [retPc]; exact run.ret) run.fp
    (by rw [live]; exact hap) (by rw [live]; exact hrc)
  rcases base' with ⟨vs, ret, stack, -⟩ | bad
  · exact .inl ⟨vs, ret, stack⟩
  · exact .inr bad
end HairyCairoChecker.V1.ArrayContents

namespace Obs.Decision
open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoChecker.V1 HairyCairoChecker.V1.Target HairyCairoSpec.Target HairyCairoChecker

/-- Facts about memory that hold for every prover. -/
def Admitted (m : Memory) : Prop := (∀ a, (m a).isSome) ∧ FieldMemory m

/-- Same contents, cell by cell, read through memory `m`. -/
abbrev Shown (cap : Nat) (m : Memory) := All2 (Reads cap m)

/-- **Exact contents** for function `F` of artifact `A`. `spec` maps argument values to result
values; neither contains an address. `fits` is the printed set of placements. -/
structure ExactContents (cap : Nat) (p : V1.Sierra) (A : Artifact) (F : SFunc)
    (dom : List AVal → Prop) (spec : List AVal → List AVal) (fits : Layout → Prop) : Prop where
  /-- Any prover: every accepted run returns the specified contents. -/
  sound : ∀ (i : Input p) l e m n z xs, i.f = F → dom xs → (abi p).entry A i e →
    Target.Accepts (abi p) A i l e m n z → Admitted m → Shown cap m i.args xs →
    ∃ ys, (stackRef ys.flatten.length).eval m z = some ys.flatten ∧ Shown cap m ys (spec xs)
  /-- Honest prover: an accepted run exists for every specified input and placement. -/
  provable : ∀ xs l, dom xs → fits l → ∃ (i : Input p) (e : Nat) (m : Memory) (n : Nat) (z : Registers), i.f = F ∧
    (abi p).entry A i e ∧ Target.Accepts (abi p) A i l e m n z ∧ Admitted m ∧ Shown cap m i.args xs

/-- The Sierra half, for every admitted heap and every choice of addresses. -/
def SierraContents (cap : Nat) (P : Nat → Option PStmt) (entry : Nat) (params : List Nat)
    (dom : List AVal → Prop) (spec : List AVal → List AVal) : Prop :=
  ∀ xs, dom xs → ∀ H, Enforced H → ∀ vals, Shown cap H.heap vals xs →
    ¬ IllTyped P H entry (Refine.Env.ofList params vals) ∧
    ∀ ys, Returns P H entry (Refine.Env.ofList params vals) ys → Shown cap H.heap ys (spec xs)

theorem of_matches {cap P Q entry params dom spec} (m : Matches cap P Q)
    (ev : ∀ xs, dom xs → Eval Q entry (Refine.Env.ofList params xs) (spec xs)) :
    SierraContents cap P entry params dom spec := by
  intro xs d H ok vals r
  exact simulate m ok (ev xs d) (Agree.setAll (xs := params) (V := []) (W := []) (fun _ _ e => by cases e) r)

/-- **Sound half from checks that run on the artifact plus the Sierra contract.** No allocator
contract and no safety premise about the unrecorded meaning. -/
theorem sound_of {p : V1.Sierra} {A : Artifact} {F : SFunc} {cap dom spec} (h : Contained p A)
    (obs : SierraContents cap (ArrayContents.program p A.casm A.cert A.md A.report.envs) F.entry
      (F.params.map Prod.fst) dom spec)
    (i : Input p) (l e m n z xs) (hf : i.f = F) (d : dom xs) (entry : (abi p).entry A i e)
    (sizes : p.sizesOf (i.f.params.map Prod.snd) = .ok (i.args.map List.length))
    (acc : Target.Accepts (abi p) A i l e m n z) (ok : Admitted m) (r : Shown cap m i.args xs) :
    ∃ ys, (stackRef ys.flatten.length).eval m z = some ys.flatten ∧ Shown cap m ys (spec xs) := by
  subst hf
  obtain ⟨u, run, rfl⟩ := h.backend acc entry ok.1 sizes
  have good := obs xs d ⟨m, l.base + A.casm.bytecode.toList.length⟩ ⟨ok.1, ok.2⟩ i.args r
  rcases ArrayContents.run_recorded h.checked h.complete i.declared sizes run with ⟨vs, ret, stack⟩ | bad
  · exact ⟨vs, by rw [stackRef_eval_ap (s := u) (t := ⟨l.fin, u.ap, l.old⟩) rfl]; exact stack, good.2 vs ret⟩
  · exact absurd bad good.1

theorem Shown.right_unique {cap m} : ∀ {ys : List Sierra.Value} {as bs : List AVal},
    Shown cap m ys as → Shown cap m ys bs → as.map (·.1) = bs.map (·.1) → as = bs
  | [], _, _, .nil, .nil, _ => rfl
  | _ :: _, _, _, .cons a as, .cons b bs, e => by
    rename_i x _ y _
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨t, v⟩ := x; obtain ⟨t', v'⟩ := y
    obtain ⟨h, e⟩ := e
    simp only at h; subst h
    have := Option.some.inj (a.2.symm.trans b.2)
    simp only at this; subst this
    rw [Shown.right_unique as bs e]
#print axioms sound_of
#print axioms of_matches
#print axioms Shown.right_unique
end Obs.Decision
namespace Obs.Decision
open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
/-- Smoke test: the panic helper meets the Sierra half with its exact word, and has a run. -/
theorem panic_contents {cap : Nat} (one : 1 ≤ cap) (field : cap < PRIME) (w : Int) :
    SierraContents cap (panicCode true w) 0 [] (· = []) (fun _ => [⟨.arr .felt, [Felt.ofInt w]⟩]) :=
  of_matches (panic_matches field w) fun xs e => by subst e; exact panic_eval one w
#print axioms panic_contents
end Obs.Decision
