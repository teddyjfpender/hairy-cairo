import HairyCairoChecker.SierraCasm.Semantic

/-! Prove a concrete obstruction to totality with the same semantic rules
as the positive interpreter. An unsuccessful search is never a proof. -/

open HairyCairoChecker HairyCairoChecker.V1 HairyCairoSpec
open HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Sierra

namespace HairyCairoChecker.V1.Terminal

/-- A forced, well-typed finite path to an actual zero-branch panic. -/
inductive Stops (P : Nat → Option PStmt) (H : RunContext) :
    Nat → Refine.Env Refine.Value → Prop where
  /-- No legal outgoing branch. -/
  | panic {i V} :
      P i = some (.invoke (fun _ => unsafePanic) [] []) → Stops P H i V
  /-- The rule forces this successor. -/
  | next {i V sem args brs vals b outs t xs} :
      P i = some (.invoke sem args brs) → Refine.Env.get V args = some vals →
      (sem H).pre vals → (sem H).Deterministic → (sem H).rel b vals outs →
      brs[b]? = some (t,xs) → outs.length = xs.length →
      Stops P H t ((Refine.Env.drop V args).setAll xs outs) → Stops P H i V

  /-- The call itself cannot return. -/
  | enter {i V entry ps args xs vals} :
      P i = some (.call entry ps args xs) → Refine.Env.get V args = some vals →
      Stops P H entry (Refine.Env.ofList ps vals) → Stops P H i V
  /-- Termination after a returning call. -/
  | resume {i V entry ps args xs vals rets} :
      P i = some (.call entry ps args xs) → Refine.Env.get V args = some vals →
      Total P H entry (Refine.Env.ofList ps vals) rets → rets.length = xs.length →
      Stops P H (i+1) ((Refine.Env.drop V args).setAll xs rets) → Stops P H i V

variable {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Refine.Env Refine.Value}

private theorem observe {s : PStmt} (h : Stops P H i V) (hp : P i = some s) :
    match s with
    | .invoke sem args brs => ∀ {vals}, V.get args = some vals → (sem H).pre vals ∧
        ∀ {b outs t xs}, (sem H).rel b vals outs → brs[b]? = some (t,xs) →
          Stops P H t ((V.drop args).setAll xs outs)
    | .call entry ps args xs => ∀ {vals}, V.get args = some vals →
        Stops P H entry (Refine.Env.ofList ps vals) ∨
        ∃ rets, Total P H entry (Refine.Env.ofList ps vals) rets ∧
          Stops P H (i+1) ((V.drop args).setAll xs rets)
    | .ret _ => False := by
  cases h with
  | panic code =>
    cases Option.some.inj (hp.symm.trans code)
    intro _ get
    cases Option.some.inj (show some [] = _ from get)
    exact ⟨rfl,fun impossible => False.elim impossible⟩
  | next code read pre det rel br _ tail =>
    cases Option.some.inj (hp.symm.trans code)
    intro _ get
    cases Option.some.inj (get.symm.trans read)
    refine ⟨pre,?_⟩
    intro _ _ _ _ step branch
    obtain ⟨rfl,rfl⟩ := det _ _ _ _ _ pre rel step
    cases Option.some.inj (br.symm.trans branch)
    exact tail

  | enter code read stop =>
    cases Option.some.inj (hp.symm.trans code)
    intro _ get
    cases Option.some.inj (get.symm.trans read)
    exact .inl stop
  | resume code read total _ tail =>
    cases Option.some.inj (hp.symm.trans code)
    intro _ get
    cases Option.some.inj (get.symm.trans read)
    exact .inr ⟨_,total,tail⟩

theorem Stops.excludes (h : Stops P H i V) {vs} : ¬ Returns P H i V vs := by
  intro run
  induction run with
  | ret code _ => exact observe h code
  | invoke code get _ rel br _ _ ih => exact ih ((observe h code get).2 rel br)
  | call code get ret _ _ left right =>
    rcases observe h code get with stop | ⟨_,run,tail⟩
    · exact left stop
    · cases run.unique ret
      exact right tail

/-- The backend invariant works for both possible behaviors. -/
def invariant (P : Nat → Option PStmt) (H : RunContext) : Typing P H where
  holds i V := Stops P H i V ∨ ∃ vs, Total P H i V vs
  inputs := by
    rintro _ _ _ _ _ _ (stop | ok) code get
    · exact (observe stop code get).1
    · exact (typing P H).inputs ok code get
  next := by
    rintro _ _ _ _ _ _ _ _ _ _ (stop | ok) code get pre rel br len
    · exact .inl ((observe stop code get).2 rel br)
    · exact .inr ((typing P H).next ok code get pre rel br len)
  enter := by
    rintro _ _ _ _ _ _ _ (stop | ok) code get
    · exact (observe stop code get).imp_right (fun ⟨_,t,_⟩ => ⟨_,t⟩)
    · exact .inr ((typing P H).enter ok code get)
  resume := by
    rintro _ _ _ _ _ _ _ _ (stop | ok) code get ret len
    · rcases observe stop code get with dead | ⟨_,t,tail⟩
      · exact False.elim (dead.excludes ret)
      · cases t.unique ret
        exact .inl tail
    · exact .inr ((typing P H).resume ok code get ret len)

/-- A computed answer, with panic distinct from an empty successful return. -/
inductive Result (P : Nat → Option PStmt) (i : Nat) (V : Refine.Env Refine.Value)
    (post : List Ty) : Option (List Refine.Value) → Prop where
  /-- Every context reaches the forced terminal instruction. -/
  | panic : (∀ H, Stops P H i V) → Result P i V post none
  /-- Every context returns these exact typed values. -/
  | success {vs} : Typed post vs → (∀ H, Total P H i V vs) → Result P i V post (some vs)

variable {T : Refine.Env Ty} {post : List Ty} {args xs : List Nat}
  {brs : List (Nat × List Nat)} {sigs : List (List Ty)}

/-- Interpreter for all inputs, with proof of the exact branch taken. -/
structure Plan (P : Nat → Option PStmt) (i : Nat) (T : Refine.Env Ty) (post : List Ty) where
  /-- Run on a concrete value environment. -/
  run : Refine.Env Refine.Value → Option (List Refine.Value)
  /-- Every admitted environment produces a justified result. -/
  valid : ∀ V, Fits T V → Result P i V post (run V)

private structure Edges (P : Nat → Option PStmt) (T : Refine.Env Ty) (post : List Ty)
    (brs : List (Nat × List Nat)) (sigs : List (List Ty)) where
  run : Nat → Refine.Env Refine.Value → List Refine.Value → Option (List Refine.Value)
  valid : ∀ {b ts V ys}, sigs[b]? = some ts → Fits T V → Typed ts ys →
    ∃ t xs, brs[b]? = some (t,xs) ∧ ys.length = xs.length ∧
      Result P t (V.setAll xs ys) post (run b V ys)

private def cons {t : Nat} {ts : List Ty} (len : ts.length = xs.length)
    (head : Plan P t (T.setAll xs ts) post) (tail : Edges P T post brs sigs) :
    Edges P T post ((t,xs)::brs) (ts::sigs) where
  run b V ys := match b with
    | 0 => head.run (V.setAll xs ys)
    | n+1 => tail.run n V ys
  valid := by
    rintro (_ | b) _ V ys hb hv hy
    · cases hb
      exact ⟨_,_,rfl,hy.length.trans len,head.valid _ (hv.setAll xs hy)⟩
    · exact tail.valid hb hv hy

private def invoke {sem : ExecSem} (hp : P i = some (.invoke sem args brs)) (r : Rule sem)
    (ht : T.get args = some r.inputs)
    (tail : Edges P (T.drop args) post brs r.outputs) : Plan P i T post where
  run V :=
    let o := r.eval ((V.get args).getD [])
    tail.run o.1 (V.drop args) o.2
  valid := by
    intro V hv
    obtain ⟨vs,he,hs⟩ := hv.get ht
    rw [he]
    obtain ⟨_,hb,hy,h⟩ := r.valid vs hs
    obtain ⟨_,_,br,len,result⟩ := tail.valid hb (hv.drop args) hy
    simp only [Option.getD_some]
    generalize tail.run _ _ _ = z at result ⊢
    cases result with
    | panic dead =>
      exact .panic fun H => .next hp he (h H).1 (h H).2.1 (h H).2.2 br len (dead H)
    | success valid run =>
      exact .success valid fun H => .invoke hp he (h H).1 (h H).2.1 (h H).2.2 br len (run H)

private def call {entry : Nat} {ps : List Nat} {ts rets : List Ty}
    (code : P i = some (.call entry ps args xs)) (ht : T.get args = some ts)
    (len : rets.length = xs.length) (callee : Plan P entry (Refine.Env.ofList ps ts) rets)
    (resume : Plan P (i+1) ((T.drop args).setAll xs rets) post) : Plan P i T post where
  run V := (callee.run (Refine.Env.ofList ps ((V.get args).getD []))).bind fun ys =>
    resume.run ((V.drop args).setAll xs ys)
  valid := by
    intro V hv
    obtain ⟨vs,he,hs⟩ := hv.get ht
    rw [he]
    have first := callee.valid _ (hs.env ps)
    simp only [Option.getD_some]
    generalize callee.run _ = z at first ⊢
    cases first with
    | panic dead => exact .panic fun H => .enter code he (dead H)
    | success valid run =>
      simp only [Option.bind_some]
      have second := resume.valid _ ((hv.drop args).setAll xs valid)
      generalize resume.run _ = w at second ⊢
      cases second with
      | panic dead =>
        exact .panic fun H => .resume code he (run H) (valid.length.trans len) (dead H)
      | success ok ret =>
        exact .success ok fun H => .call code he (run H) (valid.length.trans len) (ret H)


open Automatic

private def ret (hp : P i = some (.ret args)) (ht : T.get args = some post) :
    Plan P i T post where
  run V := V.get args
  valid V hv := by
    obtain ⟨vs,get,ok⟩ := hv.get ht
    rw [get]
    exact .success ok fun _ => .ret hp get

private def reject {α : Type} (i : Nat) (msg : String) : Except String α :=
  .error s!"terminal analysis at {i}: {msg}"

-- One unit per return leaf. Each sibling receives only the remainder after the
-- previous subtree, so a short callee cannot strand half of the allowance.
private abbrev Visit (P : Nat → Option PStmt) :=
  (i : Nat) → (T : Refine.Env Ty) → (post : List Ty) → Except String (Plan P i T post × Nat)

private def routes {P : Nat → Option PStmt} (go : Nat → Visit P) (i : Nat) (T : Refine.Env Ty)
    (post : List Ty) (budget : Nat) : (brs : List (Nat × List Nat)) → (sigs : List (List Ty)) →
    Except String (Edges P T post brs sigs × Nat)
  | [], [] => .ok (⟨fun _ _ _ => none, by intro b _ _ _ h; cases b <;> cases h⟩, budget)
  | (t, xs) :: brs, ts :: sigs => do
    unless fresh T xs do reject i "branch result variable repeated or already live"
    if len : ts.length = xs.length then
      let (head, left) ← go budget t (T.setAll xs ts) post
      let (tail, rest) ← routes go i T post left brs sigs
      return (cons len head tail, rest)
    else reject i "branch result count"
  | _, _ => reject i "incorrect branch count"

private def visit (p : Sierra) (md : Meta) :
    Nat → Nat → Visit (strictMeaning p md)
  | 0, _, i, _, _ => reject i "path depth exhausted"
  | depth + 1, budget, i, T, post => do
    unless budget > 0 do reject i "branch or call budget exhausted"
    match hs : p.stmts[i]? with
    | none => reject i "missing statement"
    | some (.ret args) =>
      unless decide args.Nodup && (T.drop args).isEmpty do reject i "live or repeated return binding"
      if ht : T.get args = some post then return (ret (strictRet hs) ht, budget - 1)
      else reject i "incorrect return types"
    | some (.invoke lf args _) =>
      unless args.Nodup do reject i "reused argument"
      match hsrc : sourceAt p md i with
      | some (.unsafePanic,[],[]) =>
        let hp := ordinary hsrc (by simp [deferredAt,hsrc]) (by decide)
        return (⟨fun _ => none,fun _ _ => .panic fun _ => .panic hp⟩,budget-1)
      | some (_, actual, targets) =>
        let some d := p.libfuncs.lookup lf | reject i "missing declaration"
        let advance {sem : ExecSem} (rule : Rule sem)
            (step : strictMeaning p md i = some (.invoke sem actual (branchTargets i targets))) := do
          if ht : T.get actual = some rule.inputs then
            let (tail, rest) ← routes (visit p md depth) i
              (T.drop actual) post budget (branchTargets i targets) rule.outputs
            return (invoke step rule ht tail, rest)
          else reject i s!"incorrect inputs for {d.generic}"
        applyRule d hsrc advance
      | none =>
        match hc : directCallAt p md i with
        | none => reject i "unknown libfunc or unresolved call"
        | some (f, actual, xs) =>
          let some ts := inputDomains p f | reject i "callee parameter type"
          let some rs := outputDomains p f | reject i "callee return type"
          let ps := f.params.map (·.1)
          unless fresh (T.drop actual) xs && decide ps.Nodup do reject i "call binding conflict"
          if ht : T.get actual = some ts then
            if len : rs.length = xs.length then
              let (callee, left) ← visit p md depth budget f.entry (Refine.Env.ofList ps ts) rs
              let (resume, rest) ← visit p md depth left (i + 1) ((T.drop actual).setAll xs rs) post
              return (call (direct hsrc hc) ht len callee resume, rest)
            else reject i "call result count"
          else reject i "incorrect call arguments"

/-- The derived plan and actual signature. -/
structure Analysis (p : Sierra) (md : Meta) (f : SFunc) where
  /-- Input types. -/
  ins : List Ty
  /-- Output types. -/
  outs : List Ty
  /-- Parameter decoding. -/
  params : inputDomains p f = some ins
  /-- Result decoding. -/
  rets : outputDomains p f = some outs
  /-- Layout agreement. -/
  sizes : p.sizesOf (f.params.map (·.2)) = .ok (ins.map (·.cells.length))
  /-- Interpreter for this entry. -/
  runner : Plan (strictMeaning p md) f.entry (Refine.Env.ofList (f.params.map (·.1)) ins) outs

/-- Visit every branch, checking callee and continuation independently. -/
def analyse (p : Sierra) (md : Meta) (f : SFunc) : Except String (Analysis p md f) := do
  let ps := f.params.map (·.1)
  unless ps.Nodup do reject f.entry "duplicate parameter"
  match hi : inputDomains p f, ho : outputDomains p f with
  | some ins, some outs =>
    match hs : p.sizesOf (f.params.map (·.2)) with
    | .ok sizes =>
      if he : sizes = ins.map (·.cells.length) then
        let (runner, _) ← visit p md 1024 4096 f.entry (Refine.Env.ofList ps ins) outs
        return ⟨ins, outs, hi, ho, he ▸ hs, runner⟩
      else reject f.entry "parameter layout mismatch"
    | .error _ => reject f.entry "unknown size"
  | _, _ => reject f.entry "unsupported parameter or return type"

variable {p : V1.Sierra} {md : Meta} {f : SFunc} {inputs : List Sierra.Value}
  {c : V1.Casm} {cert : Cert} {r : Report}

/-- The result is proof-bearing even when the interpreter yields no values. -/
theorem Analysis.sound (a : Analysis p md f) (legal : Admissible p f inputs) :
    let V := Refine.Env.ofList (f.params.map Prod.fst) inputs
    p.sizesOf (f.params.map Prod.snd) = .ok (inputs.map List.length) ∧
      Result (strictMeaning p md) f.entry V a.outs (a.runner.run V) := by
  obtain ⟨ins,hi,ok⟩ := legal
  rw [a.params] at hi
  cases hi
  exact ⟨by rw [ok.sizes]; exact a.sizes,a.runner.valid _ (ok.env _)⟩

theorem Result.safe {z} (h : Result P i V post z) (ctx : RunContext) :
    (invariant P ctx).holds i V := by
  cases h with
  | panic stop => exact .inl (stop ctx)
  | success _ run => exact .inr ⟨_,run ctx⟩

/-- No qualifying machine execution can return at a forced panic. Otherwise
the stack must equal the constructed answer, with exact binding ownership. -/
theorem Analysis.machine (a : Analysis p md f)
    (full : checkComplete p c cert md = .ok r) (legal : Admissible p f inputs)
    {mem : Casm.Memory} {base : Nat} {s t : Casm.Registers}
    (run : Automatic.Run p c cert md r f inputs mem base s t) :
    let V := Refine.Env.ofList (f.params.map Prod.fst) inputs
    ∃ vs, a.runner.run V = some vs ∧ Typed a.outs vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s.fp ∧
      ∀ ctx, Linear.Execution (strictMeaning p md) ctx f.entry V vs := by
  obtain ⟨size,result⟩ := a.sound legal
  obtain ⟨e,fe,pc⟩ := run.entry
  obtain ⟨enabled,n,hr,ap,rc⟩ := run.trace
  obtain ⟨vs,ret,stack,fp⟩ := check_sound_typed p c cert md r full f e fe inputs size
    mem base s t n run.loaded run.bound run.total pc run.frame run.params enabled hr run.ret
    run.fp ap rc (invariant _ _) (result.safe _)
  obtain ⟨ok,complete⟩ := checkComplete_ok full
  have arity : inputs.length = f.params.length := by
    obtain ⟨_,params,typed⟩ := legal
    have k := Automatic.inputDomains_length params
    have j := congrArg List.length typed.sizes
    simp only [List.length_map] at k j
    omega
  dsimp only
  generalize a.runner.run _ = z at result ⊢
  cases result with
  | panic stop => exact False.elim ((stop _).excludes ret)
  | success valid total =>
    cases (total _).unique ret
    exact ⟨_,rfl,valid,stack,fp,fun ctx => Linear.at_entry (check_linear ok complete)
      (List.of_mem_zip fe).1 arity (total ctx).returns⟩

/-- A terminal input is a counterexample to any total semantic policy,
irrespective of which compiler or CASM certificate was proposed. -/
theorem Analysis.excludes_total (a : Analysis p md f) (member : f ∈ p.funcs)
    (legal : Admissible p f inputs)
    (panic : a.runner.run (Refine.Env.ofList (f.params.map Prod.fst) inputs) = none)
    {mode} : ¬ Semantic.Accepted p c cert md r mode := by
  have result := (a.sound legal).2
  rw [panic] at result
  cases result with
  | panic stop =>
    intro h
    obtain ⟨_,o,_,exactness,_⟩ := h.sound member legal
    let ctx : RunContext := ⟨fun _ => none,0⟩
    exact (stop ctx).excludes (((exactness ctx).2 (o.render 0)).mpr ⟨0,rfl⟩)


/-- Keep this strictly separate from automatic total acceptance. -/
def check (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) :=
  Automatic.validateWith p c cert md (analyse p md)

/-- A terminal input rules out the old contract, while a returning input
produces an exact typed result. Neither outcome means analysis failure. -/
def evaluate (p : V1.Sierra) (md : Meta) (f : SFunc) (inputs : List Sierra.Value) :
    Except String (Option (List Sierra.Value)) :=
  match analyse p md f with
  | .error e => .error e
  | .ok a =>
    if Typed a.ins inputs then .ok (a.runner.run (Refine.Env.ofList (f.params.map Prod.fst) inputs))
    else .error "input outside terminal analysis domain"

/-- A returned panic is evidence against all returning certificates at
this input, including the default total semantic policy. -/
theorem evaluate_panic (member : f ∈ p.funcs) (h : evaluate p md f inputs = .ok none) :
    Admissible p f inputs ∧
    (∀ ctx, let V := Refine.Env.ofList (f.params.map Prod.fst) inputs
            ¬ IllTyped (strictMeaning p md) ctx f.entry V ∧
            ∀ vs, ¬ Returns (strictMeaning p md) ctx f.entry V vs) ∧
    (∀ mode, ¬ Semantic.Accepted p c cert md r mode) ∧
    (checkComplete p c cert md = .ok r →
      ∀ m b s t, ¬ Automatic.Run p c cert md r f inputs m b s t) := by
  cases ha : analyse p md f with
  | error e => simp [evaluate,ha] at h
  | ok a =>
    by_cases ht : Typed a.ins inputs
    · simp [evaluate,ha,ht] at h
      have ok : Admissible p f inputs := ⟨_,a.params,ht⟩
      have result := (a.sound ok).2
      rw [h] at result
      cases result with
      | panic stop =>
        refine ⟨ok,fun ctx => ⟨(invariant _ _).safe (.inl (stop ctx)),fun _ =>
          (stop ctx).excludes⟩,fun _ => a.excludes_total member ok h,?_⟩
        intro full _ _ _ _ run
        obtain ⟨_,eq,_⟩ := a.machine full ok run
        rw [h] at eq
        contradiction
    · simp [evaluate,ha,ht] at h

/-- Positive results are the unique responses in every context. -/
theorem evaluate_success {vs} (h : evaluate p md f inputs = .ok (some vs)) :
    Admissible p f inputs ∧ (∃ ts, outputDomains p f = some ts ∧ Typed ts vs) ∧
    ∀ ctx, let V := Refine.Env.ofList (f.params.map Prod.fst) inputs
           ¬ IllTyped (strictMeaning p md) ctx f.entry V ∧
           ∀ ys, Returns (strictMeaning p md) ctx f.entry V ys ↔ ys = vs := by
  cases ha : analyse p md f with
  | error e => simp [evaluate,ha] at h
  | ok a =>
    by_cases ht : Typed a.ins inputs
    · simp [evaluate,ha,ht] at h
      have ok : Admissible p f inputs := ⟨_,a.params,ht⟩
      have result := (a.sound ok).2
      rw [h] at result
      cases result with
      | success typed run =>
        exact ⟨ok,⟨_,a.rets,typed⟩,fun ctx =>
          ⟨(run ctx).safe,fun ys => ⟨(run ctx).unique,fun eq => eq.symm ▸ (run ctx).returns⟩⟩⟩
    · simp [evaluate,ha,ht] at h

end HairyCairoChecker.V1.Terminal
