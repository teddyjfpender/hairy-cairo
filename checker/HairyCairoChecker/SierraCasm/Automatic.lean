import HairyCairoChecker.SierraCasm.AutomaticRegistry
import HairyCairoSpec.Refine.AutomaticRecursion

/-! # Automatic semantic typing and totality for complete certificates

Construct a typed, total interpreter for each function before issuing a typed
receipt. Every selected instruction has the exact `strictMeaning` of the checked
program. The checker traverses all arms, even when a constant selects one arm.
-/

namespace HairyCairoChecker.V1.Automatic

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow

theorem ordinary {p : Sierra} {md : Meta} {i : Nat} {op : Impl}
    {args : List Nat} {brs : List SBranch}
    (src : sourceAt p md i = some (op, args, brs)) (hd : deferredAt p md i = none)
    (hi : op ≠ .inverse) :
    strictMeaning p md i = some (.invoke op.sem args (branchTargets i brs)) := by
  have same : withInversion p md i = meaning p md i := by
    unfold withInversion
    rw [src]
    split
    · rename_i e; cases e; contradiction
    · rfl
  simp [strictMeaning, arithmeticMeaning, hd, same, meaning_of_sourceAt src]

theorem direct {p : Sierra} {md : Meta} {i : Nat} {f : SFunc} {args xs : List Nat}
    (src : sourceAt p md i = none) (call : directCallAt p md i = some (f, args, xs)) :
    strictMeaning p md i = some (.call f.entry (f.params.map (·.1)) args xs) := by
  simp [strictMeaning, arithmeticMeaning, deferredAt, withInversion, src,
    meaning_of_directCallAt call]

private def reject {α : Type} (i : Nat) (reason : String) : Except String α :=
  .error s!"OBL-AUTO-TYPE: statement {i}: {reason}"

/-- Fresh, pairwise distinct output bindings. -/
def fresh (T : Refine.Env Ty) (xs : List Nat) : Bool :=
  decide xs.Nodup && xs.all fun x => (T.find? x).isNone

-- One unit per return leaf. Each sibling receives only the remainder after the
-- previous subtree, so a short callee cannot strand half of the allowance.
-- `M` is the function whose body is being checked; `m` meters its gas.
private abbrev Visit (P : Nat → Option PStmt) (M : Measure) :=
  (i : Nat) → (T : Refine.Env Ty) → (m : Meter) → (post : List Ty) →
    Except String (Measured P M i T m post × Nat)

private def routes {P : Nat → Option PStmt} {M : Measure} (go : Nat → Visit P M) (i : Nat)
    (T : Refine.Env Ty) (post : List Ty) (budget : Nat) :
    (brs : List (Nat × List Nat)) → (sigs : List (List Ty)) → (ms : List Meter) →
    Except String (MRoutes P M T post brs sigs ms × Nat)
  | [], [], [] => .ok (.nil, budget)
  | (t, xs) :: brs, ts :: sigs, mb :: ms => do
    unless fresh T xs do reject i "branch result variable repeated or already live"
    if len : ts.length = xs.length then
      let (head, left) ← go budget t (T.setAll xs ts) mb post
      let (tail, rest) ← routes go i T post left brs sigs ms
      return (.cons len head tail, rest)
    else reject i "branch result count"
  | _, _, _ => reject i "incorrect branch count"

/-- Semantic parameter domains in declaration order. -/
def inputDomains (p : Sierra) (f : SFunc) :=
  ((f.params.map (·.2)).mapM fun n => domain p n <|> (orderedRange p n).map (.orderedRange n ·)) <|>
    MeteredLayout.parameters p f

/-- The special metered wrapper still has one value per declared input. -/
theorem inputDomains_length {p : Sierra} {f : SFunc} {ts : List Ty}
    (h : inputDomains p f = some ts) : ts.length = (f.params.map Prod.snd).length := by
  unfold inputDomains at h
  cases plain : (f.params.map Prod.snd).mapM
      (fun n => domain p n <|> (orderedRange p n).map (.orderedRange n ·)) with
  | some data =>
    rw [plain] at h
    cases h
    exact mapM_length plain
  | none =>
    rw [plain] at h
    change MeteredLayout.parameters p f = some ts at h
    simp [MeteredLayout.parameters,guard,Option.bind_eq_some_iff] at h
    rw [h.1.2.1,←h.2]
    rfl

/-- Semantic result domains in declaration order. -/
def outputDomains (p : Sierra) (f : SFunc) := f.rets.mapM (resultDomain p)

/-- Dispatch through the same checked rule selection for both return policies.
Strengthened arithmetic relations still require their actual verifier chains. -/
def applyRule {α : Type} {p : Sierra} {md : Meta} {i : Nat} {op : Impl}
    {actual : List Nat} {targets : List SBranch}
    (d : Decl) (hsrc : sourceAt p md i = some (op, actual, targets))
    (advance : {sem : ExecSem} → Rule sem →
      strictMeaning p md i = some (.invoke sem actual (branchTargets i targets)) → Except String α) :
    Except String α := do
  if hw : op = .wordWitness ∧ pairedAt p md i then
    let some id := wordToken p | reject i "missing word guarantee"
    unless d.generic == "u128_to_u32_guarantees" && d.args.isEmpty do
      reject i "word producer declaration"
    return ← advance (produceWords id) (by
      simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, hsrc, hw.1, hw.2, wordDeferred])
  if hm : op = .mulWitness ∧ pairedAt p md i then
    let some id := productToken p | reject i "missing multiplication guarantee"
    unless d.generic == "u128_guarantee_mul" && d.args.isEmpty do
      reject i "multiplication producer declaration"
    return ← advance (produceProduct id) (by
      simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, hsrc, hm.1, productDeferred])
  if hp : op = .doubleDiv ∧ pairedAt p md i then
    let some pair := pairId p | reject i "missing u256"
    let some divisor := uniqueType p "NonZero" typeArg [pair] 2 | reject i "missing nonzero u256"
    let some id := productToken p | reject i "missing division guarantee"
    unless d.generic == "u256_safe_divmod" && d.args.isEmpty do
      reject i "u256 division declaration"
    return ← advance (dividePair pair divisor id) (by
      simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, hsrc, hp.1, doubleDivDeferred])
  if hq : op = .quadDiv ∧ pairedAt p md i then
    let some (pair, quad, divisor, id) := divisionIds p | reject i "wide division types"
    unless d.generic == "u512_safe_divmod_by_u256" && d.args.isEmpty do
      reject i "wide division declaration"
    return ← advance (divideQuad pair quad divisor id) (by
      simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, hsrc, hq.1, quadDivDeferred])
  let some rule := ruleFor p d op | reject i s!"no typing rule for {d.generic} or its arguments"
  if hi : op = .inverse then reject i "inversion requires verification"
  else match hd : deferredAt p md i with
  | some _ => reject i "deferred arithmetic"
  | none => advance rule (ordinary hsrc hd hi)

theorem inversion {p : Sierra} {md : Meta} {i : Nat} {args : List Nat} {brs : List SBranch}
    (src : sourceAt p md i = some (.inverse, args, brs)) :
    strictMeaning p md i =
      some (.invoke (fun _ => guaranteedInverse) args (branchTargets i brs)) := by
  simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, src]

/-- Every rule as a step, and the steps with free results: uninitialized locals and
multiplication tokens. No rule may read an unreadable operand. -/
def applyStep {α : Type} {p : Sierra} {md : Meta} {i : Nat} {op : Impl}
    {actual : List Nat} {targets : List SBranch}
    (d : Decl) (hsrc : sourceAt p md i = some (op, actual, targets))
    (advance : {sem : ExecSem} → Step sem →
      strictMeaning p md i = some (.invoke sem actual (branchTargets i targets)) → Except String α) :
    Except String α := do
  let plain := fun (_ : Unit) => applyRule d hsrc fun rule step =>
    if read : rule.inputs.all Ty.readable then advance (rule.step read) step
    else reject i s!"unreadable input for {d.generic}"
  if hi : op = .inverse then
    let some step := inverseStep p d | reject i s!"no typing rule for {d.generic} or its arguments"
    advance step (inversion (hi ▸ hsrc))
  else if hd : deferredAt p md i = none then
    match stepFor p d op with
    | some step => advance step (ordinary hsrc hd hi)
    | none => plain ()
  else plain ()

/-- Branch meters for any rule: kept unless the metered variable is consumed or rebound. -/
private def afterMeters {sem : ExecSem} (r : Rule sem) (args : List Nat)
    (brs : List (Nat × List Nat)) (m : Meter) : (ms : List Meter) × PLift (Transfer r args brs m ms) :=
  ⟨_, ⟨Transfer.after r args brs m⟩⟩

/-- `withdraw_gas` on the metered counter earns its amount as slack on success. -/
private def withdrawMeters (k : Nat) : (args : List Nat) → (brs : List (Nat × List Nat)) →
    (m : Meter) → (ms : List Meter) × PLift (Transfer (withdrawRule k) args brs m ms)
  | [r, x], [(t₀, [a₀, b₀]), (t₁, [a₁, b₁])], some (x', s) =>
    if h : x' = x then ⟨[some (b₀, s + k), some (b₁, s)], ⟨by subst h; exact Transfer.withdraw k⟩⟩
    else afterMeters _ _ _ _
  | args, brs, m => afterMeters _ args brs m

/-- Moving the metered counter moves the meter. -/
private def moveMeters : (args : List Nat) → (brs : List (Nat × List Nat)) → (m : Meter) →
    (ms : List Meter) × PLift (Transfer (forward (scalar .gas)) args brs m ms)
  | [x], [(t, [y])], some (x', s) =>
    if h : x' = x then ⟨[some (y, s)], ⟨by subst h; exact Transfer.move⟩⟩
    else afterMeters _ _ _ _
  | args, brs, m => afterMeters _ args brs m

/-- `redeposit_gas k` on the metered counter, when the slack pays for the refund. -/
private def redepositStep {P : Nat → Option PStmt} {M : Measure} {i : Nat} {T : Refine.Env Ty}
    {post : List Ty} {k : Nat} :
    (args : List Nat) → (brs : List (Nat × List Nat)) → (m : Meter) →
    (hp : P i = some (.invoke (fun _ => redepositGas k) args brs)) →
    (tail : (x t y s : Nat) → Except String
      (Measured P M t ((T.drop [x]).setAll [y] [scalar .gas]) (some (y, s)) post × Nat)) →
    Option (Except String (Measured P M i T m post × Nat))
  | [x], [(t, [y])], some (x', s), hp, tail =>
    if h : x' = x ∧ k ≤ s ∧ T.get [x] = some [scalar .gas] then
      some do
        let (rest, left) ← tail x t y (s - k)
        return (by obtain ⟨rfl, hk, hx⟩ := h; exact Measured.redeposit hp hx hk rest, left)
    else none
  | _, _, _, _, _ => none

/-- Position of the first gas parameter, if any. -/
def gasIndex (ts : List Ty) : Nat := ts.findIdx (· == scalar .gas)

/-- Meter the gas parameter at zero slack when the function has one. -/
private def entryMeter (M : Measure) : Meter :=
  match M.params[M.gas]?, M.ins[M.gas]? with
  | some gx, some t => if t = scalar .gas then some (gx, 0) else none
  | _, _ => none

/-- Close a checked body: by the gas fixpoint when metered, else directly. -/
private def close {P : Nat → Option PStmt} (M : Measure) :
    (m : Meter) → Measured P M M.entry (Refine.Env.ofList M.params M.ins) m M.rets →
    Except String (Runner P M.entry (Refine.Env.ofList M.params M.ins) M.rets)
  | none, body => .ok body.toRunner
  | some (gx, s), body =>
    if h : s = 0 ∧ M.params[M.gas]? = some gx ∧ M.params.Nodup ∧
        M.ins[M.gas]? = some (scalar .gas) ∧ M.ins.length = M.params.length then
      .ok (by obtain ⟨rfl, hg, nd, hs, hl⟩ := h; exact Measured.fix hg nd hs hl body)
    else reject M.entry "malformed gas measure"

-- `active` lists the entries whose bodies are being inlined on the current path.
-- Re-entering the function being checked is admitted only as a measured
-- recursive call, which needs positive gas slack. Any other re-entry (mutual
-- recursion) repeats an identical subproblem and is refused at once.
private def visit (p : Sierra) (md : Meta) (active : List Nat) :
    Nat → Nat → (M : Measure) → Visit (strictMeaning p md) M
  | 0, _, _, i, _, _, _ => reject i "path depth exhausted"
  | depth + 1, budget, M, i, T, m, post => do
    unless budget > 0 do reject i "branch or call budget exhausted"
    match hs : p.stmts[i]? with
    | none => reject i "missing statement"
    | some (.ret args) =>
      unless decide args.Nodup && (T.drop args).isEmpty do reject i "live or repeated return binding"
      if ht : T.get args = some post ∧ post.all Ty.readable then
        return (.ofRunner (.ret (strictRet hs) ht.1 ht.2), budget - 1)
      else reject i "incorrect return types"
    | some (.invoke lf args _) =>
      unless args.Nodup do reject i "reused argument"
      match hsrc : sourceAt p md i with
      | some (op, actual, targets) =>
        let some d := p.libfuncs.lookup lf | reject i "missing declaration"
        let advance {sem : ExecSem} (rule : Rule sem)
            (step : strictMeaning p md i = some (.invoke sem actual (branchTargets i targets)))
            (ms : List Meter) (tr : Transfer rule actual (branchTargets i targets) m ms) := do
          if ht : T.get actual = some rule.inputs ∧ rule.inputs.all Ty.readable then
            let (tail, rest) ← routes (fun b => visit p md active depth b M) i
              (T.drop actual) post budget (branchTargets i targets) rule.outputs ms
            return (.invoke step rule ht.1 ht.2 tr tail, rest)
          else reject i s!"incorrect inputs for {d.generic}"
        let generic := fun (_ : Unit) => applyStep d hsrc fun rule step => do
          if ht : T.get actual = some rule.inputs then
            let (tail, rest) ← routes (fun b => visit p md active depth b M) i
              (T.drop actual) post budget (branchTargets i targets) rule.outputs _
            return (.take step rule ht tail, rest)
          else reject i s!"incorrect inputs for {d.generic}"
        match hd : deferredAt p md i with
        | some _ => generic ()
        | none =>
          match op, hsrc with
          | .withdrawGas k, hsrc =>
            unless d.generic == "withdraw_gas" && d.args.isEmpty do reject i "withdrawal declaration"
            let ⟨ms, ⟨tr⟩⟩ := withdrawMeters k actual (branchTargets i targets) m
            advance (withdrawRule k) (ordinary hsrc hd (by simp)) ms tr
          | .redepositGas k, hsrc =>
            let measured := redepositStep actual (branchTargets i targets) m
              (ordinary hsrc hd (by simp)) fun x t y s => do
                unless d.generic == "redeposit_gas" && d.args.isEmpty do
                  reject i "redeposit declaration"
                unless fresh (T.drop [x]) [y] do reject i "branch result variable repeated or already live"
                visit p md active depth budget M t ((T.drop [x]).setAll [y] [scalar .gas]) (some (y, s)) post
            match measured with
            | some r => r
            | none => generic ()
          | .storeTemp, hsrc =>
            if (ruleFor p d .storeTemp).any (fun r => r.inputs == [scalar .gas]) then
              let ⟨ms, ⟨tr⟩⟩ := moveMeters actual (branchTargets i targets) m
              advance (forward (scalar .gas)) (ordinary hsrc hd (by simp)) ms tr
            else generic ()
          | .rename, hsrc =>
            if (ruleFor p d .rename).any (fun r => r.inputs == [scalar .gas]) then
              let ⟨ms, ⟨tr⟩⟩ := moveMeters actual (branchTargets i targets) m
              advance (forward (scalar .gas)) (ordinary hsrc hd (by simp)) ms tr
            else generic ()
          | _, _ => generic ()
      | none =>
        match hc : directCallAt p md i with
        | none => reject i "unknown libfunc or unresolved call"
        | some (f, actual, xs) =>
          let some ts := inputDomains p f | reject i "callee parameter type"
          let some rs := outputDomains p f | reject i "callee return type"
          let ps := f.params.map (·.1)
          unless fresh (T.drop actual) xs && decide ps.Nodup do reject i "call binding conflict"
          if ht : T.get actual = some ts ∧ ts.all Ty.readable then
            if len : rs.length = xs.length then
              if active.contains f.entry then
                if hself : f.entry = M.entry ∧ f.params.map (·.1) = M.params ∧ ts = M.ins ∧
                    rs = M.rets then
                  match hm : m with
                  | some (x, s) =>
                    if hx : actual[M.gas]? = some x ∧ 0 < s then
                      let (resume, rest) ← visit p md active depth budget M (i + 1)
                        ((T.drop actual).setAll xs rs) none post
                      return (by
                        obtain ⟨e₁, e₂, e₃, e₄⟩ := hself
                        have hp := direct hsrc hc
                        rw [e₁, e₂] at hp
                        subst e₃ e₄ hm
                        exact Measured.recurse hp ht.1 ht.2 len hx.1 hx.2 resume, rest)
                    else reject i "recursive call: needs gas measure"
                  | none => reject i "recursive call: needs gas measure"
                else reject i "recursive call: needs gas measure"
              let M' : Measure := ⟨f.entry, ps, ts, rs, gasIndex ts⟩
              let (body, left) ← visit p md (f.entry :: active) depth budget M' f.entry
                (Refine.Env.ofList ps ts) (entryMeter M') rs
              let callee ← close M' _ body
              let (resume, rest) ← visit p md active depth left M (i + 1)
                ((T.drop actual).setAll xs rs) (m.after actual xs) post
              return (.call (direct hsrc hc) ht.1 ht.2 len callee resume, rest)
            else reject i "call result count"
          else reject i "incorrect call arguments"

private structure Analysis (p : Sierra) (md : Meta) (f : SFunc) where
  ins : List Ty
  outs : List Ty
  params : inputDomains p f = some ins
  rets : outputDomains p f = some outs
  sizes : p.sizesOf (f.params.map (·.2)) = .ok (ins.map (·.cells.length))
  runner : Runner (strictMeaning p md) f.entry (Refine.Env.ofList (f.params.map (·.1)) ins) outs

private def analyse (p : Sierra) (md : Meta) (f : SFunc) : Except String (Analysis p md f) := do
  let ps := f.params.map (·.1)
  unless ps.Nodup do reject f.entry "duplicate parameter"
  match hi : inputDomains p f, ho : outputDomains p f with
  | some ins, some outs =>
    match hs : p.sizesOf (f.params.map (·.2)) with
    | .ok sizes =>
      if he : sizes = ins.map (·.cells.length) then
        let M : Measure := ⟨f.entry, ps, ins, outs, gasIndex ins⟩
        let (body, _) ← visit p md [f.entry] 1024 4096 M f.entry (Refine.Env.ofList ps ins)
          (entryMeter M) outs
        let runner ← close M _ body
        return ⟨ins, outs, hi, ho, he ▸ hs, runner⟩
      else reject f.entry "parameter layout mismatch"
    | .error _ => reject f.entry "unknown size"
  | _, _ =>
    if MeteredLayout.declared p then
      reject f.entry "allocated return span has no unique raw pointer"
    else reject f.entry "unsupported parameter or return type"

/-- Logical input domain, including per-cell bounds, recovered from the function's signature. -/
def Admissible (p : Sierra) (f : SFunc) (args : List Sierra.Value) : Prop :=
  ∃ ins, inputDomains p f = some ins ∧ Typed ins args

theorem Admissible.arity {p : Sierra} {f : SFunc} {args : List Sierra.Value} (h : Admissible p f args) :
    args.length = f.params.length := by
  obtain ⟨ins, params, typed⟩ := h
  have n := congrArg List.length typed.sizes
  have k := inputDomains_length params
  simp only [List.length_map] at n k
  omega

/-- Evaluate an open function, checking the actual input values including every range bound. -/
def evaluate (p : Sierra) (md : Meta) (f : SFunc) (args : List Sierra.Value) :
    Except String (List Sierra.Value) :=
  match analyse p md f with
  | .ok a =>
    if Typed a.ins args then .ok (a.runner.run (Refine.Env.ofList (f.params.map (·.1)) args))
    else reject f.entry "arguments outside semantic domain"
  | .error e => .error e

variable {p : Sierra} {md : Meta} {f : SFunc} {vs args : List Sierra.Value}

theorem evaluate_sound (h : evaluate p md f args = .ok vs) (H : RunContext) :
    let P := strictMeaning p md
    let V := Refine.Env.ofList (f.params.map (·.1)) args
    Admissible p f args ∧ (∃ outs, outputDomains p f = some outs ∧ Typed outs vs) ∧
      ¬ IllTyped P H f.entry V ∧ Returns P H f.entry V vs ∧
      ∀ ys, Returns P H f.entry V ys → ys = vs := by
  unfold evaluate at h
  split at h
  · rename_i a _
    split at h
    · rename_i ht
      cases h
      obtain ⟨out, runs⟩ := a.runner.valid _ (ht.env _)
      have total := runs H
      exact ⟨⟨_, a.params, ht⟩, ⟨_, a.rets, out⟩, total.safe, total.returns, fun _ => total.unique⟩
    · cases h
  · cases h

/-- Evaluate a zero-parameter function with checked deterministic Sierra rules. -/
def evaluateClosed (p : Sierra) (md : Meta) (f : SFunc) : Except String (List Sierra.Value) :=
  if f.params = [] then evaluate p md f []
  else reject f.entry "expected a closed function"

theorem evaluateClosed_sound (h : evaluateClosed p md f = .ok vs) (H : RunContext) :
    f.params = [] ∧ ¬ IllTyped (strictMeaning p md) H f.entry [] ∧
    Returns (strictMeaning p md) H f.entry [] vs ∧
    ∀ other, Returns (strictMeaning p md) H f.entry [] other → other = vs := by
  unfold evaluateClosed at h
  split at h
  · rename_i hp
    have result := (evaluate_sound h H).2.2
    rw [hp] at result
    exact ⟨hp, result⟩
  · cases h

/-- Keep the connection to the exact successful check while constructing further evidence. -/
def attach {α : Type} (x : Except String α) : Except String {a // x = .ok a} :=
  match x with
  | .ok a => .ok ⟨a, rfl⟩
  | .error e => .error e

private def allEntries {A : SFunc → Type} (analyse : (f : SFunc) → Except String (A f)) :
    (fs : List SFunc) → Except String (PLift (∀ f ∈ fs, ∃ a, analyse f = .ok a))
  | [] => .ok ⟨by simp⟩
  | f :: fs => do
    let ⟨a, ok⟩ ← attach (analyse f)
    let tail ← allEntries analyse fs
    return ⟨by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | h
      · exact ⟨a, ok⟩
      · exact tail.down _ h⟩

variable {c : Casm} {cert : Cert} {r : Report}

/-- Shared backend, registry and all-functions obligations. -/
structure Acceptance {A : SFunc → Type} (p : Sierra) (c : Casm) (cert : Cert) (md : Meta)
    (analyse : (f : SFunc) → Except String (A f)) (r : Report) : Prop where
  /-- Complete backend certificate. -/
  complete : checkComplete p c cert md = .ok r
  /-- There is at least one declared function. -/
  nonempty : p.funcs ≠ []
  /-- Every function passes the chosen analysis. -/
  entries : ∀ g ∈ p.funcs, ∃ a, analyse g = .ok a
  /-- Every declaration has correct properties. -/
  consistent : ∀ t ∈ p.types, propertiesMatch p t.1

/-- Check all declarations and all entries, even those not reached by a caller. -/
def validateWith {A : SFunc → Type} (p : Sierra) (c : Casm) (cert : Cert) (md : Meta)
    (analyse : (f : SFunc) → Except String (A f)) :
    Except String {r // Acceptance p c cert md analyse r} := do
  let ⟨r, complete⟩ ← attach (checkComplete p c cert md)
  if h : p.funcs.isEmpty || !(decide (p.funcs.map (·.id)).Nodup) ||
      !(decide (p.types.map (·.1)).Nodup) || !(decide (p.libfuncs.map (·.1)).Nodup) then
    throw "OBL-AUTO-TYPE: missing function or duplicate declaration id"
  else
    let all ← allEntries analyse p.funcs
    match flags : p.types.find? (fun t => !propertiesMatch p t.1) with
    | some (n, d) => throw s!"OBL-AUTO-TYPE: inconsistent or unsupported properties for {d.generic} at {n}"
    | none => return ⟨r, complete, fun he => h (by simp [he]), all.down,
        by simpa using List.find?_eq_none.mp flags⟩

/-- Require a complete backend proof and semantic typing of every function. -/
def check (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) : Except String Report :=
  (validateWith p c cert md (analyse p md)).map (·.val)

/-- Project the evidence of a verified computation after returning its value. -/
theorem evidence {α : Type} {P : α → Prop} {a : α} :
    ∀ x : Except String {v // P v}, x.map (·.val) = .ok a → P a
  | .ok v, h => by cases h; exact v.property
  | .error _, h => nomatch h

private theorem accepted (h : check p c cert md = .ok r) : Acceptance p c cert md (analyse p md) r :=
  evidence (validateWith p c cert md (analyse p md)) h

/-- Every declared type has inferred properties and any explicit claims agree. -/
theorem declared_properties (h : check p c cert md = .ok r) {n : Nat} {d : Decl}
    (hd : (n, d) ∈ p.types) :
    ∃ flags, properties p n = some flags ∧ ∀ supplied, p.declared.lookup n = some supplied → supplied = flags := by
  simpa [propertiesMatch, Option.any_eq_true, Option.all_eq_true] using (accepted h).consistent _ hd

theorem complete (h : check p c cert md = .ok r) : checkComplete p c cert md = .ok r :=
  (accepted h).complete

/-- Every accepted program has a function and every function has legal inputs. -/
theorem nonvacuous (h : check p c cert md = .ok r) :
    p.funcs ≠ [] ∧ ∀ g ∈ p.funcs, ∃ xs, Admissible p g xs := by
  refine ⟨(accepted h).nonempty, fun g hg => ?_⟩
  obtain ⟨a, _⟩ := (accepted h).entries g hg
  obtain ⟨xs, hx⟩ := Typed.inhabited a.ins
  exact ⟨xs, a.ins, a.params, hx⟩

/-- The executable evaluator succeeds on every admissible input of each checked function. -/
theorem evaluate_total (h : check p c cert md = .ok r) (hf : f ∈ p.funcs)
    (ha : Admissible p f args) : ∃ vs, evaluate p md f args = .ok vs := by
  obtain ⟨a, ok⟩ := (accepted h).entries f hf
  obtain ⟨ins, hi, ht⟩ := ha
  rw [a.params] at hi
  cases hi
  simp [evaluate, ok, ht]

/-- For every admitted input and context there is an actual, unique, typed Sierra return.
No memory assumptions or backend execution are needed for this direction. -/
theorem progress (h : check p c cert md = .ok r) (hf : f ∈ p.funcs) (ha : Admissible p f args)
    (H : RunContext) :
    let P := strictMeaning p md
    let V := Refine.Env.ofList (f.params.map (·.1)) args
    p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length) ∧ ¬ IllTyped P H f.entry V ∧
      ∃ vs, (∃ outs, outputDomains p f = some outs ∧ Typed outs vs) ∧ Total P H f.entry V vs ∧
        Returns P H f.entry V vs ∧ ∀ ys, Returns P H f.entry V ys → ys = vs := by
  obtain ⟨a, _⟩ := (accepted h).entries f hf
  obtain ⟨ins, hi, ht⟩ := ha
  rw [a.params] at hi; cases hi
  obtain ⟨out, runs⟩ := a.runner.valid _ (ht.env _)
  have total := runs H
  exact ⟨by rw [ht.sizes]; exact a.sizes, total.safe, _, ⟨_, a.rets, out⟩,
    total, total.returns, fun _ => total.unique⟩

/-- The unchanged machine-side assumptions of `V1.check_sound_typed`. -/
structure Run (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report) (f : SFunc)
    (args : List Sierra.Value) (mem : Memory) (base : Nat) (s₀ t : Registers) : Prop where
  /-- Certified entry and actual starting PC. -/
  entry : ∃ e, (f, some e) ∈ p.funcs.zip cert.entries ∧ s₀.pc = base + e
  /-- Loaded machine code. -/
  loaded : Loaded mem base c.bytecode.toList
  /-- Valid program region. -/
  bound : base + c.bytecode.size < 2 ^ 64
  /-- Total memory. -/
  total : ∀ a, (mem a).isSome
  /-- Fresh frame. -/
  frame : s₀.ap = s₀.fp
  /-- Function inputs at the entry. -/
  params : RefExpr.eval mem s₀ (paramCells args.flatten.length) = some args.flatten
  /-- Return statement reached. -/
  ret : (annotOf p c cert md r.envs).RetPc base t.pc
  /-- Same frame at return. -/
  fp : t.fp = s₀.fp
  /-- A real trace and the bounds and builtin hypotheses on all prefixes. -/
  trace : ∃ enabled N, let live := (annotOf p c cert md r.envs).Live mem enabled base s₀.fp
    RunS mem live N s₀ t ∧ (∀ m u, RunS mem live m s₀ u → u.ap < 2 ^ 64) ∧
    ∀ m u i comp, RunS mem live m s₀ u → u.pc = base + pcOfCert cert i → i < p.stmts.size →
      compAt p c cert md r.envs i = some comp → RcHyp mem u comp

variable {mem : Memory} {base : Nat} {s₀ t : Registers}

theorem Run.member (run : Run p c cert md r f args mem base s₀ t) : f ∈ p.funcs :=
  (List.of_mem_zip run.entry.choose_spec.1).1

/-- **A run of a complete artifact returns.** If the entry has no ill-typed execution on these
arguments, then the stack holds a return of the Sierra function. -/
theorem Run.returns (run : Run p c cert md r f args mem base s₀ t)
    (complete : checkComplete p c cert md = .ok r)
    (size : p.sizesOf (f.params.map (·.2)) = .ok (args.map List.length))
    (safe : ¬ IllTyped (strictMeaning p md) ⟨mem, base + c.bytecode.toList.length⟩ f.entry
      (Refine.Env.ofList (f.params.map (·.1)) args)) :
    ∃ vs, Returns (strictMeaning p md) ⟨mem, base + c.bytecode.toList.length⟩ f.entry
      (Refine.Env.ofList (f.params.map (·.1)) args) vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp := by
  obtain ⟨e, hfe, pc⟩ := run.entry
  obtain ⟨enabled, N, hr, ap, rc⟩ := run.trace
  obtain ⟨ok, whole⟩ := checkComplete_ok complete
  exact (V1.check_sound p c cert md r ok whole f e hfe args size mem base s₀ t N run.loaded run.bound
    run.total pc run.frame run.params enabled hr run.ret run.fp ap rc).resolve_right safe

/-- The actual typed backend theorem with both the signature size and the invariant supplied
by the automatic analysis. -/
theorem check_sound (h : check p c cert md = .ok r) (ha : Admissible p f args)
    (run : Run p c cert md r f args mem base s₀ t) :
    ∃ vs, Returns (strictMeaning p md) ⟨mem, base + c.bytecode.toList.length⟩ f.entry
      (Refine.Env.ofList (f.params.map (·.1)) args) vs ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp := by
  obtain ⟨size, safe, _⟩ := progress h run.member ha ⟨mem, base + c.bytecode.toList.length⟩
  exact run.returns (complete h) size safe

/-- All successful machine runs on evaluated inputs produce the exact computed cells. -/
theorem check_evaluated_sound (h : check p c cert md = .ok r) (out : evaluate p md f args = .ok vs)
    (run : Run p c cert md r f args mem base s₀ t) :
    (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp := by
  obtain ⟨ha, _, _, _, unique⟩ := evaluate_sound out ⟨mem, base + c.bytecode.toList.length⟩
  obtain ⟨ys, ret, stack⟩ := check_sound h ha run
  cases unique ys ret
  exact stack

private theorem sameValues : ∀ {xs ys : List Sierra.Value},
    xs.map List.length = ys.map List.length → xs.flatten = ys.flatten → xs = ys
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, sizes, flat => by
    simp only [List.map_cons, List.cons.injEq] at sizes
    simp only [List.flatten_cons] at flat
    obtain ⟨rfl, rest⟩ := List.append_inj flat sizes.1
    rw [sameValues sizes.2 rest]

/-- A constructed machine run determines the exact evaluated Sierra values. The signature
fixes their grouping, so two ways to split identical stack cells cannot both pass. -/
theorem evaluate_iff_stack (h : check p c cert md = .ok r) (ha : Admissible p f args)
    (run : Run p c cert md r f args mem base s₀ t)
    (shape : (outputDomains p f).map (·.map (·.cells.length)) = some (vs.map List.length)) :
    evaluate p md f args = .ok vs ↔ (stackRef vs.flatten.length).eval mem t = some vs.flatten := by
  refine ⟨fun out => (check_evaluated_sound h out run).1, fun stack => ?_⟩
  obtain ⟨_, hf, _⟩ := run.entry
  obtain ⟨ys, ok⟩ := evaluate_total h (List.of_mem_zip hf).1 ha
  obtain ⟨_, ho, ht⟩ := (evaluate_sound ok ⟨mem, base + c.bytecode.size⟩).2.1
  rw [ho, Option.map_some, ← ht.sizes, Option.some.injEq] at shape
  have actual := (check_evaluated_sound h ok run).1
  rw [flatten_length_of_shape shape, stack] at actual
  rw [← sameValues shape (Option.some.inj actual.symm)]
  exact ok

/-- Every successful execution of a checked closed function produces the exact evaluated cells. -/
theorem check_closed_sound (h : check p c cert md = .ok r) (out : evaluateClosed p md f = .ok vs)
    (run : Run p c cert md r f [] mem base s₀ t) :
    (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧ t.fp = s₀.fp := by
  unfold evaluateClosed at out
  split at out
  · exact check_evaluated_sound h out run
  · cases out

end HairyCairoChecker.V1.Automatic
