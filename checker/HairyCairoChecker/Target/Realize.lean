import HairyCairoChecker.Target.Advise
import HairyCairoChecker.Target.Reflect
import HairyCairoSpec.Target.Forward

/-! # The reference prover completes

`prover` is one plan for every artifact. `planned` is an executable check on an artifact, and
`Covered.whole` proves the whole-program claim for that prover: every input completes at every
honest placement, and every accepted run, by any prover, gives the same answer.

The bookkeeping in `script` (weights, open arrays) is a guess that `planned` checks. A recursive
function has no weight, and a libfunc outside `Target/Advise` has no advice, so both are refused.
HONEST ONLY: that the reference runner's prover behaves like this one is not claimed.
-/

namespace HairyCairoChecker.V1.Target

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Target

/-! ## The script -/

/-- The annotated program that the kernel validates. -/
def annotA (p : V1.Sierra) (A : Artifact) : Annot :=
  annotOfF p A.casm A.cert A.md A.report.envs (frmsOf p A.casm A.cert A.md A.report.envs)

/-- The registry implementation of a statement, as built from this artifact. -/
def implAt (p : V1.Sierra) (A : Artifact) (i : Nat) : Option (Impl × List Nat × List SBranch) :=
  instAt p A.casm A.cert A.md i

/-- The advice at a statement. -/
def adviceAt (p : V1.Sierra) (A : Artifact) (i : Nat) : Adviser :=
  match implAt p A i with
  | some (impl, _, _) => (duty impl).getD fun _ _ => {}
  | none => fun _ _ => {}

/-- One backward pass that improves the bounds. A bound appears once every successor has one, so a
cycle never gets a bound. -/
def weigh (A : Annot) (known : Array (Option Nat)) : Array (Option Nat) :=
  (List.range A.n).foldr (fun i ws =>
    let at_ (t : Nat) : Option Nat := (ws[t]?).bind id
    let own : Option Nat := match A.stmt i with
      | some (.ret _) => some 0
      | some (.call entry _ _ _) => do pure ((← at_ entry) + (← at_ (i + 1)) + 2)
      | some (.invoke _ _ brs) => do
        let c ← A.comp i
        let rest ← (c.branches.zip brs).mapM fun (br, t, _) => (at_ t).map (· + br.apChange)
        pure (c.size + rest.foldl max 0)
      | none => none
    ws.setIfInBounds i own) known

/-- Bounds on the way to the return, after one pass for each function. -/
def weights (p : V1.Sierra) (A : Artifact) : Array (Option Nat) :=
  let ann := annotA p A
  p.funcs.foldl (fun ws _ => if ws.all Option.isSome then ws else weigh ann ws)
    (weigh ann (.replicate ann.n none))

/-- Where an array still has elements to come, and how many cells. Computed backward from each
`array_append`. -/
def openings (p : V1.Sierra) (A : Artifact) : Array (Option (Nat × Nat)) :=
  let ann := annotA p A
  (List.range ann.n).foldr (fun i os =>
    let after : Option (Nat × Nat) := match ann.stmt i with
      | some (.invoke _ _ brs) => brs.findSome? fun (t, _) => (os[t]?).bind id
      | _ => none
    let own : Option (Nat × Nat) := match implAt p A i, ann.env i with
      | some (.arrayNew, _, _), _ => none
      | some (.arrayAppend, [v, x], _), some E =>
        some (v, ((E.find? x).map List.length).getD 0 + (after.map (·.2)).getD 0)
      | _, _ => after
    os.setIfInBounds i own) (.replicate ann.n none)

/-- Which variables must hold a correct product token. Computed backward from each verifier. -/
def tokens (p : V1.Sierra) (A : Artifact) : Array (List Nat) :=
  let ann := annotA p A
  (List.range ann.n).foldr (fun i ts =>
    let after : List Nat := match ann.stmt i with
      | some (.invoke _ _ brs) => (brs.flatMap fun (t, _) => ts.getD t []).eraseDups
      | _ => []
    let own : List Nat := match implAt p A i, after with
      | some (.verifyMul, [_, v], _), _ => v :: after.erase v
      | some (.storeTemp, [x], [⟨_, [y]⟩]), _ => (after.map fun v => if v == y then x else v).eraseDups
      | some (.mulWitness, _, brs), _ => after.filter fun v => !(brs.flatMap (·.results)).contains v
      | _, _ => after
    ts.setIfInBounds i own) (.replicate ann.n [])

/-- The bookkeeping for an artifact. -/
def script (p : V1.Sierra) (A : Artifact) : Script :=
  let ws := weights p A
  let os := openings p A
  let ts := tokens p A
  { adv := adviceAt p A
    car := rcCertOf p A.casm A.cert A.md A.report.envs A.report.rcTail
    weight := fun i => ((ws[i]?).bind id).getD 0
    opens := fun i => (os[i]?).bind id
    claims := fun i => (ts[i]?).getD [] }

/-- **The reference prover.** One definition for all artifacts. It never sees the input. -/
def prover (p : V1.Sierra) : Prover Artifact := fun A base => plan (annotA p A) (script p A) base

/-! ## The check -/

/-- A 128-bit product with a hinted result. -/
def isProduct : Impl → Bool
  | .mulWitness => true
  | _ => false

/-- The meaning at a statement depends on a later one at most for a product. -/
def plain (p : V1.Sierra) (A : Artifact) (i : Nat) : Bool :=
  (match sourceAt p A.md i with
    | some (.wordWitness, _, _) | some (.doubleDiv, _, _) | some (.quadDiv, _, _) | some (.inverse, _, _) => false
    | _ => true) &&
  (sourceAt p A.md i).any (isProduct ·.1) == (implAt p A i).any (isProduct ·.1)

/-- The open array is used as recorded. `ns` are the sizes of the arguments. -/
def arraysOk (Q : Script) (i : Nat) (impl : Impl) (args ns : List Nat) (brs : List (Nat × List Nat)) :
    Bool :=
  match impl, args, ns with
  | .arrayNew, _, _ => brs.all fun (t, xs) => (Q.opens t).all fun (v, r) => xs == [v] && decide (r ≤ width)
  | .arrayAppend, [a, _], [_, n] => (Q.opens i).any fun (w, r) => a == w && decide (n ≤ r) &&
      brs.all fun (t, xs) => (Q.opens t).all fun (v, r') => xs == [v] && decide (n + r' ≤ r)
  | .arrayAppend, _, _ => false
  | _, _, _ => brs.all fun (t, xs) => (Q.opens t).all fun (v, r') => (Q.opens i).any fun (w, r) =>
      w == v && decide (r' ≤ r) && !args.contains v && !xs.contains v

/-- Each claimed token was claimed before, or is a copy of one, or comes from a product. A verifier
needs its token. -/
def claimsOk (Q : Script) (i : Nat) (impl : Impl) (args : List Nat) (brs : List (Nat × List Nat)) : Bool :=
  (match impl, args with
    | .verifyMul, [_, v] => (Q.claims i).contains v
    | .verifyMul, _ => false
    | _, _ => true) &&
  brs.all fun (t, xs) => (Q.claims t).all fun v =>
    ((Q.claims i).contains v && !args.contains v && !xs.contains v) ||
      match impl, args, xs with
      | .storeTemp, [x], [y] => y == v && (Q.claims i).contains x
      | .mulWitness, _, [_, _, y] => y == v
      | _, _, _ => false

/-- The range-check pointer moves with the used cells. -/
def pointerOk (A : Annot) (Q : Script) (i : Nat) (c : Compiled) (brs : List (Nat × List Nat)) : Bool :=
  match c.rcBase with
  | some site => Q.car.car i == some site &&
      (c.branches.zip brs).all fun (br, t, _) => match br.outs with
        | r :: _ => r.asBuffer == Q.car.car t
        | [] => false
  | none => (exitsOf c.code).all fun exits => exits.all fun x =>
      match rcTarget A i x.1 brs, Q.car.car i with
      | some t, some (cell, k) => (Q.car.car t).all fun b => rcMove x.2.2 cell x.2.1 b == some k
      | _, _ => true

/-- The check at an invocation. -/
def invokeOk (A : Annot) (Q : Script) (i : Nat) (impl : Impl) (args : List Nat)
    (brs : List (Nat × List Nat)) (c : Compiled) (ins : List RefExpr) : Bool :=
  impl.helper.isNone && impl.account.isNone &&
    ((silent impl && Silent c ins) || (duty impl).isSome) &&
    (!c.code.any isCall && (squashOf c.code).isNone) && c.code.all Instr.valid && decide (c.size ≤ Q.weight i) &&
    ((c.branches.zip brs).all fun (br, t, _) => decide (Q.weight t + c.size + br.apChange ≤ Q.weight i)) &&
    decide ((brs.map (A.pcOf ·.1)).Nodup) && pointerOk A Q i c brs &&
    arraysOk Q i impl args (ins.map List.length) brs && claimsOk Q i impl args brs

/-- The check at a statement. -/
def siteOk (p : V1.Sierra) (A : Artifact) (Q : Script) (i : Nat) : Bool :=
  plain p A i && match V1.meaning p A.md i with
    | some (.ret _) => true
    | some (.call entry _ _ _) => decide (Q.weight entry + Q.weight (i + 1) + 2 ≤ Q.weight i) &&
        Q.opens entry == none && Q.opens (i + 1) == none && Q.claims entry == [] && Q.claims (i + 1) == []
    | some (.invoke _ _ _) => match implAt p A i with
      | some (impl, args, brs) => ((annotA p A).comp i).any fun c => ((annotA p A).env i).any fun E =>
          (E.get args).any fun ins => invokeOk (annotA p A) Q i impl args (branchTargets i brs) c ins
      | none => false
    | none => false

/-- The check at a function. -/
def entryOk (p : V1.Sierra) (Q : Script) (f : SFunc) : Bool :=
  decide (Q.weight f.entry < depth) && (Q.opens f.entry == none && Q.claims f.entry == []) &&
    (!(rcAbi p f).isSome || (Q.car.car f.entry).isSome) &&
    match p.sizesOf (f.params.map Prod.snd) with
    | .ok ns => decide (ns.sum < room)
    | .error _ => false

/-- **The class of artifacts that the reference prover completes.** -/
def planned (p : V1.Sierra) (A : Artifact) : Bool :=
  let Q := script p A
  decide (A.casm.bytecode.size < room) && (List.range p.stmts.size).all (siteOk p A Q) &&
    p.funcs.all (entryOk p Q)

/-! ## The check is sound -/

variable {p : V1.Sierra} {A : Artifact} {Q : Script} {i : Nat}

theorem plain_strict {impl : Impl} {args : List Nat} {brs : List SBranch} (h : plain p A i = true)
    (at_ : implAt p A i = some (impl, args, brs)) :
    strictMeaning p A.md i = some (.invoke (settled impl) args (branchTargets i brs)) := by
  have own := meaning_of_instAt at_
  simp only [plain, at_, Bool.and_eq_true, beq_iff_eq, Option.any_some] at h
  obtain ⟨h, same⟩ := h
  have keep : isProduct impl = false → settled impl = impl.sem := by cases impl <;> first | (intro _; rfl) | simp [isProduct]
  cases hs : sourceAt p A.md i with
  | none =>
    rw [hs] at same
    rw [keep same.symm, ← own]
    simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, hs]
  | some x =>
    obtain ⟨impl', args', brs'⟩ := x
    have own' := meaning_of_sourceAt hs
    have eq := own.symm.trans own'
    rw [hs] at h same
    simp only [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, hs]
    cases impl' <;> first
      | (cases h; done)
      | exact own.trans (by rw [keep same.symm])
      | (have : impl = .mulWitness := by cases impl <;> first | rfl | cases same
         subst this
         simp only [Option.some.injEq, PStmt.invoke.injEq] at eq
         rw [eq.2.1, eq.2.2]
         rfl)

theorem plain_other {md : Meta} (none_ : sourceAt p md i = none) : strictMeaning p md i = V1.meaning p md i := by
  simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, none_]

private theorem duty_heap {impl : Impl} {adv : Adviser} (h : duty impl = some adv) (no : impl ≠ .arrayAppend)
    (vals : List Sierra.Value) (ap : Nat) : (adv vals ap).heap.2 = [] := by
  unfold duty at h
  (repeat' split at h) <;> cases h
  all_goals first
    | rfl
    | (exact absurd rfl no)
    | (simp only [divAdvice, boolAdvice, eqAdvice, trimAdvice, u128AddAdvice, smallAddAdvice, subAdvice, divmodAdvice,
        downcastAdvice, splitDivAdvice, sqrtAdvice, wideAdvice, intDiffAdvice, signAdvice, nonnegativeAdvice,
        shiftAdvice, productAdvice, verifyAdvice, verifyCells, signedAdvice, treeAdvice]; (repeat' split) <;> rfl)

theorem find?_setAll_ne {α : Type} {v : Nat} : ∀ {xs : List Nat} {ys : List α} {e : Refine.Env α},
    xs.contains v = false → (e.setAll xs ys).find? v = e.find? v
  | [], ys, e, _ => by cases ys <;> rfl
  | x :: xs, [], e, _ => rfl
  | x :: xs, y :: ys, e, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    rw [Refine.Env.setAll, find?_setAll_ne h.2, Refine.Env.find?_set, ite_eq_right h.1]

private theorem opens_kept {args xs : List Nat} {t b v r v₀ r₀ : Nat} {V : Refine.Env Sierra.Value} {a : Advice}
    {outs : List Sierra.Value} (now : Q.opens i = some (v₀, r₀)) (then_ : Q.opens t = some (v, r))
    (same : v₀ = v) (le : r ≤ r₀) (na : args.contains v = false) (nx : xs.contains v = false)
    (nil : a.heap.2 = []) (is : ∃ s e : Felt, V.find? v₀ = some [s, e]) : Opens Q i args V a b outs t xs := by
  constructor
  intro v' r' h
  rw [then_] at h; cases h
  subst same
  obtain ⟨s, e, he⟩ := is
  refine ⟨s, e, ?_, .inr ⟨v₀, r₀, 0, s, e, now, he, fun _ => rfl, by omega, .inl nil⟩⟩
  rw [find?_setAll_ne nx, Refine.Env.find?_drop, na]
  exact he

/-- Growth of the cursor of an array by `n` cells, as numbers. -/
private theorem cursor_add {b : Felt} {n r : Nat} (h : b.val + (n + r) < 2 ^ 64) :
    (b + Felt.ofNat' n).val = b.val + n := by
  have big := PRIME_eq
  have small : (Felt.ofNat' n).val = n := by rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [Felt.val_add_of_lt (by omega), small]

private theorem find?_one {α : Type} (e : Refine.Env α) (v : Nat) (a : α) :
    (e.setAll [v] [a]).find? v = some a := by
  simp [Refine.Env.setAll, Refine.Env.set, Refine.Env.find?]

/-- The bookkeeping check gives the two array fields of `InvokeSite`. -/
theorem arraysOk_sound {impl : Impl} {args ns : List Nat} {brs : List (Nat × List Nat)}
    (ok : arraysOk Q i impl args ns brs = true) {H : RunContext} {V : Refine.Env Sierra.Value}
    {vals : List Sierra.Value} {ap : Nat} (hv : V.get args = some vals) (pre : (settled impl H).pre vals)
    (shape : vals.map List.length = ns) :
    let a := (duty impl).getD (fun _ _ => {}) vals ap
    (a.heap.2 = [] ∨ ∃ (v r : Nat) (s e : Felt), Q.opens i = some (v, r) ∧ V.find? v = some [s, e] ∧
        a.heap.1 = e.val ∧ a.heap.2.length ≤ r) ∧
      ((∀ v r, Q.opens i = some (v, r) → ∃ s e : Felt, V.find? v = some [s, e]) →
      ∀ (b : Nat) outs t xs, brs[b]? = some (t, xs) → (settled impl H).rel b vals outs → outs.length = xs.length →
        (∀ p, a.fresh = some p → outs = [[p, p]]) → Opens Q i args V a b outs t xs) := by
  intro a
  -- Everything except the two array operations.
  have usual : (∀ v r, Q.opens i = some (v, r) → ∃ s e : Felt, V.find? v = some [s, e]) →
      a.heap.2 = [] → (brs.all fun (t, xs) => (Q.opens t).all fun (v, r') => (Q.opens i).any fun (w, r) =>
      w == v && decide (r' ≤ r) && !args.contains v && !xs.contains v) = true →
      ∀ (b : Nat) outs t xs, brs[b]? = some (t, xs) → Opens Q i args V a b outs t xs := by
    intro is nil all b outs t xs hb
    have row := List.all_eq_true.mp all _ (List.mem_of_getElem? hb)
    simp only at row
    cases ht : Q.opens t with
    | none => exact ⟨fun v r h => by rw [ht] at h; cases h⟩
    | some x =>
      obtain ⟨v, r⟩ := x
      simp only [ht, Option.all_some, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        Bool.not_eq_true'] at row
      obtain ⟨⟨w, r₀⟩, now, ⟨⟨same, le⟩, na⟩, nx⟩ := row
      exact opens_kept now ht same le na nx nil (is _ _ now)
  unfold arraysOk at ok
  split at ok
  · -- A new array.
    refine ⟨.inl rfl, fun _ b outs t xs hb rel len fresh => ⟨fun v r ht => ?_⟩⟩
    have row := List.all_eq_true.mp ok _ (List.mem_of_getElem? hb)
    simp only [ht, Option.all_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at row
    obtain ⟨rfl, le⟩ := row
    have eq := fresh _ rfl
    subst eq
    exact ⟨_, _, find?_one _ _ _, .inl ⟨rfl, le⟩⟩
  · -- One more element.
    rename_i v x n
    obtain ⟨p, q, elem, rfl⟩ := pre
    simp only [Refine.Env.get, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, List.cons.injEq] at hv
    obtain ⟨_, hf, _, ⟨_, _, _, rfl, e₁, -⟩, rfl, e₂⟩ := hv
    simp only [List.map_cons, List.cons.injEq] at shape
    obtain ⟨-, len, -⟩ := shape
    simp only [Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨w, r⟩, now, ⟨same, le⟩, all⟩ := ok
    subst same
    refine ⟨.inr ⟨_, r, p, q, now, hf, rfl, by simp only [a, duty, Option.getD_some, appendAdvice]; omega⟩, ?_⟩
    intro _ b outs t xs hb rel _ _
    refine ⟨fun v' r' ht => ?_⟩
    have row := List.all_eq_true.mp all _ (List.mem_of_getElem? hb)
    simp only [ht, Option.all_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at row
    obtain ⟨rfl, le'⟩ := row
    obtain ⟨-, p', q', v'', same, rfl⟩ := rel
    simp only [List.cons.injEq, and_true] at same
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := same
    refine ⟨p, q + Felt.ofNat' elem.length, find?_one _ _ _,
      .inr ⟨_, r, elem.length, p, q, now, hf, fun small => cursor_add (r := 0) (by omega), by omega,
        .inr ⟨rfl, Nat.le_refl _⟩⟩⟩
  · cases ok
  · rename_i no₁ no₂ no₃
    have nil : a.heap.2 = [] := by
      simp only [a]
      cases hd : duty impl with
      | none => rfl
      | some adv => exact duty_heap hd (fun e => by subst e; simp_all) vals ap
    exact ⟨.inl nil, fun is b outs t xs hb _ _ _ => usual is nil ok b outs t xs hb⟩

private theorem zip_get {α β : Type} {xs : List α} {ys : List β} {q : α × β → Bool}
    (h : (xs.zip ys).all q = true) {b : Nat} {x : α} {y : β} (hx : xs[b]? = some x) (hy : ys[b]? = some y) :
    q (x, y) = true :=
  List.all_eq_true.mp h _ (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hx, hy⟩))

/-- The bookkeeping check gives the claims. -/
theorem claimsOk_sound {impl : Impl} {args : List Nat} {brs : List (Nat × List Nat)}
    (ok : claimsOk Q i impl args brs = true) {H : RunContext} {V : Refine.Env Sierra.Value}
    {vals : List Sierra.Value} (hv : V.get args = some vals) (claimed : Claimed Q i V) :
    ((settled impl H).pre vals → assumes impl H vals) ∧
      ∀ (b : Nat) outs t xs, brs[b]? = some (t, xs) → (settled impl H).rel b vals outs → outs.length = xs.length →
        Claimed Q t ((V.drop args).setAll xs outs) := by
  simp only [claimsOk, Bool.and_eq_true] at ok
  obtain ⟨own, all⟩ := ok
  constructor
  · intro pre
    split at own
    · rename_i r v
      obtain ⟨rc, a, b, hi, lo, rfl, ha, hb⟩ := pre
      obtain ⟨a', b', hi', lo', hf, ok⟩ := claimed v (List.contains_iff_mem.mp own)
      simp only [Refine.Env.get, List.mapM_cons, List.mapM_nil, hf, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, List.cons.injEq, and_true] at hv
      obtain ⟨_, -, -, rfl, rfl, rfl, rfl⟩ := hv
      exact ⟨rc, _, _, _, _, rfl, ha, hb, ok⟩
    · cases own
    · cases impl <;> first
        | exact pre
        | simp_all
  · intro b outs t xs hb rel len v hv'
    have row := List.all_eq_true.mp (List.all_eq_true.mp all _ (List.mem_of_getElem? hb)) v hv'
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at row
    rcases row with ⟨⟨now, na⟩, nx⟩ | row
    · obtain ⟨a, b, hi, lo, hf, ok⟩ := claimed v (List.contains_iff_mem.mp now)
      exact ⟨a, b, hi, lo, by rw [find?_setAll_ne nx, Refine.Env.find?_drop, na]; exact hf, ok⟩
    · split at row
      · simp only [Bool.and_eq_true, beq_iff_eq] at row
        obtain ⟨rfl, now⟩ := row
        obtain ⟨a, b, hi, lo, hf, ok⟩ := claimed _ (List.contains_iff_mem.mp now)
        simp only [Refine.Env.get, List.mapM_cons, List.mapM_nil, hf, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at hv
        subst hv
        obtain ⟨-, _, same, rfl⟩ := rel
        cases same
        exact ⟨a, b, hi, lo, find?_one _ _ _, ok⟩
      · simp only [beq_iff_eq] at row
        subst row
        obtain ⟨-, a, b, hi, lo, -, rfl, ok⟩ := rel
        exact ⟨a, b, hi, lo, by simp [Refine.Env.setAll, Refine.Env.find?_set], ok⟩
      · cases row

/-- The check at an invocation gives everything that `World.invoke` needs. -/
theorem invokeOk_sound {B : Annot} {impl : Impl} {args : List Nat} {brs : List (Nat × List Nat)}
    {c : Compiled} {ins : List RefExpr} {T : Int} (ok : invokeOk B Q i impl args brs c ins = true)
    (adv : Q.adv i = (duty impl).getD fun _ _ => {}) (built : impl.build T ins = some c) :
    InvokeSite B Q i args brs impl.sem (settled impl) c ins (assumes impl) (claimOf impl) := by
  simp only [invokeOk, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨noHelper, noAccount⟩, known⟩, noCall⟩, valid⟩, own⟩, bound⟩, distinct⟩, pointer⟩, arrays⟩, claims⟩ := ok
  have quiet : silent impl = true ∨ (duty impl).isSome = true := by
    rcases Bool.or_eq_true _ _ |>.mp known with h | h
    · exact .inl (Bool.and_eq_true _ _ |>.mp h).1
    · exact .inr h
  refine {
    valid := valid
    plain := ⟨by simpa using noCall.1, noCall.2⟩
    heapless := heapless quiet
    sound := fun H mem s t n vals set run out => ?_
    pre := fun H vals h => (settled_pre impl H vals).mp h
    known := fun H V vals hv pre claimed => (claimsOk_sound claims hv claimed).1 pre
    claims := fun H V vals b outs t xs hv hb rel len claimed => (claimsOk_sound claims hv claimed).2 b outs t xs hb rel len
    serves := fun H => ?_
    strong := fun _ _ _ _ _ => settled_rel
    own := own
    weight := fun b br t xs hb hbrs => of_decide_eq_true (zip_get bound hb hbrs)
    distinct := fun b b' t t' xs xs' h h' eq => ?_
    site := fun has => ?_
    still := fun none_ exits hexits x hx t cell k b ht hi hct => ?_
    element := fun H V vals ap hv pre shape => ?_
    arrays := fun H V vals ap b outs t xs hv pre shape is hb rel len fresh => ?_ }
  · have own := Impl.direct_sound noHelper noAccount built 0
    rw [heapless quiet H ⟨mem, 0⟩] at set ⊢
    exact own mem s t n vals set run out
  · rw [adv]
    cases hd : duty impl with
    | some a => exact duty_serves hd built H
    | none =>
      rw [hd] at known
      simp only [Option.isSome_none, Bool.or_false, Bool.and_eq_true] at known
      have : claimOf impl = NoClaim := by cases impl <;> first | rfl | (cases known.1; done)
      rw [this]
      exact silent_serves known.2 _
  · have at_ : ∀ {b t : Nat} {xs : List Nat}, brs[b]? = some (t, xs) → (brs.map (B.pcOf ·.1))[b]? = some (B.pcOf t) := by
      intro b t xs h; simp [h]
    have lt := (List.getElem?_eq_some_iff.mp (at_ h)).1
    exact (List.Nodup.getElem?_inj lt distinct).mp ((at_ h).trans (eq ▸ (at_ h').symm))
  · obtain ⟨site, hs⟩ := Option.isSome_iff_exists.mp has
    simp only [pointerOk, hs, Bool.and_eq_true, beq_iff_eq] at pointer
    refine ⟨pointer.1.trans hs.symm, fun b br t xs hb hbrs => ?_⟩
    have row := zip_get pointer.2 hb hbrs
    simp only at row
    split at row
    · rename_i r rest e
      exact ⟨r, rest, e, by simpa using row⟩
    · cases row
  · simp only [pointerOk, none_, hexits, Option.all_some] at pointer
    have row := List.all_eq_true.mp pointer x hx
    simpa [ht, hi, hct] using row
  · rw [adv]
    exact (arraysOk_sound arrays hv pre shape).1
  · rw [adv] at fresh ⊢
    exact (arraysOk_sound arrays hv pre shape).2 is b outs t xs hb rel len fresh

theorem siteOk_sound (ok : siteOk p A Q i = true) (adv : ∀ i, Q.adv i = adviceAt p A i) :
    Site (annotA p A) (strictMeaning p A.md) Q i := by
  simp only [siteOk, Bool.and_eq_true] at ok
  obtain ⟨strict, ok⟩ := ok
  have stmt : (annotA p A).stmt i = V1.meaning p A.md i := rfl
  unfold Site
  rw [stmt]
  cases hm : V1.meaning p A.md i with
  | none => trivial
  | some st =>
    rw [hm] at ok
    -- Only a registry implementation has a meaning of its own.
    have source : ∀ x, sourceAt p A.md i = some x → ∃ sem args brs, st = .invoke sem args brs := by
      intro ⟨impl, args, brs⟩ h
      have := meaning_of_sourceAt h
      rw [hm] at this
      cases this
      exact ⟨_, _, _, rfl⟩
    cases st with
    | ret =>
      refine (plain_other ?_).trans hm
      cases h : sourceAt p A.md i with
      | none => rfl
      | some x => obtain ⟨_, _, _, e⟩ := source x h; cases e
    | call =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
      refine ⟨(plain_other ?_).trans hm, ok.1.1.1.1, ok.1.1.1.2, ok.1.1.2, ok.1.2, ok.2⟩
      cases h : sourceAt p A.md i with
      | none => rfl
      | some x => obtain ⟨_, _, _, e⟩ := source x h; cases e
    | invoke sem args brs =>
      simp only at ok ⊢
      cases hi : implAt p A i with
      | none => rw [hi] at ok; cases ok
      | some x =>
        obtain ⟨impl, args', bs⟩ := x
        have own := meaning_of_instAt hi
        rw [hm] at own; cases own
        refine ⟨_, plain_strict strict hi, fun E c ins hE hc hins => ⟨assumes impl, claimOf impl, ?_⟩⟩
        simp only [hi, hc, hE, hins, Option.any_some] at ok
        have built : impl.build (jumpOffset A.cert i bs) ins = some c := by
          have : compAt p A.casm A.cert A.md A.report.envs i = some c := hc
          have hE : envAt A.report.envs i = some E := hE
          unfold implAt at hi
          simpa only [compAt, hi, hE, hins, Option.bind_eq_bind, Option.bind_some] using this
        exact invokeOk_sound ok (by rw [adv, adviceAt, hi]) built

/-! ## The run completes -/

variable {mode : Semantic.Mode} {O : Type} {i : Input p} {l : Layout} {e : Nat}

/-- The check makes a world at every honest placement. -/
theorem planned_world (h : Contained p A) (ok : planned p A = true)
    (honest : l.Honest A.casm.bytecode.toList.length i.args.flatten.length i.rc) :
    World (annotA p A) (strictMeaning p A.md) (script p A) l.base l.fin l.fp i.rc := by
  have valid : (annotA p A).ValidC := kernelC_valid (check_kernelC h.checked h.complete).1
  have cls := h.inside
  simp only [contained, Bool.and_eq_true] at cls
  have seg := cls.2
  rw [check_rcSegment h.checked h.complete] at seg
  simp only [planned, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ok
  have region := honest.ok.region
  have caller := honest.ok.caller
  have frame := honest.ok.frame
  have base := i.bound
  have words := valid.inWords
  have len : (annotA p A).words.length = A.casm.bytecode.toList.length := rfl
  exact {
    valid := valid
    flow := (rcSegmentB_parts seg).1
    sites := fun j hj => siteOk_sound (ok.1.2 j hj) fun _ => rfl
    zones := ⟨by have := honest.stackChecks; omega, by simp only [room]; omega⟩
    region := region
    away := fun pc h1 h2 => by omega }

/-- The prover starts in a state that matches the Sierra call. -/
theorem planned_start (h : Contained p A) (ok : planned p A = true)
    (sizes : p.sizesOf (i.f.params.map Prod.snd) = .ok (i.args.map List.length))
    (honest : l.Honest A.casm.bytecode.toList.length i.args.flatten.length i.rc)
    (entry : (abi p).entry A i e) :
    ∃ f, At (annotA p A) (script p A) l.base l.fp i.rc (initial A.casm.bytecode.toList i.args.flatten l) (l.start e)
      i.f.entry (Refine.Env.ofList (i.f.params.map Prod.fst) i.args) l.fp i.f.entry i.rc f := by
  obtain ⟨kernel, entries⟩ := check_kernelC h.checked h.complete
  have cls := h.inside
  simp only [contained, Bool.and_eq_true] at cls
  have seg := cls.2
  rw [check_rcSegment h.checked h.complete] at seg
  obtain ⟨owner, off, car⟩ := rcEntryOkB_parts ((rcSegmentB_parts seg).2 i.f i.declared)
  simp only [kernelC, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at kernel
  obtain ⟨⟨-, len⟩, rows⟩ := kernel
  have params := initial_params honest e
  obtain ⟨lt, E, hE, agree⟩ := entry_agree_of (c := A.casm) (md := A.md) len (fun x hx => by
    have := rows x hx
    simp only [entryOkCB, Bool.and_eq_true] at this
    exact this.1) i.declared sizes params
  obtain ⟨f, frm, start⟩ : ∃ f, (annotA p A).frm i.f.entry = some f ∧ ∀ a, f.apOff = some a → a = 0 := by
    have hl : (p.funcs.zip A.cert.params).map Prod.fst = p.funcs := List.map_fst_zip (Nat.le_of_eq len)
    have hf := i.declared
    rw [← hl] at hf
    obtain ⟨⟨f', refs⟩, paired, eq⟩ := List.mem_map.mp hf
    have own := rows _ paired
    simp only at eq
    subst eq
    simp only [entryOkCB, Bool.and_eq_true] at own
    have own := own.2
    split at own
    · rename_i fe hfe
      refine ⟨fe, hfe, fun a ha => ?_⟩
      simp only [Bool.or_eq_true, beq_iff_eq] at own
      rcases own with own | own <;> rw [own] at ha <;> cases ha
      rfl
    · cases own
  have small := i.bound
  have fits := honest.fits
  simp only [planned, Bool.and_eq_true, List.all_eq_true] at ok
  have entryOk := ok.2 i.f i.declared
  simp only [Target.entryOk, Bool.and_eq_true, beq_iff_eq] at entryOk
  refine ⟨f, {
    lt := lt
    pc := by rw [entry_pc entries entry]; rfl
    fp := rfl
    apLe := Nat.le_refl _
    agree := ⟨E, hE, agree⟩
    frm := frm
    off := fun a ha => by rw [start a ha]; rfl
    owner := owner
    same := rfl
    ptr := fun cell k hc => ?_
    known := fun a ha => by rw [off a ha]; rfl
    link := ⟨by omega, by rw [initial_ret honest]; rfl, by rw [initial_saved honest]; rfl⟩
    loaded := initial_loaded l
    free := ?_
    opened := fun v r ho => by rw [entryOk.1.1.2.1] at ho; cases ho
    claimed := fun v h => by rw [entryOk.1.1.2.2] at h; cases h }⟩
  · rcases car with none_ | ⟨cell', q, some_, found, -⟩
    · cases none_.symm.trans hc
    · cases some_.symm.trans hc
      refine ⟨_, rcParam found params sizes, ?_, ?_⟩ <;>
        rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by rw [PRIME_eq]; omega)]
      · exact Nat.le_refl _
      · rfl
  · refine ⟨Nat.le_refl _, Nat.le_refl _, fun a h1 h2 => ?_, fun a h1 h2 j hj => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩
    · exact initial_stack honest h1 (by simp only [depth, room] at *; omega)
    · exact initial_stack honest (by simp only [heapAt, Layout.start] at *; omega)
        (by simp only [heapAt, depth, width, room, Layout.start] at *; omega)
    · exact initial_checks honest h1 h2
    · omega

/-- **The run of the reference prover**, at every input, honest placement and entry. The verifier accepts its
memory, the pointer that it returns is the end of the used range checks, and it returns the cells of a Sierra
answer. It writes to the stack, its arrays and the range-check segment only. -/
theorem planned_run (h : Contained p A) (ok : planned p A = true) {render : Felt → List Sierra.Value}
    (a : Answers p A.md i render)
    (honest : l.Honest A.casm.bytecode.toList.length i.args.flatten.length i.rc)
    (entry : (abi p).entry A i e) :
    ∃ n σ x, Plays (prover p A l.base) l.fin n ((abi p).begin A i l e) σ ∧
      Accepts (abi p) A i l e σ.mem n σ.reg ∧ Tight σ.mem σ.reg ((abi p).base i) ((abi p).slot i) ∧
      result (abi p) i σ.mem σ.reg = some (render x).flatten ∧
      Quiet l.fp i.rc (initial A.casm.bytecode.toList i.args.flatten l) σ.mem := by
  have w := planned_world h ok honest
  obtain ⟨f, start⟩ := planned_start h ok a.sizes honest entry
  have checks := ok
  simp only [planned, Bool.and_eq_true, List.all_eq_true] at checks
  have entryOk := checks.2 i.f i.declared
  simp only [Target.entryOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at entryOk
  obtain ⟨⟨⟨light, -⟩, carried⟩, -⟩ := entryOk
  have cls := h.inside
  simp only [contained, Bool.and_eq_true] at cls
  have seg := cls.2
  rw [check_rcSegment h.checked h.complete] at seg
  obtain ⟨-, -, car⟩ := rcEntryOkB_parts ((rcSegmentB_parts seg).2 i.f i.declared)
  have small := i.bound
  have frame := honest.ok.frame
  have caller := honest.ok.caller
  have big := PRIME_eq
  obtain ⟨m, t, n, cur, vs, c⟩ := w.forward (H := ⟨fun _ => none, 0⟩) (a.paths _) start
    (by simp only [Layout.start]; omega) (by simp only [depth, room] at *; omega)
  -- The last step is the `ret` to the caller.
  have le := c.plays.le
  have ret := le _ _ (initial_ret honest)
  have saved := le _ _ (initial_saved honest)
  have loaded := loaded_mono le (initial_loaded l)
  have code := h.ret_loaded loaded c.pc
  have frame' := c.fp
  have last := step_ret code (by omega) (by rw [frame']; exact ret) (by rw [frame']; exact saved)
  have finv : (Felt.ofNat' l.fin).val = l.fin := by rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
  have oldv : (Felt.ofNat' l.old).val = l.old := by rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [finv, oldv] at last
  have away : t.pc ≠ l.fin := by
    obtain ⟨r, hr, ⟨args, stmt⟩, pc⟩ := c.pc
    have lt := w.valid.end_le hr
    have size : (annotA p A).size r = 1 := by simp [Annot.size, stmt]
    exact w.away t.pc (by omega) (by omega)
  have quiet : prover p A l.base m t = some [] := by
    obtain ⟨r, hr, ⟨args, stmt⟩, pc⟩ := c.pc
    have size : 0 < (annotA p A).size r := by simp [Annot.size, stmt]
    simp only [prover, plan, pc, startAt_self w.valid.layout hr size, stmt]
  have plays := c.plays.snoc away (υ := ⟨m, ⟨l.fin, t.ap, l.old⟩⟩) ⟨[], quiet, rfl, last⟩
  have steps := c.steps
  -- The returned pointer is the end of the used cells.
  have pointer : ∀ q, (abi p).slot i = some q → ∃ Q : Felt,
      CellRef.read m ⟨l.fin, t.ap, l.old⟩ ⟨.ap, -(q : Int)⟩ = some Q ∧ Q.val = cur := by
    intro q hq
    obtain ⟨⟨cell, _⟩, abi_, rfl⟩ := Option.map_eq_some_iff.mp hq
    rcases car with none_ | ⟨cell', q', some_, found, slot⟩
    · rcases carried with no | yes
      · rw [abi_] at no; cases no
      · have : (rcCertOf p A.casm A.cert A.md A.report.envs A.report.rcTail).car i.f.entry = none := none_
        rw [show (script p A).car = rcCertOf p A.casm A.cert A.md A.report.envs A.report.rcTail from rfl, this] at yes
        cases yes
    · cases abi_.symm.trans found
      obtain ⟨q₁, r, h1, h2, h3⟩ := c.slot _ _ some_
      cases h1.symm.trans slot
      exact ⟨r, h2, h3⟩
  have low := c.free.start
  have high := c.more
  have acc : Accepts (abi p) A i l e m (n + 1) ⟨l.fin, t.ap, l.old⟩ := {
    ok := honest.ok
    loaded := loaded
    params := paramCells_mono le (initial_params honest e)
    ret := ret
    saved := saved
    run := plays.run
    done := rfl
    checked := fun q hq Q read => by
      obtain ⟨R, own, value⟩ := pointer q hq
      cases read.symm.trans own
      refine ⟨by rw [value]; exact low, by rw [value]; simp only [depth] at *; omega, fun a h1 h2 v hv => ?_⟩
      obtain ⟨x, hx, bound⟩ := c.free.used a h1 (value ▸ h2)
      cases hv.symm.trans hx
      exact bound
    short := by simp only [maxGrowth, depth] at *; omega }
  obtain ⟨x, rfl⟩ := (a.exact _ _).mp c.returns
  have width : (abi p).width i = (render x).flatten.length := by
    rw [List.length_flatten, a.shape x]; rfl
  refine ⟨n + 1, _, x, plays, acc, fun q hq => ?_, ?_, c.still⟩
  · obtain ⟨Q, own, value⟩ := pointer q hq
    refine ⟨Q, own, by rw [value]; exact low, fun lt => ?_, fun a h1 h2 => c.free.checks a (value ▸ h1) h2⟩
    have lt : i.rc < Q.val := lt
    obtain ⟨x, hx, _⟩ := c.free.used (Q.val - 1) (by omega) (by omega)
    exact Option.isSome_iff_exists.mpr ⟨x, hx⟩
  · rw [result, width]
    exact (stackRef_eval_ap (s := t) (t := ⟨l.fin, t.ap, l.old⟩) rfl _).trans c.stack

/-- **The reference prover completes** at every input, honest placement and entry, and what it shows
is a return of the Sierra call. -/
theorem planned_completes (h : Contained p A) (ok : planned p A = true) {render : Felt → List Sierra.Value}
    (a : Answers p A.md i render) (view : View (Input p) O)
    (honest : l.Honest A.casm.bytecode.toList.length i.args.flatten.length i.rc)
    (entry : (abi p).entry A i e) :
    ∃ o, Completes (abi p) view (prover p) A i l e o := by
  obtain ⟨n, σ, x, plays, acc, tight, shown, -⟩ := planned_run h ok a honest entry
  exact ⟨_, n, σ, _, plays, acc, tight, shown, rfl⟩

/-- Every input of the class has an honest placement. -/
theorem planned_placed (ok : planned p A = true) (a : p.sizesOf (i.f.params.map Prod.snd) = .ok (i.args.map List.length)) :
    ∃ l : Layout, l.Honest A.casm.bytecode.toList.length i.args.flatten.length i.rc := by
  simp only [planned, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  have entryOk := ok.2 i.f i.declared
  simp only [Target.entryOk, Bool.and_eq_true, a, decide_eq_true_eq] at entryOk
  exact Layout.Honest.exists (by simpa using ok.1.1) (by rw [List.length_flatten]; exact entryOk.2) i.bound

/-- **Whole-program correctness for the class, in both directions.** Every accepted run, by any
prover, shows the Sierra outcome. The reference prover produces an accepted run for every input at
every honest placement, and never fails. -/
theorem Covered.whole {table : Gas.Costs} (h : Covered p table A mode) (ok : planned p A = true) :
    Whole p table A (readout p mode) (prover p) := by
  refine .of_honest h (fun i => ?_) fun i => ?_
  · obtain ⟨_, _, a⟩ := h.admitted.answers i
    obtain ⟨e, entry⟩ := entries_given (check_kernelC h.contained.checked h.contained.complete).2 i.declared
    obtain ⟨l, honest⟩ := planned_placed ok a.sizes
    obtain ⟨o, run⟩ := planned_completes h.contained ok a (readout p mode) honest entry
    exact ⟨o, l, e, honest, entry, run⟩
  · obtain ⟨_, _, a⟩ := h.admitted.answers i
    obtain ⟨e, entry⟩ := entries_given (check_kernelC h.contained.checked h.contained.complete).2 i.declared
    rintro ⟨l, honest, none_ | ⟨e, entry, stuck⟩⟩
    · exact none_ e entry
    · obtain ⟨o, run⟩ := planned_completes h.contained ok a (readout p mode) honest entry
      exact stuck o run

end HairyCairoChecker.V1.Target
