import HairyCairoSpec.Opt.Loop
import HairyCairoChecker.Opt.Canon

/-! # The O2 simulation check and its soundness

`checkLoop old new R` decides that two loop functions (`HairyCairoSpec.Opt.LoopProg`) mean the
same, given a **state map** `R` from the certificate's witness:

* `R.alpha`: every new state cell `q` with the value it must hold, as a polynomial over the old
  state (`var`) and the arguments (`arg`) — the rule's location map (O2-FRAME), shifted value
  (O2-IV, O2-AFFINE);
* `R.inv`: old state cells that always hold a fixed value (an invariant moved to an fp home, a
  constant folded away: O2-FRAME, O2-CONST).

It compares the entry trees, then the loop trees with the new one re-expressed over the old
state (`fAlpha`) and the old one with its invariants substituted (`fInv`), leaf by leaf: the same
branches (values equal up to sign), the same assertions, the same events with equal arguments,
equal returned values, and next states that satisfy the map again.

`checkLoop_sound`: acceptance implies `LoopProg.Equiv`. The proof is an induction over
iterations with `Rel.Holds` as the invariant.
-/

namespace HairyCairoChecker.Opt

open HairyCairoSpec HairyCairoSpec.Opt

/-- The witness's state map. -/
structure Rel where
  /-- New state cell `q` ↦ its value over the old state and the arguments. -/
  alpha : List (Int × Poly)
  /-- Old state cell `k` ↦ the value it always holds. -/
  inv : List (Int × Poly)
  deriving Repr, Inhabited

/-- Substitutes the old invariants. -/
def fInv (I : List (Int × Poly)) : Atom → Poly
  | .var k => match I.lookup k with
    | some v => v
    | none => Poly.atom (.var k)
  | a => Poly.atom a

/-- The value of a new state cell over the old state. -/
def alphaOf (R : Rel) (q : Int) : Poly := (R.alpha.lookup q).getD []

/-- Re-expresses the new program's state over the old state. -/
def fAlpha (R : Rel) : Atom → Poly
  | .var q => Poly.subst (fInv R.inv) (alphaOf R q)
  | a => Poly.atom a

/-- Reads a state variable from a `next` leaf's cells (absent cells are `0`, as in `stateOf`). -/
def fCells (cells : List (Int × Poly)) : Atom → Poly
  | .var k => (cells.lookup k).getD []
  | a => Poly.atom a

/-- Substitution in a tree. -/
def Tree.subst (f : Atom → Poly) : Tree → Tree
  | .leaf cs evs out =>
    .leaf (cs.map (Poly.subst f)) (evs.map fun e => (e.1, e.2.map (Poly.subst f)))
      (match out with
       | .exit vals => .exit (vals.map (Poly.subst f))
       | .next cells => .next (cells.map fun c => (c.1, Poly.subst f c.2)))
  | .branch c nz z => .branch (Poly.subst f c) (Tree.subst f nz) (Tree.subst f z)

/-- Every assertion of `xs` is trivial or matches one of `ys`. -/
def csIn (xs ys : List Poly) : Bool := xs.all fun x => isZero x || ys.any fun y => eqPM x y

/-- The same events, in order, with equal arguments. -/
def evSim : List (String × List Poly) → List (String × List Poly) → Bool
  | [], [] => true
  | (k, as) :: xs, (k', bs) :: ys =>
    k == k' && as.length == bs.length && (as.zip bs).all (fun (a, b) => eqP a b) && evSim xs ys
  | _, _ => false

/-- Values equal pairwise. -/
def valsSim : List Poly → List Poly → Bool
  | [], [] => true
  | a :: as, b :: bs => eqP a b && valsSim as bs
  | _, _ => false

/-- Outcomes correspond: equal returns, or next states related by `R`. -/
def outSim (R : Rel) : Out → Out → Bool
  | .exit vo, .exit vn => valsSim vo vn
  | .next co, .next cn =>
    cn.all (fun c => (R.alpha.lookup c.1).isSome) &&
    R.alpha.all (fun t => match cn.lookup t.1 with
      | some p => eqP p (Poly.subst (fCells co) t.2)
      | none => false) &&
    R.inv.all (fun t => match co.lookup t.1 with
      | some p => eqP p (Poly.subst (fCells co) t.2)
      | none => false)
  | _, _ => false

/-- Two trees correspond leaf by leaf. -/
def treeSim (R : Rel) : Tree → Tree → Bool
  | .leaf cso evo oo, .leaf csn evn on =>
    csIn cso csn && csIn csn cso && evSim evo evn && outSim R oo on
  | .branch co nzo zo, .branch cn nzn zn => eqPM co cn && treeSim R nzo nzn && treeSim R zo zn
  | _, _ => false

/-- The O2 checker rule: the new loop function means what the old one means. -/
def checkLoop (old new : LoopProg) (R : Rel) : Bool :=
  R.alpha.all (fun t => Poly.noEv t.2) && R.inv.all (fun t => Poly.noEv t.2) &&
  treeSim R old.entry new.entry &&
  treeSim R (Tree.subst (fInv R.inv) old.body) (Tree.subst (fAlpha R) new.body)

/-! ## Soundness -/

/-- The state map holds between an old and a new state. -/
def Rel.Holds (R : Rel) (args : Int → Felt) (σo σn : Int → Felt) : Prop :=
  (∀ k v, R.inv.lookup k = some v → σo k = Poly.eval (env σo args fun _ => 0) v) ∧
  (∀ q, σn q = Poly.eval (env σo args fun _ => 0) (alphaOf R q))

/-- Segment results correspond. -/
def ResRel (R : Rel) (args : Int → Felt) : Res → Res → Prop
  | .fail, .fail => True
  | .exit v, .exit w => v = w
  | .next σo, .next σn => R.Holds args σo σn
  | _, _ => False

theorem lookup_mem {β : Type} (l : List (Int × β)) (k : Int) (v : β)
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons t l ih =>
    obtain ⟨k', v'⟩ := t
    simp only [List.lookup] at h
    split at h
    · next he =>
      simp only [Option.some.injEq] at h
      subst h; simp only [beq_iff_eq] at he; subst he; simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookup_map {β γ : Type} (l : List (Int × β)) (g : β → γ) (k : Int) :
    (l.map fun c => (c.1, g c.2)).lookup k = (l.lookup k).map g := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨k', v'⟩ := t
    simp only [List.map_cons, List.lookup]
    split <;> simp_all

theorem holds_subst (ρ : Val) (f : Atom → Poly) (cs : List Poly) :
    holds ρ (cs.map (Poly.subst f)) = holds (fun a => Poly.eval ρ (f a)) cs := by
  simp only [holds, List.all_map]
  congr 1; funext c; simp [Function.comp, Poly.eval_subst]

theorem stateOf_subst (ρ : Val) (f : Atom → Poly) (cells : List (Int × Poly)) :
    stateOf ρ (cells.map fun c => (c.1, Poly.subst f c.2)) =
      stateOf (fun a => Poly.eval ρ (f a)) cells := by
  funext k
  simp only [stateOf, lookup_map]
  cases cells.lookup k <;> simp [Poly.eval_subst]

theorem Tree.eval_subst (ρ : Val) (f : Atom → Poly) (t : Tree) :
    Tree.eval ρ (Tree.subst f t) = Tree.eval (fun a => Poly.eval ρ (f a)) t := by
  induction t with
  | leaf cs evs out =>
    simp only [Tree.subst, Tree.eval, holds_subst]
    cases out with
    | exit vals =>
      have hc : (Poly.eval ρ ∘ Poly.subst f) = Poly.eval (fun a => Poly.eval ρ (f a)) :=
        funext fun p => Poly.eval_subst ρ f p
      simp only [Out.eval, List.map_map, hc]
    | next cells => simp only [Out.eval, stateOf_subst]
  | branch c nz z ihnz ihz =>
    simp only [Tree.subst, Tree.eval, Poly.eval_subst, ihnz, ihz]

theorem csIn_sound (ρ : Val) (xs ys : List Poly) (h : csIn xs ys = true)
    (hy : holds ρ ys = true) : holds ρ xs = true := by
  simp only [csIn, List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at h
  simp only [holds, List.all_eq_true, beq_iff_eq] at hy ⊢
  intro x hx
  rcases h x hx with hz | ⟨y, hy', he⟩
  · exact isZero_sound ρ x hz
  · exact (eqPM_sound ρ x y he).2 (hy y hy')

theorem valsSim_sound (ρ : Val) (vo vn : List Poly) (h : valsSim vo vn = true) :
    vo.map (Poly.eval ρ) = vn.map (Poly.eval ρ) := by
  induction vo generalizing vn with
  | nil => cases vn <;> simp_all [valsSim]
  | cons a as ih =>
    cases vn with
    | nil => simp [valsSim] at h
    | cons b bs =>
      simp only [valsSim, Bool.and_eq_true] at h
      simp only [List.map_cons, eqP_sound ρ a b h.1, ih bs h.2]

/-- A `var`-free reading of `fCells`: the interpretation the next segment starts from. -/
theorem fCells_env (σ : Int → Felt) (args : Int → Felt) (χ : String → Felt)
    (cells : List (Int × Poly)) (a : Atom) :
    Poly.eval (env σ args χ) (fCells cells a) =
      env (stateOf (env σ args χ) cells) args χ a := by
  cases a with
  | var k =>
    simp only [fCells, env, stateOf]
    cases cells.lookup k <;> simp [Poly.eval]
  | arg c => simp [fCells, env, Poly.eval_atom]
  | ev s => simp [fCells, env, Poly.eval_atom]

theorem env_agree (σ args : Int → Felt) (χ χ' : String → Felt) :
    ∀ a, (∀ s, a ≠ .ev s) → env σ args χ a = env σ args χ' a := by
  intro a ha
  cases a with
  | var k => rfl
  | arg c => rfl
  | ev s => exact absurd rfl (ha s)

theorem outSim_sound (R : Rel) (args : Int → Felt) (σ : Int → Felt) (χ : String → Felt)
    (hα : R.alpha.all (fun t => Poly.noEv t.2) = true)
    (hI : R.inv.all (fun t => Poly.noEv t.2) = true)
    (oo on : Out) (h : outSim R oo on = true) :
    ResRel R args (Out.eval (env σ args χ) oo) (Out.eval (env σ args χ) on) := by
  cases oo with
  | exit vo =>
    cases on with
    | exit vn => simp only [outSim] at h; simp only [Out.eval, ResRel, valsSim_sound _ vo vn h]
    | next _ => simp [outSim] at h
  | next co =>
    cases on with
    | exit _ => simp [outSim] at h
    | next cn =>
      simp only [outSim, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨⟨hdom, hal⟩, hin⟩ := h
      simp only [List.all_eq_true] at hα hI
      simp only [Out.eval, ResRel, Rel.Holds]
      constructor
      · intro k v hk
        have hm := lookup_mem _ _ _ hk
        have hc := hin (k, v) hm
        simp only at hc
        split at hc
        · next p hp =>
          rw [show stateOf (env σ args χ) co k = Poly.eval (env σ args χ) p by
            simp [stateOf, hp]]
          rw [eqP_sound _ p _ hc, Poly.eval_subst]
          have : (fun a => Poly.eval (env σ args χ) (fCells co a)) =
              env (stateOf (env σ args χ) co) args χ := funext (fCells_env σ args χ co)
          rw [this]
          exact Poly.eval_noEv _ _ v (hI (k, v) hm) (env_agree _ _ _ _)
        · simp at hc
      · intro q
        cases hq : R.alpha.lookup q with
        | none =>
          simp only [alphaOf, hq, Option.getD_none, Poly.eval]
          simp only [stateOf]
          cases hcn : cn.lookup q with
          | none => rfl
          | some p =>
            have := hdom (q, p) (lookup_mem _ _ _ hcn)
            simp [hq] at this
        | some a =>
          have hm := lookup_mem _ _ _ hq
          have hc := hal (q, a) hm
          simp only at hc
          split at hc
          · next p hp =>
            simp only [alphaOf, hq, Option.getD_some]
            rw [show stateOf (env σ args χ) cn q = Poly.eval (env σ args χ) p by
              simp [stateOf, hp]]
            rw [eqP_sound _ p _ hc, Poly.eval_subst]
            have : (fun a => Poly.eval (env σ args χ) (fCells co a)) =
                env (stateOf (env σ args χ) co) args χ := funext (fCells_env σ args χ co)
            rw [this]
            exact Poly.eval_noEv _ _ a (hα (q, a) hm) (env_agree _ _ _ _)
          · simp at hc

theorem treeSim_sound (R : Rel) (args : Int → Felt) (σ : Int → Felt) (χ : String → Felt)
    (hα : R.alpha.all (fun t => Poly.noEv t.2) = true)
    (hI : R.inv.all (fun t => Poly.noEv t.2) = true) :
    ∀ (to tn : Tree), treeSim R to tn = true →
      ResRel R args (Tree.eval (env σ args χ) to) (Tree.eval (env σ args χ) tn) := by
  intro to
  induction to with
  | leaf cso evo oo =>
    intro tn h
    cases tn with
    | branch _ _ _ => simp [treeSim] at h
    | leaf csn evn on =>
      simp only [treeSim, Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, _⟩, h4⟩ := h
      simp only [Tree.eval]
      by_cases hn : holds (env σ args χ) csn = true
      · have ho := csIn_sound _ _ _ h1 hn
        simp only [hn, ho, ite_true]
        exact outSim_sound R args σ χ hα hI oo on h4
      · have ho : ¬ holds (env σ args χ) cso = true := fun ho => hn (csIn_sound _ _ _ h2 ho)
        simp only [Bool.not_eq_true] at hn ho
        simp [hn, ho, ResRel]
  | branch co nzo zo ihnz ihz =>
    intro tn h
    cases tn with
    | leaf _ _ _ => simp [treeSim] at h
    | branch cn nzn zn =>
      simp only [treeSim, Bool.and_eq_true] at h
      obtain ⟨⟨hc, hnz⟩, hz⟩ := h
      have he := eqPM_sound (env σ args χ) co cn hc
      simp only [Tree.eval]
      by_cases h0 : Poly.eval (env σ args χ) co = 0
      · have h0' := he.1 h0
        simp only [h0, h0', ne_eq, not_true_eq_false, ite_false]
        exact ihz zn hz
      · have h0' : ¬ Poly.eval (env σ args χ) cn = 0 := fun h' => h0 (he.2 h')
        simp only [ne_eq, h0, h0', not_false_eq_true, ite_true]
        exact ihnz nzn hnz

/-- One iteration: related states give related results. -/
theorem body_step (old new : LoopProg) (R : Rel) (h : checkLoop old new R = true)
    (args : Int → Felt) (χ : String → Felt) (σo σn : Int → Felt) (hR : R.Holds args σo σn) :
    ResRel R args (Tree.eval (env σo args χ) old.body) (Tree.eval (env σn args χ) new.body) := by
  simp only [checkLoop, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hα, hI⟩, _⟩, hb⟩ := h
  have hα' := hα
  have hI' := hI
  simp only [List.all_eq_true] at hα' hI'
  -- the invariant substitution reads the old state unchanged
  have hinv : (fun a => Poly.eval (env σo args χ) (fInv R.inv a)) = env σo args χ := by
    funext a
    cases a with
    | var k =>
      simp only [fInv]
      cases hk : R.inv.lookup k with
      | none => simp [Poly.eval_atom]
      | some v =>
        simp only [env]
        rw [hR.1 k v hk]
        exact Poly.eval_noEv _ _ v (hI' (k, v) (lookup_mem _ _ _ hk)) (env_agree _ _ _ _)
    | arg c => simp [fInv, Poly.eval_atom]
    | ev s => simp [fInv, Poly.eval_atom]
  have halpha : (fun a => Poly.eval (env σo args χ) (fAlpha R a)) = env σn args χ := by
    funext a
    cases a with
    | var q =>
      simp only [fAlpha, Poly.eval_subst, hinv, env]
      rw [hR.2 q]
      apply Poly.eval_noEv _ _ _ _ (env_agree _ _ _ _)
      simp only [alphaOf]
      cases hq : R.alpha.lookup q with
      | none => rfl
      | some v => exact hα' (q, v) (lookup_mem _ _ _ hq)
    | arg c => simp [fAlpha, Poly.eval_atom, env]
    | ev s => simp [fAlpha, Poly.eval_atom, env]
  have := treeSim_sound R args σo χ hα hI _ _ hb
  rw [Tree.eval_subst, Tree.eval_subst, hinv, halpha] at this
  exact this

theorem iterate_sim (old new : LoopProg) (R : Rel) (h : checkLoop old new R = true)
    (args : Int → Felt) (χ : Nat → String → Felt) :
    ∀ fuel i σo σn, R.Holds args σo σn →
      iterate old.body args χ fuel i σo = iterate new.body args χ fuel i σn := by
  intro fuel
  induction fuel with
  | zero => intro i σo σn _; rfl
  | succ n ih =>
    intro i σo σn hR
    have hs := body_step old new R h args (χ i) σo σn hR
    simp only [iterate]
    generalize Tree.eval (env σo args (χ i)) old.body = ro at hs ⊢
    generalize Tree.eval (env σn args (χ i)) new.body = rn at hs ⊢
    cases ro <;> cases rn <;> simp only [ResRel] at hs
    all_goals first | rfl | exact hs.elim | (subst hs; rfl) | exact ih _ _ _ hs

/-- **The O2 checker rule is sound**: if `checkLoop` accepts, the old and new loop functions
mean the same for every argument, every choice of external values and every fuel. -/
theorem checkLoop_sound (old new : LoopProg) (R : Rel) (h : checkLoop old new R = true) :
    LoopProg.Equiv old new := by
  intro args χ fuel
  have h' := h
  simp only [checkLoop, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨hα, hI⟩, he⟩, _⟩ := h'
  have hs := treeSim_sound R args (fun _ => 0) (χ 0) hα hI _ _ he
  simp only [LoopProg.run]
  generalize Tree.eval (env (fun _ => 0) args (χ 0)) old.entry = ro at hs ⊢
  generalize Tree.eval (env (fun _ => 0) args (χ 0)) new.entry = rn at hs ⊢
  cases ro <;> cases rn <;> simp only [ResRel] at hs
  all_goals first | rfl | exact hs.elim | (subst hs; rfl) |
    exact iterate_sim old new R h args χ _ _ _ _ hs

end HairyCairoChecker.Opt
