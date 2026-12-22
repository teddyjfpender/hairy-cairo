/-! Relational contract for allocating programs: placements of named blocks (toy, core Lean only). -/
namespace Inj

/-! ## 1. Definitions a contract needs -/

/-- Source-side values keep pointers apart from numbers. -/
inductive Val where
  | int (n : Nat) | ptr (block off : Nat)
deriving DecidableEq, Repr

abbrev Store := Nat → List Val          -- named blocks, grown at the end
abbrev Mem := Nat → Nat                 -- the prover's one total memory

inductive Res (V : Type) where
  | ret (vs : List V) | panic (start stop : V)
deriving Repr

/-- Named to named: CompCert's `meminj`. Partial, and NOT required to be injective. -/
abbrev Map := Nat → Option (Nat × Nat)
/-- Named to raw: where each block sits. Partial, and NOT required to be injective. -/
abbrev Placement := Nat → Option Nat

def VRel (δ : Map) : Val → Val → Prop
  | .int n, w => w = .int n
  | .ptr b o, w => ∃ b' a, δ b = some (b', a) ∧ w = .ptr b' (a + o)
def Enc (ι : Placement) : Val → Nat → Prop
  | .int n, w => w = n
  | .ptr b o, w => ∃ a, ι b = some a ∧ w = a + o

/-- The memory clause. This is what `typed-family` lacks. -/
def HRel (δ : Map) (H H' : Store) : Prop := ∀ b b' a, δ b = some (b', a) →
  ∀ i v, (H b)[i]? = some v → ∃ v', (H' b')[a + i]? = some v' ∧ VRel δ v v'
def Place (ι : Placement) (H : Store) (m : Mem) : Prop := ∀ b a, ι b = some a →
  ∀ i v, (H b)[i]? = some v → Enc ι v (m (a + i))

inductive All2 {A B : Type} (R : A → B → Prop) : List A → List B → Prop where
  | nil : All2 R [] []
  | cons {a b as bs} : R a b → All2 R as bs → All2 R (a :: as) (b :: bs)

def ResRel {V W : Type} (R : V → W → Prop) : Res V → Res W → Prop
  | .ret vs, .ret ws => All2 R vs ws
  | .panic s e, .panic s' e' => R s s' ∧ R e e'
  | _, _ => False

/-- Different blocks occupy different cells. Only the honest half promises it. -/
def Separated (ι : Placement) (H : Store) : Prop := ∀ b c a a' i j, b ≠ c → ι b = some a → ι c = some a' →
  i < (H b).length → j < (H c).length → a + i ≠ a' + j

abbrev Named (I : Type) := I → Store → Res Val → Nat → Prop    -- last argument: cost
abbrev Raw (I : Type) := I → Mem → Res Nat → Nat → Prop

/-- A pass between named levels. `fine` relates target cost to source cost. -/
structure Pass {I} (fine : Nat → Nat → Prop) (S T : Named I) : Prop where
  reflect : ∀ i H' r' k', T i H' r' k' → ∃ H r k δ, S i H r k ∧ HRel δ H H' ∧ ResRel (VRel δ) r r' ∧ fine k' k
  realize : ∀ i H r k, S i H r k → ∃ H' r' k' δ, T i H' r' k' ∧ HRel δ H H' ∧ ResRel (VRel δ) r r' ∧ fine k' k

/-- **The contract.** `sound` is for every prover, `real` for an honest one. -/
structure Compiled {I} (fine : Nat → Nat → Prop) (S : Named I) (T : Raw I) : Prop where
  sound : ∀ i m o k', T i m o k' → ∃ H r k ι, S i H r k ∧ Place ι H m ∧ ResRel (Enc ι) r o ∧ fine k' k
  real : ∀ i H r k, S i H r k → ∃ m o k' ι, T i m o k' ∧ Place ι H m ∧ ResRel (Enc ι) r o ∧ fine k' k

/-! ## 2. Composition. No injectivity is used. -/

def Map.comp (δ ε : Map) : Map := fun b => (δ b).bind fun x => (ε x.1).map fun y => (y.1, y.2 + x.2)
def Map.place (δ : Map) (ι : Placement) : Placement := fun b => (δ b).bind fun x => (ι x.1).map (· + x.2)

theorem VRel.comp {δ ε v w x} (h : VRel δ v w) (g : VRel ε w x) : VRel (δ.comp ε) v x := by
  cases v with
  | int n => simp only [VRel] at h; subst h; exact g
  | ptr b o =>
    obtain ⟨b', a, e, rfl⟩ := h; obtain ⟨c, a', e', rfl⟩ := g
    exact ⟨c, a' + a, by simp [Map.comp, e, e'], by rw [Nat.add_assoc]⟩
theorem VRel.enc {δ ι v w x} (h : VRel δ v w) (g : Enc ι w x) : Enc (δ.place ι) v x := by
  cases v with
  | int n => simp only [VRel] at h; subst h; exact g
  | ptr b o =>
    obtain ⟨b', a, e, rfl⟩ := h; obtain ⟨a', e', rfl⟩ := g
    exact ⟨a' + a, by simp [Map.place, e, e'], by rw [Nat.add_assoc]⟩

theorem HRel.comp {δ ε H H' H''} (h : HRel δ H H') (g : HRel ε H' H'') : HRel (δ.comp ε) H H'' := by
  intro b c a e i v hv
  simp only [Map.comp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨⟨b', a'⟩, e, ⟨c', a''⟩, e', eq⟩ := e
  injection eq with p q; subst p; subst q
  obtain ⟨w, hw, r⟩ := h _ _ _ e _ _ hv
  obtain ⟨x, hx, s⟩ := g _ _ _ e' _ _ hw
  exact ⟨x, by rw [Nat.add_assoc]; exact hx, r.comp s⟩
theorem HRel.place {δ ι H H' m} (h : HRel δ H H') (g : Place ι H' m) : Place (δ.place ι) H m := by
  intro b a e i v hv
  simp only [Map.place, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨⟨b', a'⟩, e, a'', e', rfl⟩ := e
  obtain ⟨w, hw, r⟩ := h _ _ _ e _ _ hv
  have := g _ _ e' _ _ hw
  rw [Nat.add_assoc]; exact r.enc this

theorem All2.comp {A B C : Type} {R : A → B → Prop} {S : B → C → Prop} {T : A → C → Prop}
    (f : ∀ a b c, R a b → S b c → T a c) : ∀ {as bs cs}, All2 R as bs → All2 S bs cs → All2 T as cs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h t, .cons g u => .cons (f _ _ _ h g) (All2.comp f t u)
theorem ResRel.comp {A B C : Type} {R : A → B → Prop} {S : B → C → Prop} {T : A → C → Prop}
    (f : ∀ a b c, R a b → S b c → T a c) {r s t} (h : ResRel R r s) (g : ResRel S s t) : ResRel T r t := by
  cases r <;> cases s <;> cases t <;> simp only [ResRel] at h g ⊢
  · exact h.comp f g
  · exact ⟨f _ _ _ h.1 g.1, f _ _ _ h.2 g.2⟩

theorem Pass.trans {I f g h} {S T U : Named I} (fg : ∀ {a b c}, g c b → f b a → h c a)
    (p : Pass f S T) (q : Pass g T U) : Pass h S U where
  reflect i H r k run := by
    obtain ⟨H1, r1, k1, ε, t, hh, hr, hk⟩ := q.reflect i H r k run
    obtain ⟨H0, r0, k0, δ, s, gh, gr, gk⟩ := p.reflect _ _ _ _ t
    exact ⟨H0, r0, k0, δ.comp ε, s, gh.comp hh, gr.comp (R := VRel δ) (S := VRel ε) (T := VRel (δ.comp ε)) (fun _ _ _ => VRel.comp) hr, fg hk gk⟩
  realize i H r k run := by
    obtain ⟨H1, r1, k1, δ, t, hh, hr, hk⟩ := p.realize i H r k run
    obtain ⟨H2, r2, k2, ε, s, gh, gr, gk⟩ := q.realize _ _ _ _ t
    exact ⟨H2, r2, k2, δ.comp ε, s, hh.comp gh, hr.comp (R := VRel δ) (S := VRel ε) (T := VRel (δ.comp ε)) (fun _ _ _ => VRel.comp) gr, fg gk hk⟩

/-- **Any number of passes, then the machine.** -/
theorem Compiled.after {I f g h} {S T : Named I} {U : Raw I} (fg : ∀ {a b c}, g c b → f b a → h c a)
    (p : Pass f S T) (q : Compiled g T U) : Compiled h S U where
  sound i m o k run := by
    obtain ⟨H1, r1, k1, ι, t, hh, hr, hk⟩ := q.sound i m o k run
    obtain ⟨H0, r0, k0, δ, s, gh, gr, gk⟩ := p.reflect _ _ _ _ t
    exact ⟨H0, r0, k0, δ.place ι, s, gh.place hh, gr.comp (R := VRel δ) (S := Enc ι) (T := Enc (δ.place ι)) (fun _ _ _ => VRel.enc) hr, fg hk gk⟩
  real i H r k run := by
    obtain ⟨H1, r1, k1, δ, t, hh, hr, hk⟩ := p.realize i H r k run
    obtain ⟨m, o, k2, ι, s, gh, gr, gk⟩ := q.real _ _ _ _ t
    exact ⟨m, o, k2, δ.place ι, s, hh.place gh, hr.comp (R := VRel δ) (S := Enc ι) (T := Enc (δ.place ι)) (fun _ _ _ => VRel.enc) gr, fg gk hk⟩

/-! ## 3. What a deployer reads: no address, no map -/

inductive Obs where
  | returned (ns : List Nat) | panicked (data : List Nat)

def Res.shows (H : Store) : Res Val → Obs → Prop
  | .ret vs, .returned ns => vs = ns.map .int
  | .panic s e, .panicked ds => ∃ b o, s = .ptr b o ∧ e = .ptr b (o + ds.length) ∧
      ∀ i d, ds[i]? = some d → (H b)[o + i]? = some (.int d)
  | _, _ => False
def Res.reads (m : Mem) : Res Nat → Obs → Prop
  | .ret ws, .returned ns => ws = ns
  | .panic s e, .panicked ds => e = s + ds.length ∧ ∀ i d, ds[i]? = some d → m (s + i) = d
  | _, _ => False

theorem all_ints {ι} : ∀ {ns ws}, All2 (Enc ι) (ns.map Val.int) ws → ws = ns
  | [], _, .nil => rfl
  | _ :: _, _, .cons h t => by simp only [Enc] at h; rw [h, all_ints t]

/-- The relation forces the panic words, not only the pointers. -/
theorem adequate {ι H m r o d} (p : Place ι H m) (h : ResRel (Enc ι) r o) (s : r.shows H d) : o.reads m d := by
  cases r <;> cases o <;> cases d <;> simp only [ResRel, Res.shows, Res.reads] at *
  · subst s; exact all_ints h
  · obtain ⟨b, o, rfl, rfl, cells⟩ := s
    obtain ⟨⟨a, e, rfl⟩, ⟨a', e', rfl⟩⟩ := h
    cases Option.some.inj (e.symm.trans e')
    exact ⟨by omega, fun i d hd => by have := p _ _ e _ _ (cells i d hd); rwa [← Nat.add_assoc] at this⟩

theorem reads_unique {m o d d'} (h : Res.reads m o d) (g : Res.reads m o d') : d = d' := by
  cases o <;> cases d <;> cases d' <;> simp only [Res.reads] at h g
  · rw [← h, ← g]
  · next xs ys =>
    have len : xs.length = ys.length := by omega
    refine congrArg _ (List.ext_getElem len fun i a b => ?_)
    rw [← h.2 i _ (List.getElem?_eq_getElem a), ← g.2 i _ (List.getElem?_eq_getElem b)]

/-- The relational contract implies the content contract, for every prover. -/
theorem Compiled.content {I f} {S : Named I} {T : Raw I} (c : Compiled f S T) {i d}
    (src : ∀ H r k, S i H r k → r.shows H d) {m o k} (run : T i m o k) : ∀ d', o.reads m d' ↔ d' = d := by
  obtain ⟨H, r, k', ι, s, p, h, _⟩ := c.sound _ _ _ _ run
  have := adequate p h (src _ _ _ s)
  exact fun d' => ⟨fun g => reads_unique g this, fun e => e ▸ this⟩

/-! ## 4. The toy language and its two machines -/

inductive Code where
  | lit (d n : Nat) (k : Code) | new (s e : Nat) (k : Code) | push (e x d : Nat) (k : Code)
  | jz (x : Nat) (k j : Code) | ret (xs : List Nat) | panic (s e : Nat)

def set {V : Type} (R : Nat → V) (r : Nat) (v : V) : Nat → V := fun x => if x = r then v else R x
def grow (S : Store) (b : Nat) (v : Val) : Store := fun c => if c = b then S b ++ [v] else S c

/-- Source meaning. `new` takes the next name, so no address is chosen. `none` is stuck. -/
def Code.eval : Code → Nat → Store → (Nat → Val) → Option (Store × Res Val × Nat)
  | .lit d n k, f, S, R => (k.eval f S (set R d (.int n))).map fun x => (x.1, x.2.1, x.2.2 + 1)
  | .new s e k, f, S, R =>
    (k.eval (f + 1) S (set (set R s (.ptr f 0)) e (.ptr f 0))).map fun x => (x.1, x.2.1, x.2.2 + 1)
  | .push e x d k, f, S, R => match R e with
    | .ptr b o => if o = (S b).length then
        (k.eval f (grow S b (R x)) (set R d (.ptr b (o + 1)))).map fun x => (x.1, x.2.1, x.2.2 + 1) else none
    | .int _ => none
  | .jz x k j, f, S, R => match R x with
    | .int 0 => (k.eval f S R).map fun x => (x.1, x.2.1, x.2.2 + 1)
    | .int _ => (j.eval f S R).map fun x => (x.1, x.2.1, x.2.2 + 1)
    | .ptr _ _ => none
  | .ret xs, _, S, R => some (S, .ret (xs.map R), 1)
  | .panic s e, _, S, R => some (S, .panic (R s) (R e), 1)

/-- Accepted runs in the prover's memory. `new` returns ANY address. `push` only asserts a cell. -/
inductive Run (m : Mem) : Code → (Nat → Nat) → Res Nat → Nat → Prop where
  | lit {d n k ρ o c} : Run m k (set ρ d n) o c → Run m (.lit d n k) ρ o (c + 1)
  | new {s e k ρ o c} (p : Nat) : Run m k (set (set ρ s p) e p) o c → Run m (.new s e k) ρ o (c + 1)
  | push {e x d k ρ o c} : m (ρ e) = ρ x → Run m k (set ρ d (ρ e + 1)) o c → Run m (.push e x d k) ρ o (c + 1)
  | zero {x k j ρ o c} : ρ x = 0 → Run m k ρ o c → Run m (.jz x k j) ρ o (c + 1)
  | some {x k j ρ o c} : ρ x ≠ 0 → Run m j ρ o c → Run m (.jz x k j) ρ o (c + 1)
  | ret {xs ρ} : Run m (.ret xs) ρ (.ret (xs.map ρ)) 1
  | panic {s e ρ} : Run m (.panic s e) ρ (.panic (ρ s) (ρ e)) 1

/-- Input in register 0. -/
def start {V : Type} (z : Nat → V) (i : Nat) : Nat → V := fun r => if r = 0 then z i else z 0
def Code.named (c : Code) : Named Nat := fun i H r k => c.eval 0 (fun _ => []) (start .int i) = some (H, r, k)
def Code.raw (c : Code) : Raw Nat := fun i m o k => Run m c (start id i) o k

/-! ## 5. Address choice is harmless: once for the language -/

def Incr (ι κ : Placement) : Prop := ∀ b a, ι b = some a → κ b = some a
theorem Enc.mono {ι κ v w} (h : Incr ι κ) (g : Enc ι v w) : Enc κ v w := by
  cases v with
  | int => exact g
  | ptr => obtain ⟨a, e, r⟩ := g; exact ⟨a, h _ _ e, r⟩
theorem set_rel {A B : Type} {P : A → B → Prop} {R ρ r v w} (h : ∀ x, P (R x) (ρ x)) (g : P v w) :
    ∀ x, P (set R r v x) (set ρ r w x) := by
  intro x; unfold set; split
  · exact g
  · exact h x
theorem map_rel {ι R ρ} (h : ∀ x, Enc ι (R x) (ρ x)) : ∀ xs : List Nat, All2 (Enc ι) (xs.map R) (xs.map ρ)
  | [] => .nil
  | x :: xs => .cons (h x) (map_rel h xs)

theorem tick {A B : Type} {x : Option (A × B × Nat)} {H r k} (h : x.map (fun x => (x.1, x.2.1, x.2.2 + 1)) = some (H, r, k)) :
    ∃ j, x = some (H, r, j) ∧ k = j + 1 := by
  cases x with
  | none => cases h
  | some x => cases h; exact ⟨_, rfl, rfl⟩

/-- **Simulation.** Every accepted run is the source run under a placement built along the way. -/
theorem simulate {m : Mem} {c ρ o k'} (run : Run m c ρ o k') : ∀ {f S R H r k ι}, c.eval f S R = some (H, r, k) →
    (∀ x, Enc ι (R x) (ρ x)) → Place ι S m → (∀ b, f ≤ b → ι b = none ∧ S b = []) →
    ∃ κ, Incr ι κ ∧ Place κ H m ∧ ResRel (Enc κ) r o ∧ k' = k := by
  induction run with
  | lit _ ih =>
    intro f S R H r k ι ev reg pl fr
    obtain ⟨j, ev', rfl⟩ := tick ev
    obtain ⟨κ, a, b, c, rfl⟩ := ih ev' (set_rel reg rfl) pl fr
    exact ⟨κ, a, b, c, rfl⟩
  | new p _ ih =>
    intro f S R H r k ι ev reg pl fr
    obtain ⟨j, ev', rfl⟩ := tick ev
    let ι' : Placement := fun b => if b = f then some p else ι b
    have inc : Incr ι ι' := fun b a h => by
      by_cases e : b = f
      · subst e; rw [(fr b (Nat.le_refl _)).1] at h; cases h
      · simp [ι', e, h]
    have here : Enc ι' (.ptr f 0) p := ⟨p, by simp [ι'], rfl⟩
    obtain ⟨κ, a, b, c, rfl⟩ := ih (ι := ι') ev' (set_rel (set_rel (fun x => (reg x).mono inc) here) here)
      (fun b a h i v hv => by
        by_cases e : b = f
        · subst e; rw [(fr b (Nat.le_refl _)).2] at hv; cases hv
        · exact (pl b a (by simpa [ι', e] using h) i v hv).mono inc)
      (fun b h => ⟨by have : b ≠ f := by omega
                      simp [ι', this, (fr b (by omega)).1], (fr b (by omega)).2⟩)
    exact ⟨κ, fun _ _ h => a _ _ (inc _ _ h), b, c, rfl⟩
  | @push e x d k ρ o c eq _ ih =>
    intro f S R H r k ι ev reg pl fr
    simp only [Code.eval] at ev
    split at ev
    · next b off he =>
      split at ev
      · next len =>
        obtain ⟨j, ev', rfl⟩ := tick ev
        have re := reg e; rw [he] at re
        obtain ⟨a, ha, hw⟩ := re
        obtain ⟨κ, x1, x2, x3, rfl⟩ := ih ev' (set_rel reg ⟨a, ha, by omega⟩)
          (fun b' a' h i v hv => by
            simp only [grow] at hv
            split at hv
            · next e' =>
              subst e'; cases Option.some.inj (ha.symm.trans h)
              rw [List.getElem?_append] at hv
              split at hv
              · exact pl _ _ h _ _ hv
              · have : i = off := by
                  have := (List.getElem?_eq_some_iff.mp hv).1; simp at this; omega
                subst this
                rw [len] at hv; simp at hv; subst hv
                rw [← hw, eq]; exact reg x
            · exact pl _ _ h _ _ hv)
          (fun b' h => ⟨(fr b' h).1, by
            have : b' ≠ b := by rintro rfl; rw [(fr _ h).1] at ha; cases ha
            simp [grow, this, (fr b' h).2]⟩)
        exact ⟨κ, x1, x2, x3, rfl⟩
      · cases ev
    · cases ev
  | @zero x k j ρ o c z _ ih =>
    intro f S R H r k ι ev reg pl fr
    have rx := reg x
    simp only [Code.eval] at ev
    split at ev
    · obtain ⟨j, ev', rfl⟩ := tick ev
      obtain ⟨κ, a, b, c, rfl⟩ := ih ev' reg pl fr
      exact ⟨κ, a, b, c, rfl⟩
    · next n ne e => rw [e] at rx; simp only [Enc] at rx; exact (ne (rx.symm.trans z)).elim
    · cases ev
  | @some x k j ρ o c z _ ih =>
    intro f S R H r k ι ev reg pl fr
    have rx := reg x
    simp only [Code.eval] at ev
    split at ev
    · next e => rw [e] at rx; exact absurd rx z
    · obtain ⟨j, ev', rfl⟩ := tick ev
      obtain ⟨κ, a, b, c, rfl⟩ := ih ev' reg pl fr
      exact ⟨κ, a, b, c, rfl⟩
    · cases ev
  | ret =>
    intro f S R H r k ι ev reg pl fr
    cases ev; exact ⟨ι, fun _ _ h => h, pl, map_rel reg _, rfl⟩
  | panic =>
    intro f S R H r k ι ev reg pl fr
    cases ev; exact ⟨ι, fun _ _ h => h, pl, ⟨reg _, reg _⟩, rfl⟩

/-! ## 6. An honest prover exists, with separated blocks -/

theorem eval_grows : ∀ (c : Code) {f : Nat} {S : Store} {R : Nat → Val} {H : Store} {r : Res Val} {k : Nat}, c.eval f S R = some (H, r, k) → ∀ (b i : Nat) (v : Val), (S b)[i]? = some v → (H b)[i]? = some v
  | .lit _ _ k, _, _, _, _, _, _, ev, b, i, v, h => by
    obtain ⟨_, ev', _⟩ := tick ev; exact eval_grows k ev' b i v h
  | .new _ _ k, _, _, _, _, _, _, ev, b, i, v, h => by
    obtain ⟨_, ev', _⟩ := tick ev; exact eval_grows k ev' b i v h
  | .push _ _ _ k, _, _, _, _, _, _, ev, b, i, v, h => by
    simp only [Code.eval] at ev
    split at ev
    · split at ev
      · obtain ⟨_, ev', _⟩ := tick ev
        refine eval_grows k ev' b i v ?_
        simp only [grow]; split
        · next e => subst e; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
        · exact h
      · cases ev
    · cases ev
  | .jz _ k j, _, _, _, _, _, _, ev, b, i, v, h => by
    simp only [Code.eval] at ev
    split at ev
    · obtain ⟨_, ev', _⟩ := tick ev; exact eval_grows k ev' b i v h
    · obtain ⟨_, ev', _⟩ := tick ev; exact eval_grows j ev' b i v h
    · cases ev
  | .ret _, _, _, _, _, _, _, ev, _, _, _, h => by cases ev; exact h
  | .panic _ _, _, _, _, _, _, _, ev, _, _, _, h => by cases ev; exact h

theorem eval_bound : ∀ (c : Code) {f S R H r k K}, c.eval f S R = some (H, r, k) → (∀ b, (S b).length ≤ K) →
    ∃ K', ∀ b, (H b).length ≤ K'
  | .lit _ _ k, _, _, _, _, _, _, _, ev, h => by obtain ⟨_, ev', _⟩ := tick ev; exact eval_bound k ev' h
  | .new _ _ k, _, _, _, _, _, _, _, ev, h => by obtain ⟨_, ev', _⟩ := tick ev; exact eval_bound k ev' h
  | .push _ _ _ k, _, _, _, _, _, _, K, ev, h => by
    simp only [Code.eval] at ev
    split at ev
    · split at ev
      · obtain ⟨_, ev', _⟩ := tick ev
        refine eval_bound k (K := K + 1) ev' fun b => ?_
        simp only [grow]; split
        · next e => subst e; simp [h b]
        · exact Nat.le_succ_of_le (h b)
      · cases ev
    · cases ev
  | .jz _ k j, _, _, _, _, _, _, _, ev, h => by
    simp only [Code.eval] at ev
    split at ev
    · obtain ⟨_, ev', _⟩ := tick ev; exact eval_bound k ev' h
    · obtain ⟨_, ev', _⟩ := tick ev; exact eval_bound j ev' h
    · cases ev
  | .ret _, _, _, _, _, _, _, K, ev, h => by cases ev; exact ⟨K, h⟩
  | .panic _ _, _, _, _, _, _, _, K, ev, h => by cases ev; exact ⟨K, h⟩

theorem total {m : Mem} {κ : Nat → Nat} : ∀ (c : Code) {f S R H r k ρ}, c.eval f S R = some (H, r, k) →
    Place (fun b => some (κ b)) H m → (∀ x, Enc (fun b => some (κ b)) (R x) (ρ x)) →
    ∃ o, Run m c ρ o k ∧ ResRel (Enc fun b => some (κ b)) r o
  | .lit _ _ k, _, _, _, _, _, _, _, ev, pl, reg => by
    obtain ⟨_, ev', rfl⟩ := tick ev
    obtain ⟨o, a, b⟩ := total k ev' pl (set_rel reg rfl); exact ⟨o, .lit a, b⟩
  | .new _ _ k, f, _, _, _, _, _, _, ev, pl, reg => by
    obtain ⟨_, ev', rfl⟩ := tick ev
    obtain ⟨o, a, b⟩ := total k ev' pl (set_rel (set_rel reg ⟨κ f, rfl, rfl⟩) ⟨κ f, rfl, rfl⟩)
    exact ⟨o, .new (κ f) a, b⟩
  | .push e x _ k, _, S, R, _, _, _, ρ, ev, pl, reg => by
    simp only [Code.eval] at ev
    split at ev
    · next b off he =>
      split at ev
      · next len =>
        obtain ⟨_, ev', rfl⟩ := tick ev
        have re := reg e; rw [he] at re
        obtain ⟨a, ha, hw⟩ := re
        cases ha
        obtain ⟨o, i, j⟩ := total k (ρ := set ρ _ (ρ e + 1)) ev' pl (set_rel reg ⟨κ b, rfl, by omega⟩)
        refine ⟨o, .push ?_ i, j⟩
        have := pl b _ rfl off (R x) (eval_grows k ev' _ _ _ (by simp [grow, len]))
        rw [← hw] at this
        have rx := reg x
        cases hx : R x with
        | int n => rw [hx] at this rx; simp only [Enc] at this rx; rw [this, rx]
        | ptr b o =>
          rw [hx] at this rx
          obtain ⟨_, p, q⟩ := this; obtain ⟨_, p', q'⟩ := rx
          cases p; cases p'; rw [q, q']
      · cases ev
    · cases ev
  | .jz x k j, _, _, _, _, _, _, _, ev, pl, reg => by
    have rx := reg x
    simp only [Code.eval] at ev
    split at ev
    · next e =>
      obtain ⟨_, ev', rfl⟩ := tick ev
      obtain ⟨o, a, b⟩ := total k ev' pl reg; rw [e] at rx; exact ⟨o, .zero rx a, b⟩
    · next n ne e =>
      obtain ⟨_, ev', rfl⟩ := tick ev
      obtain ⟨o, a, b⟩ := total j ev' pl reg; rw [e] at rx
      exact ⟨o, .some (fun z => ne ((show _ = n from rx).symm.trans z)) a, b⟩
    · cases ev
  | .ret _, _, _, _, _, _, _, _, ev, _, reg => by cases ev; exact ⟨_, .ret, map_rel reg _⟩
  | .panic _ _, _, _, _, _, _, _, _, ev, _, reg => by cases ev; exact ⟨_, .panic, reg _, reg _⟩

/-- Block `b` starts at `1 + b * (K+1)`. -/
def layout (K : Nat) (b : Nat) : Nat := 1 + b * (K + 1)
def code (K : Nat) : Val → Nat | .int n => n | .ptr b o => layout K b + o
def image (K : Nat) (H : Store) : Mem := fun a =>
  (((H ((a - 1) / (K + 1)))[(a - 1) % (K + 1)]?).map (code K)).getD 0

theorem image_place {K H} (h : ∀ b, (H b).length ≤ K) : Place (fun b => some (layout K b)) H (image K H) := by
  intro b a e i v hv
  cases e
  have hi : i < K + 1 := by have := (List.getElem?_eq_some_iff.mp hv).1; have := h b; omega
  have q : (layout K b + i - 1) / (K + 1) = b := by
    have : layout K b + i - 1 = i + b * (K + 1) := by simp only [layout]; omega
    rw [this, Nat.add_mul_div_right _ _ (Nat.succ_pos K), Nat.div_eq_of_lt hi, Nat.zero_add]
  have r : (layout K b + i - 1) % (K + 1) = i := by
    have : layout K b + i - 1 = i + b * (K + 1) := by simp only [layout]; omega
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  simp only [image, q, r, hv]
  cases v with
  | int => rfl
  | ptr b o => exact ⟨_, rfl, rfl⟩

theorem layout_separated {K H} (h : ∀ b, (H b).length ≤ K) : Separated (fun b => some (layout K b)) H := by
  intro b c a a' i j ne e e' hi hj eq
  cases e; cases e'
  have hb := h b; have hc := h c
  simp only [layout] at eq
  have eq : i + b * (K + 1) = j + c * (K + 1) := by omega
  have := congrArg (· / (K + 1)) eq
  simp only [Nat.add_mul_div_right _ _ (Nat.succ_pos K), Nat.div_eq_of_lt (show i < K + 1 by omega),
    Nat.div_eq_of_lt (show j < K + 1 by omega), Nat.zero_add] at this
  exact ne this

/-- The honest half, with separation as an extra. -/
theorem honest (c : Code) {i H r k} (s : c.named i H r k) :
    ∃ m o ι, c.raw i m o k ∧ Place ι H m ∧ ResRel (Enc ι) r o ∧ Separated ι H := by
  obtain ⟨K, h⟩ := eval_bound c (K := 0) s (fun _ => Nat.le_refl _)
  obtain ⟨o, a, b⟩ := total c (ρ := start id i) s (image_place h) fun x => by unfold start; split <;> rfl
  exact ⟨_, o, _, a, image_place h, b, layout_separated h⟩

/-- **Main theorem, for every program of the language** whose source meaning is never stuck. -/
theorem compiled (c : Code) (safe : ∀ i, ∃ H r k, c.named i H r k) : Compiled Eq c.named c.raw where
  sound i m o k' run := by
    obtain ⟨H, r, k, s⟩ := safe i
    obtain ⟨κ, _, a, b, e⟩ := simulate (ι := fun _ => none) run s
      (fun x => by unfold start; split <;> rfl) (fun _ _ h => nomatch h) (fun _ _ => ⟨rfl, rfl⟩)
    exact ⟨H, r, k, κ, s, a, b, e⟩
  real i H r k s := by
    obtain ⟨m, o, ι, a, b, c, _⟩ := honest c s
    exact ⟨m, o, k, ι, a, b, c, rfl⟩

/-! ## 7. One allocation, one panic -/

/-- `if x == 0 { panic([msg]) } else { x }` -/
def guard (msg : Nat) : Code := .jz 0 (.lit 1 msg (.new 2 3 (.push 3 1 3 (.panic 2 3)))) (.ret [0])
/-- The same, after an unused allocation: the pass must drop block 0 and rename block 1. -/
def source : Code := .new 5 6 (guard 42)

def meant : Nat → Obs | 0 => .panicked [42] | n + 1 => .returned [n + 1]

theorem guard_eval (msg i) : (guard msg).named i = match i with
    | 0 => fun H r k => some (grow (fun _ => []) 0 (.int msg), .panic (.ptr 0 0) (.ptr 0 1), 5) = some (H, r, k)
    | n + 1 => fun H r k => some ((fun _ => []), .ret [.int (n + 1)], 2) = some (H, r, k) := by cases i <;> rfl
theorem source_eval (i) : source.named i = match i with
    | 0 => fun H r k => some (grow (fun _ => []) 1 (.int 42), .panic (.ptr 1 0) (.ptr 1 1), 6) = some (H, r, k)
    | n + 1 => fun H r k => some ((fun _ => []), .ret [.int (n + 1)], 3) = some (H, r, k) := by cases i <;> rfl

def drop0 : Map := fun b => if b = 1 then some (0, 0) else none

/-- A pass that removes an allocation. Cheaper is allowed, dearer is not. -/
theorem dead_alloc : Pass (· ≤ ·) source.named (guard 42).named := by
  have heap : HRel drop0 (grow (fun _ => []) 1 (.int 42)) (grow (fun _ => []) 0 (.int 42)) := by
    intro b b' a e i v hv
    by_cases h : b = 1
    · subst h; simp only [drop0, ite_true] at e; cases e
      cases i with
      | zero => cases hv; exact ⟨_, rfl, rfl⟩
      | succ i => simp [grow] at hv
    · simp [drop0, h] at e
  have empty : HRel drop0 (fun _ => []) (fun _ => []) := fun _ _ _ _ _ _ h => by simp at h
  have p : ∀ o, VRel drop0 (.ptr 1 o) (.ptr 0 o) := fun o => ⟨0, 0, rfl, by simp⟩
  constructor
  · intro i H r k h
    rw [guard_eval] at h; rw [source_eval]
    cases i <;> cases h
    · exact ⟨_, _, _, drop0, rfl, heap, ⟨p 0, p 1⟩, by decide⟩
    · exact ⟨_, _, _, drop0, rfl, empty, .cons rfl .nil, by decide⟩
  · intro i H r k h
    rw [source_eval] at h; rw [guard_eval]
    cases i <;> cases h
    · exact ⟨_, _, _, drop0, rfl, heap, ⟨p 0, p 1⟩, by decide⟩
    · exact ⟨_, _, _, drop0, rfl, empty, .cons rfl .nil, by decide⟩

theorem guard_safe (msg i) : ∃ H r k, (guard msg).named i H r k := by
  rw [guard_eval]; cases i <;> exact ⟨_, _, _, rfl⟩

/-- **End to end**: source, allocation-removing pass, machine. -/
theorem end_to_end : Compiled (· ≤ ·) source.named (guard 42).raw :=
  Compiled.after (g := Eq) (fun e h => e ▸ h) dead_alloc (compiled _ (guard_safe 42))

theorem source_shows {i H r k} (h : source.named i H r k) : r.shows H (meant i) := by
  rw [source_eval] at h
  cases i <;> cases h
  · refine ⟨1, 0, rfl, rfl, fun i d h => ?_⟩
    cases i with
    | zero => cases h; rfl
    | succ i => simp at h
  · rfl

/-- What a deployer gets, in any memory: the exact panic word. No map appears. -/
theorem deployer {i m o k} (run : (guard 42).raw i m o k) : ∀ d, o.reads m d ↔ d = meant i :=
  end_to_end.content (fun _ _ _ => source_shows) run

/-! ## 8. Refusals -/

/-- What `typed-family` says: the outcome is fixed up to one free address. -/
def Family (T : Raw Nat) : Prop := ∀ i m o k, T i m o k →
  (i = 0 ∧ ∃ p, o = .panic p (p + 1)) ∨ (i ≠ 0 ∧ o = .ret [i])

theorem wrong_family : Family (guard 43).raw := by
  intro i m o k run
  cases run with
  | zero z run =>
    cases run with | lit run => cases run with | new p run => cases run with | push _ run =>
    cases run; exact .inl ⟨z, p, by simp [set]⟩
  | some z run => cases run; exact .inr ⟨z, rfl⟩

/-- **The wrong message is refused** at every cost relation, though `typed-family` accepts it. -/
theorem wrong_refused (fine) : ¬ Compiled fine source.named (guard 43).raw := by
  intro c
  obtain ⟨m, o, ι, run, p, h, _⟩ := honest (guard 43) (i := 0) (by rw [guard_eval])
  have a := (c.content (fun _ _ _ => source_shows) run (meant 0)).mpr rfl
  have b : o.reads m (.panicked [43]) := adequate p h ⟨0, 0, rfl, rfl, fun i d h => by
    cases i with
    | zero => cases h; rfl
    | succ i => simp at h⟩
  cases reads_unique a b

/-! ## 9. Limits of the relation -/

/-- Two arrays `[5]`. -/
def two : Code := .lit 1 5 (.new 2 3 (.push 3 1 3 (.new 4 5 (.push 5 1 5 (.ret [2, 4])))))
/-- One array `[5]`, returned twice. -/
def one : Code := .lit 1 5 (.new 2 3 (.push 3 1 3 (.ret [2, 2])))

/-- **A bijection is false.** A correct program has an accepted run whose placement cannot be injective. -/
theorem no_bijection : Compiled Eq two.named two.raw ∧ ∃ m o k, two.raw 0 m o k ∧
    ¬ ∃ H r j ι, two.named 0 H r j ∧ Place ι H m ∧ ResRel (Enc ι) r o ∧ ∀ b c a, ι b = some a → ι c = some a → b = c := by
  refine ⟨compiled _ fun i => ⟨_, _, _, rfl⟩, fun _ => 5, .ret [1, 1], _,
    .lit (.new 1 (.push rfl (.new 1 (.push rfl .ret)))), ?_⟩
  rintro ⟨H, r, j, ι, s, _, h, inj⟩
  cases s
  cases h with | cons h t => cases t with | cons h' _ =>
  obtain ⟨a, e, w⟩ := h; obtain ⟨a', e', w'⟩ := h'
  have x : a = 1 := by simpa using w.symm
  have y : a' = 1 := by simpa using w'.symm
  subst x; subst y
  exact absurd (inj _ _ _ e e') (by decide)

/-- Sharing two equal arrays is a legal pass. -/
theorem share : ∃ δ H r j H' r' j', two.named 0 H r j ∧ one.named 0 H' r' j' ∧ HRel δ H H' ∧ ResRel (VRel δ) r r' := by
  refine ⟨fun b => if b < 2 then some (0, 0) else none, _, _, _, _, _, _, rfl, rfl, ?_, ?_⟩
  · intro b b' a e i v hv
    match b, i with
    | 0, 0 => cases e; cases hv; exact ⟨_, rfl, rfl⟩
    | 1, 0 => cases e; cases hv; exact ⟨_, rfl, rfl⟩
    | 0, i + 1 => simp [grow] at hv
    | 1, i + 1 => simp [grow] at hv
    | b + 2, _ => simp at e; omega
  · exact .cons ⟨0, 0, rfl, rfl⟩ (.cons ⟨0, 0, rfl, rfl⟩ .nil)

/-- **Copying is refused although it is correct**: both results still read `[5]`, but one block
cannot be at two places. A content contract accepts this pass. -/
theorem copy_refused (fine) : ¬ Pass fine one.named two.named := by
  intro p
  obtain ⟨H, r, k, δ, s, _, h, _⟩ := p.reflect 0 _ _ _ rfl
  cases s
  cases h with | cons h t => cases t with | cons h' _ =>
  obtain ⟨_, _, e, w⟩ := h; obtain ⟨_, _, e', w'⟩ := h'
  cases e.symm.trans e'
  exact absurd (w.trans w'.symm) (by decide)

/-- The two programs of `copy_refused` return pointers to the same contents. -/
theorem copy_same : (∃ H k, one.named 0 H (.ret [.ptr 0 0, .ptr 0 0]) k ∧ H 0 = [.int 5]) ∧
    ∃ H k, two.named 0 H (.ret [.ptr 0 0, .ptr 1 0]) k ∧ H 0 = [.int 5] ∧ H 1 = [.int 5] :=
  ⟨⟨_, _, rfl, rfl⟩, _, _, rfl, rfl, rfl⟩

/-- **Two provers** are related through the names, not by a renaming of addresses. -/
theorem two_provers (c : Code) (safe : ∀ i, ∃ H r k, c.named i H r k) {i m m' o o' k k'}
    (a : c.raw i m o k) (b : c.raw i m' o' k') : k = k' ∧ ∃ H r ι κ,
      (Place ι H m ∧ ResRel (Enc ι) r o) ∧ Place κ H m' ∧ ResRel (Enc κ) r o' := by
  obtain ⟨H, r, j, ι, s, p, h, rfl⟩ := (compiled c safe).sound _ _ _ _ a
  obtain ⟨H', r', j', κ, s', p', h', rfl⟩ := (compiled c safe).sound _ _ _ _ b
  cases Option.some.inj (s.symm.trans s')
  exact ⟨rfl, H, r, ι, κ, ⟨p, h⟩, p', h'⟩

end Inj
#print axioms Inj.end_to_end
#print axioms Inj.deployer
#print axioms Inj.compiled
#print axioms Inj.honest
#print axioms Inj.wrong_family
#print axioms Inj.wrong_refused
#print axioms Inj.no_bijection
#print axioms Inj.share
#print axioms Inj.copy_same
#print axioms Inj.two_provers
#print axioms Inj.Pass.trans
#print axioms Inj.copy_refused
