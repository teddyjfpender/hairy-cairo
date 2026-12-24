import HairyCairoSpec.Cairo.Eval

/-!
# Laws of the evaluator

`Closed.step` is the only case analysis over the language. A relation between runs that respects
`M.seq`, and that holds for computations without a gas site, holds for one layer. Three instances
give the main facts: more fuel never changes an answer (`eval_mono`), the language satisfies its
own equation without fuel (`den_unfold`), and gas can stop a run but never change its result
(`eval_cut`).
-/

namespace HairyCairoSpec.Cairo

variable {α β : Type}

/-! ## Computations without a gas site -/

/-- The computation ends and passes no gas site, and so it cannot run out of gas. -/
def Quiet (m : M α) : Prop := ∀ s, match m s with
  | .timeout => False
  | .stuck => True
  | .halt h n => h ≠ .outOfGas ∧ n = s.visits
  | .jump _ t | .ok _ t => t.visits = s.visits

namespace Quiet

theorem seq {m : M α} {k : Flow α → M β} (hm : Quiet m) (hk : ∀ x, Quiet (k x)) :
    Quiet (M.seq m k) := by
  intro s
  have a := hm s
  simp only [M.seq]
  cases r : m s with
  | ok x t => rw [r] at a; have b := hk (.val x) t; simp only at a; rw [a] at b; exact b
  | jump x t => rw [r] at a; have b := hk (.jump x) t; simp only at a; rw [a] at b; exact b
  | _ => rw [r] at a; exact a

theorem pure (a : α) : Quiet (Pure.pure a : M α) := fun _ => rfl
theorem jump (j : Jump) : Quiet (M.jump j : M α) := fun _ => rfl
theorem stuck : Quiet (Cairo.stuck : M α) := fun _ => trivial
theorem panic (d : List Felt) : Quiet (Cairo.panic d : M α) := fun _ => ⟨nofun, rfl⟩
theorem getEnv : Quiet Cairo.getEnv := fun _ => rfl
theorem setEnv (e : List Val) : Quiet (Cairo.setEnv e) := fun _ => rfl
theorem lift : (o : Option α) → Quiet (Cairo.lift o)
  | some a => .pure a
  | none => .stuck
theorem require (b : Bool) : Quiet (Cairo.require b) := by
  cases b
  · exact .stuck
  · exact .pure _
theorem reply : (r : Reply) → Quiet (Cairo.reply r)
  | .value v => .pure v
  | .panic d => .panic d
  | .stuck => .stuck
theorem bind {m : M α} {k : α → M β} (hm : Quiet m) (hk : ∀ x, Quiet (k x)) :
    Quiet (m >>= k) := hm.seq fun
  | .val a => hk a
  | .jump j => .jump j
theorem force (o : Opd) : Quiet (Cairo.force o) := getEnv.bind fun _ => .lift _
theorem writePlace (p : Place) (v : Val) : Quiet (Cairo.writePlace p v) :=
  getEnv.bind fun _ => (Quiet.lift _).bind fun _ => (Quiet.lift _).bind fun _ => .setEnv _
theorem writeAll : ∀ l, Quiet (Cairo.writeAll l)
  | [] => .pure _
  | _ :: r => bind (.writePlace _ _) fun _ => writeAll r
theorem leaveScope (n : Nat) : (f : Flow Opd) → Quiet (Cairo.leaveScope n f)
  | .val _ => getEnv.bind fun _ => (Quiet.lift _).bind fun _ => (Quiet.setEnv _).bind fun _ =>
      .pure _
  | .jump _ => getEnv.bind fun _ => (Quiet.setEnv _).bind fun _ => .jump _
theorem returned : (f : Flow Val) → Quiet (Cairo.returned f)
  | .val _ | .jump (.ret _) => .pure _
  | .jump (.brk _) | .jump .cont => .stuck
theorem leaveCall (d : Decl) (c : List Val) (rs : List Place) (v : Val) :
    Quiet (Cairo.leaveCall d c rs v) :=
  getEnv.bind fun _ => (Quiet.require _).bind fun _ => (Quiet.setEnv _).bind fun _ =>
    (Quiet.writeAll _).bind fun _ => .pure _

end Quiet

/-! ## The one case analysis -/

variable {ι : Type} {R : ∀ {α : Type}, (ι → M α) → Prop}

/-- A predicate on families of computations that `step` cannot break. -/
structure Closed (ι : Type) (R : ∀ {α : Type}, (ι → M α) → Prop) : Prop where
  /-- It holds for one computation without a gas site. -/
  const : ∀ {α} {m : M α}, Quiet m → R fun _ => m
  /-- It respects sequencing. -/
  seq : ∀ {α β} (m : ι → M α) (k : ι → Flow α → M β), R m → (∀ x, R fun i => k i x) →
    R fun i => M.seq (m i) (k i)

namespace Closed

theorem bind (h : Closed ι R) {m : ι → M α} {k : ι → α → M β} (hm : R m)
    (hk : ∀ x, R fun i => k i x) : R fun i => m i >>= k i :=
  h.seq m (fun i => fun | .val a => k i a | .jump j => M.jump j) hm fun
    | .val a => hk a
    | .jump _ => h.const (.jump _)

/-- `Closed.bind` when the first computation is the same in the whole family. -/
theorem after (h : Closed ι R) {m : M α} {k : ι → α → M β} (hm : Quiet m)
    (hk : ∀ x, R fun i => k i x) : R fun i => m >>= k i := h.bind (h.const hm) hk

/-- `Closed.bind` when the rest is the same in the whole family. -/
theorem andThen (h : Closed ι R) {m : ι → M α} {k : α → M β} (hm : R m)
    (hk : ∀ x, Quiet (k x)) : R fun i => m i >>= k := h.bind hm fun x => h.const (hk x)

theorem value (h : Closed ι R) {m : ι → M Opd} (hm : R m) : R fun i => value (m i) :=
  h.andThen hm fun _ => .force _

variable {ev : ι → Expr → M Opd}

theorem values (h : Closed ι R) (hev : ∀ e, R fun i => ev i e) :
    ∀ es, R fun i => values (ev i) es
  | [] => h.const (.pure _)
  | e :: es => h.bind (h.value (hev e)) fun _ => h.andThen (h.values hev es) fun _ => .pure _

theorem operands (h : Closed ι R) (hev : ∀ e, R fun i => ev i e) :
    ∀ es, R fun i => operands (ev i) es
  | [] => h.const (.pure _)
  | e :: es => h.bind (hev e) fun _ => h.andThen (h.operands hev es) fun _ => .pure _

theorem fieldValues (h : Closed ι R) (hev : ∀ e, R fun i => ev i e) :
    ∀ fs, R fun i => fieldValues (ev i) fs
  | [] => h.const (.pure _)
  | (_, e) :: fs =>
      h.bind (h.value (hev e)) fun _ => h.andThen (h.fieldValues hev fs) fun _ => .pure _

theorem inScope (h : Closed ι R) {m : ι → M Opd} (v : Val) (hm : R m) :
    R fun i => inScope v (m i) :=
  h.after .getEnv fun _ => h.after (.setEnv _) fun _ =>
    h.seq _ _ hm fun x => h.const (.leaveScope _ x)

theorem enter (h : Closed ι R) {vis : ι → M Unit} (hv : R vis) (b : Bool) :
    R fun i => enter (vis i) b := by
  cases b
  · exact h.const (.pure _)
  · exact hv

/-- One layer keeps the predicate. -/
theorem step (h : Closed ι R) (P : Program) {vis : ι → M Unit} (hv : R vis)
    (hev : ∀ e, R fun i => ev i e) : ∀ e, R fun i => step P (vis i) (ev i) e
  | .lit _ | .place _ => h.const (.pure _)
  | .cont => h.const (.jump _)
  | .tuple es => h.andThen (h.operands hev es) fun _ => .pure _
  | .struct fs => h.andThen (h.fieldValues hev fs) fun _ => (Quiet.lift _).bind fun _ => .pure _
  | .prim _ es => h.andThen (h.values hev es) fun _ => (Quiet.reply _).bind fun _ => .pure _
  | .call _ as rs =>
      h.after (.lift _) fun d => h.bind (h.values hev as) fun _ => h.after .getEnv fun c =>
        h.after (.lift _) fun _ => h.after (.require _) fun _ =>
          h.bind (h.enter hv d.site) fun _ =>
            h.after (.setEnv _) fun _ =>
              h.bind (h.seq _ _ (h.value (hev _)) fun x => h.const (.returned x)) fun out =>
                h.const (.leaveCall d c rs out)
  | .mat _ e _ => h.bind (h.value (hev e)) fun
      | .enm _ v => h.after (.lift _) fun a =>
          h.andThen (h.value (h.inScope v (hev a))) fun _ => .pure _
      | .felt _ | .int _ _ | .tup _ | .arr _ => h.const .stuck
  | .letE _ e b => h.bind (h.value (hev e)) fun v => h.inScope v (hev b)
  | .seq _ a b => h.bind (hev a) fun _ => hev b
  | .assign _ e =>
      h.andThen (h.value (hev e)) fun _ => (Quiet.writePlace _ _).bind fun _ => .pure _
  | .loop _ b => h.bind hv fun _ => h.seq _ _ (hev b) fun
      | .val _ | .jump .cont => hev _
      | .jump (.brk _) => h.const (.pure _)
      | .jump (.ret _) => h.const (.jump _)
  | .brk e => h.andThen (h.value (hev e)) fun _ => .jump _
  | .ret e => h.andThen (h.value (hev e)) fun _ => .jump _

end Closed

/-! ## More fuel never changes an answer -/

/-- `false` is the run with less fuel. -/
theorem below_closed : Closed Bool fun m => ∀ s, m false s = .timeout ∨ m false s = m true s where
  const _ _ := .inr rfl
  seq m k hm hk s := by
    simp only [M.seq]
    rcases hm s with h | h
    · left; rw [h]
    · rw [h]
      cases m true s with
      | ok a t => exact hk _ t
      | jump j t => exact hk _ t
      | _ => exact .inr rfl

variable {P : Program} {cut : Option Nat} {n m : Nat} {e : Expr} {s : St}

theorem eval_succ (P : Program) (cut : Option Nat) : ∀ n e s,
    eval P cut n e s = .timeout ∨ eval P cut n e s = eval P cut (n + 1) e s
  | 0, _, _ => .inl rfl
  | n + 1, e, s =>
    let ev : Bool → Expr → M Opd := fun b => if b then eval P cut (n + 1) else eval P cut n
    have hev : ∀ e s, ev false e s = .timeout ∨ ev false e s = ev true e s :=
      fun e s => eval_succ P cut n e s
    below_closed.step P (vis := fun _ => visit cut) (ev := ev) (fun _ => .inr rfl) hev e s

/-- An answer stays the same with any larger fuel. -/
theorem eval_mono (h : eval P cut n e s ≠ .timeout) (le : n ≤ m) :
    eval P cut m e s = eval P cut n e s := by
  induction le with
  | refl => rfl
  | @step m _ ih =>
    rcases eval_succ P cut m e s with t | t
    · exact absurd (ih ▸ t) h
    · exact t ▸ ih

/-- Two answers of one run agree, whatever the two amounts of fuel. -/
theorem eval_agree (h : eval P cut n e s ≠ .timeout) (h' : eval P cut m e s ≠ .timeout) :
    eval P cut n e s = eval P cut m e s :=
  (eval_mono h (Nat.le_max_left n m)).symm.trans (eval_mono h' (Nat.le_max_right n m))

/-! ## The language without fuel -/

open Classical in
/-- The limit of `eval`. Here `timeout` means that the run does not end. -/
noncomputable def den (P : Program) (cut : Option Nat) (e : Expr) : M Opd := fun s =>
  if h : ∃ n, eval P cut n e s ≠ .timeout then eval P cut h.choose e s else .timeout

theorem den_limit (P : Program) (cut : Option Nat) (e : Expr) (s : St) :
    ∃ N, ∀ n, N ≤ n → eval P cut n e s = den P cut e s := by
  by_cases h : ∃ n, eval P cut n e s ≠ .timeout
  · exact ⟨h.choose, fun n le => by
      simp only [den, h, dite_true]; exact eval_mono h.choose_spec le⟩
  · exact ⟨0, fun n _ => by
      simp only [den, h, dite_false]; exact Classical.not_not.mp (not_exists.mp h n)⟩

/-- An answer at some fuel is the limit. -/
theorem den_of_eval {r : Res Opd} (h : eval P cut n e s = r) (nt : r ≠ .timeout) :
    den P cut e s = r := by
  obtain ⟨N, hN⟩ := den_limit P cut e s
  have := eval_mono (h ▸ nt) (Nat.le_max_left n N)
  rw [← hN _ (Nat.le_max_right n N), this, h]

/-- `none` is the limit, and `some n` the run with fuel `n`. -/
theorem limit_closed : Closed (Option Nat) fun m =>
    ∀ s, ∃ N, ∀ n, N ≤ n → m (some n) s = m none s where
  const _ _ := ⟨0, fun _ _ => rfl⟩
  seq m k hm hk s := by
    obtain ⟨N, hN⟩ := hm s
    cases r : m none s with
    | ok a t =>
      obtain ⟨K, hK⟩ := hk (.val a) t
      exact ⟨max N K, fun n h => by simp only [M.seq, hN n (by omega), r, hK n (by omega)]⟩
    | jump j t =>
      obtain ⟨K, hK⟩ := hk (.jump j) t
      exact ⟨max N K, fun n h => by simp only [M.seq, hN n (by omega), r, hK n (by omega)]⟩
    | _ => exact ⟨N, fun n h => by simp only [M.seq, hN n h, r]⟩

/-- The defining equation of the language, without fuel. Proofs about loops and recursion
use it. -/
theorem den_unfold (P : Program) (cut : Option Nat) (e : Expr) :
    den P cut e = step P (visit cut) (den P cut) e := by
  funext s
  obtain ⟨N, hN⟩ := den_limit P cut e s
  obtain ⟨K, hK⟩ := limit_closed.step P (vis := fun _ => visit cut)
    (ev := fun | none => den P cut | some n => eval P cut n) (fun _ => ⟨0, fun _ _ => rfl⟩)
    (fun e s => den_limit P cut e s) e s
  exact (hN (max N K + 1) (by omega)).symm.trans (hK (max N K) (by omega))

/-! ## Gas can only stop a run -/

/-- The gas sites passed at the end, if the run ended. -/
def Res.visits : Res α → Option Nat
  | .halt _ n => some n
  | .jump _ s | .ok _ s => some s.visits
  | _ => none

theorem Quiet.visits {m : M α} (q : Quiet m) {s : St} {v : Nat} (h : (m s).visits = some v) :
    v = s.visits := by
  have q := q s
  cases r : m s <;> rw [r] at q h <;> simp only [Res.visits, Option.some.injEq, reduceCtorEq] at q h
  · exact h ▸ q.2
  · exact h ▸ q
  · exact h ▸ q

theorem Quiet.no_gas {m : M α} (q : Quiet m) (s : St) (v : Nat) : m s ≠ .halt .outOfGas v := by
  intro r
  have q := q s
  rw [r] at q
  exact q.1 rfl

/-- `false` is cut at `k`, and `true` is never cut. The two agree if the uncut run passes at most
`k` sites. If it ends after more than `k`, the cut run is out of gas. -/
def CutRel (k : Nat) {α : Type} (m : Bool → M α) : Prop := ∀ s : St,
  (∀ v, (m true s).visits = some v → s.visits ≤ v) ∧
  (∀ v, m true s ≠ .halt .outOfGas v) ∧
  (s.visits ≤ k →
    (m false s = m true s ∧ ∀ v, (m true s).visits = some v → v ≤ k) ∨
    ((∃ v, m false s = .halt .outOfGas v) ∧ ∀ v, (m true s).visits = some v → k < v))

/-- The rest of a sequence, from the state after a first part that did not stop. -/
theorem cut_rest {k : Nat} {s t : St} {x y : Res α} {f g : M β}
    (st : s.visits ≤ t.visits)
    (first : (x = y ∧ t.visits ≤ k) ∨ ((∃ v, x = .halt .outOfGas v) ∧ k < t.visits))
    (rest : (∀ v, (f t).visits = some v → t.visits ≤ v) ∧
      (∀ v, f t ≠ .halt .outOfGas v) ∧
      (t.visits ≤ k → (g t = f t ∧ ∀ v, (f t).visits = some v → v ≤ k) ∨
        ((∃ v, g t = .halt .outOfGas v) ∧ ∀ v, (f t).visits = some v → k < v)))
    {z : Res β} (same : x = y → z = g t)
    (out : ∀ v, x = .halt .outOfGas v → z = .halt .outOfGas v) :
    (∀ v, (f t).visits = some v → s.visits ≤ v) ∧ (∀ v, f t ≠ .halt .outOfGas v) ∧
      ((z = f t ∧ ∀ v, (f t).visits = some v → v ≤ k) ∨
        ((∃ v, z = .halt .outOfGas v) ∧ ∀ v, (f t).visits = some v → k < v)) := by
  obtain ⟨mono, no, cut⟩ := rest
  refine ⟨fun v h => Nat.le_trans st (mono v h), no, ?_⟩
  rcases first with ⟨e, b⟩ | ⟨⟨v, e⟩, b⟩
  · rw [same e]; exact cut b
  · exact .inr ⟨⟨v, out v e⟩, fun v h => Nat.lt_of_lt_of_le b (mono v h)⟩

theorem cut_seq {k : Nat} {m : Bool → M α} {f : Bool → Flow α → M β} (hm : CutRel k m)
    (hf : ∀ x, CutRel k fun b => f b x) : CutRel k fun b => M.seq (m b) (f b) := by
  intro s
  obtain ⟨mono, no, cut⟩ := hm s
  simp only [M.seq]
  cases r : m true s with
  | timeout | stuck =>
    refine ⟨fun _ h => by simp [Res.visits] at h, nofun, fun le => ?_⟩
    rcases cut le with ⟨e, _⟩ | ⟨⟨v, e⟩, _⟩
    · exact .inl ⟨by simp [e, r], fun _ h => by simp [Res.visits] at h⟩
    · exact .inr ⟨⟨v, by simp [e]⟩, fun _ h => by simp [Res.visits] at h⟩
  | halt h n =>
    rw [r] at mono no cut
    refine ⟨mono, fun v e => no v (by cases e; rfl), fun le => ?_⟩
    rcases cut le with ⟨e, b⟩ | ⟨⟨v, e⟩, b⟩
    · exact .inl ⟨by simp [e], b⟩
    · exact .inr ⟨⟨v, by simp [e]⟩, b⟩
  | ok a t =>
    rw [r] at mono cut
    have rest := hf (.val a) t
    refine ⟨fun v h => Nat.le_trans (mono _ rfl) (rest.1 v h), rest.2.1, fun le => ?_⟩
    exact (cut_rest (mono _ rfl) ((cut le).imp (.imp_right (· _ rfl)) (.imp_right (· _ rfl))) rest
      (fun e => by simp [e]) (fun v e => by simp [e])).2.2
  | jump a t =>
    rw [r] at mono cut
    have rest := hf (.jump a) t
    refine ⟨fun v h => Nat.le_trans (mono _ rfl) (rest.1 v h), rest.2.1, fun le => ?_⟩
    exact (cut_rest (mono _ rfl) ((cut le).imp (.imp_right (· _ rfl)) (.imp_right (· _ rfl))) rest
      (fun e => by simp [e]) (fun v e => by simp [e])).2.2

theorem cut_visit (k : Nat) : CutRel k fun b => visit (if b then none else some k) := by
  intro s
  refine ⟨fun v h => ?_, nofun, fun le => ?_⟩
  · simp [visit, Res.visits] at h; omega
  · by_cases e : k = s.visits
    · right; simp [visit, Res.visits, e]
    · left; simp [visit, Res.visits, e]; omega

theorem cut_closed (k : Nat) : Closed Bool (CutRel k) where
  const q s := ⟨fun _ h => Nat.le_of_eq (q.visits h).symm, q.no_gas s,
    fun le => .inl ⟨rfl, fun _ h => q.visits h ▸ le⟩⟩
  seq _ _ := cut_seq

theorem eval_cut (P : Program) (k : Nat) : ∀ n e,
    CutRel k fun b => eval P (if b then none else some k) n e
  | 0, _ => fun _ => by simp [eval, Res.visits]
  | n + 1, e => by
    have := (cut_closed k).step P (vis := fun b => visit (if b then none else some k))
      (ev := fun b => eval P (if b then none else some k) n) (cut_visit k) (eval_cut P k n) e
    exact this

end HairyCairoSpec.Cairo
