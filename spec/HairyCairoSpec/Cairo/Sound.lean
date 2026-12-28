import HairyCairoSpec.Cairo.Check
import HairyCairoSpec.Cairo.Meaning

/-!
# A checked program is never stuck

`Program.sound` is type soundness for the concrete checker `Program.check`: no admitted run of a
checked program is stuck, in either gas mode and under every tariff. The proof has one Hoare
triple, `Meets`, one case analysis, `step_meets`, and an induction on fuel. `Program.defined`
turns the theorem into `Source.Defined`, so no program needs a proof of its own.

The theorem says nothing about termination, which `Halts.lean` treats, or about agreement with
upstream. See docs/spec/20-cairo-source-semantics.md.
-/

namespace HairyCairoSpec.Cairo

variable {α β : Type}

/-! ## Typed frames and operands -/

/-- Every slot of the frame has its type. -/
abbrev Framed (Γ : List Ty) (env : List Val) : Prop := Ty.hasAll Γ env = true

mutual
/-- An operand that has the type whenever the frame is typed. -/
def Opd.Has (Γ : List Ty) : Ty → Opd → Prop
  | t, .val v => t.has v = true
  | t, .place p => p.ty Γ = some t
  | .tup ts, .tup os => Opd.HasAll Γ ts os
  | _, .tup _ => False
/-- `Opd.Has` at each position. -/
def Opd.HasAll (Γ : List Ty) : List Ty → List Opd → Prop
  | [], [] => True
  | t :: ts, o :: os => Opd.Has Γ t o ∧ Opd.HasAll Γ ts os
  | _, _ => False
end

theorem Ty.hasAll_set {w : Val} {t : Ty} : ∀ {ts : List Ty} {vs : List Val} {k : Nat},
    Ty.hasAll ts vs = true → ts[k]? = some t → t.has w = true →
      Ty.hasAll ts (vs.set k w) = true
  | [], _, _, _, e, _ => by simp at e
  | _ :: _, [], _, h, _, _ => by simp [Ty.hasAll] at h
  | _ :: _, _ :: _, 0, h, e, hw => by
    simp only [Ty.hasAll, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e
    simp [Ty.hasAll, h.2, e ▸ hw]
  | _ :: _, _ :: _, k + 1, h, e, hw => by
    simp only [Ty.hasAll, Bool.and_eq_true] at h
    simp only [List.set_cons_succ, Ty.hasAll, h.1, Bool.true_and]
    exact Ty.hasAll_set h.2 (by simpa using e) hw

theorem Ty.hasAll_snoc {Γ : List Ty} {env : List Val} (h : Framed Γ env) {t : Ty} {v : Val}
    (hv : t.has v = true) : Framed (Γ ++ [t]) (env ++ [v]) := by
  simp [Framed, Ty.hasAll_append h, Ty.hasAll, hv]

theorem Ty.hasAll_split : ∀ {as bs : List Ty} {vs : List Val}, Ty.hasAll (as ++ bs) vs = true →
    Ty.hasAll as (vs.take as.length) = true ∧ Ty.hasAll bs (vs.drop as.length) = true
  | [], _, _, h => ⟨by simp [Ty.hasAll], by simpa using h⟩
  | _ :: _, _, [], h => by simp [Ty.hasAll] at h
  | a :: as, _, v :: vs, h => by
    simp only [List.cons_append, Ty.hasAll, Bool.and_eq_true] at h
    have ih := Ty.hasAll_split h.2
    simp [Ty.hasAll, h.1, ih.1, ih.2]

/-- Reading a typed field. -/
theorem Val.get_typed {s : Ty} : ∀ {path : List Nat} {t : Ty} {v : Val}, t.at path = some s →
    t.has v = true → ∃ w, v.get path = some w ∧ s.has w = true
  | [], _, v, e, h => by cases e; exact ⟨v, by simp [Val.get], h⟩
  | k :: ks, t, v, e, h => by
    cases t <;> simp only [Ty.at, reduceCtorEq, Option.bind_eq_some_iff] at e
    case tup ts =>
      obtain ⟨u, at', rest⟩ := e
      cases v <;> simp only [Ty.has, Bool.false_eq_true] at h
      case tup vs =>
        obtain ⟨x, found, hx⟩ := Ty.hasAll_get h at'
        obtain ⟨w, got, hw⟩ := Val.get_typed rest hx
        exact ⟨w, by simp [Val.get, found, got], hw⟩

/-- Writing a typed value to a field keeps the type. -/
theorem Val.set_typed {s : Ty} {w : Val} (hw : s.has w = true) : ∀ {path : List Nat} {t : Ty}
    {v : Val}, t.at path = some s → t.has v = true →
      ∃ v', v.set path w = some v' ∧ t.has v' = true
  | [], _, _, e, _ => by cases e; exact ⟨w, by simp [Val.set], hw⟩
  | k :: ks, t, v, e, h => by
    cases t <;> simp only [Ty.at, reduceCtorEq, Option.bind_eq_some_iff] at e
    case tup ts =>
      obtain ⟨u, at', rest⟩ := e
      cases v <;> simp only [Ty.has, Bool.false_eq_true] at h
      case tup vs =>
        obtain ⟨x, found, hx⟩ := Ty.hasAll_get h at'
        obtain ⟨y, put, hy⟩ := Val.set_typed hw rest hx
        exact ⟨.tup (vs.set k y), by simp [Val.set, found, put],
          by simpa [Ty.has] using Ty.hasAll_set h at' hy⟩

theorem Place.read_typed {Γ : List Ty} {env : List Val} {p : Place} {t : Ty} (h : Framed Γ env)
    (e : p.ty Γ = some t) : ∃ v, p.read env = some v ∧ t.has v = true := by
  simp only [Place.ty, Option.bind_eq_some_iff] at e
  obtain ⟨s, slot, path⟩ := e
  obtain ⟨x, found, hx⟩ := Ty.hasAll_get h slot
  obtain ⟨v, got, hv⟩ := Val.get_typed path hx
  exact ⟨v, by simp [Place.read, found, got], hv⟩

theorem Place.readAll_typed {Γ : List Ty} {env : List Val} (h : Framed Γ env) :
    ∀ {ps : List Place} {ts : List Ty}, ps.map (Place.ty Γ) = ts.map some →
      ∃ vs, Place.readAll env ps = some vs ∧ Ty.hasAll ts vs = true
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, e | _ :: _, [], e => by simp at e
  | p :: ps, t :: ts, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨v, r, hv⟩ := Place.read_typed h e.1
    obtain ⟨vs, rs, hvs⟩ := Place.readAll_typed h e.2
    exact ⟨v :: vs, by simp [Place.readAll, r, rs], by simp [Ty.hasAll, hv, hvs]⟩

mutual
theorem Opd.force_typed {Γ : List Ty} {env : List Val} (h : Framed Γ env) :
    ∀ {o : Opd} {t : Ty}, Opd.Has Γ t o → ∃ v, o.force env = some v ∧ t.has v = true
  | .val v, _, x => ⟨v, rfl, by simpa [Opd.Has] using x⟩
  | .place _, _, x => Place.read_typed h (by simpa [Opd.Has] using x)
  | .tup os, t, x => by
    cases t <;> simp only [Opd.Has] at x
    case tup ts =>
      obtain ⟨vs, e, hvs⟩ := Opd.forceAll_typed h x
      exact ⟨.tup vs, by simp [Opd.force, e], by simpa [Ty.has] using hvs⟩
theorem Opd.forceAll_typed {Γ : List Ty} {env : List Val} (h : Framed Γ env) :
    ∀ {os : List Opd} {ts : List Ty}, Opd.HasAll Γ ts os →
      ∃ vs, Opd.forceAll env os = some vs ∧ Ty.hasAll ts vs = true
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, x | _ :: _, [], x => by simp [Opd.HasAll] at x
  | o :: os, t :: ts, x => by
    simp only [Opd.HasAll] at x
    obtain ⟨v, e, hv⟩ := Opd.force_typed h x.1
    obtain ⟨vs, es, hvs⟩ := Opd.forceAll_typed h x.2
    exact ⟨v :: vs, by simp [Opd.forceAll, e, es], by simp [Ty.hasAll, hv, hvs]⟩
end

mutual
/-- After the last slot leaves scope, the operand has its type in the shorter frame. -/
theorem Opd.close_typed {Γ : List Ty} {s : Ty} {env : List Val} (h : Framed (Γ ++ [s]) env) :
    ∀ {o : Opd} {t : Ty}, Opd.Has (Γ ++ [s]) t o →
      ∃ o', o.close env Γ.length = some o' ∧ Opd.Has Γ t o'
  | .val v, _, x => ⟨.val v, rfl, by simpa [Opd.Has] using x⟩
  | .place p, t, x => by
    simp only [Opd.Has] at x
    by_cases low : p.slot < Γ.length
    · refine ⟨.place p, by simp [Opd.close, low], ?_⟩
      simpa [Opd.Has, Place.ty, List.getElem?_append_left low] using x
    · obtain ⟨v, r, hv⟩ := Place.read_typed h x
      exact ⟨.val v, by simp [Opd.close, low, r], by simpa [Opd.Has] using hv⟩
  | .tup os, t, x => by
    cases t <;> simp only [Opd.Has] at x
    case tup ts =>
      obtain ⟨os', e, hos⟩ := Opd.closeAll_typed h x
      exact ⟨.tup os', by simp [Opd.close, e], by simpa [Opd.Has] using hos⟩
theorem Opd.closeAll_typed {Γ : List Ty} {s : Ty} {env : List Val} (h : Framed (Γ ++ [s]) env) :
    ∀ {os : List Opd} {ts : List Ty}, Opd.HasAll (Γ ++ [s]) ts os →
      ∃ os', Opd.closeAll env Γ.length os = some os' ∧ Opd.HasAll Γ ts os'
  | [], [], _ => ⟨[], rfl, by simp [Opd.HasAll]⟩
  | [], _ :: _, x | _ :: _, [], x => by simp [Opd.HasAll] at x
  | o :: os, t :: ts, x => by
    simp only [Opd.HasAll] at x
    obtain ⟨v, e, hv⟩ := Opd.close_typed h x.1
    obtain ⟨vs, es, hvs⟩ := Opd.closeAll_typed h x.2
    exact ⟨v :: vs, by simp [Opd.closeAll, e, es], by simp [Opd.HasAll, hv, hvs]⟩
end

/-! ## A triple that excludes stuck runs -/

/-- From a frame that satisfies `pre` the computation is not stuck. A result satisfies `post` and
a jump satisfies `esc`, each with the new frame. -/
def Meets (pre : List Val → Prop) (m : M α) (post : α → List Val → Prop)
    (esc : Jump → List Val → Prop) : Prop := ∀ s, pre s.env → match m s with
  | .stuck => False
  | .ok a t => post a t.env
  | .jump j t => esc j t.env
  | .timeout | .halt .. => True

namespace Meets

variable {pre : List Val → Prop} {post : α → List Val → Prop} {esc : Jump → List Val → Prop}

theorem seq {m : M α} {k : Flow α → M β} {mid : α → List Val → Prop}
    {out : Jump → List Val → Prop} {post : β → List Val → Prop} (hm : Meets pre m mid out)
    (hk : ∀ a, Meets (mid a) (k (.val a)) post esc)
    (hj : ∀ j, Meets (out j) (k (.jump j)) post esc) : Meets pre (M.seq m k) post esc := by
  intro s h
  have x := hm s h
  simp only [M.seq]
  cases r : m s with
  | ok a t => rw [r] at x; exact hk a t x
  | jump j t => rw [r] at x; exact hj j t x
  | stuck => rw [r] at x; exact x
  | _ => trivial

theorem bind {m : M α} {k : α → M β} {mid : α → List Val → Prop} {post : β → List Val → Prop}
    (hm : Meets pre m mid esc) (hk : ∀ a, Meets (mid a) (k a) post esc) :
    Meets pre (m >>= k) post esc := hm.seq hk fun _ _ h => h

theorem pure {a : α} (h : ∀ env, pre env → post a env) : Meets pre (Pure.pure a) post esc :=
  fun s x => h s.env x

theorem jump {j : Jump} (h : ∀ env, pre env → esc j env) : Meets pre (M.jump j : M α) post esc :=
  fun s x => h s.env x

/-- A weaker postcondition. -/
theorem mono {post' : α → List Val → Prop} {m : M α} (h : Meets pre m post esc)
    (le : ∀ a env, post a env → post' a env) : Meets pre m post' esc := by
  intro s x
  have y := h s x
  cases r : m s <;> rw [r] at y
  case ok => exact le _ _ y
  all_goals exact y

/-- A fact that holds in every start frame may be used in the proof. -/
theorem given {m : M α} (h : ∀ env, pre env → Meets (fun e => e = env) m post esc) :
    Meets pre m post esc := fun s x => h s.env x s rfl

theorem getEnv {post : List Val → List Val → Prop} (h : ∀ env, pre env → post env env) :
    Meets pre getEnv post esc := fun s x => h s.env x

theorem setEnv {e : List Val} {post : Unit → List Val → Prop} (h : ∀ env, pre env → post () e) :
    Meets pre (setEnv e) post esc := fun s x => h s.env x

theorem lift {o : Option α} (h : ∀ env, pre env → ∃ a, o = some a ∧ post a env) :
    Meets pre (lift o) post esc := fun s x => by
  obtain ⟨a, rfl, y⟩ := h s.env x; exact y

theorem require {b : Bool} {post : Unit → List Val → Prop}
    (h : ∀ env, pre env → b = true ∧ post () env) : Meets pre (require b) post esc := fun s x => by
  obtain ⟨rfl, y⟩ := h s.env x; exact y

end Meets

/-! ## Typed computations -/

/-- The jump is allowed where it occurs, and its value has the type that is expected there. -/
def Jump.Has (S : Scope) : Jump → Prop
  | .brk v => ∃ t, S.loop = some t ∧ t.has v = true
  | .cont => S.loop.isSome = true
  | .ret v => S.out.has v = true

/-- The computation keeps the frame typed, and its results satisfy `Q`. -/
abbrev Keeps (S : Scope) (Γ : List Ty) (m : M α) (Q : α → Prop) : Prop :=
  Meets (Framed Γ) m (fun a env => Framed Γ env ∧ Q a) (fun j env => Framed Γ env ∧ j.Has S)

variable {S : Scope} {Γ : List Ty}

theorem Keeps.bind {m : M α} {k : α → M β} {Q : α → Prop} {R : β → Prop} (hm : Keeps S Γ m Q)
    (hk : ∀ a, Q a → Keeps S Γ (k a) R) : Keeps S Γ (m >>= k) R :=
  Meets.bind hm fun a s x => hk a x.2 s x.1

theorem Keeps.pure {a : α} {Q : α → Prop} (h : Q a) : Keeps S Γ (Pure.pure a) Q :=
  Meets.pure fun _ x => ⟨x, h⟩

theorem Keeps.jump {j : Jump} {Q : α → Prop} (h : j.Has S) : Keeps S Γ (M.jump j) Q :=
  Meets.jump fun _ x => ⟨x, h⟩

theorem Keeps.lift {o : Option α} {a : α} {Q : α → Prop} (e : o = some a) (h : Q a) :
    Keeps S Γ (Cairo.lift o) Q := Meets.lift fun _ x => ⟨a, e, x, h⟩

theorem Keeps.force {o : Opd} {t : Ty} (h : Opd.Has Γ t o) :
    Keeps S Γ (Cairo.force o) (fun v => t.has v = true) := by
  intro s x
  obtain ⟨v, e, hv⟩ := Opd.force_typed x h
  simp only [Cairo.force, Bind.bind, M.seq, Cairo.getEnv, e, Cairo.lift]
  exact ⟨x, hv⟩

theorem Keeps.value {m : M Opd} {t : Ty} (h : Keeps S Γ m (Opd.Has Γ t)) :
    Keeps S Γ (Cairo.value m) (fun v => t.has v = true) := h.bind fun _ => Keeps.force

theorem Keeps.reply {r : Reply} {t : Ty} (h : r.Typed t) :
    Keeps S Γ (Cairo.reply r) (fun v => t.has v = true) := by
  cases r with
  | value v => exact Keeps.pure h
  | panic d => exact fun _ _ => trivial
  | stuck => exact h.elim

theorem Keeps.visit {cut : Option Nat} : Keeps S Γ (Cairo.visit cut) (fun _ => True) := by
  intro s x
  by_cases e : cut = some s.visits
  · simp [Cairo.visit, e]
  · simpa [Cairo.visit, e] using x

theorem Keeps.enter {vis : M Unit} (h : Keeps S Γ vis (fun _ => True)) (b : Bool) :
    Keeps S Γ (Cairo.enter vis b) (fun _ => True) := by
  cases b
  · exact Keeps.pure trivial
  · exact h

theorem Keeps.writePlace {p : Place} {t : Ty} {v : Val} (e : p.ty Γ = some t)
    (h : t.has v = true) : Keeps S Γ (Cairo.writePlace p v) (fun _ => True) := by
  intro s x
  simp only [Place.ty, Option.bind_eq_some_iff] at e
  obtain ⟨u, slot, path⟩ := e
  obtain ⟨old, found, ho⟩ := Ty.hasAll_get x slot
  obtain ⟨new, put, hn⟩ := Val.set_typed h path ho
  simp only [Cairo.writePlace, Bind.bind, M.seq, Cairo.getEnv, found, Cairo.lift, Pure.pure, put,
    Cairo.setEnv]
  exact ⟨Ty.hasAll_set x slot hn, trivial⟩

theorem Keeps.writeAll : ∀ {ps : List Place} {ts : List Ty} {vs : List Val},
    ps.map (Place.ty Γ) = ts.map some → Ty.hasAll ts vs = true →
      Keeps S Γ (Cairo.writeAll (ps.zip vs)) (fun _ => True)
  | [], _, _, _, _ => Keeps.pure trivial
  | _ :: _, [], _, e, _ => by simp at e
  | _ :: _, _ :: _, [], _, h => by simp [Ty.hasAll] at h
  | p :: ps, t :: ts, v :: vs, e, h => by
    simp only [List.map_cons, List.cons.injEq] at e
    simp only [Ty.hasAll, Bool.and_eq_true] at h
    exact (Keeps.writePlace e.1 h.1).bind fun _ _ => Keeps.writeAll e.2 h.2

/-- A scope with one more slot. -/
theorem Keeps.inScope {s t : Ty} {v : Val} {m : M Opd} (hv : s.has v = true)
    (h : Keeps S (Γ ++ [s]) m (Opd.Has (Γ ++ [s]) t)) :
    Keeps S Γ (Cairo.inScope v m) (Opd.Has Γ t) := by
  refine Meets.given fun env x => ?_
  have len := Ty.hasAll_length x
  refine Meets.bind (mid := fun a e => a = env ∧ e = env) (Meets.getEnv fun e y => ⟨y, y⟩) ?_
  intro a
  refine Meets.given fun _ ⟨same, _⟩ => ?_
  subst same
  refine Meets.bind (mid := fun _ e => Framed (Γ ++ [s]) e)
    (Meets.setEnv fun _ _ => Ty.hasAll_snoc x hv) fun _ => ?_
  refine Meets.seq h (fun o s y => ?_) (fun j s y => ?_)
  · obtain ⟨o', e, ho⟩ := Opd.close_typed y.1 y.2
    simp only [leaveScope, Bind.bind, M.seq, Cairo.getEnv, len, e, Cairo.lift, Pure.pure,
      Cairo.setEnv]
    exact ⟨(Ty.hasAll_split y.1).1, ho⟩
  · simp only [leaveScope, Bind.bind, M.seq, Cairo.getEnv, len, Cairo.setEnv, M.jump]
    exact ⟨(Ty.hasAll_split y.1).1, y.2⟩

/-! ## Expressions -/

variable {P : Program} {ev : Expr → M Opd}

/-- Every checked expression keeps its frame typed and gives an operand of its type. -/
def Sound (P : Program) (ev : Expr → M Opd) : Prop := ∀ {S Γ e t}, S.program = P →
  Expr.ok S Γ e t = true → Keeps S Γ (ev e) (Opd.Has Γ t)

theorem Keeps.values (h : Sound P ev) (same : S.program = P) : ∀ {es : List Expr} {ts : List Ty},
    Expr.okAll S Γ es ts = true → Keeps S Γ (Cairo.values ev es) (fun vs => Ty.hasAll ts vs = true)
  | [], [], _ => Keeps.pure rfl
  | [], _ :: _, o | _ :: _, [], o => by simp [Expr.okAll] at o
  | e :: es, t :: ts, o => by
    simp only [Expr.okAll, Bool.and_eq_true] at o
    exact (h same o.1).value.bind fun v hv => (Keeps.values h same o.2).bind fun vs hvs =>
      Keeps.pure (by simp [Ty.hasAll, hv, hvs])

theorem Keeps.operands (h : Sound P ev) (same : S.program = P) :
    ∀ {es : List Expr} {ts : List Ty}, Expr.okAll S Γ es ts = true →
      Keeps S Γ (Cairo.operands ev es) (Opd.HasAll Γ ts)
  | [], [], _ => Keeps.pure (by simp [Opd.HasAll])
  | [], _ :: _, o | _ :: _, [], o => by simp [Expr.okAll] at o
  | e :: es, t :: ts, o => by
    simp only [Expr.okAll, Bool.and_eq_true] at o
    exact (h same o.1).bind fun v hv => (Keeps.operands h same o.2).bind fun vs hvs =>
      Keeps.pure (by simp [Opd.HasAll, hv, hvs])

/-- Field values with the written indices, each of the type at its index. -/
def FieldsHave (ts : List Ty) (fs : List (Nat × Val)) : Prop :=
  ∀ f ∈ fs, ∃ t, ts[f.1]? = some t ∧ t.has f.2 = true

theorem Keeps.fieldValues (h : Sound P ev) (same : S.program = P) {ts : List Ty} :
    ∀ {fs : List (Nat × Expr)}, Expr.okFields S Γ fs ts = true →
      Keeps S Γ (Cairo.fieldValues ev fs)
        (fun vs => vs.map (·.1) = fs.map (·.1) ∧ FieldsHave ts vs)
  | [], _ => Keeps.pure ⟨rfl, nofun⟩
  | (k, e) :: fs, o => by
    simp only [Expr.okFields, Bool.and_eq_true] at o
    cases at' : ts[k]? with
    | none => simp [at'] at o
    | some t =>
      simp only [at'] at o
      refine (h same o.1).value.bind fun v hv => (Keeps.fieldValues h same o.2).bind
        fun vs hvs => Keeps.pure ⟨by simp [hvs.1], fun f m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨t, at', hv⟩
      · exact hvs.2 f m

/-- Distinct indices below `n`, `n` of them, are all the indices below `n`. -/
theorem mem_of_nodup_lt : ∀ {n : Nat} {l : List Nat}, l.Nodup → l.length = n →
    (∀ x ∈ l, x < n) → ∀ k < n, k ∈ l := by
  intro n l nodup len low k hk
  apply Classical.byContradiction
  intro out
  have sub : (k :: l) ⊆ List.range n := by
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact List.mem_range.mpr hk
    · exact List.mem_range.mpr (low x m)
  have := (List.nodup_cons.mpr ⟨out, nodup⟩).length_le_of_subset sub
  simp [len] at this
  omega

theorem mapM_typed {f : Nat → Option Val} : ∀ (ts : List Ty) (a : Nat),
    (∀ j t, ts[j]? = some t → ∃ v, f (a + j) = some v ∧ t.has v = true) →
      ∃ vs, (List.range' a ts.length).mapM f = some vs ∧ Ty.hasAll ts vs = true
  | [], _, _ => ⟨[], rfl, rfl⟩
  | t :: ts, a, h => by
    obtain ⟨v, e, hv⟩ := h 0 t rfl
    obtain ⟨vs, es, hvs⟩ := mapM_typed (f := f) ts (a + 1) fun j u at' => by
      simpa [Nat.add_assoc, Nat.add_comm 1] using h (j + 1) u (by simpa using at')
    exact ⟨v :: vs, by simp_all [List.range'_succ], by simp [Ty.hasAll, hv, hvs]⟩

/-- Fields that cover the struct can be put into declaration order. -/
theorem inOrder_typed {ts : List Ty} {fs : List (Nat × Val)} (len : fs.length = ts.length)
    (nodup : (fs.map (·.1)).Nodup) (typed : FieldsHave ts fs) :
    ∃ vs, inOrder ts.length fs = some vs ∧ Ty.hasAll ts vs = true := by
  unfold inOrder
  rw [List.range_eq_range']
  refine mapM_typed ts 0 fun j t at' => ?_
  have low : ∀ x ∈ fs.map (·.1), x < ts.length := by
    intro x m
    obtain ⟨f, mem, rfl⟩ := List.mem_map.mp m
    obtain ⟨_, e, _⟩ := typed f mem
    exact (List.getElem?_eq_some_iff.mp e).1
  have here := mem_of_nodup_lt nodup (by simpa using len) low j
    (List.getElem?_eq_some_iff.mp at').1
  obtain ⟨f, m, is⟩ := List.mem_map.mp here
  cases found : fs.find? (·.1 = j) with
  | none => exact absurd is (by simpa using List.find?_eq_none.mp found f m)
  | some g =>
    have key : g.1 = j := by simpa using List.find?_some found
    obtain ⟨u, e, hu⟩ := typed g (List.mem_of_find?_eq_some found)
    rw [key, at'] at e; cases e
    exact ⟨g.2, by simp [found], hu⟩

theorem Keeps.leaveCall {d : Decl} {caller : List Val} {refs : List Place} {out : Val}
    (hc : Framed Γ caller) (hr : refs.map (Place.ty Γ) = d.refs.map some) :
    Meets (fun env => Framed (d.args ++ d.refs) env ∧ d.out.has out = true)
      (Cairo.leaveCall d caller refs out) (fun o env => Framed Γ env ∧ Opd.Has Γ d.out o)
      (fun j env => Framed Γ env ∧ j.Has S) := by
  refine Meets.given fun env ⟨x, ho⟩ => ?_
  have results := (Ty.hasAll_split x).2
  refine Meets.bind (mid := fun a _ => a = env) (Meets.getEnv fun _ y => y) fun a => ?_
  refine Meets.given fun _ same => ?_
  subst same
  refine Meets.bind (mid := fun _ _ => True)
    (Meets.require fun _ _ => ⟨by simp [ho, results], trivial⟩) fun _ => ?_
  refine Meets.bind (mid := fun _ => Framed Γ) (Meets.setEnv fun _ _ => hc) fun _ => ?_
  exact (Keeps.writeAll hr results).bind fun _ _ => Keeps.pure (by simpa [Opd.Has] using ho)

/-- A call of a checked function. -/
theorem Keeps.call (h : Sound P ev) {vis : M Unit}
    (hv : ∀ {S Γ}, Keeps S Γ vis fun _ => True) {d : Decl}
    (body : Expr.ok ⟨P, d.out, none⟩ (d.args ++ d.refs) d.body d.out = true) {vs ws : List Val}
    {caller : List Val} {refs : List Place} (hc : Framed Γ caller)
    (hr : refs.map (Place.ty Γ) = d.refs.map some)
    (ha : Ty.hasAll d.args vs = true) (hw : Ty.hasAll d.refs ws = true) :
    Keeps S Γ (do
      Cairo.enter vis d.site
      Cairo.setEnv (vs ++ ws)
      let out ← M.seq (Cairo.value (ev d.body)) returned
      Cairo.leaveCall d caller refs out) (Opd.Has Γ d.out) := by
  refine (Keeps.enter hv _).bind fun _ _ => ?_
  refine Meets.bind (mid := fun _ => Framed (d.args ++ d.refs))
    (Meets.setEnv fun _ _ => by simp [Framed, Ty.hasAll_append ha, hw]) fun _ => ?_
  refine Meets.bind
    (mid := fun out env => Framed (d.args ++ d.refs) env ∧ d.out.has out = true) ?_
    fun _ => Keeps.leaveCall hc hr
  refine Meets.seq (h (S := ⟨P, d.out, none⟩) rfl body).value (fun v => Meets.pure fun _ x => x) ?_
  intro j
  refine Meets.given fun env ⟨x, y⟩ => ?_
  cases j with
  | ret v => exact Meets.pure fun _ e => e ▸ ⟨x, y⟩
  | brk v => obtain ⟨_, e, _⟩ := y; cases e
  | cont => cases y

theorem okArms_get : ∀ {arms : List Expr} {ts : List Ty} {t s : Ty} {k : Nat},
    Expr.okArms S Γ arms ts t = true → ts[k]? = some s →
      ∃ a, arms[k]? = some a ∧ Expr.ok S (Γ ++ [s]) a t = true
  | [], [], _, _, _, _, e => by simp at e
  | [], _ :: _, _, _, _, o, _ | _ :: _, [], _, _, _, o, _ => by simp [Expr.okArms] at o
  | a :: _, _ :: _, _, _, 0, o, e => by
    simp only [Expr.okArms, Bool.and_eq_true] at o
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e
    exact ⟨a, rfl, e ▸ o.1⟩
  | _ :: _, _ :: _, _, _, k + 1, o, e => by
    simp only [Expr.okArms, Bool.and_eq_true] at o
    simpa using okArms_get o.2 (by simpa using e)

/-- Every function body has its declared type. -/
def Program.Bodies (P : Program) : Prop := ∀ (f : Nat) (d : Decl), P[f]? = some d →
  Expr.ok ⟨P, d.out, none⟩ (d.args ++ d.refs) d.body d.out = true

/-- One layer is sound if what it calls is. This is the only case analysis of the proof. -/
theorem step_sound (bodies : P.Bodies) {vis : M Unit}
    (hv : ∀ {S Γ}, Keeps S Γ vis fun _ => True) (h : Sound P ev) : Sound P (step P vis ev) := by
  intro S Γ e t same o
  cases e with
  | lit v => exact Keeps.pure (by simpa [Opd.Has, Expr.ok] using o)
  | place p => exact Keeps.pure (by simpa [Opd.Has, Expr.ok] using o)
  | tuple es =>
    cases t <;> simp only [Expr.ok, Bool.false_eq_true] at o
    exact (Keeps.operands h same o).bind fun _ x => Keeps.pure (by simpa [Opd.Has] using x)
  | struct fs =>
    cases t <;> simp only [Expr.ok, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at o
    obtain ⟨⟨len, nodup⟩, o⟩ := o
    refine (Keeps.fieldValues h same o).bind fun vs ⟨keys, x⟩ => ?_
    have size : vs.length = fs.length := by simpa using congrArg List.length keys
    obtain ⟨ws, e, y⟩ := inOrder_typed (size.trans len) (keys ▸ nodup) x
    exact (Keeps.lift (Q := fun ws => Ty.hasAll _ ws = true) (len ▸ e) y).bind fun _ z =>
      Keeps.pure (by simpa [Opd.Has, Ty.has] using z)
  | prim p es =>
    simp only [Expr.ok] at o
    cases sig : p.sig with
    | none => simp [sig] at o
    | some r =>
      obtain ⟨ts, out⟩ := r
      simp only [sig, Bool.and_eq_true, decide_eq_true_eq] at o
      obtain ⟨rfl, o⟩ := o
      exact (Keeps.values h same o).bind fun _ x => (Keeps.reply (p.sound sig x)).bind
        fun _ y => Keeps.pure (by simpa [Opd.Has] using y)
  | call f as rs =>
    simp only [Expr.ok, same] at o
    cases found : P[f]? with
    | none => simp [found] at o
    | some d =>
      simp only [found, Bool.and_eq_true, decide_eq_true_eq] at o
      obtain ⟨⟨rfl, refs⟩, o⟩ := o
      refine (Keeps.lift (Q := (· = d)) found rfl).bind fun _ e => ?_
      subst e
      refine (Keeps.values h same o).bind fun vs hvs => ?_
      refine Meets.given fun env x => ?_
      refine Meets.bind (mid := fun a e => a = env ∧ e = env)
        (Meets.getEnv fun _ y => ⟨y, y⟩) fun a => ?_
      refine Meets.given fun _ ⟨e, e'⟩ => ?_
      subst e e'
      obtain ⟨ws, read, hws⟩ := Place.readAll_typed x refs
      refine Meets.bind (mid := fun b e => b = ws ∧ Framed Γ e)
        (Meets.lift fun _ y => ⟨ws, read, rfl, y.symm ▸ x⟩) fun b => ?_
      refine Meets.given fun _ ⟨e, y⟩ => ?_
      subst e
      refine Meets.bind (mid := fun _ => Framed Γ)
        (Meets.require fun _ z => ⟨by simp [hvs, hws], z ▸ y⟩) fun _ => ?_
      exact Keeps.call h hv (bodies f _ found) x refs hvs hws
  | mat ts e arms =>
    simp only [Expr.ok, Bool.and_eq_true] at o
    refine (h same o.1).value.bind fun v hv => ?_
    obtain ⟨k, w, s, rfl, at', hw⟩ := Ty.has_enm hv
    obtain ⟨a, found, oa⟩ := okArms_get o.2 at'
    refine (Keeps.lift (Q := (· = a)) found rfl).bind fun _ e => ?_
    subst e
    exact (Keeps.inScope hw (h same oa)).value.bind fun _ x =>
      Keeps.pure (by simpa [Opd.Has] using x)
  | letE s e b =>
    simp only [Expr.ok, Bool.and_eq_true] at o
    exact (h same o.1).value.bind fun _ hv => Keeps.inScope hv (h same o.2)
  | seq s a b =>
    simp only [Expr.ok, Bool.and_eq_true] at o
    exact (h same o.1).bind fun _ _ => h same o.2
  | assign p e =>
    simp only [Expr.ok, Bool.and_eq_true, decide_eq_true_eq] at o
    obtain ⟨rfl, o⟩ := o
    cases ty : p.ty Γ with
    | none => simp [ty] at o
    | some s =>
      simp only [ty] at o
      exact (h same o).value.bind fun _ hv => (Keeps.writePlace ty hv).bind fun _ _ =>
        Keeps.pure (by simp [Opd.Has, Ty.has, Ty.hasAll])
  | loop s b =>
    have whole := o
    simp only [Expr.ok, Bool.and_eq_true, decide_eq_true_eq] at o
    obtain ⟨rfl, o⟩ := o
    refine hv.bind fun _ _ => ?_
    refine Meets.seq (h (S := { S with loop := some s }) same o)
      (fun _ s x => h same whole s x.1) fun j => ?_
    refine Meets.given fun env ⟨x, y⟩ => ?_
    cases j with
    | brk v =>
      obtain ⟨u, e, hu⟩ := y
      cases e
      exact Meets.pure fun _ e => ⟨e ▸ x, by simpa [Opd.Has] using hu⟩
    | cont => exact fun s e => h same whole s (e ▸ x)
    | ret v => exact Meets.jump fun _ e => ⟨e ▸ x, y⟩
  | brk e =>
    simp only [Expr.ok] at o
    cases l : S.loop with
    | none => simp [l] at o
    | some s =>
      simp only [l] at o
      exact (h same o).value.bind fun v hv => Keeps.jump ⟨s, l, hv⟩
  | cont => exact Keeps.jump (by simpa [Expr.ok, Jump.Has] using o)
  | ret e =>
    simp only [Expr.ok] at o
    exact (h same o).value.bind fun v hv => Keeps.jump hv

/-- The interpreter is sound at every fuel. -/
theorem eval_sound (bodies : P.Bodies) (cut : Option Nat) : ∀ n, Sound P (eval P cut n)
  | 0 => fun _ _ _ _ => trivial
  | n + 1 => step_sound bodies Keeps.visit (eval_sound bodies cut n)

/-! ## Programs -/

theorem Program.bodies_of_check (h : P.check = true) : P.Bodies := by
  intro f d found
  have low := (List.getElem?_eq_some_iff.mp found).1
  simp only [Program.check, Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.1 f (List.mem_range.mpr low)
  simp only [found, Decl.ok, Bool.and_eq_true] at this
  exact this.1

/-- The literals of a request are typed arguments. -/
theorem okAll_lits : ∀ {ts : List Ty} {vs : List Val}, Ty.hasAll ts vs = true →
    Expr.okAll S Γ (vs.map .lit) ts = true
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [Ty.hasAll] at h
  | _ :: _, _ :: _, h => by
    simp only [Ty.hasAll, Bool.and_eq_true] at h
    simp [Expr.okAll, Expr.ok, h.1, okAll_lits h.2]

/-- The slots of the start frame have the types of the `ref` parameters. -/
theorem slots_typed : ∀ (ts pre : List Ty),
    (Place.slots pre.length ts.length).map (Place.ty (pre ++ ts)) = ts.map some
  | [], _ => rfl
  | t :: ts, pre => by
    have rest := slots_typed ts (pre ++ [t])
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add] at rest
    simp [Place.slots, Place.ty, Ty.at, rest]

/-- **Type soundness.** No admitted run of a checked program is stuck. This holds in both gas
modes and under every tariff, because no premise mentions how a run ends. -/
theorem Program.sound (check : P.check = true) {m : Mode} {i : Invocation}
    (admitted : P.admits m i = true) (τ : Tariff) : ¬ Behaves P τ i none := by
  intro b
  cases b with
  | done n _ _ e =>
  unfold Program.admits at admitted
  cases found : P[i.entry]? with
  | none => simp [found] at admitted
  | some d =>
    simp only [found, Bool.and_eq_true] at admitted
    obtain ⟨⟨⟨_, args⟩, refs⟩, _⟩ := admitted
    have slots := slots_typed d.refs []
    simp only [List.nil_append, List.length_nil, ← Ty.hasAll_length refs] at slots
    -- The caller has no loop and an empty result type, so no jump can leave the call.
    have ok : Expr.ok ⟨P, .never, none⟩ d.refs
        (.call i.entry (i.args.map .lit) (Place.slots 0 i.refs.length)) d.out = true := by
      simp [Expr.ok, found, slots, okAll_lits args]
    have run := eval_sound (bodies_of_check check) (τ.cut i) n rfl ok ⟨i.refs, 0⟩ refs
    unfold exec at e
    cases r : eval P (τ.cut i) n (.call i.entry (i.args.map .lit)
        (Place.slots 0 i.refs.length)) ⟨i.refs, 0⟩ with
    | timeout => rw [r] at e; cases e
    | stuck => rw [r] at run; exact run
    | halt h v => rw [r] at e; cases h <;> simp [Res.ending?] at e
    | ok o s =>
      rw [r] at e run
      obtain ⟨v, f, _⟩ := Opd.force_typed run.1 run.2
      simp [Res.ending?, f] at e
    | jump j s =>
      rw [r] at run
      cases j with
      | brk v => obtain ⟨_, l, _⟩ := run.2; cases l
      | cont => cases run.2
      | ret v => exact absurd run.2 (by simp [Jump.Has, Ty.never_empty])

/-- A checked program is defined over its whole input domain, given one admitted input. -/
theorem Program.defined (check : P.check = true) {m : Mode} {i : Invocation}
    (one : P.admits m i = true) (τ : Tariff) : Source.Defined (P.meaning m τ) P :=
  Program.defined_iff.mpr ⟨⟨⟨i, one⟩⟩, fun j => Program.sound check j.2 _⟩

end HairyCairoSpec.Cairo
