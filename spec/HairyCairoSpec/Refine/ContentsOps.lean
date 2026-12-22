import HairyCairoSpec.Refine.ContentsFlow
import HairyCairoSpec.Refine.ContentsScalars

/-! # Operations, built from the declared types

Every definition below takes type ids and returns an `Op`: the rule of one Sierra
operation at these types, with a proof that only a stated limit can stop it. It
returns `none` if the declarations do not have the shape that the rule needs. The
result types may come from anywhere, because they are compared with the
declarations here.

`Op.calc` turns every scalar operation of `Refine/ContentsScalars.lean` into an
`Op`. The others are the operations on snapshots, structs, enums, boxes, nullable
pointers, arrays, gas and locals.
-/

namespace HairyCairoSpec.Refine.Contents

open HairyCairoSpec.Sierra HairyCairoSpec.Refine.WriteOnce

variable {D : Decls} {cap : Nat} {W : View} {v : AVal} {t u w : Nat} {c : Value} {ts us : List Nat} {nz : Bool}

/-! ## The form of a value at a type -/

theorem Reads.is_num {lo hi : Int} {fits : hi - lo ≤ PRIME} (h : Reads W v t c)
    (n : W.decls.node t = some ⟨nz, .num lo hi fits⟩) : ∃ x, v = .num x := by
  cases v <;> simp [Reads, n] at h ⊢

theorem Reads.is_used (h : Reads W v t c) (n : W.decls.node t = some ⟨nz, .cursor⟩) : ∃ k, v = .used k := by
  cases v <;> simp [Reads, n] at h ⊢

theorem Reads.is_struct (h : Reads W v t c) (n : W.decls.node t = some ⟨nz, .struct ts⟩) :
    ∃ vs, v = .struct vs ∧ vs.length = ts.length := by
  cases v with
  | struct vs => exact ⟨vs, rfl, by obtain ⟨_, _, _, _, r⟩ := (Reads.struct_iff n).mp h; exact r.lengths.1⟩
  | _ => simp [Reads, n] at h

theorem Reads.is_variant {few : ts.length ≤ 2 ^ 30} (h : Reads W v t c) (n : W.decls.node t = some ⟨nz, .enum ts few⟩) :
    ∃ k x, v = .variant k x ∧ k < ts.length := by
  cases v with
  | variant k x =>
    simp only [Reads, n, Option.some.injEq, Node.mk.injEq, Shape.enum.injEq] at h
    obtain ⟨_, _, _, _, _, ⟨_, rfl⟩, _, _, at_, _⟩ := h
    exact ⟨k, x, rfl, (List.getElem?_eq_some_iff.mp at_).1⟩
  | _ => simp [Reads, n] at h

theorem Reads.is_box (h : Reads W v t c) (n : W.decls.node t = some ⟨nz, .box u⟩) : ∃ x, v = .box x := by
  cases v <;> simp [Reads, n] at h ⊢

theorem Reads.is_arr (h : Reads W v t c) (n : W.decls.node t = some ⟨nz, .arr u⟩) : ∃ vs, v = .arr vs := by
  cases v <;> simp [Reads, n] at h ⊢

theorem Reads.is_words {rs : List (Int × Int)} {s : Bool} {fits : ∀ r ∈ rs, r.2 - r.1 ≤ PRIME} (h : Reads W v t c)
    (n : W.decls.node t = some ⟨nz, .words rs s fits⟩) : ∃ xs, v = .words xs := by
  cases v <;> simp [Reads, n] at h ⊢

theorem Reads.is_nullable (h : Reads W v t c) (n : W.decls.node t = some ⟨nz, .nullable u⟩) :
    v = .null ∨ ∃ x, v = .full x := by
  cases v <;> simp [Reads, n] at h ⊢

variable {as : List TVal} {vals : List Value}

theorem one_type (h : as.map Prod.fst = [t]) : ∃ v, as = [(t, v)] := by
  match as, h with
  | [(_, v)], h => cases h; exact ⟨v, rfl⟩

theorem two_types (h : as.map Prod.fst = [t, u]) : ∃ v w, as = [(t, v), (u, w)] := by
  match as, h with
  | [(_, v), (_, w)], h => cases h; exact ⟨v, w, rfl⟩

/-- The first value of a list with declared types. -/
theorem Carries.head {a : TVal} (h : Carries W (a :: as) vals) : ∃ g, Reads W a.2 a.1 g ∧ ∃ rest, Carries W as rest := by
  obtain ⟨g, rest, _, one, more⟩ := h.cons_left
  exact ⟨g, one, rest, more⟩

/-! ## Types that hold integers -/

/-- The range of a plain one-cell number. -/
def cellOf (D : Decls) (t : Nat) : Option (Int × Int) :=
  match D.node t with
  | some ⟨false, .num lo hi _⟩ => if D.size t = 1 then some (lo, hi) else none
  | _ => none

/-- The integers a type holds, if it holds nothing else. -/
def layOf (D : Decls) (t : Nat) : Option Lay :=
  match D.node t with
  | some ⟨nz, .num lo hi _⟩ => if D.size t = 1 then some ⟨[(lo, hi)], nz, false⟩ else none
  | some ⟨nz, .words rs s _⟩ => if D.size t = rs.length then some ⟨rs, nz, s⟩ else none
  | some ⟨nz, .struct ts⟩ => (ts.mapM (cellOf D)).bind fun rs => if D.size t = rs.length then some ⟨rs, nz, false⟩ else none
  | _ => none

/-- The integer of a number. -/
def numOf : AVal → Int
  | .num x => x
  | _ => 0

/-- The integers of a value. -/
def ints : AVal → List Int
  | .num x => [x]
  | .words xs => xs
  | .struct vs => vs.map numOf
  | _ => []

/-- The value of a type with these integers. -/
def dec (D : Decls) (t : Nat) (xs : List Int) : AVal :=
  match D.node t with
  | some ⟨_, .num ..⟩ => .num (xs.headD 0)
  | some ⟨_, .words ..⟩ => .words xs
  | _ => .struct (xs.map .num)

private theorem enc_nonzero {xs : List Int} : (∃ y ∈ enc xs, y ≠ 0) ↔ ∃ x ∈ xs, Felt.ofInt x ≠ 0 := by
  constructor
  · rintro ⟨_, m, ne⟩
    obtain ⟨x, m', rfl⟩ := List.mem_map.mp m
    exact ⟨x, m', ne⟩
  · exact fun ⟨x, m, ne⟩ => ⟨_, List.mem_map_of_mem m, ne⟩

theorem InRanges.length : ∀ {rs : List (Int × Int)} {xs : List Int}, InRanges rs xs → xs.length = rs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [InRanges.length h.2]

private theorem members_read : ∀ {ts : List Nat} {rs : List (Int × Int)} {vs : List AVal} {gs : List Value},
    ts.mapM (cellOf W.decls) = some rs → Shown W vs ts gs →
      gs.flatten = enc (vs.map numOf) ∧ InRanges rs (vs.map numOf)
  | [], _, [], _, e, h => by
    cases e
    simp only [Shown] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, trivial⟩
  | [], _, _ :: _, _, _, h => by simp [Shown] at h
  | _ :: _, _, [], _, _, h => by simp [Shown] at h
  | t :: ts, rs, v :: vs, _, e, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨r, hr, rest, hrest, rfl⟩ := e
    simp only [Shown] at h
    obtain ⟨_, _, g, gs, ⟨⟩, rfl, one, all⟩ := h
    unfold cellOf at hr
    split at hr
    case h_2 => cases hr
    next node =>
    split at hr <;> cases hr
    obtain ⟨x, rfl⟩ := one.is_num node
    obtain ⟨_, _, rfl, l, r⟩ := (Reads.num_iff node).mp one
    obtain ⟨eq, rng⟩ := members_read hrest all
    exact ⟨by simp [enc, numOf, eq], ⟨l, r⟩, rng⟩

/-- The cells of a type of integers are its integers, in range. -/
theorem flat_read {l : Lay} (e : layOf W.decls t = some l) (h : Reads W v t c) : c = enc (ints v) ∧ l.Has (ints v) := by
  unfold layOf at e
  split at e
  · next node =>
    split at e <;> cases e
    obtain ⟨x, rfl⟩ := h.is_num node
    obtain ⟨_, z, rfl, l, r⟩ := (Reads.num_iff node).mp h
    exact ⟨rfl, ⟨⟨l, r⟩, trivial⟩, fun n => enc_nonzero.mp (z n), fun _ => trivial⟩
  · next node =>
    split at e <;> cases e
    obtain ⟨xs, rfl⟩ := h.is_words node
    simp only [Reads, node, Option.some.injEq, Node.mk.injEq, Shape.words.injEq] at h
    obtain ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, _, z, rfl, r, s⟩ := h
    exact ⟨rfl, r, fun n => enc_nonzero.mp (z n), s⟩
  · next node =>
    obtain ⟨rs, all, e⟩ := Option.bind_eq_some_iff.mp e
    split at e <;> cases e
    obtain ⟨vs, rfl, _⟩ := h.is_struct node
    obtain ⟨_, z, gs, rfl, shown⟩ := (Reads.struct_iff node).mp h
    obtain ⟨eq, r⟩ := members_read all shown
    exact ⟨eq, r, fun n => enc_nonzero.mp (eq ▸ z n), by simp⟩
  · cases e

private theorem members_show : ∀ {ts : List Nat} {rs : List (Int × Int)} {xs : List Int},
    ts.mapM (cellOf W.decls) = some rs → InRanges rs xs → Shown W (xs.map .num) ts (xs.map fun x => [Felt.ofInt x])
  | [], _, [], _, _ => .nil
  | [], _, _ :: _, e, h => by cases e; exact h.elim
  | t :: ts, rs, xs, e, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨r, hr, rest, hrest, rfl⟩ := e
    cases xs with
    | nil => exact h.elim
    | cons x xs =>
      unfold cellOf at hr
      split at hr
      case h_2 => cases hr
      next node =>
      split at hr <;> cases hr
      next size =>
      exact Shown.cons_iff.mpr ⟨(Reads.num_iff node).mpr ⟨size.symm, by simp, rfl, h.1⟩, members_show hrest h.2⟩

private theorem enc_flatten : ∀ xs : List Int, enc xs = (xs.map fun x => [Felt.ofInt x]).flatten
  | [] => rfl
  | x :: xs => by rw [List.map_cons, List.flatten_cons, ← enc_flatten xs]; rfl

/-- Integers in range are a value of the type. -/
theorem flat_show {l : Lay} {xs : List Int} (e : layOf W.decls t = some l) (h : l.Has xs) :
    Reads W (dec W.decls t xs) t (enc xs) := by
  unfold layOf at e
  unfold dec
  split at e
  · next node =>
    split at e <;> cases e
    next size =>
    rw [node]
    match xs, h.1 with
    | [x], r => exact (Reads.num_iff node).mpr ⟨size.symm, fun n => enc_nonzero.mpr (h.2.1 n), rfl, r.1⟩
  · next node =>
    split at e <;> cases e
    next size =>
    rw [node]
    simp only [Reads, node, Option.some.injEq, Node.mk.injEq, Shape.words.injEq]
    exact ⟨_, _, _, by assumption, ⟨rfl, rfl, rfl⟩, by simp [size, h.1.length], fun n => enc_nonzero.mpr (h.2.1 n), trivial, h.1, h.2.2⟩
  · next node =>
    obtain ⟨rs, all, e⟩ := Option.bind_eq_some_iff.mp e
    split at e <;> cases e
    next size =>
    rw [node]
    exact (Reads.struct_iff node).mpr ⟨by simp [size, h.1.length], fun n => enc_nonzero.mpr (h.2.1 n), _, enc_flatten xs,
      members_show all h.1⟩
  · cases e

private theorem fits_read : ∀ {ts : List Nat} {ls : List Lay} {as : List TVal} {gs : List Value},
    ts.mapM (layOf W.decls) = some ls → as.map Prod.fst = ts → Carries W as gs →
      gs = (as.map fun a => ints a.2).map enc ∧ Fits ls (as.map fun a => ints a.2)
  | [], _, [], _, e, _, h => by cases e; cases h.nil_left; exact ⟨rfl, trivial⟩
  | _ :: _, _, a :: as, _, e, tys, h => by
    cases tys
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨l, hl, rest, hrest, rfl⟩ := e
    obtain ⟨g, gs, rfl, one, all⟩ := h.cons_left
    obtain ⟨rfl, has⟩ := flat_read hl one
    obtain ⟨eq, fits⟩ := fits_read hrest rfl all
    exact ⟨by rw [eq]; rfl, has, fits⟩

/-- Results of the declared types. -/
def decs (D : Decls) (ts : List Nat) (xss : List (List Int)) : List TVal := ts.zipWith (fun t xs => (t, dec D t xs)) xss

private theorem fits_show : ∀ {ts : List Nat} {ls : List Lay} {xss : List (List Int)},
    ts.mapM (layOf W.decls) = some ls → Fits ls xss →
      Carries W (decs W.decls ts xss) (xss.map enc) ∧ (decs W.decls ts xss).map Prod.fst = ts
  | [], _, [], _, _ => ⟨.nil, rfl⟩
  | [], _, _ :: _, e, h => by cases e; exact h.elim
  | t :: ts, _, xss, e, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨l, hl, rest, hrest, rfl⟩ := e
    obtain ⟨xs, more, rfl, has, fits⟩ := h.cons
    obtain ⟨c, tys⟩ := fits_show hrest fits
    exact ⟨Carries.cons_iff.mpr ⟨flat_show hl has, c⟩, by simp only [decs, List.zipWith_cons_cons, List.map_cons]; rw [← decs, tys]⟩

/-! ## Scalar operations -/

/-- A builtin pointer type. -/
def Cursor (D : Decls) (t : Nat) : Prop := D.node t = some ⟨false, .cursor⟩ ∧ D.size t = 1

/-- Decided on the declaration. -/
def isCursor (D : Decls) (t : Nat) : Bool :=
  (match D.node t with | some ⟨false, .cursor⟩ => true | _ => false) && D.size t == 1

theorem isCursor_iff (h : isCursor D t = true) : Cursor D t := by
  unfold isCursor at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨?_, h.2⟩
  have h := h.1
  split at h
  · assumption
  · cases h

theorem advance_by {k n : Nat} (node : W.decls.node t = some ⟨false, .cursor⟩) (h : Reads W (.used n) t c)
    (small : n + k ≤ W.cap) : ∃ p, c = [p] ∧ Reads W (.used (n + k)) t [p + Felt.ofNat' k] := by
  obtain ⟨len, _, p, start, rfl, _⟩ := (Reads.used_iff node).mp h
  exact ⟨_, rfl, (Reads.used_iff node).mpr ⟨len, by simp, p, start, by rw [ofNat'_add, Felt.add_assoc'], small⟩⟩

/-- The step of a scalar operation without a builtin pointer. -/
def pureF (D : Decls) {sem : LibfuncSem} (o : Calc sem) (ts : List Nat) (us : List (List Nat)) : Step := fun as =>
  if as.map Prod.fst = ts then
    let out := o.run (as.map fun a => ints a.2)
    some (out.1, decs D (us.getD out.1 []) out.2.2)
  else none

/-- The step of a scalar operation that moves a builtin pointer. -/
def checkedF (D : Decls) (cap : Nat) {sem : LibfuncSem} (o : Calc sem) (r : Nat) (ts : List Nat) (us : List (List Nat)) :
    Step
  | (s, .used n) :: as =>
    if s = r ∧ as.map Prod.fst = ts then
      let out := o.run (as.map fun a => ints a.2)
      if n + out.2.1 ≤ cap then some (out.1, (r, .used (n + out.2.1)) :: decs D (us.getD out.1 []) out.2.2) else none
    else none
  | _ => none

/-- The pointer would leave the segment. -/
def checkedLim (cap : Nat) {sem : LibfuncSem} (o : Calc sem) : List TVal → Bool
  | (_, .used n) :: as => cap < n + (o.run (as.map fun a => ints a.2)).2.1
  | _ => false

private theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
    ∀ {i : Nat} {y : β}, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ f x = some y
  | [], _, e, _, _, h => by cases e; simp at h
  | x :: xs, ys, e, i, y, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨z, hz, zs, hzs, rfl⟩ := e
    cases i with
    | zero => cases h; exact ⟨x, rfl, hz⟩
    | succ i => simpa using mapM_get hzs (by simpa using h)

private theorem results {sem : LibfuncSem} {o : Calc sem} {us : List (List Nat)}
    (hout : us.mapM (·.mapM (layOf W.decls)) = some o.outs) {xss : List (List Int)} (fits : Fits o.ins xss) :
    us[(o.run xss).1]? = some (us.getD (o.run xss).1 []) ∧
    Carries W (decs W.decls (us.getD (o.run xss).1 []) (o.run xss).2.2) ((o.run xss).2.2.map enc) ∧
      (decs W.decls (us.getD (o.run xss).1 []) (o.run xss).2.2).map Prod.fst = us.getD (o.run xss).1 [] := by
  obtain ⟨ls, at_, good⟩ := (o.ok xss fits).1
  obtain ⟨ts, at', e⟩ := mapM_get hout at_
  have same : us.getD (o.run xss).1 [] = ts := by simp [List.getD, at']
  rw [same]
  exact ⟨at', fits_show e good⟩

/-- **A scalar operation at declared types.** `r` is the type of the builtin pointer, if there is one. -/
def Op.calc (D : Decls) (cap : Nat) {sem : LibfuncSem} (o : Calc sem) (r : Nat) (ts : List Nat) (us : List (List Nat)) :
    Option (Op D cap fun _ => sem) :=
  if h : ts.mapM (layOf D) = some o.ins ∧ us.mapM (·.mapM (layOf D)) = some o.outs then
    if rc : o.rc = false then some {
      ins := ts
      outs := us
      f := pureF D o ts us
      lim := fun _ => false
      rule := by
        intro hold H start ok vals as shown b bs e
        unfold pureF at e
        split at e
        case isFalse => cases e
        next tys =>
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨rfl, fits⟩ := fits_read (W := Frame.view ⟨D, cap, hold⟩ start H) h.1 tys shown
        obtain ⟨pre, rel⟩ := (o.ok _ fits).2 0
        simp only [entry, exit, rc, Bool.false_eq_true, ite_false] at pre rel
        refine ⟨pre, fun b' outs h' => ?_⟩
        obtain ⟨rfl, rfl⟩ := rel _ _ h'
        exact ⟨rfl, (results (W := Frame.view ⟨D, cap, hold⟩ start H) h.2 fits).2.1⟩
      shape := by
        intro W as vals b bs hD hc shown tys e
        subst hD
        simp only [pureF, tys, ite_true, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨-, fits⟩ := fits_read h.1 tys shown
        obtain ⟨at_, -, same⟩ := results h.2 fits
        rw [same]
        exact at_
      total := by
        intro W as vals hD hc shown tys lim
        simp [pureF, tys] }
    else if cur : isCursor D r = true then some {
      ins := r :: ts
      outs := us.map (r :: ·)
      f := checkedF D cap o r ts us
      lim := checkedLim cap o
      rule := by
        intro hold H start ok vals as shown b bs e
        unfold checkedF at e
        split at e
        case h_2 => cases e
        next s n as =>
        split at e
        case isFalse => cases e
        next tys =>
        obtain ⟨rfl, tys⟩ := tys
        simp only at e
        split at e
        case isFalse => cases e
        next small =>
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨g, gs, rfl, one, rest⟩ := shown.cons_left
        obtain ⟨p, rfl, next⟩ := advance_by (W := Frame.view ⟨D, cap, hold⟩ start H) (isCursor_iff cur).1 one small
        obtain ⟨rfl, fits⟩ := fits_read (W := Frame.view ⟨D, cap, hold⟩ start H) h.1 tys rest
        obtain ⟨pre, rel⟩ := (o.ok _ fits).2 p
        simp only [entry, exit, rc, ite_true] at pre rel
        refine ⟨pre, fun b' outs h' => ?_⟩
        obtain ⟨rfl, rfl⟩ := rel _ _ h'
        exact ⟨rfl, Carries.cons_iff.mpr ⟨next, (results (W := Frame.view ⟨D, cap, hold⟩ start H) h.2 fits).2.1⟩⟩
      shape := by
        intro W as vals b bs hD hc shown tys e
        subst hD
        unfold checkedF at e
        split at e
        case h_2 => cases e
        next s n as =>
        split at e
        case isFalse => cases e
        next tys =>
        simp only at e
        split at e
        case isFalse => cases e
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨g, gs, rfl, one, rest⟩ := shown.cons_left
        obtain ⟨-, fits⟩ := fits_read h.1 tys.2 rest
        obtain ⟨at_, -, same⟩ := results h.2 fits
        rw [List.map_cons, same, List.getElem?_map, at_]
        rfl
      total := by
        intro W as vals hD hc shown tys lim
        subst hD
        match as, tys with
        | (_, v) :: as, tys =>
          simp only [List.map_cons, List.cons.injEq] at tys
          obtain ⟨rfl, same⟩ := tys
          obtain ⟨g, one, _⟩ := shown.head
          obtain ⟨n, rfl⟩ := one.is_used (isCursor_iff cur).1
          simp only [checkedLim, decide_eq_false_iff_not, Nat.not_lt] at lim
          simp [checkedF, same, lim] }
    else none
  else none

end HairyCairoSpec.Refine.Contents
