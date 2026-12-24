import HairyCairoChecker.Same.Meaning

/-! # One numbering for the declarations of two programs

`Table` gives equal declarations one number, across both programs. `Table.libs_sound` shows that a
number stands for the term that `Meaning.spelled` gives, so the renumbered programs mean what the
original ones do. Nothing here is searched: the numbering is checked by its construction. -/

namespace HairyCairoChecker.Same

open Lean (Json)
open HairyCairoChecker.V1
open HairyCairoSpec.Improve

/-- An argument of a declaration in the table. -/
inductive Slot where
  /-- An earlier entry of the table. -/
  | ref (n : Nat)
  /-- A number. -/
  | value (n : Int)
  /-- The name of a user type. -/
  | user
deriving BEq, DecidableEq, Hashable, Repr

/-- Declarations by number. -/
structure Table where
  /-- The generic name and the arguments. -/
  rows : Array (String × List Slot) := #[]
  /-- The same spelled out. -/
  terms : Array Term := #[]
  /-- Where a row is. Not trusted: `add` looks at the row. -/
  index : Std.HashMap (String × List Slot) Nat := {}

namespace Table

/-- The term of an argument. -/
def slot (terms : Array Term) : Slot → Option Term
  | .ref n => terms[n]?
  | .value n => some (.value n)
  | .user => some .user

/-- Each term spells its row out. -/
def Right (t : Table) : Prop := t.rows.size = t.terms.size ∧ ∀ (k : Nat) (row : String × List Slot),
  t.rows[k]? = some row → ∃ ts, row.2.mapM (slot t.terms) = some ts ∧
    t.terms[k]? = some (.decl row.1 ts)

/-- `u` has the entries of `t`. -/
def Grows (t u : Table) : Prop := ∀ (k : Nat) (x : Term), t.terms[k]? = some x → u.terms[k]? = some x

theorem Grows.refl (t : Table) : Grows t t := fun _ _ => id
theorem Grows.trans {t u v : Table} (h : Grows t u) (g : Grows u v) : Grows t v :=
  fun k x e => g k x (h k x e)

theorem right_empty : Right {} := ⟨rfl, by intro k row h; simp at h⟩

private theorem mapM_grows {f g : Slot → Option Term} (h : ∀ s x, f s = some x → g s = some x) :
    ∀ {ss : List Slot} {ts : List Term}, ss.mapM f = some ts → ss.mapM g = some ts
  | [], _, e => e
  | s :: ss, ts, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e ⊢
    obtain ⟨a, ha, bs, hb, e⟩ := e
    exact ⟨a, h _ _ ha, bs, mapM_grows h hb, e⟩

theorem Grows.slots {t u : Table} (h : Grows t u) {ss : List Slot} {ts : List Term}
    (e : ss.mapM (slot t.terms) = some ts) : ss.mapM (slot u.terms) = some ts :=
  mapM_grows (fun s x e => by
    cases s with
    | ref n => exact h n x e
    | _ => exact e) e

/-- The number of a declaration, new or old. `none` if an argument has no entry. -/
def add (t : Table) (row : String × List Slot) : Option (Table × Nat) :=
  let fresh : Option (Table × Nat) := (row.2.mapM (slot t.terms)).map fun ts =>
    (⟨t.rows.push row, t.terms.push (.decl row.1 ts), t.index.insert row t.rows.size⟩, t.rows.size)
  match t.index[row]? with
  | some k => if t.rows[k]? = some row then some (t, k) else fresh
  | none => fresh

theorem add_sound {t u : Table} {row : String × List Slot} {k : Nat} (h : t.add row = some (u, k))
    (r : Right t) : Right u ∧ Grows t u ∧
      ∃ ts, row.2.mapM (slot t.terms) = some ts ∧ u.terms[k]? = some (.decl row.1 ts) := by
  have new (h : ((row.2.mapM (slot t.terms)).map fun ts => ((⟨t.rows.push row,
      t.terms.push (.decl row.1 ts), t.index.insert row t.rows.size⟩ : Table), t.rows.size)) =
        some (u, k)) : Right u ∧ Grows t u ∧
      ∃ ts, row.2.mapM (slot t.terms) = some ts ∧ u.terms[k]? = some (.decl row.1 ts) := by
    obtain ⟨ts, hts, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    have grows : Grows t ⟨t.rows.push row, t.terms.push (.decl row.1 ts),
        t.index.insert row t.rows.size⟩ := by
      intro j x e
      have lt := (Array.getElem?_eq_some_iff.mp e).1
      simp only [Array.getElem?_push, show j ≠ t.terms.size by omega, ite_false, e]
    refine ⟨⟨by simp [r.1], fun j row' e => ?_⟩, grows, ts, hts, by simp [r.1]⟩
    simp only [Array.getElem?_push] at e
    split at e
    · rename_i eq
      cases e
      exact ⟨ts, grows.slots hts, by simp [eq, r.1]⟩
    · obtain ⟨ts', a, b⟩ := r.2 j row' e
      exact ⟨ts', grows.slots a, grows j _ b⟩
  unfold add at h
  split at h
  · split at h
    · rename_i at_
      cases h
      obtain ⟨ts, a, b⟩ := r.2 _ _ at_
      exact ⟨r, .refl t, ts, a, b⟩
    · exact new h
  · exact new h

/-! ## The types of a program -/

/-- An argument as an entry, where `ids` numbers the types of the program. -/
def argument (ids : Std.HashMap Nat Nat) (j : Json) : Option Slot :=
  match typeArg j with
  | some t => ids[t]?.map .ref
  | none => match valueArg j with
    | some n => some (.value n)
    | none => if (j.getObjVal? "UserType").isOk then some .user else none

/-- The number of a declaration of the program. -/
def enter (t : Table) (ids : Std.HashMap Nat Nat) (d : V1.Decl) : Option (Table × Nat) :=
  (d.args.mapM (argument ids)).bind fun ss => t.add (d.generic, ss)

/-- `ids` numbers what `names` spells out. -/
def Numbers (t : Table) (ids : Std.HashMap Nat Nat) (names : Nat → Option Term) : Prop :=
  ∀ i, (ids[i]?).bind (fun k : Nat => t.terms[k]?) = names i ∧ ∀ k, ids[i]? = some k → k < t.terms.size

theorem Numbers.grows {t u : Table} {ids : Std.HashMap Nat Nat} {names : Nat → Option Term}
    (h : t.Numbers ids names) (g : Grows t u) : u.Numbers ids names := by
  intro i
  obtain ⟨a, b⟩ := h i
  cases e : ids[i]? with
  | none => rw [e] at a; exact ⟨a, nofun⟩
  | some k =>
    have lt := b k e
    have at_ : t.terms[k]? = some t.terms[k] := Array.getElem?_eq_getElem lt
    rw [e, Option.bind_some, at_] at a
    refine ⟨by rw [Option.bind_some, g _ _ at_, a], fun j eq => ?_⟩
    cases eq
    exact (Array.getElem?_eq_some_iff.mp (g _ _ at_)).1

private theorem argument_sound {t : Table} {ids : Std.HashMap Nat Nat} {names : Nat → Option Term}
    (h : t.Numbers ids names) (j : Json) :
    (argument ids j).bind (slot t.terms) = Same.argument names j := by
  unfold argument Same.argument
  cases typeArg j with
  | some i =>
    simp only
    rw [← (h i).1]
    cases ids[i]? <;> rfl
  | none =>
    cases valueArg j with
    | some n => rfl
    | none => simp only; split <;> rfl

private theorem argument_bound {t : Table} {ids : Std.HashMap Nat Nat} {names : Nat → Option Term}
    (h : t.Numbers ids names) {j : Json} {s : Slot} (e : argument ids j = some s) :
    ∃ x, slot t.terms s = some x := by
  unfold argument at e
  split at e
  · rename_i i _
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨_, Array.getElem?_eq_getElem ((h i).2 k hk)⟩
  · split at e
    · cases e; exact ⟨_, rfl⟩
    · split at e <;> cases e; exact ⟨_, rfl⟩

private theorem arguments_sound {t : Table} {ids : Std.HashMap Nat Nat} {names : Nat → Option Term}
    (h : t.Numbers ids names) : ∀ js : List Json,
    (js.mapM (argument ids)).bind (·.mapM (slot t.terms)) = js.mapM (Same.argument names) ∧
      ∀ ss, js.mapM (argument ids) = some ss → ∃ ts, ss.mapM (slot t.terms) = some ts
  | [] => ⟨rfl, fun _ e => by cases e; exact ⟨_, rfl⟩⟩
  | j :: js => by
    obtain ⟨a, b⟩ := arguments_sound h js
    have c := argument_sound h j
    constructor
    · simp only [List.mapM_cons, Option.bind_eq_bind, ← a, ← c]
      cases hj : argument ids j with
      | none => rfl
      | some s =>
        obtain ⟨x, hx⟩ := argument_bound h hj
        cases hs : js.mapM (argument ids) with
        | none => simp [hx]
        | some ss =>
          obtain ⟨ts, ht⟩ := b ss hs
          simp [hx, ht]
    · intro ss e
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨s, hs, ss', hs', e⟩ := e
      cases e
      obtain ⟨x, hx⟩ := argument_bound h hs
      obtain ⟨ts, ht⟩ := b ss' hs'
      exact ⟨x :: ts, by simp [hx, ht]⟩

/-- The entry of a declaration spells the declaration out. A declaration without an entry has no
term either. -/
theorem enter_sound {t : Table} {ids : Std.HashMap Nat Nat} {names : Nat → Option Term}
    (r : Right t) (h : t.Numbers ids names) (d : V1.Decl) : match t.enter ids d with
      | some (u, k) => Right u ∧ Grows t u ∧ ∃ x, u.terms[k]? = some x ∧ spell names d = some x
      | none => spell names d = none := by
  obtain ⟨a, b⟩ := arguments_sound h d.args
  unfold spell
  rw [← a]
  split
  · rename_i u k e
    obtain ⟨ss, hs, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨r', g, ts, ht, at_⟩ := add_sound e r
    exact ⟨r', g, _, at_, by rw [hs, Option.bind_some, ht]; rfl⟩
  · rename_i e
    unfold enter at e
    cases hs : d.args.mapM (argument ids) with
    | none => rfl
    | some ss =>
      rw [hs, Option.bind_some] at e
      obtain ⟨ts, ht⟩ := b ss hs
      unfold add at e
      simp only at e ht
      rw [ht] at e
      split at e
      · split at e <;> cases e
      · cases e

/-- Enter all types. -/
def types (t : Table) (ids : Std.HashMap Nat Nat) : List (Nat × V1.Decl) →
    Except String (Table × Std.HashMap Nat Nat)
  | [] => .ok (t, ids)
  | (i, d) :: ds =>
    if ids.contains i then .error "OBL-SAME: repeated type declaration" else
    match t.enter ids d with
    | some (u, k) => types u (ids.insert i k) ds
    | none => types t ids ds

theorem types_sound : ∀ {ds : List (Nat × V1.Decl)} {t u : Table} {ids ids' : Std.HashMap Nat Nat}
    {names : Nat → Option Term}, t.types ids ds = .ok (u, ids') → Right t → t.Numbers ids names →
      Right u ∧ Grows t u ∧ u.Numbers ids' (spellTypes names ds)
  | [], t, u, ids, ids', names, h, r, n => by cases h; exact ⟨r, .refl _, n⟩
  | (i, d) :: ds, t, u, ids, ids', names, h, r, n => by
    unfold types at h
    split at h
    · cases h
    · rename_i no
      have none_ : ids[i]? = none := by simpa using no
      have e := enter_sound r n d
      split at h
      · rename_i v k hv
        rw [hv] at e
        obtain ⟨r', g, x, at_, sp⟩ := e
        have n' : v.Numbers (ids.insert i k) fun j => if j = i then spell names d else names j := by
          intro j
          rw [Std.HashMap.getElem?_insert]
          by_cases eq : j = i
          · subst eq
            simp only [beq_self_eq_true, ite_true, Option.bind_some, at_, sp, true_and]
            intro k' e; cases e
            exact (Array.getElem?_eq_some_iff.mp at_).1
          · have : (i == j) = false := by simpa using fun e => eq e.symm
            simp only [this, Bool.false_eq_true, ite_false, eq]
            exact n.grows g j
        obtain ⟨a, b, c⟩ := types_sound h r' n'
        exact ⟨a, g.trans b, c⟩
      · rename_i hv
        rw [hv] at e
        have n' : t.Numbers ids fun j => if j = i then spell names d else names j := by
          intro j
          by_cases eq : j = i
          · subst eq
            simp only [none_, ite_true, e]
            exact ⟨rfl, nofun⟩
          · simp only [eq, ite_false]; exact n j
        have := types_sound h r n'
        exact this

/-! ## The libfuncs of a program -/

/-- Enter all libfuncs. The first declaration of a number counts. -/
def libs (t : Table) (ids : Std.HashMap Nat Nat) : List (Nat × V1.Decl) →
    Table × Std.HashMap Nat Nat
  | [] => (t, {})
  | (i, d) :: ds =>
    match t.enter ids d with
    | some (u, k) => let (v, more) := libs u ids ds; (v, more.insert i k)
    | none => let (v, more) := libs t ids ds; (v, more.erase i)

theorem libs_sound {ids : Std.HashMap Nat Nat} {names : Nat → Option Term} :
    ∀ {ds : List (Nat × V1.Decl)} {t : Table}, Right t → t.Numbers ids names →
      Right (t.libs ids ds).1 ∧ Grows t (t.libs ids ds).1 ∧
        (t.libs ids ds).1.Numbers (t.libs ids ds).2 fun i => ds.lookup i >>= spell names
  | [], t, r, _ => ⟨r, .refl _, fun i => by simp [libs]⟩
  | (i, d) :: ds, t, r, n => by
    have e := enter_sound r n d
    unfold libs
    split
    · rename_i u k hu
      rw [hu] at e
      obtain ⟨r', g, x, at_, sp⟩ := e
      obtain ⟨a, b, c⟩ := libs_sound (ds := ds) r' (n.grows g)
      refine ⟨a, g.trans b, fun j => ?_⟩
      have at' := b _ _ at_
      simp only [Std.HashMap.getElem?_insert, List.lookup]
      by_cases eq : j = i
      · subst eq
        simp only [beq_self_eq_true, ite_true, Option.bind_some, at', Option.bind_eq_bind, sp, true_and]
        intro k' e; cases e
        exact (Array.getElem?_eq_some_iff.mp at').1
      · have h1 : (i == j) = false := by simpa using fun e => eq e.symm
        have h2 : (j == i) = false := by simpa using eq
        simp only [h1, h2, Bool.false_eq_true, ite_false]
        exact c j
    · rename_i hu
      rw [hu] at e
      obtain ⟨a, b, c⟩ := libs_sound (ds := ds) r n
      refine ⟨a, b, fun j => ?_⟩
      simp only [Std.HashMap.getElem?_erase, List.lookup]
      by_cases eq : j = i
      · subst eq
        simp [e]
      · have h1 : (i == j) = false := by simpa using fun e => eq e.symm
        have h2 : (j == i) = false := by simpa using eq
        simp only [h1, h2, Bool.false_eq_true, ite_false]
        exact c j

end Table

/-! ## Both programs -/

/-- Two programs over one table. -/
structure Merged where
  /-- The declarations of both. -/
  table : Table
  /-- The numbers of the libfuncs of the first program. -/
  old : Std.HashMap Nat Nat
  /-- The numbers of the libfuncs of the second program. -/
  new : Std.HashMap Nat Nat

/-- Number the declarations of both programs. -/
def merge (p q : Sierra) : Except String Merged := do
  let (t, ids) ← Table.types {} {} (ordered p.types)
  let (t, ids') ← Table.types t {} (ordered q.types)
  let (t, old) := t.libs ids p.libfuncs
  let (t, new) := t.libs ids' q.libfuncs
  return ⟨t, old, new⟩

/-- The number of a libfunc in the table. One without an entry gets a number without a meaning. -/
def Merged.lib (m : Merged) (ids : Std.HashMap Nat Nat) (lib : Nat) : Nat :=
  (ids[lib]?).getD m.table.terms.size

/-- The names of the numbers. -/
def Merged.name (m : Merged) (k : Nat) : Option Term := m.table.terms[k]?

private theorem numbers_empty (t : Table) : t.Numbers {} fun _ => none :=
  fun i => by simp

/-- **A number of the table stands for the same declaration as the number in the program.** -/
theorem merge_sound {p q : Sierra} {m : Merged} (h : merge p q = .ok m) (lib : Nat) :
    spelled p lib = m.name (m.lib m.old lib) ∧ spelled q lib = m.name (m.lib m.new lib) := by
  unfold merge at h
  simp only [Bind.bind, Except.bind] at h
  split at h
  · cases h
  rename_i x hx
  obtain ⟨t1, ids⟩ := x
  simp only at h
  split at h
  · cases h
  rename_i y hy
  obtain ⟨t2, ids'⟩ := y
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨r1, g1, n1⟩ := Table.types_sound hx Table.right_empty (numbers_empty _)
  obtain ⟨r2, g2, n2⟩ := Table.types_sound hy r1 (numbers_empty _)
  obtain ⟨r3, g3, n3⟩ := Table.libs_sound (ds := p.libfuncs) r2 (n1.grows g2)
  obtain ⟨r4, g4, n4⟩ := Table.libs_sound (ds := q.libfuncs) r3 (n2.grows g3)
  subst h
  have key {ids : Std.HashMap Nat Nat} {names : Nat → Option Term} {t : Table}
      (n : t.Numbers ids names) : names lib = t.terms[(ids[lib]?).getD t.terms.size]? := by
    rw [← (n lib).1]
    cases ids[lib]? with
    | none => simp
    | some k => rfl
  exact ⟨key (n3.grows g4), key n4⟩

end HairyCairoChecker.Same
