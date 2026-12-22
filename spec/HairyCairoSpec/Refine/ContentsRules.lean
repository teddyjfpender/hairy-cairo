import HairyCairoSpec.Refine.ContentsRun
import HairyCairoSpec.Sierra.Libfuncs.EnumV2
import HairyCairoSpec.Sierra.Libfuncs.Felt252
import HairyCairoSpec.Sierra.Libfuncs.Gas

/-! # The rules of the address-free operations

Each `Step` below is the meaning of one Sierra operation on values, and each
`rule_*` theorem ties it to the relation the project's checker uses. Nothing here
speaks of a program.

Hypotheses name the declared types of the operands (`node`) and their sizes. They
are facts of the Sierra declarations, decidable for a given program.

* A step is `none` where the operation has no result that contents can state, for
  example an array that would grow past `cap`. The domain of a contract has to
  exclude such inputs, or the address-free program does not evaluate.
* Snapshots and widening casts keep the cells and change the declared type.
  `Similar` says when two declared types read alike, and `Reads.similar` moves a
  value from one to the other.
* `rule_append` needs the recorded relation (`recordSem`), so the store that the
  code of `array_append` proves is used, and no freshness.

There is no rule for dictionaries, builtins with a computed result, elliptic
curves or system calls. `Refine/ContentsControls.lean` proves that the relations
of `felt252_dict_get` and `pedersen` have none without further premises.
-/

namespace HairyCairoSpec.Refine.Contents

open HairyCairoSpec.Sierra HairyCairoSpec.Refine.WriteOnce

variable {S : Frame} {W : View} {v : AVal} {vs : List AVal} {t u w : Nat} {c g : Value} {gs : List Value}
  {ts us : List Nat} {R : Nat → Nat → Prop}

/-! ## Types that read alike -/

/-- The relation holds position by position. -/
def Each (R : Nat → Nat → Prop) : List Nat → List Nat → Prop
  | [], [] => True
  | t :: ts, u :: us => R t u ∧ Each R ts us
  | _, _ => False

/-- One shape reads like the other, given that the types inside do. A number may widen. -/
def Shape.Like (R : Nat → Nat → Prop) (t u : Nat) : Shape → Shape → Prop
  | .num lo hi _, .num lo' hi' _ => lo' ≤ lo ∧ hi ≤ hi'
  | .cursor, .cursor => t = u
  | .struct ts, .struct us => Each R ts us
  | .enum ts _, .enum us _ => Each R ts us
  | .box a, .box b => R a b
  | .arr a, .arr b => R a b
  | .words rs s _, .words rs' s' _ => rs = rs' ∧ s = s'
  | .nullable a, .nullable b => R a b
  | .junk, .junk => True
  | _, _ => False

/-- `R` relates only types whose cells mean the same. It may be recursive, like the types. -/
def Similar (D : Decls) (R : Nat → Nat → Prop) : Prop := ∀ t u, R t u → D.size t = D.size u ∧
  ∀ n, D.node t = some n → ∃ m, D.node u = some m ∧ (m.nonzero = true → n.nonzero = true) ∧ n.shape.Like R t u m.shape

theorem Each.length : ∀ {ts us : List Nat}, Each R ts us → ts.length = us.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [Each.length h.2]

theorem Each.get : ∀ {ts us : List Nat}, Each R ts us → ∀ {k : Nat}, ts[k]? = some t → ∃ u, us[k]? = some u ∧ R t u
  | [], [], _, _, e => by simp at e
  | _ :: _, u :: _, h, 0, e => by cases e; exact ⟨u, rfl, h.1⟩
  | _ :: _, _ :: _, h, k + 1, e => by simpa using Each.get h.2 (by simpa using e)

theorem Each.refl (all : ∀ t, R t t) : ∀ ts : List Nat, Each R ts ts
  | [] => trivial
  | t :: ts => ⟨all t, Each.refl all ts⟩

theorem Each.replicate (h : R t u) : ∀ n, Each R (List.replicate n t) (List.replicate n u)
  | 0 => trivial
  | n + 1 => ⟨h, Each.replicate h n⟩

mutual
/-- **Cells keep their value at a type that reads alike.** -/
theorem Reads.similar (sim : Similar W.decls R) : ∀ {v : AVal} {t u : Nat} {c : Value}, R t u → Reads W v t c →
    Reads W v u c
  | .num x, t, u, c, r, h => by
    obtain ⟨size, all_⟩ := sim t u r
    simp only [Reads] at h ⊢
    obtain ⟨_, lo, hi, fits, n, len, z, rfl, l, h⟩ := h
    obtain ⟨⟨mz, s'⟩, m, keep, like⟩ := all_ _ n
    cases s' <;> simp only [Shape.Like] at like
    exact ⟨mz, _, _, _, m, len.trans size, fun e => z (keep e), rfl, Int.le_trans like.1 l, Int.lt_of_lt_of_le h like.2⟩
  | .used k, t, u, c, r, h => by
    obtain ⟨size, all_⟩ := sim t u r
    simp only [Reads] at h ⊢
    obtain ⟨_, p, n, len, z, start, rfl, le⟩ := h
    obtain ⟨⟨mz, s'⟩, m, keep, like⟩ := all_ _ n
    cases s' <;> simp only [Shape.Like] at like
    subst like
    exact ⟨mz, p, m, len, fun e => z (keep e), start, rfl, le⟩
  | .struct vs, t, u, c, r, h => by
    obtain ⟨size, all_⟩ := sim t u r
    simp only [Reads] at h ⊢
    obtain ⟨_, ts, gs, n, len, z, rfl, all⟩ := h
    obtain ⟨⟨mz, s'⟩, m, keep, like⟩ := all_ _ n
    cases s' <;> simp only [Shape.Like] at like
    exact ⟨mz, _, gs, m, len.trans size, fun e => z (keep e), rfl, Shown.similar sim like all⟩
  | .variant k v, t, u, c, r, h => by
    obtain ⟨size, all_⟩ := sim t u r
    simp only [Reads] at h ⊢
    obtain ⟨_, ts, few, a, g, n, len, z, at_, rfl, one⟩ := h
    obtain ⟨⟨mz, s'⟩, m, keep, like⟩ := all_ _ n
    cases s' <;> simp only [Shape.Like] at like
    obtain ⟨b, at', rel⟩ := like.get at_
    refine ⟨mz, _, _, b, g, m, len.trans size, fun e => z (keep e), at', ?_, Reads.similar sim rel one⟩
    rw [like.length, size, (sim a b rel).1]
  | .box v, t, u, c, r, h => by
    obtain ⟨size, all_⟩ := sim t u r
    simp only [Reads] at h ⊢
    obtain ⟨_, a, p, g, n, len, z, rfl, cells, one⟩ := h
    obtain ⟨⟨mz, s'⟩, m, keep, like⟩ := all_ _ n
    cases s' <;> simp only [Shape.Like] at like
    exact ⟨mz, _, p, g, m, len.trans size, fun e => z (keep e), rfl, (sim _ _ like).1 ▸ cells, Reads.similar sim like one⟩
  | .arr vs, t, u, c, r, h => by
    obtain ⟨size, all_⟩ := sim t u r
    simp only [Reads] at h ⊢
    obtain ⟨_, a, p, q, gs, n, len, z, rfl, pos, cells, le, all⟩ := h
    obtain ⟨⟨mz, s'⟩, m, keep, like⟩ := all_ _ n
    cases s' <;> simp only [Shape.Like] at like
    have e := (sim _ _ like).1
    exact ⟨mz, _, p, q, gs, m, len.trans size, fun e => z (keep e), rfl, e ▸ pos, e ▸ cells, e ▸ le,
      Shown.similar sim (Each.replicate like _) all⟩
  | .words xs, t, u, c, r, h => by
    obtain ⟨size, all_⟩ := sim t u r
    simp only [Reads] at h ⊢
    obtain ⟨_, rs, s, fits, n, len, z, rest⟩ := h
    obtain ⟨⟨mz, s'⟩, m, keep, like⟩ := all_ _ n
    cases s' <;> simp only [Shape.Like] at like
    obtain ⟨rfl, rfl⟩ := like
    exact ⟨mz, _, _, _, m, len.trans size, fun e => z (keep e), rest⟩
  | .null, t, u, c, r, h => by
    obtain ⟨size, all_⟩ := sim t u r
    simp only [Reads] at h ⊢
    obtain ⟨_, a, n, len, z, rest⟩ := h
    obtain ⟨⟨mz, s'⟩, m, keep, like⟩ := all_ _ n
    cases s' <;> simp only [Shape.Like] at like
    exact ⟨mz, _, m, len.trans size, fun e => z (keep e), rest⟩
  | .full v, t, u, c, r, h => by
    obtain ⟨size, all_⟩ := sim t u r
    simp only [Reads] at h ⊢
    obtain ⟨_, a, p, g, n, len, z, rfl, ne, cells, one⟩ := h
    obtain ⟨⟨mz, s'⟩, m, keep, like⟩ := all_ _ n
    cases s' <;> simp only [Shape.Like] at like
    exact ⟨mz, _, p, g, m, len.trans size, fun e => z (keep e), rfl, ne, (sim _ _ like).1 ▸ cells,
      Reads.similar sim like one⟩
  | .junk, t, u, c, r, h => by
    obtain ⟨size, all_⟩ := sim t u r
    simp only [Reads] at h ⊢
    obtain ⟨_, n, len, z⟩ := h
    obtain ⟨⟨mz, s'⟩, m, keep, like⟩ := all_ _ n
    cases s' <;> simp only [Shape.Like] at like
    exact ⟨mz, m, len.trans size, fun e => z (keep e)⟩
/-- The same for several values. -/
theorem Shown.similar (sim : Similar W.decls R) : ∀ {vs : List AVal} {ts us : List Nat} {gs : List Value},
    Each R ts us → Shown W vs ts gs → Shown W vs us gs
  | [], _, us, _, r, h => by
    simp only [Shown] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    cases us with
    | nil => exact ⟨rfl, rfl⟩
    | cons => exact r.elim
  | v :: vs, _, us, _, r, h => by
    simp only [Shown] at h
    obtain ⟨t, ts, g, gs, rfl, rfl, one, rest⟩ := h
    cases us with
    | nil => exact r.elim
    | cons u us => exact Shown.cons_iff.mpr ⟨Reads.similar sim r.1 one, Shown.similar sim r.2 rest⟩
end

/-- Equal types read alike. -/
theorem similar_eq (D : Decls) : Similar D Eq := by
  rintro t _ rfl
  refine ⟨rfl, fun n h => ⟨n, h, id, ?_⟩⟩
  cases n.shape <;> simp [Shape.Like, Each.refl (R := Eq) fun _ => rfl]

/-! ## One value at a known type -/

theorem Reads.arr_iff {nz : Bool} (node : W.decls.node t = some ⟨nz, .arr u⟩) :
    Reads W (.arr vs) t c ↔ c.length = W.decls.size t ∧ (nz = true → ∃ y ∈ c, y ≠ 0) ∧ ∃ a b gs, c = [a, b] ∧
      0 < W.decls.size u ∧ Holds W.heap (W.decls.size u) a b gs ∧ gs.length * W.decls.size u ≤ W.cap ∧
      Shown W vs (List.replicate gs.length u) gs := by
  simp only [Reads, node, Option.some.injEq, Node.mk.injEq, Shape.arr.injEq]
  constructor
  · rintro ⟨_, _, a, b, gs, ⟨rfl, rfl⟩, len, z, rest⟩
    exact ⟨len, z, a, b, gs, rest⟩
  · rintro ⟨len, z, a, b, gs, rest⟩
    exact ⟨_, _, a, b, gs, ⟨rfl, rfl⟩, len, z, rest⟩

theorem Reads.box_iff {nz : Bool} (node : W.decls.node t = some ⟨nz, .box u⟩) :
    Reads W (.box v) t c ↔ c.length = W.decls.size t ∧ (nz = true → ∃ y ∈ c, y ≠ 0) ∧ ∃ a g, c = [a] ∧
      W.heap.read a (W.decls.size u) = some g ∧ Reads W v u g := by
  simp only [Reads, node, Option.some.injEq, Node.mk.injEq, Shape.box.injEq]
  constructor
  · rintro ⟨_, _, a, g, ⟨rfl, rfl⟩, len, z, rest⟩
    exact ⟨len, z, a, g, rest⟩
  · rintro ⟨len, z, a, g, rest⟩
    exact ⟨_, _, a, g, ⟨rfl, rfl⟩, len, z, rest⟩

theorem Reads.num_iff {nz : Bool} {lo hi x : Int} {fits : hi - lo ≤ PRIME}
    (node : W.decls.node t = some ⟨nz, .num lo hi fits⟩) : Reads W (.num x) t c ↔ c.length = W.decls.size t ∧
      (nz = true → ∃ y ∈ c, y ≠ 0) ∧ c = [Felt.ofInt x] ∧ lo ≤ x ∧ x < hi := by
  simp only [Reads, node, Option.some.injEq, Node.mk.injEq, Shape.num.injEq]
  constructor
  · rintro ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, rest⟩
    exact rest
  · exact fun rest => ⟨_, _, _, fits, ⟨rfl, rfl, rfl⟩, rest⟩

theorem Reads.used_iff {nz : Bool} {k : Nat} (node : W.decls.node t = some ⟨nz, .cursor⟩) :
    Reads W (.used k) t c ↔ c.length = W.decls.size t ∧ (nz = true → ∃ y ∈ c, y ≠ 0) ∧ ∃ p, W.start t = some p ∧
      c = [p + Felt.ofNat' k] ∧ k ≤ W.cap := by
  simp only [Reads, node, Option.some.injEq, Node.mk.injEq]
  constructor
  · rintro ⟨_, p, ⟨rfl, -⟩, len, z, rest⟩
    exact ⟨len, z, p, rest⟩
  · rintro ⟨len, z, p, rest⟩
    exact ⟨_, p, ⟨rfl, trivial⟩, len, z, rest⟩

theorem Reads.struct_iff {nz : Bool} (node : W.decls.node t = some ⟨nz, .struct ts⟩) :
    Reads W (.struct vs) t c ↔ c.length = W.decls.size t ∧ (nz = true → ∃ y ∈ c, y ≠ 0) ∧ ∃ gs, c = gs.flatten ∧
      Shown W vs ts gs := by
  simp only [Reads, node, Option.some.injEq, Node.mk.injEq, Shape.struct.injEq]
  constructor
  · rintro ⟨_, _, gs, ⟨rfl, rfl⟩, len, z, rest⟩
    exact ⟨len, z, gs, rest⟩
  · rintro ⟨len, z, gs, rest⟩
    exact ⟨_, _, gs, ⟨rfl, rfl⟩, len, z, rest⟩

theorem Reads.variant_iff {nz : Bool} {k : Nat} {few : ts.length ≤ 2 ^ 30}
    (node : W.decls.node t = some ⟨nz, .enum ts few⟩) : Reads W (.variant k v) t c ↔ c.length = W.decls.size t ∧
      (nz = true → ∃ y ∈ c, y ≠ 0) ∧ ∃ u g, ts[k]? = some u ∧ c = Felt.ofInt (selector ts.length k) ::
        (List.replicate (W.decls.size t - 1 - W.decls.size u) 0 ++ g) ∧ Reads W v u g := by
  simp only [Reads, node, Option.some.injEq, Node.mk.injEq, Shape.enum.injEq]
  constructor
  · rintro ⟨_, _, _, u, g, ⟨rfl, rfl⟩, len, z, rest⟩
    exact ⟨len, z, u, g, rest⟩
  · rintro ⟨len, z, u, g, rest⟩
    exact ⟨_, _, few, u, g, ⟨rfl, rfl⟩, len, z, rest⟩

/-- Elements of one type, position by position. -/
theorem shown_uniform : ∀ {vs : List AVal} {gs : List Value}, Shown W vs (List.replicate gs.length u) gs ↔
    vs.length = gs.length ∧ ∀ (i : Nat) (h : i < vs.length) (h' : i < gs.length), Reads W vs[i] u gs[i]
  | [], [] => by simp
  | [], _ :: _ => by simp [Shown]
  | _ :: _, [] => by simp [Shown]
  | v :: vs, g :: gs => by
    rw [show List.replicate (g :: gs).length u = u :: List.replicate gs.length u from rfl, Shown.cons_iff, shown_uniform]
    constructor
    · rintro ⟨one, len, all⟩
      refine ⟨by simp [len], fun i h h' => ?_⟩
      cases i with
      | zero => exact one
      | succ i => exact all i (by simpa using h) (by simpa using h')
    · rintro ⟨len, all⟩
      exact ⟨all 0 (by simp) (by simp), by simpa using len,
        fun i h h' => all (i + 1) (by simpa using h) (by simpa using h')⟩

/-! ## Values that keep their cells -/

/-- `(a) -> (a)` at another declared type. -/
def moveF (t u : Nat) : Step
  | [(s, v)] => if s = t then some (0, [(u, v)]) else none
  | _ => none

/-- `(a) -> (a, a)`. `snapshot_take` gives the second copy the snapshot type. -/
def dupF (t u u' : Nat) : Step
  | [(s, v)] => if s = t then some (0, [(u, v), (u', v)]) else none
  | _ => none

/-- `(a) -> ()`. -/
def dropF (t : Nat) : Step
  | [(s, _)] => if s = t then some (0, []) else none
  | _ => none

/-- `(a₁, …, aₖ) -> (a₁, …, aₖ)` at other declared types. -/
def passF (ts us : List Nat) : Step := fun as =>
  if as.map Prod.fst = ts then some (0, typed us (as.map Prod.snd)) else none

/-- `store_temp`, `rename`. -/
theorem rule_move (sim : Similar S.decls R) (r : R t u) : Rule S (fun _ => identity) (moveF t u) := by
  intro H start ok vals as shown b bs e
  unfold moveF at e
  split at e
  case h_2 => cases e
  case h_1 s v =>
    split at e <;> cases e
    next same =>
    subst same
    obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
    cases rest.nil_left
    refine ⟨⟨g, rfl⟩, ?_⟩
    rintro b' outs ⟨rfl, _, ⟨⟩, rfl⟩
    exact ⟨rfl, Carries.cons_iff.mpr ⟨one.similar sim r, .nil⟩⟩

/-- `dup`, `snapshot_take`. -/
theorem rule_dup {u' : Nat} (sim : Similar S.decls R) (r : R t u) (r' : R t u') :
    Rule S (fun _ => duplicate) (dupF t u u') := by
  intro H start ok vals as shown b bs e
  unfold dupF at e
  split at e
  case h_2 => cases e
  case h_1 s v =>
    split at e <;> cases e
    next same =>
    subst same
    obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
    cases rest.nil_left
    refine ⟨⟨g, rfl⟩, ?_⟩
    rintro b' outs ⟨rfl, _, ⟨⟩, rfl⟩
    exact ⟨rfl, Carries.cons_iff.mpr ⟨one.similar sim r, Carries.cons_iff.mpr ⟨one.similar sim r', .nil⟩⟩⟩

/-- `drop`. -/
theorem rule_drop (t : Nat) : Rule S (fun _ => dropValue) (dropF t) := by
  intro H start ok vals as shown b bs e
  unfold dropF at e
  split at e
  case h_2 => cases e
  case h_1 s v =>
    split at e <;> cases e
    obtain ⟨g, _, rfl, _, rest⟩ := shown.cons_left
    cases rest.nil_left
    refine ⟨⟨g, rfl⟩, ?_⟩
    rintro b' outs ⟨rfl, _, rfl⟩
    exact ⟨rfl, .nil⟩

/-- Casts that keep the cells, `struct_snapshot_deconstruct` of nothing, and every operation without values. -/
theorem rule_pass (sim : Similar S.decls R) (r : Each R ts us) : Rule S (fun _ => passthrough) (passF ts us) := by
  intro H start ok vals as shown b bs e
  unfold passF at e
  split at e <;> cases e
  next same =>
  refine ⟨trivial, ?_⟩
  rintro b' outs ⟨rfl, rfl⟩
  refine ⟨rfl, (carries_typed ?_).mpr (Shown.similar sim r (same ▸ shown))⟩
  rw [← r.length, ← same]; simp

/-- `jump`, `branch_align`. -/
theorem rule_nothing : Rule S (fun _ => nothing) (passF [] []) := by
  intro H start ok vals as shown b bs e
  unfold passF at e
  split at e <;> cases e
  next same =>
  cases List.map_eq_nil_iff.mp same
  cases shown.nil_left
  exact ⟨rfl, fun b' outs ⟨x, _, y⟩ => ⟨x, y ▸ .nil⟩⟩

/-! ## Numbers -/

/-- A constant of a declared number type. -/
def constF (t : Nat) (x : Int) : Step
  | [] => some (0, [(t, .num x)])
  | _ => none

/-- The value must lie in the declared range, and not be zero in a `NonZero`. -/
theorem rule_const {nz : Bool} {lo hi x : Int} {fits : hi - lo ≤ PRIME} (node : S.decls.node t = some ⟨nz, .num lo hi fits⟩)
    (size : S.decls.size t = 1) (low : lo ≤ x) (high : x < hi) (keep : nz = true → Felt.ofInt x ≠ 0) :
    Rule S (fun _ => felt252Const x) (constF t x) := by
  intro H start ok vals as shown b bs e
  unfold constF at e
  split at e <;> cases e
  cases shown.nil_left
  refine ⟨rfl, fun b' outs ⟨a, _, y⟩ => ⟨a, y ▸ Carries.cons_iff.mpr ⟨?_, .nil⟩⟩⟩
  exact (Reads.num_iff node).mpr ⟨size.symm, fun z => ⟨_, List.mem_singleton_self _, keep z⟩, rfl, low, high⟩

/-- `felt252` arithmetic. -/
def feltF (f : Felt → Felt → Felt) (t : Nat) : Step
  | [(s, .num x), (s', .num y)] =>
    if s = t ∧ s' = t then some (0, [(t, .num (f (Felt.ofInt x) (Felt.ofInt y)).val)]) else none
  | _ => none

private theorem ofInt_val (x : Felt) : Felt.ofInt x.val = x := by
  rw [Felt.ofInt_natCast]
  exact Fin.ext (val_small x.isLt)

/-- `felt252_add`, `felt252_sub`, `felt252_mul`. -/
theorem rule_felt {fits : (PRIME : Int) - 0 ≤ PRIME} (f : Felt → Felt → Felt)
    (node : S.decls.node t = some ⟨false, .num 0 PRIME fits⟩) (size : S.decls.size t = 1) :
    Rule S (fun _ => felt252BinOp f) (feltF f t) := by
  intro H start ok vals as shown b bs e
  unfold feltF at e
  split at e
  case h_2 => cases e
  case h_1 s x s' y =>
    split at e <;> cases e
    next same =>
    obtain ⟨rfl, rfl⟩ := same
    obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
    obtain ⟨g', _, rfl, two, rest⟩ := rest.cons_left
    cases rest.nil_left
    obtain ⟨_, _, rfl, _⟩ := (Reads.num_iff node).mp one
    obtain ⟨_, _, rfl, _⟩ := (Reads.num_iff node).mp two
    refine ⟨⟨_, _, rfl⟩, ?_⟩
    rintro b' outs ⟨rfl, _, _, ⟨⟩, rfl⟩
    refine ⟨rfl, Carries.cons_iff.mpr ⟨(Reads.num_iff node).mpr ⟨size.symm, by simp, by rw [ofInt_val], ?_, ?_⟩, .nil⟩⟩
    · exact Int.natCast_nonneg _
    · exact Int.ofNat_lt.mpr (Fin.isLt _)

/-- Zero test: branch 0 on zero, branch 1 with the value at its `NonZero` type. -/
def isZeroF (t u : Nat) : Step
  | [(s, .num x)] => if s = t then (if Felt.ofInt x = 0 then some (0, []) else some (1, [(u, .num x)])) else none
  | _ => none

/-- `felt252_is_zero` and the zero tests of the integers. -/
theorem rule_isZero {nz : Bool} {lo hi lo' hi' : Int} {fits : hi - lo ≤ PRIME} {fits' : hi' - lo' ≤ PRIME}
    (node : S.decls.node t = some ⟨nz, .num lo hi fits⟩) (node' : S.decls.node u = some ⟨true, .num lo' hi' fits'⟩)
    (size : S.decls.size u = 1) (wide : lo' ≤ lo ∧ hi ≤ hi') : Rule S (fun _ => felt252IsZero) (isZeroF t u) := by
  intro H start ok vals as shown b bs e
  unfold isZeroF at e
  split at e
  case h_2 => cases e
  case h_1 s x =>
    split at e
    case isFalse => cases e
    case isTrue same =>
      subst same
      obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
      cases rest.nil_left
      obtain ⟨_, _, rfl, low, high⟩ := (Reads.num_iff node).mp one
      refine ⟨⟨_, rfl⟩, ?_⟩
      split at e <;> cases e
      · next zero =>
        rintro b' outs ⟨_, ⟨⟩, ⟨rfl, _, rfl⟩ | ⟨_, no, _⟩⟩
        · exact ⟨rfl, .nil⟩
        · exact absurd zero no
      · next no =>
        rintro b' outs ⟨_, ⟨⟩, ⟨_, zero, _⟩ | ⟨rfl, _, rfl⟩⟩
        · exact absurd zero no
        · exact ⟨rfl, Carries.cons_iff.mpr ⟨(Reads.num_iff node').mpr ⟨size.symm,
            fun _ => ⟨_, List.mem_singleton_self _, no⟩, rfl, Int.le_trans wide.1 low, Int.lt_of_lt_of_le high wide.2⟩, .nil⟩⟩

/-! ## Gas

The amount `k` is a parameter of the relation. The contract fixes it by the price
table (`Priced`), not by this rule. -/

/-- `withdraw_gas` charging `k`. -/
def withdrawF (cap k rc gas : Nat) : Step
  | [(s, .used n), (s', .num x)] =>
    if s = rc ∧ s' = gas ∧ n + 1 ≤ cap then
      some (if (k : Int) ≤ x then (0, [(rc, .used (n + 1)), (gas, .num (x - k))]) else (1, [(rc, .used (n + 1)), (gas, .num x)]))
    else none
  | _ => none

theorem Reads.advance {nz : Bool} {k : Nat} (node : W.decls.node t = some ⟨nz, .cursor⟩) (plain : nz = false)
    (h : Reads W (.used k) t c) (small : k + 1 ≤ W.cap) :
    ∃ p, c = [p] ∧ Reads W (.used (k + 1)) t [p + 1] := by
  obtain ⟨len, _, p, start, rfl, _⟩ := (Reads.used_iff node).mp h
  refine ⟨_, rfl, (Reads.used_iff node).mpr ⟨len, by simp [plain], p, start, ?_, small⟩⟩
  rw [ofNat'_add, Felt.add_assoc']
  rfl

/-- `withdraw_gas`, without builtin costs. -/
theorem rule_withdraw {k rc gas : Nat} {fits : (2 : Int) ^ 128 - 0 ≤ PRIME} (cursor : S.decls.node rc = some ⟨false, .cursor⟩)
    (node : S.decls.node gas = some ⟨false, .num 0 (2 ^ 128) fits⟩) :
    Rule S (fun _ => withdrawGas k) (withdrawF S.cap k rc gas) := by
  intro H start ok vals as shown b bs e
  unfold withdrawF at e
  split at e
  case h_2 => cases e
  case h_1 s n s' x =>
    split at e
    case isFalse => cases e
    case isTrue same =>
      obtain ⟨rfl, rfl, small⟩ := same
      obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
      obtain ⟨g', _, rfl, two, rest⟩ := rest.cons_left
      cases rest.nil_left
      obtain ⟨p, rfl, next⟩ := one.advance cursor rfl small
      obtain ⟨len, _, rfl, low, high⟩ := (Reads.num_iff node).mp two
      have value : ((Felt.ofInt x).val : Int) = x := by
        rw [Felt.val_ofInt]; simp only [PRIME_eq] at *; omega
      refine ⟨⟨p, _, rfl, by omega⟩, ?_⟩
      rintro b' outs ⟨_, _, r, ⟨⟩, rfl, h⟩
      rcases h with ⟨rfl, le, eq⟩ | ⟨rfl, lt, rfl⟩
      · rw [ite_eq_left (show (k : Int) ≤ x by omega)] at e
        cases e
        refine ⟨rfl, Carries.cons_iff.mpr ⟨next, Carries.cons_iff.mpr ⟨(Reads.num_iff node).mpr
          ⟨len, by simp, ?_, by omega, by omega⟩, .nil⟩⟩⟩
        congr 1
        apply Fin.ext
        have less : ((Felt.ofInt (x - k)).val : Int) = x - k := by
          rw [Felt.val_ofInt]; simp only [PRIME_eq] at *; omega
        omega
      · rw [ite_eq_right (show ¬(k : Int) ≤ x by omega)] at e
        cases e
        exact ⟨rfl, Carries.cons_iff.mpr ⟨next, Carries.cons_iff.mpr ⟨two, .nil⟩⟩⟩

/-! ## Structs and enums -/

/-- `struct_construct`. -/
def constructF (t : Nat) (ts : List Nat) : Step := fun as =>
  if as.map Prod.fst = ts then some (0, [(t, .struct (as.map Prod.snd))]) else none

/-- `struct_deconstruct`, and with other member types `struct_snapshot_deconstruct`. -/
def deconstructF (t : Nat) (us : List Nat) : Step
  | [(s, .struct vs)] => if s = t ∧ vs.length = us.length then some (0, typed us vs) else none
  | _ => none

/-- `struct_construct`. -/
theorem rule_construct (node : S.decls.node t = some ⟨false, .struct ts⟩) (size : S.decls.size t = (ts.map S.decls.size).sum) :
    Rule S (fun _ => structConstruct) (constructF t ts) := by
  intro H start ok vals as shown b bs e
  unfold constructF at e
  split at e <;> cases e
  next same =>
  subst same
  refine ⟨trivial, ?_⟩
  rintro b' outs ⟨rfl, rfl⟩
  refine ⟨rfl, Carries.cons_iff.mpr ⟨(Reads.struct_iff node).mpr ⟨?_, by simp, vals, rfl, shown⟩, .nil⟩⟩
  rw [List.length_flatten, shown.lengths.2]
  exact size.symm

/-- `struct_deconstruct` and `struct_snapshot_deconstruct`. -/
theorem rule_deconstruct {nz : Bool} {sizes : List Nat} (node : S.decls.node t = some ⟨nz, .struct ts⟩)
    (sim : Similar S.decls R) (r : Each R ts us) (widths : sizes = ts.map S.decls.size) :
    Rule S (fun _ => structDeconstruct sizes) (deconstructF t us) := by
  intro H start ok vals as shown b bs e
  unfold deconstructF at e
  split at e
  case h_2 => cases e
  case h_1 s vs =>
    split at e <;> cases e
    next same =>
    obtain ⟨rfl, count⟩ := same
    obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
    cases rest.nil_left
    obtain ⟨_, _, gs, rfl, all⟩ := (Reads.struct_iff node).mp one
    have cut : sizes = gs.map List.length := widths.trans all.lengths.2.symm
    refine ⟨⟨_, rfl, by rw [List.length_flatten, cut]⟩, ?_⟩
    rintro b' outs ⟨rfl, _, ⟨⟩, rfl⟩
    rw [cut, split_flatten]
    exact ⟨rfl, (carries_typed count).mpr (Shown.similar sim r all)⟩

/-- `enum_init` of variant `k`, whose payload has type `u`. -/
def initF (t k u : Nat) : Step
  | [(s, v)] => if s = u then some (0, [(t, .variant k v)]) else none
  | _ => none

/-- `enum_match`, with the payload types `us`. Variant `k` takes branch `k`. -/
def matchF (t : Nat) (us : List Nat) : Step
  | [(s, .variant k v)] => if s = t then us[k]?.map fun u => (k, [(u, v)]) else none
  | _ => none

/-- `enum_init`. -/
theorem rule_init {few : ts.length ≤ 2 ^ 30} {k pad : Nat} {sel : Int} (node : S.decls.node t = some ⟨false, .enum ts few⟩)
    (variant : ts[k]? = some u) (size : S.decls.size t = 1 + pad + S.decls.size u) (code : sel = selector ts.length k) :
    Rule S (fun _ => enumInit sel pad) (initF t k u) := by
  intro H start ok vals as shown b bs e
  unfold initF at e
  split at e
  case h_2 => cases e
  case h_1 s v =>
    split at e <;> cases e
    next same =>
    subst same
    obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
    cases rest.nil_left
    refine ⟨⟨g, rfl⟩, ?_⟩
    rintro b' outs ⟨rfl, _, ⟨⟩, rfl⟩
    have len : g.length = S.decls.size s := one.length
    refine ⟨rfl, Carries.cons_iff.mpr ⟨(Reads.variant_iff node).mpr ⟨?_, by simp, s, g, variant, ?_, one⟩, .nil⟩⟩
    · show _ = S.decls.size t
      simp [len, size]; omega
    · rw [code, show pad = S.decls.size t - 1 - S.decls.size s by omega]
      rfl

/-- What a match finds in the cells of variant `k`. -/
theorem Reads.payload {nz : Bool} {few : ts.length ≤ 2 ^ 30} {k : Nat} (sim : Similar W.decls R) (r : Each R ts us)
    (node : W.decls.node t = some ⟨nz, .enum ts few⟩)
    (h : Reads W (.variant k v) t c) (at_ : us[k]? = some u) :
    ∃ inner, c = Felt.ofInt (selector ts.length k) :: inner ∧ inner.length = W.decls.size t - 1 ∧ k < ts.length ∧
      ∃ s, ts[k]? = some s ∧ Reads W v u (inner.drop (W.decls.size t - 1 - W.decls.size s)) := by
  obtain ⟨len, _, s, g, variant, rfl, one⟩ := (Reads.variant_iff node).mp h
  obtain ⟨u', at', rel⟩ := r.get variant
  cases at_.symm.trans at'
  refine ⟨_, rfl, ?_, (List.getElem?_eq_some_iff.mp variant).1, s, variant, ?_⟩
  · simp only [List.length_cons] at len
    omega
  · rw [List.drop_left' List.length_replicate]
    exact one.similar sim rel

/-- `enum_match` of one variant. -/
theorem rule_match1 {nz : Bool} {n a : Nat} {few : [a].length ≤ 2 ^ 30} (sim : Similar S.decls R) (r : Each R [a] us)
    (node : S.decls.node t = some ⟨nz, .enum [a] few⟩) (size : S.decls.size t = 1 + S.decls.size a)
    (inner : n = S.decls.size a) : Rule S (fun _ => enumMatchOne n) (matchF t us) := by
  intro H start ok vals as shown b bs e
  unfold matchF at e
  split at e
  case h_2 => cases e
  case h_1 s k v =>
    split at e
    case isFalse => cases e
    case isTrue same =>
      subst same
      obtain ⟨u, at_, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
      cases rest.nil_left
      obtain ⟨xs, rfl, len, lt, s', variant, pay⟩ := one.payload sim r node at_
      obtain rfl : b = 0 := by simpa using lt
      cases variant
      have len : xs.length = S.decls.size a := by rw [len]; show S.decls.size s - 1 = _; omega
      have whole : (Frame.view S start H).decls.size s - 1 - (Frame.view S start H).decls.size a = 0 := by
        show S.decls.size s - 1 - S.decls.size a = 0
        omega
      rw [whole, List.drop_zero] at pay
      refine ⟨⟨xs, rfl, len.trans inner.symm⟩, ?_⟩
      rintro b' outs ⟨rfl, _, eq, _, rfl⟩
      simp only [List.cons.injEq, and_true] at eq
      cases eq.2
      exact ⟨rfl, Carries.cons_iff.mpr ⟨pay, .nil⟩⟩

/-- `enum_match` of two variants, `bool` among them. -/
theorem rule_match2 {nz : Bool} {n a a' : Nat} {few : [a, a'].length ≤ 2 ^ 30} (sim : Similar S.decls R)
    (r : Each R [a, a'] us) (node : S.decls.node t = some ⟨nz, .enum [a, a'] few⟩) (size : S.decls.size t = 1 + n) :
    Rule S (fun _ => enumMatch2 n (S.decls.size a) (S.decls.size a')) (matchF t us) := by
  intro H start ok vals as shown b bs e
  unfold matchF at e
  split at e
  case h_2 => cases e
  case h_1 s k v =>
    split at e
    case isFalse => cases e
    case isTrue same =>
      subst same
      obtain ⟨u, at_, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
      cases rest.nil_left
      obtain ⟨xs, rfl, len, lt, s', variant, pay⟩ := one.payload sim r node at_
      have inner : (Frame.view S start H).decls.size s - 1 = n := by show S.decls.size s - 1 = n; omega
      rw [inner] at len pay
      have zero : Felt.ofInt (selector 2 0) = 0 := by decide
      have one' : Felt.ofInt (selector 2 1) = 1 := by decide
      have apart : (0 : Felt) ≠ 1 := by decide
      match b, lt with
      | 0, _ =>
        cases variant
        refine ⟨⟨_, xs, rfl, len, .inl zero⟩, ?_⟩
        rintro b' outs ⟨_, _, ⟨⟩, ⟨rfl, _, rfl⟩ | ⟨_, h, _⟩⟩
        · exact ⟨rfl, Carries.cons_iff.mpr ⟨pay, .nil⟩⟩
        · exact absurd (zero.symm.trans h) apart
      | 1, _ =>
        cases variant
        refine ⟨⟨_, xs, rfl, len, .inr one'⟩, ?_⟩
        rintro b' outs ⟨_, _, ⟨⟩, ⟨_, h, _⟩ | ⟨rfl, _, rfl⟩⟩
        · exact absurd (h.symm.trans one') apart
        · exact ⟨rfl, Carries.cons_iff.mpr ⟨pay, .nil⟩⟩

/-- `enum_match` of more than two variants. -/
theorem rule_matchN {nz : Bool} {n : Nat} {sizes : List Nat} {few : ts.length ≤ 2 ^ 30} (sim : Similar S.decls R)
    (r : Each R ts us) (node : S.decls.node t = some ⟨nz, .enum ts few⟩) (many : 2 < ts.length)
    (size : S.decls.size t = 1 + n) (widths : sizes = ts.map S.decls.size) :
    Rule S (fun _ => enumMatchN n sizes) (matchF t us) := by
  intro H start ok vals as shown b bs e
  unfold matchF at e
  split at e
  case h_2 => cases e
  case h_1 s k v =>
    split at e
    case isFalse => cases e
    case isTrue same =>
      subst same
      obtain ⟨u, at_, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
      cases rest.nil_left
      obtain ⟨xs, rfl, len, lt, s', variant, pay⟩ := one.payload sim r node at_
      have inner : (Frame.view S start H).decls.size s - 1 = n := by show S.decls.size s - 1 = n; omega
      rw [inner] at len pay
      have count : sizes.length = ts.length := by simp [widths]
      have long : ∀ j, selector ts.length j = longSelector sizes.length j := fun j => by
        unfold selector
        rw [ite_eq_right (by omega), count]
      refine ⟨⟨_, xs, rfl, len, b, count ▸ lt, by rw [long]⟩, ?_⟩
      rintro b' outs ⟨_, _, ⟨⟩, lt', same, rfl⟩
      rw [← long] at same
      obtain rfl := selector_inj few lt (count ▸ lt') same
      have width : sizes.getD b 0 = S.decls.size s' := by simp [widths, List.getD, variant]
      rw [width]
      exact ⟨rfl, Carries.cons_iff.mpr ⟨pay, .nil⟩⟩

/-! ## Boxes -/

/-- `into_box`: the contents do not change. -/
def boxF (t u : Nat) : Step
  | [(s, v)] => if s = t then some (0, [(u, .box v)]) else none
  | _ => none

/-- `unbox`, with the contents at type `t`. -/
def unboxF (u t : Nat) : Step
  | [(s, .box v)] => if s = u then some (0, [(t, v)]) else none
  | _ => none

/-- `into_box`. The prover picks the address, and the relation says what is there. -/
theorem rule_box {n : Nat} (node : S.decls.node u = some ⟨false, .box t⟩) (size : S.decls.size u = 1)
    (width : n = S.decls.size t) : Rule S (HeapSem.atRun (intoBox n)) (boxF t u) := by
  intro H start ok vals as shown b bs e
  unfold boxF at e
  split at e
  case h_2 => cases e
  case h_1 s v =>
    split at e <;> cases e
    next same =>
    subst same
    obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
    cases rest.nil_left
    refine ⟨⟨g, rfl, one.length.trans width.symm⟩, ?_⟩
    rintro b' outs ⟨rfl, _, p, ⟨⟩, rfl, cells, _⟩
    exact ⟨rfl, Carries.cons_iff.mpr ⟨(Reads.box_iff node).mpr ⟨size.symm, by simp, p, g, rfl, width ▸ cells, one⟩, .nil⟩⟩

/-- `unbox`. No contract that quantifies over all heaps covers it, and this one needs no allocator. -/
theorem rule_unbox {nz : Bool} {n : Nat} (sim : Similar S.decls R) (r : R w t) (node : S.decls.node u = some ⟨nz, .box w⟩)
    (width : n = S.decls.size w) : Rule S (HeapSem.atRun (unbox n)) (unboxF u t) := by
  intro H start ok vals as shown b bs e
  unfold unboxF at e
  split at e
  case h_2 => cases e
  case h_1 s v =>
    split at e <;> cases e
    next same =>
    subst same
    obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
    cases rest.nil_left
    obtain ⟨_, _, p, g, rfl, cells, one⟩ := (Reads.box_iff node).mp one
    refine ⟨⟨p, rfl⟩, ?_⟩
    rintro b' outs ⟨rfl, _, g', ⟨⟩, cells', rfl⟩
    have same : H.heap.read p n = some g := width ▸ cells
    cases same.symm.trans cells'
    exact ⟨rfl, Carries.cons_iff.mpr ⟨one.similar sim r, .nil⟩⟩

/-! ## Arrays -/

/-- `array_new`. -/
def newF (t : Nat) : Step
  | [] => some (0, [(t, .arr [])])
  | _ => none

/-- `array_append` for elements of `n` cells. Undefined past `cap`. -/
def appendF (cap n t u : Nat) : Step
  | [(s, .arr vs), (s', v)] =>
    if s = t ∧ s' = u ∧ (vs.length + 1) * n ≤ cap then some (0, [(t, .arr (vs ++ [v]))]) else none
  | _ => none

/-- `array_pop_front` and its variants, with `b` the type of the returned box. -/
def popF (consume : Bool) (t b : Nat) : Step
  | [(s, .arr vs)] => if s = t then
      match vs with
      | [] => some (1, if consume then [] else [(t, .arr [])])
      | v :: rest => some (0, [(t, .arr rest), (b, .box v)])
    else none
  | _ => none

/-- `array_len`, at the declared type `i` of the result. Undefined from `2^32` on. -/
def lenF (t i : Nat) : Step
  | [(s, .arr vs)] => if s = t ∧ vs.length < 2 ^ 32 then some (0, [(i, .num vs.length)]) else none
  | _ => none

/-- `array_get`, with `b` the type of the returned box. -/
def getF (cap rc t i b : Nat) : Step
  | [(s, .used k), (s', .arr vs), (s'', .num x)] => if s = rc ∧ s' = t ∧ s'' = i ∧ k + 1 ≤ cap then
      match vs[x.toNat]? with
      | some v => some (0, [(rc, .used (k + 1)), (b, .box v)])
      | none => some (1, [(rc, .used (k + 1))])
    else none
  | _ => none

/-- `array_new`, at any address the prover picks. -/
theorem rule_new (node : S.decls.node t = some ⟨false, .arr u⟩) (size : S.decls.size t = 2) (pos : 0 < S.decls.size u) :
    Rule S (fun _ => arrayNew) (newF t) := by
  intro H start ok vals as shown b bs e
  unfold newF at e
  split at e <;> cases e
  cases shown.nil_left
  refine ⟨rfl, ?_⟩
  rintro b' outs ⟨rfl, _, p, rfl⟩
  exact ⟨rfl, Carries.cons_iff.mpr ⟨(Reads.arr_iff node).mpr ⟨size.symm, by simp, p, p, [], rfl, pos,
    ⟨trivial, by simp [add_zero']⟩, by simp, by simp⟩, .nil⟩⟩

/-- **`array_append`**, from the store that its code proves. Freshness is not used. -/
theorem rule_append {n : Nat} (node : S.decls.node t = some ⟨false, .arr u⟩) (width : n = S.decls.size u) :
    Rule S (recordSem fun _ => arrayAppend) (appendF S.cap n t u) := by
  intro H start ok vals as shown b bs e
  unfold appendF at e
  split at e
  case h_2 => cases e
  case h_1 s vs s' v =>
    split at e <;> cases e
    next same =>
    obtain ⟨rfl, rfl, small⟩ := same
    obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
    obtain ⟨g', _, rfl, two, rest⟩ := rest.cons_left
    cases rest.nil_left
    obtain ⟨_, _, p, q, _, rfl, _⟩ := (Reads.arr_iff node).mp one
    have len : g'.length = S.decls.size s' := two.length
    refine ⟨⟨p, q, g', rfl⟩, ?_⟩
    rintro b' outs ⟨⟨rfl, _, _, _, ⟨⟩, rfl⟩, stored⟩
    have cells := (stored _ _ _ rfl).read ok.field
    rw [len] at cells ⊢
    exact ⟨rfl, Carries.cons_iff.mpr ⟨Reads.append (W := S.view start H) node one cells two (by simp)
      (width ▸ small), .nil⟩⟩

private theorem next_apart {n : Nat} {a b : Felt} {gs : List Value} (h : Holds W.heap n a b gs) (pos : 0 < n)
    (small : gs.length * n < PRIME) : a = b ↔ gs = [] := by
  constructor
  · intro same
    have d := h.2
    rw [← same] at d
    have := add_left_cancel' ((add_zero' a).trans d)
    have := congrArg Fin.val this
    rw [val_small small, val_small (by rw [PRIME_eq]; decide)] at this
    cases gs with
    | nil => rfl
    | cons g gs =>
      simp only [List.length_cons, Nat.succ_mul] at this
      omega
  · rintro rfl
    rw [h.2]
    simp [add_zero']

/-- `array_pop_front`, `array_snapshot_pop_front`, `array_pop_front_consume`. The box points into the array. -/
theorem rule_pop {n b : Nat} {consume : Bool} (field : S.cap < PRIME) (sim : Similar S.decls R) (r : R u w)
    (node : S.decls.node t = some ⟨false, .arr u⟩) (size : S.decls.size t = 2)
    (box : S.decls.node b = some ⟨false, .box w⟩) (one_cell : S.decls.size b = 1) (width : n = S.decls.size u) :
    Rule S (fun _ => arrayPopFront n consume) (popF consume t b) := by
  intro H start ok vals as shown br bs e
  unfold popF at e
  split at e
  case h_2 => cases e
  case h_1 s vs =>
    split at e
    case isFalse => cases e
    case isTrue same =>
      subst same
      obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
      cases rest.nil_left
      obtain ⟨_, _, p, q, gs, rfl, pos, cells, le, all⟩ := (Reads.arr_iff node).mp one
      have empty := next_apart cells pos (Nat.lt_of_le_of_lt le field)
      have count := all.lengths.1
      refine ⟨⟨p, q, rfl⟩, ?_⟩
      split at e <;> cases e
      · obtain rfl : gs = [] := by simpa using count.symm
        have same := empty.mpr rfl
        rintro b' outs ⟨_, _, ⟨⟩, ⟨_, ne, _⟩ | ⟨rfl, _, rfl⟩⟩
        · exact absurd same ne
        · cases consume
          · exact ⟨rfl, Carries.cons_iff.mpr ⟨one, .nil⟩⟩
          · exact ⟨rfl, .nil⟩
      · next v rest =>
        cases gs with
        | nil => simp at count
        | cons g gs =>
          rw [List.length_cons, List.replicate_succ, Shown.cons_iff] at all
          rintro b' outs ⟨_, _, ⟨⟩, ⟨rfl, _, rfl⟩ | ⟨_, eq, _⟩⟩
          · refine ⟨rfl, Carries.cons_iff.mpr ⟨(Reads.arr_iff node).mpr ⟨size.symm, by simp, _, _, gs, rfl, pos,
              ⟨width ▸ cells.1.2, ?_⟩, ?_, all.2⟩, Carries.cons_iff.mpr ⟨(Reads.box_iff box).mpr
              ⟨one_cell.symm, by simp, p, g, rfl, ?_, all.1.similar sim r⟩, .nil⟩⟩⟩
            · rw [cells.2, Felt.add_assoc', width, ← ofNat'_add, List.length_cons, Nat.succ_mul, Nat.add_comm]
              rfl
            · exact Nat.le_trans (Nat.mul_le_mul_right _ (by simp)) le
            · exact (show S.decls.size u = S.decls.size w from (sim _ _ r).1) ▸ cells.1.1
          · exact absurd (empty.mp eq) (by simp)

/-- `array_len`: the difference of the two pointers is the number of elements. -/
theorem rule_len {n i : Nat} {fits : (2 : Int) ^ 32 - 0 ≤ PRIME} (field : S.cap < PRIME)
    (node : S.decls.node t = some ⟨false, .arr u⟩) (width : n = S.decls.size u) (narrow : n < PRIME)
    (index : S.decls.node i = some ⟨false, .num 0 (2 ^ 32) fits⟩) (size : S.decls.size i = 1) :
    Rule S (fun _ => arrayLength n) (lenF t i) := by
  intro H start ok vals as shown br bs e
  unfold lenF at e
  split at e
  case h_2 => cases e
  case h_1 s vs =>
    split at e <;> cases e
    next same =>
    obtain ⟨rfl, small⟩ := same
    obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
    cases rest.nil_left
    obtain ⟨_, _, p, q, gs, rfl, pos, cells, le, all⟩ := (Reads.arr_iff node).mp one
    have count : vs.length = gs.length := by simpa using all.lengths.1
    subst width
    refine ⟨?_, fun b' outs rel => ?_⟩
    · show (arrayLength _).pre _
      unfold arrayLength
      split <;> exact ⟨p, q, rfl⟩
    · obtain ⟨rfl, rfl⟩ := cells.length pos (Nat.lt_of_le_of_lt le field) narrow rel
      refine ⟨rfl, Carries.cons_iff.mpr ⟨(Reads.num_iff index).mpr ⟨size.symm, by simp, ?_, ?_, ?_⟩, .nil⟩⟩
      · rw [Felt.ofInt_natCast, count]
      · exact Int.natCast_nonneg _
      · exact Int.ofNat_lt.mpr small

/-- `array_get`: the element at the index, or the out-of-bounds branch, and nothing else. -/
theorem rule_get {n rc i b : Nat} {fits : (2 : Int) ^ 32 - 0 ≤ PRIME} (field : S.cap < 2 ^ 128) (sim : Similar S.decls R)
    (r : R u w) (cursor : S.decls.node rc = some ⟨false, .cursor⟩) (node : S.decls.node t = some ⟨false, .arr u⟩)
    (index : S.decls.node i = some ⟨false, .num 0 (2 ^ 32) fits⟩) (box : S.decls.node b = some ⟨false, .box w⟩)
    (one_cell : S.decls.size b = 1) (width : n = S.decls.size u) (narrow : n ≤ 2 ^ 95) :
    Rule S (fun _ => arrayGet n) (getF S.cap rc t i b) := by
  intro H start ok vals as shown br bs e
  unfold getF at e
  split at e
  case h_2 => cases e
  case h_1 s k s' vs s'' x =>
    split at e
    case isFalse => cases e
    case isTrue same =>
      obtain ⟨rfl, rfl, rfl, small⟩ := same
      obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
      obtain ⟨g', _, rfl, two, rest⟩ := rest.cons_left
      obtain ⟨g'', _, rfl, three, rest⟩ := rest.cons_left
      cases rest.nil_left
      obtain ⟨c, rfl, next⟩ := one.advance cursor rfl small
      obtain ⟨_, _, p, q, gs, rfl, pos, cells, le, all⟩ := (Reads.arr_iff node).mp two
      obtain ⟨_, _, rfl, low, high⟩ := (Reads.num_iff index).mp three
      have value : (Felt.ofInt x).val = x.toNat := by
        rw [Felt.val_ofInt]; simp only [PRIME_eq] at *; omega
      have bound : x.toNat < 2 ^ 32 := by omega
      change 0 < S.decls.size u at pos
      change Holds H.heap (S.decls.size u) p q gs at cells
      have le : gs.length * n ≤ S.cap := width ▸ le
      have total : (q - p).val = gs.length * n := by
        rw [cells.2, add_sub_self, ← width]
        exact val_small (Nat.lt_of_le_of_lt le (Nat.lt_trans field (by rw [PRIME_eq]; decide)))
      have offset : x.toNat * n < 2 ^ 128 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ narrow)
        (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right bound (by decide)) (by decide))
      have place : (Felt.ofInt x * Felt.ofNat' n) = Felt.ofNat' (x.toNat * n) := by rw [mul_offset, value]
      have stop : (Felt.ofNat' (x.toNat * n)).val = x.toNat * n :=
        val_small (Nat.lt_trans offset (by rw [PRIME_eq]; decide))
      have inside : x.toNat * n < gs.length * n ↔ x.toNat < gs.length := Nat.mul_lt_mul_right (width ▸ pos)
      have count : vs.length = gs.length := by simpa using all.lengths.1
      refine ⟨⟨c, p, q, _, rfl, by rw [value]; exact bound⟩, ?_⟩
      rintro b' outs ⟨_, _, _, _, ⟨⟩, h⟩
      rw [place] at h
      have test := arrayGet_inRange_iff (q - p) (Felt.ofNat' (x.toNat * n)) (by rw [total]; omega) (by rw [stop]; exact offset)
      rw [total, stop, inside] at test
      have exclusive := not_both_small _ _ (sub_add_sub_add_one (q - p) (Felt.ofNat' (x.toNat * n)))
      split at e <;> cases e
      · next v found =>
        have found := List.getElem?_eq_some_iff.mp found
        have hit : x.toNat < gs.length := count ▸ found.1
        rcases h with ⟨rfl, _, rfl⟩ | ⟨rfl, out, _⟩
        · have read := cells.1.get hit
          have value := (shown_uniform.mp all).2 x.toNat found.1 hit
          rw [found.2] at value
          refine ⟨rfl, Carries.cons_iff.mpr ⟨next, Carries.cons_iff.mpr ⟨(Reads.box_iff box).mpr
            ⟨one_cell.symm, by simp, _, _, rfl, ?_, value.similar sim r⟩, .nil⟩⟩⟩
          have same : S.decls.size u = S.decls.size w := (sim _ _ r).1
          show H.heap.read _ (S.decls.size w) = _
          rw [← same, width]
          exact read
        · exact (exclusive (test.mpr hit) out).elim
      · next none =>
        have miss : ¬x.toNat < gs.length := by
          have := List.getElem?_eq_none_iff.mp none
          omega
        rcases h with ⟨rfl, hit, _⟩ | ⟨rfl, _, rfl⟩
        · exact absurd (test.mp hit) miss
        · exact ⟨rfl, Carries.cons_iff.mpr ⟨next, .nil⟩⟩

end HairyCairoSpec.Refine.Contents
