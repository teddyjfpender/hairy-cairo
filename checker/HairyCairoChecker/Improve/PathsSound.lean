import HairyCairoChecker.Improve.Paths

/-! # The paths are all paths

`explore_sound` says that every finished run of the original fits one of the paths of `Excerpt.paths`. It covers runs
of every prover, at every amount of gas, with every answer of Starknet, and it takes a gas test both ways
(`Level.free`). `Optimized.Valid.on_paths` puts it in front of `Optimized.Valid.carry_blind`: check a list of paths once, and
the property holds for the CASM of each accepted new program.
-/

namespace HairyCairoChecker.Improve.Paths

open HairyCairoChecker.V1 (Casm Cert Sierra ImplCtx)
open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.EndToEnd HairyCairoSpec.Sierra
open HairyCairoSpec.Simulation (Row Listing Lts)
open HairyCairoSpec.Trust (AirFns)
open HairyCairoChecker.Gas.Pointers (strictSem)

/-! ## The literal and the program -/

/-- **The literal is about this comparison.** -/
structure Reads (J : Join) (P : Excerpt) : Prop where
  /-- The entry point. -/
  start : J.pair.old.listing.funcs[P.entry]? = some P.start
  /-- The rows. -/
  row : ∀ i r, P.code.at i = some r → J.pair.old.listing.rows[i]? = some r
  /-- The libfuncs. -/
  lib : ∀ id l, libIn P.libs id = some l → J.pair.decl id = some l.decl ∧ (∀ i, l.impl = some i → J.impl id 0 = some i) ∧
    (l.plain = false → J.takes id = some l.takes) ∧ (∀ b ts, l.gives[b]? = some ts → J.gives id b = some ts) ∧
    (l.impl = some .arrayAppend → (J.code.libfuncs.lookup id).any (·.generic == "array_append") = true)

mutual
theorem shape_eq : ∀ {s t : Shape}, s.beq t = true → s = t
  | .word _, t, h | .cells _, t, h | .array _, t, h | .box _, t, h | .blank _, t, h | .due, t, h | .system, t, h
  | .gas, t, h | .prices, t, h => by cases t <;> simp_all [Shape.beq]
  | .struct _, t, h | .enum _, t, h => by
    cases t <;> simp only [Shape.beq, Bool.false_eq_true] at h
    rw [shapes_eq h]
theorem shapes_eq : ∀ {ss ts : List Shape}, Shape.beqs ss ts = true → ss = ts
  | [], [], _ => rfl
  | s :: ss, t :: ts, h => by
    simp only [Shape.beqs, Bool.and_eq_true] at h
    rw [shape_eq h.1, shapes_eq h.2]
end

/-- One libfunc is read as the literal says. -/
def libOk (J : Join) (l : Lib) : Bool :=
  J.pair.decl l.id == some l.decl && l.impl.all (fun i => J.impl l.id 0 == some i) &&
    (l.plain || (J.takes l.id).any (Shape.beqs · l.takes)) &&
      (l.gives.zipIdx.all fun (ts, b) => (J.gives l.id b).any (Shape.beqs · ts)) &&
      (l.impl != some .arrayAppend || (J.code.libfuncs.lookup l.id).any (·.generic == "array_append"))

/-- **Compare the literal with an accepted pair of programs.** This runs outside the kernel. -/
def _root_.HairyCairoChecker.Improve.Join.reads (J : Join) (P : Excerpt) : Bool :=
  J.pair.old.listing.funcs[P.entry]? == some P.start &&
    (P.code.parts.all fun (a, rows) => rows.zipIdx.all fun (r, k) => J.pair.old.listing.rows[a + k]? == some r) &&
      P.libs.all fun (_, libs) => libs.all (libOk J)

private theorem Rows.at_mem : ∀ {code : Rows} {i : Nat} {r : Row}, code.at i = some r →
    ∃ a rows k, (a, rows) ∈ code.parts ∧ rows[k]? = some r ∧ i = a + k
  | .leaf a rows, i, r, h => by
    unfold Rows.at at h
    split at h
    · exact ⟨a, rows, i - a, List.mem_cons_self .., h, by omega⟩
    · cases h
  | .node _ below above, i, r, h => by
    unfold Rows.at at h
    split at h <;> obtain ⟨a, rows, k, mem, at_, eq⟩ := Rows.at_mem h
    · exact ⟨a, rows, k, List.mem_append_left _ mem, at_, eq⟩
    · exact ⟨a, rows, k, List.mem_append_right _ mem, at_, eq⟩

private theorem libIn_mem : ∀ {libs : List (Nat × List Lib)} {id : Nat} {l : Lib}, libIn libs id = some l →
    l.id = id ∧ ∃ p ∈ libs, l ∈ p.2
  | (a, ls) :: rest, id, l, h => by
    unfold libIn at h
    split at h
    · exact ⟨by simpa using List.find?_some h, _, List.mem_cons_self .., List.mem_of_find?_eq_some h⟩
    · obtain ⟨same, p, mem, inside⟩ := libIn_mem h
      exact ⟨same, p, List.mem_cons_of_mem _ mem, inside⟩

theorem reads_sound {J : Join} {P : Excerpt} (h : J.reads P = true) : Reads J P := by
  simp only [Join.reads, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨start, rows⟩, libs⟩ := h
  refine ⟨start, fun i r at_ => ?_, fun id l found => ?_⟩
  · obtain ⟨a, rs, k, mem, look, rfl⟩ := Rows.at_mem at_
    exact rows _ mem (r, k) (List.mem_zipIdx_iff_getElem?.mpr look)
  · obtain ⟨same, p, mem, inside⟩ := libIn_mem found
    have ok := libs p mem l inside
    subst same
    simp only [libOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, Option.any_eq_true, Option.all_eq_true_iff_get] at ok
    obtain ⟨⟨⟨⟨decl, impl⟩, takes⟩, gives⟩, append⟩ := ok
    refine ⟨decl, fun i some_ => ?_, fun some_ => ?_, fun b ts at_ => ?_, fun is => ?_⟩
    · have := impl (by simp [some_]); simpa [some_] using this
    · rcases takes with yes | ⟨ss, takes, eq⟩
      · rw [some_] at yes; cases yes
      · rw [takes, shapes_eq eq]
    · obtain ⟨us, has, eq⟩ := gives (ts, b) (List.mem_zipIdx_iff_getElem?.mpr at_)
      rw [has, shapes_eq eq]
    · obtain ⟨d, look, named⟩ := append.resolve_left (by simp [is])
      simp [look, named]

/-! ## Implementations that do not depend on the statement -/

private def steady : Impl → Option Impl
  | .arrayPopFront n c => some (.arrayPopFront n c)
  | .unbox n => some (.unbox n)
  | .trim t => some (.trim t)
  | .arrayNew => some .arrayNew
  | .arrayAppend => some .arrayAppend
  | _ => none

private theorem bind_nothing {α β : Type} (o : Option α) : (o.bind fun _ => (none : Option β)) = none := by cases o <;> rfl

private theorem implFor_steady (p : Sierra) (d : V1.Decl) (ctx ctx' : ImplCtx) :
    (p.implFor d ctx).bind steady = (p.implFor d ctx').bind steady := by
  unfold V1.Sierra.implFor
  rcases V1.families.lookup d.generic with _ | fam
  · rfl
  · cases fam <;> first | rfl | simp [steady, Option.bind_assoc]
    all_goals try rfl
    all_goals try (simp only [apply_ite (Option.bind · steady), Option.bind_some, steady, ite_self, bind_nothing])
    · congr 1; funext x; congr 1; funext y; congr 1; funext sizes
      split <;> simp [steady, Option.bind_assoc]
    · congr 1; funext x; congr 1; funext y; congr 1; funext l
      split <;> simp [steady, Option.bind_assoc]

private theorem impl_steady {J : Join} {lib site : Nat} {i k : Impl} (zero : J.impl lib 0 = some i)
    (fixed : steady i = some i) (here : J.impl lib site = some k) : k = i := by
  simp only [Join.impl, Option.bind_eq_bind, Option.bind_eq_some_iff] at zero here
  obtain ⟨d, look, a⟩ := zero
  obtain ⟨d', look', b⟩ := here
  cases look.symm.trans look'
  have := implFor_steady J.code d (V1.metaCtx J.md 0) (V1.metaCtx J.md site)
  rw [a, b, Option.bind_some, Option.bind_some, fixed] at this
  cases k <;> simp_all [steady]


/-! ## Values and terms -/

variable {C : Scene}

private theorem allIs_length : ∀ {ts : List Term} {vs : List Val}, AllIs C ts vs → ts.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [allIs_length h.2]

private theorem allIs_any : ∀ {n : Nat} {vs : List Val}, vs.length = n → AllIs C (List.replicate n .any) vs
  | 0, [], _ => trivial
  | n + 1, _ :: vs, h => ⟨trivial, allIs_any (by simpa using h)⟩

private theorem allIs_append : ∀ {ts us : List Term} {vs ws : List Val}, AllIs C ts vs → AllIs C us ws →
    AllIs C (ts ++ us) (vs ++ ws)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, g => ⟨h.1, allIs_append h.2 g⟩

private theorem allIs_drop : ∀ {n : Nat} {ts : List Term} {vs : List Val}, AllIs C ts vs → AllIs C (ts.drop n) (vs.drop n)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: _, _ :: _, h => allIs_drop (n := n) h.2

private theorem list_is : ∀ {ts : List Term} {vs : List Val}, AllIs C ts vs → (Term.list ts).Is C (.list vs)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => ⟨_, _, rfl, h.1, list_is h.2⟩

private theorem members_is : ∀ {n : Nat} {t : Term} {ts : List Term} {v : Val} {vs : List Val}, t.members n = some ts →
    t.Is C v → v.members n = some vs → AllIs C ts vs
  | 0, t, ts, v, vs, h, is, g => by
    cases t <;> simp only [Term.members, reduceCtorEq, Option.some.injEq] at h
    subst h; cases (show v = .nil from is)
    cases g; trivial
  | n + 1, t, ts, v, vs, h, is, g => by
    cases t <;> simp only [Term.members, reduceCtorEq, Option.map_eq_some_iff] at h
    obtain ⟨us, h, rfl⟩ := h
    obtain ⟨p, q, rfl, a, b⟩ := is
    simp only [Val.members, Option.map_eq_some_iff] at g
    obtain ⟨ws, g, rfl⟩ := g
    exact ⟨a, members_is h b g⟩

private theorem of_is : ∀ v : Val, (Term.of v).Is C v
  | .word _ => rfl
  | .nil => rfl
  | .cons x y => ⟨x, y, rfl, of_is x, of_is y⟩
  | .variant .. | .due .. | .token | .junk .. => trivial

/-- What an outcome says about the results of a branch. -/
def Effect.Right (C : Scene) (o : Effect) (outs : List Val) : Prop := match o with
  | .never => False
  | .gives ts fs => AllIs C ts outs ∧ ∀ f ∈ fs, f.Holds C
  | .unknown => True

private theorem one_is {x : Term} {vs : List Val} (h : AllIs C [x] vs) : ∃ v, vs = [v] ∧ x.Is C v := by
  rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩
  · exact h.elim
  · exact ⟨v, rfl, h.1⟩
  · exact h.2.elim

private theorem two_is {x y : Term} {vs : List Val} (h : AllIs C [x, y] vs) :
    ∃ v w, vs = [v, w] ∧ x.Is C v ∧ y.Is C w := by
  rcases vs with _ | ⟨v, vs⟩
  · exact h.elim
  · obtain ⟨w, rfl, is⟩ := one_is h.2
    exact ⟨v, w, rfl, h.1, is⟩

private theorem three_is {x y z : Term} {vs : List Val} (h : AllIs C [x, y, z] vs) :
    ∃ v w u, vs = [v, w, u] ∧ x.Is C v ∧ y.Is C w ∧ z.Is C u := by
  rcases vs with _ | ⟨v, vs⟩
  · exact h.elim
  · obtain ⟨w, u, rfl, is⟩ := two_is h.2
    exact ⟨v, w, u, rfl, h.1, is⟩

private theorem none_is {vs : List Val} (h : AllIs C [] vs) : vs = [] := by cases vs with | nil => rfl | cons => exact h.elim

private theorem no_facts : ∀ f ∈ ([] : List Found), f.Holds C := nofun

private theorem sum_mod (a b : Nat) : (Felt.ofNat' a + Felt.ofNat' b).val = (a + b) % PRIME := by
  show ((a % PRIME) + (b % PRIME)) % PRIME = _
  exact (Nat.add_mod ..).symm

private theorem opOf_right {op : Op} {args : List Term} {vs outs : List Val} {b : Nat} (all : AllIs C args vs)
    (h : op.accept vs b outs) : (opOf op args b).Right C outs := by
  unfold opOf
  split <;> try trivial
  · obtain ⟨v, rfl, is⟩ := one_is all; cases h; exact ⟨⟨is, trivial⟩, no_facts⟩
  · obtain ⟨v, rfl, is⟩ := one_is all; cases h; exact ⟨⟨is, is, trivial⟩, no_facts⟩
  · obtain ⟨v, rfl, is⟩ := one_is all; cases h; exact ⟨trivial, no_facts⟩
  · cases none_is all; cases h; exact ⟨trivial, no_facts⟩
  · cases none_is all; cases h; exact ⟨⟨of_is _, trivial⟩, no_facts⟩
  · simp only [Op.accept, Op.run] at h
    split at h <;> cases h
    exact ⟨⟨list_is all, trivial⟩, no_facts⟩
  · obtain ⟨v, rfl, is⟩ := one_is all
    simp only [Op.accept, Op.run, Option.map_eq_some_iff] at h
    obtain ⟨ws, g, h⟩ := h
    cases h
    split
    · exact ⟨members_is ‹_› is g, no_facts⟩
    · trivial
  · obtain ⟨v, rfl, p, q, rfl, is, p', q', rfl, is', nil⟩ := one_is all
    cases (show p = _ from is); cases (show p' = _ from is'); cases (show q' = _ from nil)
    simp only [Op.accept, Op.run, Option.map_eq_some_iff] at h
    obtain ⟨⟨lo, hi⟩, g, h⟩ := h
    obtain ⟨same, a, b⟩ := Val.limbs_iff.mp g
    cases same; cases h
    refine ⟨⟨rfl, rfl, trivial⟩, fun f mem => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact a
    · exact b
  · obtain ⟨v, rfl, is⟩ := one_is all; cases h; exact ⟨⟨⟨v, rfl, is⟩, trivial⟩, no_facts⟩
  · obtain ⟨v, rfl, p, rfl, is⟩ := one_is all
    simp only [Op.accept, Op.run] at h
    split at h <;> cases h
    simp only [↓reduceIte]
    exact ⟨⟨is, trivial⟩, no_facts⟩
  · obtain ⟨v, w, rfl, -, is⟩ := two_is all
    cases (show w = _ from is)
    simp only [Op.accept, Op.run] at h
    split at h
    · split at h <;> cases h
      · refine ⟨⟨trivial, rfl, trivial⟩, fun f mem => ?_⟩
        cases List.mem_singleton.mp mem
        assumption
      · refine ⟨⟨trivial, trivial, trivial, trivial⟩, fun f mem => ?_⟩
        cases List.mem_singleton.mp mem
        exact Nat.not_lt.mp ‹_›
    · cases h
  · obtain ⟨v, w, u, rfl, -, is, is'⟩ := three_is all
    cases (show w = _ from is); cases (show u = _ from is')
    simp only [Op.accept, Op.run] at h
    split at h
    · split at h <;> cases h
      all_goals
        refine ⟨⟨trivial, rfl, trivial⟩, fun f mem => ?_⟩
        cases List.mem_singleton.mp mem
        first | assumption | exact Nat.not_lt.mp ‹_›
    · cases h
  · obtain ⟨v, w, u, rfl, -, is, is'⟩ := three_is all
    cases (show w = _ from is); cases (show u = _ from is')
    simp only [Op.accept, Op.run] at h
    split at h
    · split at h <;> cases h
      all_goals
        refine ⟨⟨trivial, rfl, trivial⟩, fun f mem => ?_⟩
        cases List.mem_singleton.mp mem
        first | assumption | exact Nat.not_lt.mp ‹_›
    · cases h
  · obtain ⟨v, w, rfl, is, is'⟩ := two_is all
    cases (show v = _ from is); cases (show w = _ from is')
    cases h
    exact ⟨⟨congrArg Val.word (sum_mod ..).symm, trivial⟩, no_facts⟩

private theorem isWord_lt : ∀ {n : Num}, n.isWord = true → n.eval C < PRIME := by
  intro n h
  cases n <;> first | exact Fin.isLt _ | cases h

private theorem functionOf_right {i : Impl} {args : List Term} {vs outs : List Val} {b : Nat} (all : AllIs C args vs)
    (len : ∀ ts fs, functionOf i args b = .gives ts fs → outs.length = ts.length)
    (h : Join.outcome C.air i vs = some (b, outs)) : (functionOf i args b).Right C outs := by
  unfold functionOf
  split <;> try trivial
  · obtain ⟨v, w, rfl, is, is'⟩ := two_is all
    cases (show v = _ from is); cases (show w = _ from is')
    cases h
    have one := len _ _ rfl
    simp only [List.length_map, List.length_singleton] at one
    obtain ⟨c, eq⟩ := List.length_eq_one_iff.mp one
    refine ⟨?_, no_facts⟩
    simp only [eq, List.map_cons, List.map_nil]
    exact ⟨by simp only [Term.Is, Num.eval, hashOf, eq, List.headD_cons], trivial⟩
  · obtain ⟨v, rfl, is⟩ := one_is all
    cases (show v = _ from is); cases h
    exact ⟨⟨rfl, trivial⟩, no_facts⟩
  · obtain ⟨v, w, rfl, is, is'⟩ := two_is all
    cases (show v = _ from is); cases (show w = _ from is')
    cases h
    exact ⟨⟨rfl, trivial⟩, no_facts⟩
  · obtain ⟨v, w, rfl, is, is'⟩ := two_is all
    cases (show v = _ from is); cases (show w = _ from is')
    cases h
    refine ⟨⟨?_, trivial⟩, no_facts⟩
    split
    · rename_i zero
      obtain ⟨w, rfl⟩ := zero
      refine congrArg Val.word ?_
      show (Felt.ofNat' _ - Felt.ofNat' 0).val = _
      rw [Felt.val_sub, Felt.val_ofNat', Felt.val_ofNat', Nat.mod_eq_of_lt (a := Num.eval C _) (isWord_lt w), Nat.zero_mod,
        Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt (isWord_lt w)]
    · rfl
  · obtain ⟨v, rfl, is⟩ := one_is all
    cases (show v = _ from is)
    simp only [Join.outcome] at h
    split at h <;> cases h
    · refine ⟨trivial, fun f mem => ?_⟩
      cases List.mem_singleton.mp mem
      assumption
    · refine ⟨⟨rfl, trivial⟩, fun f mem => ?_⟩
      cases List.mem_singleton.mp mem
      assumption
  · obtain ⟨v, rfl, is⟩ := one_is all
    cases (show v = _ from is)
    rename_i len_ x
    have same (w : x.isWord = true) : (Felt.ofNat' (x.eval C) + Felt.ofInt ((0 : Nat) : Int)).val = x.eval C := by
      rw [show Felt.ofInt ((0 : Nat) : Int) = Felt.ofNat' 0 from rfl, sum_mod, Nat.add_zero, Nat.mod_eq_of_lt (isWord_lt w)]
    simp only [Join.outcome, decide_eq_true_eq] at h
    split at h <;> cases h
    all_goals
      first
      | refine ⟨⟨rfl, trivial⟩, fun f mem => ?_⟩
      | refine ⟨trivial, fun f mem => ?_⟩
      split at mem
      · rename_i w
        cases List.mem_singleton.mp mem
        rename_i test
        rw [same w] at test
        first | exact test | exact Nat.not_lt.mp test
      · cases mem
  · obtain ⟨v, w, rfl, is, is'⟩ := two_is all
    cases (show v = _ from is); cases (show w = _ from is')
    simp only [Join.outcome, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rename_i x y
    by_cases same : x.eval C = y.eval C
    all_goals
      simp only [same, ite_true, ite_false, Nat.one_ne_zero]
      refine ⟨trivial, fun f mem => ?_⟩
      cases List.mem_singleton.mp mem
      exact same
  · cases none_is all
    cases h
    exact ⟨⟨rfl, trivial⟩, no_facts⟩


/-! ## Boxes, arrays and replies -/

private theorem kept_inj : ∀ {v w : Value}, Shape.kept v = Shape.kept w → v = w
  | [], [], _ => rfl
  | a :: v, b :: w, h => by
    simp only [Shape.kept, List.map_cons, Val.list, Val.cons.injEq, Val.word.injEq] at h
    rw [Fin.ext h.1, kept_inj (v := v) (w := w) h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Shape.kept, Val.list] at h

private theorem back (c : Felt) : Felt.ofNat' c.val = c :=
  Fin.ext (by rw [Felt.val_ofNat', Nat.mod_eq_of_lt c.isLt])

private theorem next_cell (c : Felt) (k : Nat) : c + Felt.ofNat' k + Felt.ofNat' 1 = c + Felt.ofNat' (k + 1) := by
  rw [Felt.add_assoc']
  exact congrArg (c + ·) (Fin.ext (sum_mod k 1))

private theorem mapM_get {H : Heap} : ∀ {l : List Nat} {f : Nat → Nat} {v : Value}, l.mapM (fun i => H (f i)) = some v →
    v = l.map fun i => (H (f i)).getD 0
  | [], _, v, h => by simpa using h.symm
  | i :: l, f, v, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨c, a, w, b, rfl⟩ := h
    simp [a, mapM_get b]

private theorem read_between {H : Heap} {p : Felt} {n : Nat} {v : Value} (h : H.read p n = some v) :
    v = Shape.between H p.val (p.val + n) := by
  rw [Shape.between, Nat.add_sub_cancel_left]; exact mapM_get h

private theorem read_length {H : Heap} {p : Felt} {n : Nat} {v : Value} (h : H.read p n = some v) : v.length = n := by
  rw [read_between h]; simp [Shape.between]

private theorem opened_is {at_ : Nat → Num} : ∀ {ss : List Shape} {i : Nat} {v : Value},
    (∀ j c, v[j]? = some c → (at_ (i + j)).eval C = c.val) → v.length = Shape.total ss →
      (opened at_ ss i).Is C (.list (Shape.readAll ss v))
  | [], _, _, _, _ => rfl
  | s :: ss, i, v, cells, len => by
    have tail : (opened at_ ss (i + s.size)).Is C (.list (Shape.readAll ss (v.drop s.size))) := by
      refine opened_is (fun j c at_ => ?_) (by simp only [List.length_drop, len, Shape.total]; omega)
      rw [Nat.add_assoc]; exact cells _ _ (by simpa using at_)
    cases s
    case word l =>
      obtain ⟨c, w, rfl⟩ : ∃ c w, v = c :: w := by
        cases v with
        | nil => simp [Shape.total, Shape.size] at len; omega
        | cons c w => exact ⟨c, w, rfl⟩
      refine ⟨_, _, rfl, ?_, tail⟩
      have := cells 0 c rfl
      simp only [Nat.add_zero] at this
      simp [Term.Is, Shape.read, Shape.size, this]
    all_goals exact ⟨_, _, rfl, trivial, tail⟩

private theorem reading_one {s : Shape} {ins : List Value} {v : Val} (h : readings [s] ins = [v]) (len : ins.length = 1) :
    ∃ x, ins = [x] ∧ s.read x = v := by
  match ins, len with
  | [x], _ => exact ⟨x, rfl, by simpa [readings] using h⟩

/-- An array that is one longer. -/
private theorem built_is {xs : List Num} {x : Num} {p : Felt}
    (cells : ∀ j n, xs[j]? = some n → C.heap (p.val + j) = some (Felt.ofNat' (n.eval C)))
    (last : C.heap (p.val + xs.length) = some (Felt.ofNat' (x.eval C))) :
    ∀ j n, (xs ++ [x])[j]? = some n → C.heap (p.val + j) = some (Felt.ofNat' (n.eval C)) := by
  intro j n look
  rcases Nat.lt_trichotomy j xs.length with lt | rfl | gt
  · exact cells j n (by rwa [List.getElem?_append_left lt] at look)
  · simp at look; exact look ▸ last
  · rw [List.getElem?_eq_none (by simp; omega)] at look; cases look

private theorem otherOf_right {i : Impl} {takes : List Shape} {gives : List (List Shape)} {args : List Term}
    {vs outs : List Val} {b : Nat} {R : RunContext} (heap : C.heap = R.heap) (field : Refine.FieldMemory R.heap)
    (all : AllIs C args vs) {ts : List Shape} (at_ : ∀ us, gives[b]? = some us → us = ts) {ins res : List Value} (rel : (i.sem R).rel b ins res)
    (kept_ : i = .arrayAppend → Refine.AppendStored R.heap ins)
    (hi : readings takes ins = vs) (ho : readings ts res = outs) : (otherOf i takes gives args b).Right C outs := by
  unfold otherOf
  split <;> try trivial
  · obtain ⟨v, rfl, is⟩ := one_is all
    obtain ⟨x, y, rfl, h⟩ := rel
    have := kept_inj ((List.cons.inj hi).1.trans is)
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl⟩ := this
    rcases h with ⟨rfl, ne, rfl⟩ | ⟨rfl, eq, rfl⟩
    · cases at_ _ rfl
      subst ho
      refine ⟨⟨congrArg (fun z => Shape.kept [z, C.last]) (next_cell _ _), rfl, trivial⟩, fun f mem => ?_⟩
      cases List.mem_singleton.mp mem
      exact ne
    · cases at_ _ rfl
      subst ho
      refine ⟨⟨rfl, trivial⟩, fun f mem => ?_⟩
      cases List.mem_singleton.mp mem
      exact eq
  · obtain ⟨rfl, p, v, rfl, read, rfl⟩ := rel
    cases at_ _ rfl
    obtain ⟨w, rfl, is⟩ := one_is all
    have := kept_inj ((List.cons.inj hi).1.trans is)
    simp only [List.cons.injEq, and_true] at this
    subst this ho
    cases read_between read
    refine ⟨⟨?_, trivial⟩, no_facts⟩
    simp [Term.Is, Num.eval, Scene.word, heap, Shape.between, Shape.read]
  · obtain ⟨rfl, p, v, rfl, read, rfl⟩ := rel
    cases at_ _ rfl
    simp only [↓reduceIte]
    split <;> try trivial
    rename_i size
    obtain ⟨rfl, size⟩ := size
    obtain ⟨w, rfl, q, data, is, told, cell⟩ := one_is all
    have := kept_inj ((List.cons.inj hi).1.trans is)
    simp only [List.cons.injEq, and_true] at this
    subst this ho
    refine ⟨⟨opened_is (fun j c look => ?_) ((read_length read).trans size.symm), trivial⟩, no_facts⟩
    rw [read_between read, ← heap] at look
    simp [Num.eval, Scene.told, told, cell, look]
  · obtain ⟨v, rfl, is⟩ := one_is all
    obtain ⟨x, rfl, h⟩ := rel
    have same := Val.word.inj ((List.cons.inj hi).1.trans is)
    rcases h with ⟨rfl, eq, rfl⟩ | ⟨rfl, ne, rfl⟩
    · subst ho
      refine ⟨by cases ts <;> trivial, fun f mem => ?_⟩
      cases List.mem_singleton.mp mem
      exact same.symm.trans (congrArg Fin.val eq)
    · cases at_ _ rfl
      subst ho
      refine ⟨⟨by simp [Term.Is, Shape.read, same], trivial⟩, fun f mem => ?_⟩
      cases List.mem_singleton.mp mem
      exact fun eq => ne (Fin.ext (same.trans eq))
  · obtain ⟨rfl, rfl, p, rfl⟩ := rel
    cases at_ _ rfl
    subst ho
    exact ⟨⟨⟨p, congrArg (fun q => Shape.kept [p, q]) (Fin.ext (by
      rw [Felt.val_add]; exact (Nat.mod_eq_of_lt p.isLt).symm)), nofun⟩, trivial⟩, no_facts⟩
  · obtain ⟨rfl, a, e, w, rfl, rfl⟩ := rel
    cases at_ _ rfl
    obtain ⟨u, u', eq, ⟨p, is, cells⟩, is'⟩ := two_is all
    rw [eq] at hi
    simp only [readings, List.zipWith_cons_cons, List.zipWith_nil_left, List.cons.injEq, and_true] at hi
    have := kept_inj (hi.1.trans is)
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl⟩ := this
    have word := hi.2.trans is'
    obtain ⟨c, rfl⟩ : ∃ c, w = [c] := by
      match w, word with
      | [c], _ => exact ⟨c, rfl⟩
      | [], h | _ :: _ :: _, h => cases h
    rename_i xs x
    have stored := (kept_ rfl _ _ _ rfl).read field
    subst ho
    refine ⟨⟨⟨a, ?_, built_is cells ?_⟩, trivial⟩, no_facts⟩
    · exact congrArg (fun q => Shape.kept [a, q]) (by rw [List.length_append]; exact next_cell _ _)
    · have look : R.heap ((a + Felt.ofNat' xs.length).val) = some c := by
        cases at_end : R.heap ((a + Felt.ofNat' xs.length).val) with
        | none => simp [Heap.read, at_end] at stored
        | some d => simpa [Heap.read, at_end] using stored
      have cell : (a + Felt.ofNat' xs.length).val = (a.val + xs.length) % PRIME := by
        rw [Felt.val_add, Felt.val_ofNat', Nat.add_mod_mod]
      rw [heap, field, ← cell, look, ← Val.word.inj word, back]


/-! ## One statement -/

variable {J : Join} {P : Excerpt} {F : AirFns} {R : RunContext} {refund : Nat → List Val → Nat}

private theorem allows_right {l : Lib} {i : Impl} {args : List Term} {vs outs : List Val} {b : Nat}
    (heap : C.heap = R.heap) (field : Refine.FieldMemory R.heap)
    (append : i = .arrayAppend → (J.code.libfuncs.lookup l.id).any (·.generic == "array_append") = true) (all : AllIs C args vs) (impl : J.impl l.id 0 = some i) (takes : J.takes l.id = some l.takes)
    (gives : ∀ b ts, l.gives[b]? = some ts → J.gives l.id b = some ts) (h : J.Allows F R l.id vs b outs) :
    (otherOf i l.takes l.gives args b).Right C outs := by
  obtain ⟨site, sem, op, ins, res, ss, ts, raw, here, hs, ht, -, rel, -, -, -, hi, ho⟩ := h
  cases takes.symm.trans hs
  by_cases fixed : steady i = some i
  · cases impl_steady impl fixed here
    have strict := (raw_strict (R := R) (b := b) (ins := ins) (outs := res) raw here (by rintro rfl; cases fixed)).2 rel
    refine otherOf_right heap field all (fun us at_ => ?_) ?_ (fun is => ?_) hi ho
    · exact Option.some.inj ((gives _ _ at_).symm.trans ht)
    · cases i <;> first | exact strict | cases fixed
    · simp only [Join.raw, append is, ite_true, Option.map_eq_some_iff] at raw
      obtain ⟨_, -, rfl⟩ := raw
      exact rel.2
  · unfold otherOf
    split <;> first | trivial | exact (fixed rfl).elim

private theorem outcome_gives {n : Nat} {args ts : List Term} {vs outs : List Val} (all : AllIs C args vs) (h : AllIs C ts outs) :
    AllIs C (List.replicate (min n args.length) .any ++ ts) (vs.take n ++ outs) :=
  allIs_append (allIs_any (by rw [List.length_take, allIs_length all])) h

private theorem act_right {l : Lib} {act_ : Act Val} {args : List Term} {vs outs : List Val} {b m : Nat}
    {mode : Mode} {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {site : Nat} {w w' : Wallet} {es : List Mark}
    (air : C.air = F) (heap : C.heap = R.heap) (field : Refine.FieldMemory R.heap) (all : AllIs C args vs)
    (decl : J.pair.decl l.id = some l.decl)
    (append : l.impl = some .arrayAppend → (J.code.libfuncs.lookup l.id).any (·.generic == "array_append") = true)
    (impl : ∀ i, l.impl = some i → J.impl l.id 0 = some i) (takes : l.plain = false → J.takes l.id = some l.takes)
    (gives : ∀ b ts, l.gives[b]? = some ts → J.gives l.id b = some ts)
    (known : model (J.others F R refund) J.pair.decl l.id = some act_) (quiet : ∀ ws, l.decl ≠ .syscall ws)
    (len : outs.length = m) (does : Does mode host price site act_ w vs es b outs w') :
    asks es = [] ∧ ((∀ ts fs, act l args b = .gives ts fs → ts.length = m) → (act l args b).Right C outs) := by
  simp only [model, decl] at known
  unfold act
  split at known
  · rename_i op same
    cases known
    rw [Option.some.inj same]
    simp only
    have pure_ : ∀ {accept honest sound}, Does mode host price site (.pure accept honest sound) w vs es b outs w' →
        (accept vs b outs) ∧ es = [] := by
      rintro _ _ sound ⟨h⟩
      refine ⟨?_, rfl⟩
      split at h
      · exact sound h
      · exact h
    by_cases one : op = .withdraw
    · subst one; exact ⟨by cases does <;> rfl, fun _ => by unfold opOf; split <;> first | trivial | contradiction⟩
    by_cases two : op = .refund
    · subst two; exact ⟨by cases does; rfl, fun _ => by unfold opOf; split <;> first | trivial | contradiction⟩
    have form : op.act = .pure op.accept op.run Op.run_accept := by cases op <;> first | rfl | contradiction
    rw [form] at does
    obtain ⟨acc, rfl⟩ := pure_ does
    exact ⟨rfl, fun _ => opOf_right all acc⟩
  · rename_i ws same; exact (quiet ws (Option.some.inj same)).elim
  · rename_i n same
    cases known
    rw [Option.some.inj same]
    cases does with
    | pure h =>
      simp only [ite_self] at h
      refine ⟨rfl, fun long => ?_⟩
      cases some_ : l.impl with
      | none => trivial
      | some i =>
        simp only [some_] at long ⊢
        simp only [Others.call, Join.others, Join.apply, impl i some_, Option.map_eq_some_iff] at h
        obtain ⟨⟨b', rest⟩, eq, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Option.bind_eq_bind, Option.bind_some] at eq
        rw [← air] at eq
        cases what : functionOf i (args.drop n) b' with
        | never =>
          have := functionOf_right (allIs_drop (n := n) all) (by simp [what]) eq
          rwa [what] at this
        | unknown => trivial
        | gives ts fs =>
          simp only [what] at long ⊢
          have size := long _ _ rfl
          have counts := allIs_length all
          have right := functionOf_right (allIs_drop (n := n) all) (fun ts' fs' e => by
            cases what.symm.trans e
            simp only [List.length_append, List.length_replicate, List.length_take] at size len
            omega) eq
          rw [what] at right
          exact ⟨outcome_gives all right.1, right.2⟩
  · rename_i same
    cases known; rw [Option.some.inj same]
    cases does; exact ⟨rfl, fun _ => trivial⟩
  · rename_i same
    cases known; rw [Option.some.inj same]
    cases does; exact ⟨rfl, fun _ => trivial⟩
  · rename_i same
    cases known; rw [Option.some.inj same]
    cases does with
    | pure h =>
      refine ⟨rfl, fun _ => ?_⟩
      cases some_ : l.impl with
      | none => trivial
      | some i =>
        refine allows_right (F := F) heap field (fun is => append (is ▸ some_)) all (impl i some_) (takes (by simp [Lib.plain, Option.some.inj same])) gives ?_
        split at h
        · cases h
        · exact h
  · cases known


/-! ## System calls -/

/-- The host sees the array that the program made, also where it wraps around the end of the field. -/
theorem built_span {H : Heap} (heap : C.heap = H) {xs : List Num} (small : xs.length < PRIME) {p : Felt}
    (cells : ∀ j n, xs[j]? = some n → C.heap (p.val + j) = some (Felt.ofNat' (n.eval C))) :
    Shape.span H p.val (p + Felt.ofNat' xs.length).val = xs.map fun n => Felt.ofNat' (n.eval C) := by
  have len : ((p + Felt.ofNat' xs.length).val + PRIME - p.val) % PRIME = xs.length := by
    have := p.isLt
    rw [Felt.val_add, Felt.val_ofNat', Nat.add_mod_mod]
    rcases Nat.lt_or_ge (p.val + xs.length) PRIME with lt | ge
    · rw [Nat.mod_eq_of_lt lt, show p.val + xs.length + PRIME - p.val = xs.length + PRIME by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt small]
    · rw [Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt (a := p.val + xs.length - PRIME) (by omega),
        show p.val + xs.length - PRIME + PRIME - p.val = xs.length by omega, Nat.mod_eq_of_lt small]
  refine List.ext_getElem? fun j => ?_
  simp only [Shape.span, len, List.getElem?_map, ← heap]
  by_cases lt : j < xs.length
  · rw [List.getElem?_range lt, List.getElem?_eq_getElem lt]
    simp [cells j _ (List.getElem?_eq_getElem lt)]
  · rw [List.getElem?_eq_none (by simpa using lt), List.getElem?_eq_none (by omega)]; rfl

/-- The host sees the numbers that the path knows. -/
private theorem sent_one {H : Heap} (heap : C.heap = H) {s : Shape} {t : Term} {v : Val} {ns : List Num}
    (eq : sent s t = some ns) (is : t.Is C v) : Shape.content H s v = ns.map fun n => Felt.ofNat' (n.eval C) := by
  unfold sent at eq
  split at eq
  · cases eq
    cases (show v = _ from is)
    simp [Shape.content, Val.numbers]
  · split at eq <;> cases eq
    obtain ⟨p, rfl, cells⟩ := is
    simpa [Shape.content, Shape.kept, Val.list, Val.numbers] using built_span heap ‹_› cells
  · split at eq <;> cases eq
    obtain ⟨_, _, rfl, ⟨p, rfl, cells⟩, nil⟩ := is
    cases (show _ = Val.nil from nil)
    simpa [Shape.content, Shape.contentAll, Shape.kept, Val.list, Val.numbers] using built_span heap ‹_› cells
  · cases eq

private theorem sent_is {H : Heap} (heap : C.heap = H) : ∀ {ss : List Shape} {ts : List Term} {vs : List Val}, AllIs C ts vs →
    Sent C (List.zipWith sent ss ts) (Join.contents H ss vs)
  | [], _, _, _ => trivial
  | _ :: _, [], [], _ => trivial
  | s :: ss, t :: ts, v :: vs, h => by
    exact ⟨fun ns eq => sent_one heap eq h.1, sent_is heap h.2⟩

private theorem replied_is {H : Heap} (heap : C.heap = H) {k : Nat} {all : List (List Felt)}
    (told : C.answers[k]? = some (.done all)) : ∀ {ss : List Shape} {data : List Value} {a j : Nat},
    Join.valuesAt H a ss = some data →
      (∀ i x, (Join.contents H ss (readings ss data))[i]? = some x → all[j + i]? = some x) →
      AllIs C (replied k ss j) (readings ss data)
  | [], data, _, _, _, _ => by simp [replied, readings, AllIs]
  | s :: ss, data, a, j, h, has => by
    simp only [Join.valuesAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, one, more, rest, rfl⟩ := h
    have tail : AllIs C (replied k ss (j + 1)) (readings ss more) :=
      replied_is heap told rest fun i y at_ => by
        rw [Nat.add_right_comm, Nat.add_assoc]; exact has (i + 1) y (by simpa [Join.contents, readings] using at_)
    have head := has 0 _ (by simp only [Join.contents, readings, List.zipWith_cons_cons, List.getElem?_cons_zero]; rfl)
    have cell (n : s.size = 1) : ∃ c, x = [c] := by
      rw [n] at one
      simp only [List.range_succ, List.range_zero, List.nil_append, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at one
      obtain ⟨c, -, _, rfl, rfl⟩ := one
      exact ⟨c, rfl⟩
    cases s
    case word l =>
      obtain ⟨c, rfl⟩ := cell rfl
      refine ⟨?_, tail⟩
      simp only [Shape.read, Shape.content, Val.numbers, List.map_cons, List.map_nil, back, Nat.add_zero] at head
      simp [Term.Is, Shape.read, Num.eval, Scene.told, told, head]
    case box n =>
      obtain ⟨c, rfl⟩ := cell rfl
      refine ⟨⟨c, all, rfl, told, ?_⟩, tail⟩
      simpa [Shape.read, Shape.content, Shape.kept, Val.list, Val.numbers, heap] using head
    all_goals exact ⟨trivial, tail⟩

/-- A success gives the data of the answer. -/
private theorem reply_success {lib : Nat} {vs outs : List Val} {a : Answer} {ts : List Shape} (gives : J.gives lib 0 = some ts)
    (h : J.reply R.heap lib vs a = some (0, outs)) : ∃ p q data at_,
      outs = p :: q :: readings (ts.drop 2) data ∧ Join.valuesAt R.heap at_ (ts.drop 2) = some data ∧
        a = .done (Join.contents R.heap (ts.drop 2) (readings (ts.drop 2) data)) := by
  have never {n : Nat} {o : List Val} : ¬ some (1, List.replicate n Val.token) = some (0, o) := by simp
  unfold Join.reply at h
  split at h
  · split at h
    · rename_i b outs' rec_
      split at h
      · rename_i ss look
        split at h
        · rename_i good
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          cases gives.symm.trans look
          simp only [Join.recorded, Option.bind_eq_bind, Option.bind_eq_some_iff] at rec_
          obtain ⟨op, -, rec_⟩ := rec_
          split at rec_
          · split at rec_
            · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at rec_
              obtain ⟨flag, -, us, look', data, read, zero, eq⟩ := rec_
              rw [zero] at look'
              cases gives.symm.trans look'
              subst eq
              refine ⟨_, _, data, _, rfl, read, ?_⟩
              simpa [Join.answer] using good.2.symm
            · simp at rec_
          · simp at rec_
        · exact (never h).elim
      · exact (never h).elim
    · exact (never h).elim
  · cases h

/-- A failure gives its reason, or a token if the reply is not the one in the record. -/
private theorem reply_failure {lib : Nat} {vs outs : List Val} {a : Answer} {s t : Shape} {n : Nat}
    (gives : J.gives lib 1 = some [s, t, .array n]) (len : outs.length = 3)
    (h : J.reply R.heap lib vs a = some (1, outs)) : ∃ p q v, outs = [p, q, v] ∧
      (v = .token ∨ ∃ x y : Felt, v = Shape.kept [x, y] ∧ a = .failed (Shape.span R.heap x.val y.val)) := by
  have other {m : Nat} {o : List Val} (len : o.length = 3) (h : some (1, List.replicate m Val.token) = some (1, o)) :
      ∃ p q v, o = [p, q, v] ∧
        (v = .token ∨ ∃ x y : Felt, v = Shape.kept [x, y] ∧ a = .failed (Shape.span R.heap x.val y.val)) := by
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
    subst h
    simp only [List.length_replicate] at len
    subst len
    exact ⟨_, _, _, rfl, .inl rfl⟩
  unfold Join.reply at h
  split at h
  · split at h
    · rename_i b outs' rec_
      split at h
      · rename_i ss look
        split at h
        · rename_i good
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          cases gives.symm.trans look
          simp only [Join.recorded, Option.bind_eq_bind, Option.bind_eq_some_iff] at rec_
          obtain ⟨op, -, rec_⟩ := rec_
          split at rec_
          · split at rec_
            · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at rec_
              obtain ⟨flag, -, us, look', data, read, one, eq⟩ := rec_
              rw [one] at look'
              cases gives.symm.trans look'
              subst eq
              simp only [List.drop_succ_cons, List.drop_zero, Join.valuesAt, Option.bind_eq_bind, Option.bind_eq_some_iff,
                Option.pure_def, Option.some.injEq] at read
              obtain ⟨v, cells, _, rfl, rfl⟩ := read
              obtain ⟨x, y, rfl⟩ : ∃ x y, v = [x, y] := by
                have := HairyCairoSpec.Refine.mapM_length cells
                match v, this with
                | [x, y], _ => exact ⟨x, y, rfl⟩
              refine ⟨_, _, _, rfl, .inr ⟨x, y, rfl, ?_⟩⟩
              simpa [Join.answer, Join.contents, readings, Shape.read, Shape.content, Shape.kept, Val.list, Val.numbers] using
                good.2.symm
            · simp at rec_
          · simp at rec_
        · exact other len h
      · exact other len h
    · exact other len h
  · cases h

private theorem ask_right {l : Lib} {op : SystemCall} {act_ : Act Val} {args : List Term} {vs outs : List Val} {b m k : Nat}
    {mode : Mode} {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {site : Nat} {w w' : Wallet} {es : List Mark}
    {ws : List Nat} (heap : C.heap = R.heap) (all : AllIs C args vs) (decl : J.pair.decl l.id = some (.syscall ws))
    (impl : J.impl l.id 0 = some (.syscallFrame op)) (takes : J.takes l.id = some l.takes)
    (gives : ∀ b ts, l.gives[b]? = some ts → J.gives l.id b = some ts) (some_ : ∃ ts, l.gives[0]? = some ts)
    (known : model (J.others F R refund) J.pair.decl l.id = some act_)
    (len : outs.length = m) (does : Does mode host price site act_ w vs es b outs w') :
    ∃ e, asks es = [e] ∧ Ask.Is C ⟨op, List.zipWith sent (l.takes.drop 2) (args.drop 2), b == 0⟩ e ∧
      (C.answers[k]? = some e.response.answer →
        AllIs C (l.results k b m) outs) := by
  simp only [model, decl, Option.some.injEq] at known
  subst known
  cases does with
  | @ask _ _ _ _ _ _ h q sent told reply =>
    refine ⟨⟨q, host h q⟩, rfl, ?_⟩
    have first : J.gives l.id 0 = some (l.gives.headD []) := by
      obtain ⟨ts, at_⟩ := some_
      refine gives _ _ ?_
      cases g : l.gives <;> simp_all
    simp only [Join.others, Join.request, Join.call, impl, takes, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at sent
    split at sent
    · simp only [Option.some.injEq, Prod.mk.injEq] at sent
      by_cases zero : b = 0
      · subst zero
        obtain ⟨p, r, data, at_, rfl, read, ans⟩ := reply_success first reply
        refine ⟨⟨sent.1.symm, sent.2 ▸ sent_is heap (allIs_drop all), fun _ => ⟨_, ans⟩⟩, fun here => ?_⟩
        rw [Lib.results, ite_eq_left rfl]
        exact ⟨trivial, trivial, replied_is heap (here.trans (congrArg some ans)) read
          fun i x at_ => by simpa using at_⟩
      · refine ⟨⟨sent.1.symm, sent.2 ▸ sent_is heap (allIs_drop all), fun yes => (zero (by simpa using yes)).elim⟩, fun here => ?_⟩
        rw [Lib.results, ite_eq_right zero]
        split
        · rename_i one; subst one
          split
          · rename_i s t n at_
            have failure := gives _ _ at_
            split
            · rename_i three; subst three
              obtain ⟨p, q, v, rfl, is⟩ := reply_failure failure len reply
              refine ⟨trivial, trivial, ?_, trivial⟩
              rcases is with rfl | ⟨x, y, rfl, eq⟩
              · exact .inl rfl
              · exact .inr ⟨x, y, rfl, by rw [here, eq, heap]⟩
            · exact allIs_any len
          · exact allIs_any len
        · exact allIs_any len
    · cases sent

/-! ## All paths -/

/-- The variables hold what the names say. -/
private def EnvIs (C : Scene) (e : Refine.Env Term) (E : Refine.Env Val) : Prop :=
  ∀ v t, e.find? v = some t → ∃ w, E.find? v = some w ∧ t.Is C w

private theorem env_get {e : Refine.Env Term} {E : Refine.Env Val} (h : EnvIs C e E) :
    ∀ {args : List Nat} {ts : List Term} {vs : List Val}, e.get args = some ts → E.get args = some vs → AllIs C ts vs
  | [], ts, vs, a, b => by
    cases (show ts = [] by simpa [Refine.Env.get] using a.symm)
    cases (show vs = [] by simpa [Refine.Env.get] using b.symm)
    trivial
  | x :: args, ts, vs, a, b => by
    obtain ⟨t, ts, one, more, rfl⟩ := get_cons a
    obtain ⟨v, vs, one', more', rfl⟩ := get_cons b
    obtain ⟨w, look, is⟩ := h _ _ one
    cases one'.symm.trans look
    exact ⟨is, env_get h more more'⟩

private theorem env_set : ∀ {xs : List Nat} {ts : List Term} {vs : List Val} {e : Refine.Env Term} {E : Refine.Env Val},
    EnvIs C e E → AllIs C ts vs → EnvIs C (e.setAll xs ts) (E.setAll xs vs)
  | [], _, _, _, _, h, _ => h
  | _ :: _, [], [], _, _, h, _ => h
  | x :: xs, t :: ts, v :: vs, e, E, h, all => by
    refine env_set (xs := xs) (fun y u look => ?_) all.2
    simp only [Refine.Env.find?_set] at look ⊢
    split at look
    · cases look; rename_i eq; exact ⟨v, by simp [eq], all.1⟩
    · rename_i ne; simp only [ne, ite_false]; exact h y u look

private theorem env_drop {e : Refine.Env Term} {E : Refine.Env Val} (h : EnvIs C e E) (xs : List Nat) :
    EnvIs C (e.drop xs) (E.drop xs) := by
  intro y t look
  rw [Refine.Env.find?_drop] at look ⊢
  split at look
  · cases look
  · rename_i no; simp only [no]; exact h y t look

private def StackIs (C : Scene) : List Caller → List (Frame Val) → Prop
  | [], [] => True
  | c :: cs, f :: fs => (c.pc = f.pc ∧ c.results = f.results ∧ EnvIs C c.saved f.saved) ∧ StackIs C cs fs
  | _, _ => False

/-- The machine is at this place, after the exchanges `before`. -/
private structure Place.Is (C : Scene) (p : Place) (s : State Val) (before : List (EndToEnd.Event Request Reply)) : Prop where
  pc : p.pc = s.pc
  env : EnvIs C p.env s.env
  stack : StackIs C p.stack s.stack
  facts : ∀ f ∈ p.facts, f.Holds C
  asks : AskIs C p.asks.reverse before

private theorem askIs_length : ∀ {as : List Ask} {es}, AskIs C as es → as.length = es.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [askIs_length h.2]

private theorem askIs_append : ∀ {as bs : List Ask} {es fs}, AskIs C as es → AskIs C bs fs → AskIs C (as ++ bs) (es ++ fs)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, g => ⟨h.1, askIs_append h.2 g⟩

private theorem branches_mem {go : Nat → Nat → List Nat → Option (List Path)} : ∀ {brs : List (Nat × List Nat)} {k b t : Nat}
    {xs : List Nat} {ps : List Path}, branches go k brs = some ps → brs[b]? = some (t, xs) →
      ∃ qs, go (k + b) t xs = some qs ∧ ∀ q ∈ qs, q ∈ ps
  | (t, xs) :: brs, k, b, t', xs', ps, h, at_ => by
    unfold branches at h
    split at h
    · rename_i us vs one more
      cases h
      cases b with
      | zero => cases at_; exact ⟨us, one, fun q mem => List.mem_append_left _ mem⟩
      | succ b =>
        obtain ⟨qs, eq, sub⟩ := branches_mem more at_
        exact ⟨qs, by rw [← eq]; congr 1; omega, fun q mem => List.mem_append_right _ (sub q mem)⟩
    · cases h

private theorem asks_append : ∀ (a b : List Mark), asks (a ++ b) = asks a ++ asks b
  | [], _ => rfl
  | .ask .. :: a, b => by simp [asks, asks_append a b]
  | .short :: a, b => by simp [asks, asks_append a b]

private theorem explore_all (reads : Reads J P) (air : C.air = F) (heap : C.heap = R.heap) (field : Refine.FieldMemory R.heap)
    {mode : Mode}
    {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {decode : List Val → Ending} :
    ∀ (fuel : Nat) (p : Place) (ps : List Path) (n : Nat) (s t : State Val) (es : List Mark)
      (before : List (EndToEnd.Event Request Reply)) (o : EndToEnd.Outcome), explore P fuel p = some ps → p.Is C s before →
      (values (model (J.others F R refund) J.pair.decl) decode mode host price J.pair.old.listing).Steps n s es t →
      (values (model (J.others F R refund) J.pair.decl) decode mode host price J.pair.old.listing).final t o →
      C.answers = (before ++ asks es).map (·.response.answer) →
      ∃ q ∈ ps, ∃ vs, q.Is C (before ++ asks es) vs ∧ o.ending = decode vs
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _ => by cases h
  | fuel + 1, p, ps, n, s, t, es, before, o, h, is, run, fin, ans => by
    unfold explore at h
    split at h
    · cases h
    · rename_i row
      have row' := reads.row _ _ row
      rw [is.pc] at row'
      cases run with
      | refl =>
        obtain ⟨args', vs, last, got, none_, rfl⟩ := fin
        cases row'.symm.trans last
      | cons move rest =>
        rw [asks_append, ← List.append_assoc] at ans ⊢
        cases move with
        | skip r =>
          cases row'.symm.trans r
          refine explore_all reads air heap field fuel _ ps _ _ _ _ _ o h ?_ rest fin ans
          exact ⟨rfl, is.env, is.stack, is.facts, by simpa [asks] using is.asks⟩
        | op r known got does br len => cases row'.symm.trans r
        | call r got len => cases row'.symm.trans r
        | ret r got st len => cases row'.symm.trans r
    · rename_i row
      have row' := reads.row _ _ row
      rw [is.pc] at row'
      cases run with
      | refl =>
        obtain ⟨args', vs, last, got, none_, rfl⟩ := fin
        cases row'.symm.trans last
      | cons move rest =>
        rw [asks_append, ← List.append_assoc] at ans ⊢
        cases move with
        | call r got len =>
          cases row'.symm.trans r
          split at h
          · cases h
          · rename_i ts look
            refine explore_all reads air heap field fuel _ ps _ _ _ _ _ o h ⟨rfl, ?_, ?_, is.facts, ?_⟩ rest fin ans
            · exact env_set (fun _ _ no => by cases no) (env_get is.env look got)
            · exact ⟨⟨by rw [is.pc], rfl, env_drop is.env _⟩, is.stack⟩
            · simpa [asks] using is.asks
        | op r known got does br len => cases row'.symm.trans r
        | ret r got st len => cases row'.symm.trans r
        | skip r => cases row'.symm.trans r
    · rename_i row
      have row' := reads.row _ _ row
      rw [is.pc] at row'
      cases run with
      | refl =>
        obtain ⟨args', vs, last, got, none_, rfl⟩ := fin
        cases row'.symm.trans last
        split at h
        · cases h
        · rename_i ts look
          have st := is.stack
          rw [none_] at st
          split at h
          · cases h
            refine ⟨_, List.mem_cons_self .., vs, ⟨is.facts, ?_, env_get is.env look got⟩, rfl⟩
            simpa [asks] using is.asks
          · rename_i eq; rw [eq] at st; exact st.elim
      | cons move rest =>
        rw [asks_append, ← List.append_assoc] at ans ⊢
        cases move with
        | ret r got st len =>
          cases row'.symm.trans r
          split at h
          · cases h
          · rename_i ts look
            have same := is.stack
            rw [st] at same
            split at h
            · rename_i eq; rw [eq] at same; exact same.elim
            · rename_i eq; rw [eq] at same
              refine explore_all reads air heap field fuel _ ps _ _ _ _ _ o h ⟨same.1.1, ?_, same.2, is.facts, ?_⟩ rest fin ans
              · show EnvIs C (Refine.Env.setAll _ _ _) (Refine.Env.setAll _ _ _)
                rw [same.1.2.1]; exact env_set same.1.2.2 (env_get is.env look got)
              · simpa [asks] using is.asks
        | op r known got does br len => cases row'.symm.trans r
        | call r got len => cases row'.symm.trans r
        | skip r => cases row'.symm.trans r
    · rename_i lib site args brs row
      have row' := reads.row _ _ row
      rw [is.pc] at row'
      cases run with
      | refl =>
        obtain ⟨args', vs, last, got, none_, rfl⟩ := fin
        cases row'.symm.trans last
      | cons move rest =>
        rw [asks_append, ← List.append_assoc] at ans ⊢
        cases move with
        | op r known got does br len =>
          cases row'.symm.trans r
          rename_i act_ vs b outs w to xs
          split at h
          · rename_i l ts found look
            have id_ := (libIn_mem found).1
            subst id_
            obtain ⟨decl, impl, takes, gives, append⟩ := reads.lib _ _ found
            have all := env_get is.env look got
            have env_ {us : List Term} (g : AllIs C us outs) : EnvIs C ((p.env.drop args).setAll xs us)
                ((s.env.drop args).setAll xs outs) := env_set (env_drop is.env _) g
            dsimp only at h
            split at h
            · rename_i ws op same frame
              split at h
              · cases h
              · rename_i some_
                obtain ⟨qs, go, sub⟩ := branches_mem h br
                rw [Nat.zero_add] at go
                obtain ⟨e', one, ask, results⟩ := ask_right (F := F) (refund := refund) (k := p.asks.length) heap all
                  (decl.trans (congrArg some same)) (impl _ frame) (takes (by simp [Lib.plain, same])) gives (by
                    cases g : l.gives with
                    | nil => simp [g] at some_
                    | cons a _ => exact ⟨a, rfl⟩) known len does
                rw [one] at ans ⊢
                have here := results (by
                  have count := askIs_length is.asks
                  rw [List.length_reverse] at count
                  rw [ans, count]; simp)
                have at_ : Place.Is C ⟨to, _, p.stack, p.facts, _ :: p.asks⟩ ⟨to, _, s.stack, w⟩ (before ++ [e']) :=
                  ⟨rfl, env_ here, is.stack, is.facts, by
                    simpa using askIs_append is.asks (bs := [_]) (fs := [e']) ⟨ask, trivial⟩⟩
                obtain ⟨q, mem, more⟩ := explore_all reads air heap field fuel _ qs _ _ _ _ _ o go at_ rest fin ans
                exact ⟨q, sub q mem, more⟩
            · cases h
            · rename_i no _
              obtain ⟨qs, go, sub⟩ := branches_mem h br
              rw [Nat.zero_add] at go
              obtain ⟨silent, right⟩ := act_right (F := F) (refund := refund) (m := xs.length) air heap field all decl append impl takes gives known
                (fun ws eq => by
                  cases f : l.impl with
                  | none => exact no ws eq
                  | some i => exact no ws eq) len does
              rw [silent, List.append_nil] at ans ⊢
              have finish {q : Place} (go : explore P fuel q = some qs) (at_ : q.Is C _ before) :=
                explore_all reads air heap field fuel q qs _ _ _ _ _ o go at_ rest fin ans
              split at go
              · rename_i what; rw [what] at right; exact (right nofun).elim
              · rename_i us fs what
                split at go
                · rename_i size
                  rw [what] at right
                  have right := right fun ts fs e => by cases e; exact size
                  split at go
                  · rename_i clash
                    obtain ⟨f, mem, no⟩ := List.any_eq_true.mp clash
                    exact (Found.no_iff.mp (is.facts _ (List.contains_iff_mem.mp no)) (right.2 f mem)).elim
                  · obtain ⟨q, mem, more⟩ := finish go ⟨rfl, env_ right.1, is.stack, fun f mem =>
                      (List.mem_append.mp mem).elim (fun mem => right.2 f (List.mem_filter.mp mem).1) (is.facts f), is.asks⟩
                    exact ⟨q, sub q mem, more⟩
                · cases go
              · obtain ⟨q, mem, more⟩ := finish go ⟨rfl, env_ (allIs_any len), is.stack, is.facts, is.asks⟩
                exact ⟨q, sub q mem, more⟩
          · cases h
        | call r got len => cases row'.symm.trans r
        | ret r got st len => cases row'.symm.trans r
        | skip r => cases row'.symm.trans r

/-- **Every finished run of the original takes one of the paths.** The run may be one of any prover, at any gas, and a gas
test in it may go either way. -/
theorem explore_sound {J : Join} {P : Excerpt} {F : AirFns} {R : RunContext} {refund : Nat → List Val → Nat}
    {decode : List Val → Ending} (field : Refine.FieldMemory R.heap) (reads : Reads J P) {fuel : Nat} {args : List Term} {ps : List Path}
    (paths : P.paths fuel args = some ps) {i : Input Val} (here : i.entry = P.entry) {first last : Felt} {y : Shown}
    (fits : AllIs ⟨F, R.heap, first, last, (observed y).1.map (·.response.answer)⟩ args i.args)
    (run : (J.original F R refund decode).free J.pair.old.listing ⟨i, trivial⟩ (y.1, some y.2)) :
    ∃ q ∈ ps, ∃ vs, q.Is ⟨F, R.heap, first, last, (observed y).1.map (·.response.answer)⟩ (observed y).1 vs ∧
      (observed y).2.ending = decode vs := by
  obtain ⟨w, s, ⟨f, look, len, rfl⟩, n, t, steps, fin⟩ := run
  dsimp only at look
  rw [here, reads.start] at look
  cases look
  let C : Scene := ⟨F, R.heap, first, last, (observed y).1.map (·.response.answer)⟩
  have empty : EnvIs C [] [] := fun _ _ no => by cases no
  have at_ : Place.Is C ⟨P.start.1, .ofList P.start.2 args, [], [], []⟩ ⟨P.start.1, .ofList P.start.2 i.args, [], ⟨i.gas, []⟩⟩ [] :=
    ⟨rfl, env_set empty fits, trivial, nofun, trivial⟩
  exact explore_all (C := C) (before := []) reads rfl rfl field fuel _ ps n _ t y.1 y.2 paths at_ steps (fin _ rfl) rfl

/-! ## The CASM -/

/-- A property of one finished call that may also name the first and the last cell of the calldata. -/
abbrev OnCalldata := AirFns → RunContext → (List Val → Ending) → Input Val → Felt → Felt → Observation → Prop

/-- What the theorem gives for a call: if it is a call of this entry point and its arguments fit, then the property. -/
def OnCalldata.at (φ : OnCalldata) (P : Excerpt) (args : List Term) : Property := fun F R decode i z =>
  i.entry = P.entry → ∀ first last, (∀ answers, AllIs ⟨F, R.heap, first, last, answers⟩ args i.args) →
    φ F R decode i first last z

/-- **Look at the paths of the original once, and have the property for every covered run of the CASM.** `new` may be any
program that `accept` accepted for this original, and also the original itself. `reads` compares the literal with the
original of the pair. -/
theorem _root_.HairyCairoChecker.Improve.Optimized.Valid.on_paths {x : Optimized} {old new : Sierra} {c : Casm} {cert : Cert}
    (h : x.Valid old new c cert) {P : Excerpt} (reads : x.join.reads P = true) {fuel : Nat} {args : List Term}
    {ps : List Path} (paths : P.paths fuel args = some ps) {φ : OnCalldata}
    (blind : ∀ F R decode i first last, GasBlind (φ F R decode i first last))
    (each : ∀ F R decode i first last (z : Observation) (vs : List Val), Sane F R → ∀ q ∈ ps,
      q.Is ⟨F, R.heap, first, last, z.1.map (·.response.answer)⟩ z.1 vs → z.2.ending = decode vs →
        φ F R decode i first last z) :
    x.join.EveryRun x.types c cert x.report fun F R _ decode i y => φ.at P args F R decode i (observed y) :=
  h.carry_blind (φ := φ.at P args)
    (fun F R decode i y z same has here first last fits =>
      blind F R decode i first last y z same (has here first last fits))
    fun F R _ decode i sane y run here first last fits => by
      obtain ⟨q, mem, vs, is, ending⟩ := explore_sound sane.1.2 (reads_sound reads) paths here (fits _) run
      exact each F R decode i first last _ vs sane q mem is ending

end HairyCairoChecker.Improve.Paths
