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
  row : ∀ i r, rowIn P.code i = some r → J.pair.old.listing.rows[i]? = some r
  /-- The libfuncs. -/
  lib : ∀ id l, libIn P.libs id = some l → J.pair.decl id = some l.decl ∧ (∀ i, l.impl = some i → J.impl id 0 = some i) ∧
    (l.plain = false → J.takes id = some l.takes) ∧ ∀ b ts, l.gives[b]? = some ts → J.gives id b = some ts

mutual
private theorem shape_eq : ∀ {s t : Shape}, s.beq t = true → s = t
  | .word _, t, h | .cells _, t, h | .array _, t, h | .box _, t, h | .blank _, t, h | .due, t, h | .system, t, h
  | .gas, t, h | .prices, t, h => by cases t <;> simp_all [Shape.beq]
  | .struct _, t, h | .enum _, t, h => by
    cases t <;> simp only [Shape.beq, Bool.false_eq_true] at h
    rw [shapes_eq h]
private theorem shapes_eq : ∀ {ss ts : List Shape}, Shape.beqs ss ts = true → ss = ts
  | [], [], _ => rfl
  | s :: ss, t :: ts, h => by
    simp only [Shape.beqs, Bool.and_eq_true] at h
    rw [shape_eq h.1, shapes_eq h.2]
end

/-- One libfunc is read as the literal says. -/
def libOk (J : Join) (l : Lib) : Bool :=
  J.pair.decl l.id == some l.decl && l.impl.all (fun i => J.impl l.id 0 == some i) &&
    (l.plain || (J.takes l.id).any (Shape.beqs · l.takes)) &&
      l.gives.zipIdx.all fun (ts, b) => (J.gives l.id b).any (Shape.beqs · ts)

/-- **Compare the literal with an accepted pair of programs.** This runs outside the kernel. -/
def _root_.HairyCairoChecker.Improve.Join.reads (J : Join) (P : Excerpt) : Bool :=
  J.pair.old.listing.funcs[P.entry]? == some P.start &&
    (P.code.all fun (a, rows) => rows.zipIdx.all fun (r, k) => J.pair.old.listing.rows[a + k]? == some r) &&
      P.libs.all (libOk J)

private theorem rowIn_mem : ∀ {code : List (Nat × List Row)} {i : Nat} {r : Row}, rowIn code i = some r →
    ∃ a rows k, (a, rows) ∈ code ∧ rows[k]? = some r ∧ i = a + k
  | (a, rows) :: rest, i, r, h => by
    unfold rowIn at h
    split at h
    · exact ⟨a, rows, i - a, List.mem_cons_self .., h, by omega⟩
    · obtain ⟨a, rows, k, mem, at_, eq⟩ := rowIn_mem h
      exact ⟨a, rows, k, List.mem_cons_of_mem _ mem, at_, eq⟩

theorem reads_sound {J : Join} {P : Excerpt} (h : J.reads P = true) : Reads J P := by
  simp only [Join.reads, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨start, rows⟩, libs⟩ := h
  refine ⟨start, fun i r at_ => ?_, fun id l found => ?_⟩
  · obtain ⟨a, rs, k, mem, look, rfl⟩ := rowIn_mem at_
    exact rows _ mem (r, k) (List.mem_zipIdx_iff_getElem?.mpr look)
  · have same : l.id = id := by simpa using List.find?_some found
    have ok := libs l (List.mem_of_find?_eq_some found)
    subst same
    simp only [libOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, Option.any_eq_true, Option.all_eq_true_iff_get] at ok
    obtain ⟨⟨⟨decl, impl⟩, takes⟩, gives⟩ := ok
    refine ⟨decl, fun i some_ => ?_, fun some_ => ?_, fun b ts at_ => ?_⟩
    · have := impl (by simp [some_]); simpa [some_] using this
    · rcases takes with yes | ⟨ss, takes, eq⟩
      · rw [some_] at yes; cases yes
      · rw [takes, shapes_eq eq]
    · obtain ⟨us, has, eq⟩ := gives (ts, b) (List.mem_zipIdx_iff_getElem?.mpr at_)
      rw [has, shapes_eq eq]

/-! ## Implementations that do not depend on the statement -/

private def steady : Impl → Option Impl
  | .arrayPopFront n c => some (.arrayPopFront n c)
  | .unbox n => some (.unbox n)
  | .trim t => some (.trim t)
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
      · trivial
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
    exact ⟨⟨rfl, trivial⟩, no_facts⟩
  · obtain ⟨v, rfl, is⟩ := one_is all
    cases (show v = _ from is)
    simp only [Join.outcome] at h
    split at h <;> cases h
    · exact ⟨trivial, no_facts⟩
    · refine ⟨⟨rfl, trivial⟩, fun f mem => ?_⟩
      cases List.mem_singleton.mp mem
      assumption
  · obtain ⟨v, rfl, is⟩ := one_is all
    cases (show v = _ from is)
    simp only [Join.outcome] at h
    split at h <;> cases h
    · exact ⟨⟨rfl, trivial⟩, no_facts⟩
    · trivial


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

private theorem otherOf_right {i : Impl} {takes : List Shape} {gives : List (List Shape)} {args : List Term}
    {vs outs : List Val} {b : Nat} {R : RunContext} (heap : C.heap = R.heap) (all : AllIs C args vs) {ts : List Shape}
    (at_ : ∀ us, gives[b]? = some us → us = ts) {ins res : List Value} (rel : (i.sem R).rel b ins res)
    (hi : readings takes ins = vs) (ho : readings ts res = outs) : (otherOf i takes gives args b).Right C outs := by
  unfold otherOf
  split <;> try trivial
  · split <;> try trivial
    rename_i zero; subst zero
    cases at_ _ rfl
    obtain ⟨v, rfl, is⟩ := one_is all
    obtain ⟨x, y, rfl, h⟩ := rel
    rcases h with ⟨-, -, rfl⟩ | ⟨h, -⟩
    · have := kept_inj ((List.cons.inj hi).1.trans is)
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, rfl⟩ := this
      subst ho
      exact ⟨⟨congrArg (fun z => Shape.kept [z, C.last]) (next_cell _ _), rfl, trivial⟩, no_facts⟩
    · cases h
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
  · split <;> try trivial
    rename_i one; subst one
    cases at_ _ rfl
    obtain ⟨v, rfl, is⟩ := one_is all
    obtain ⟨x, rfl, h⟩ := rel
    rcases h with ⟨h, -⟩ | ⟨-, ne, rfl⟩
    · cases h
    · have same := Val.word.inj ((List.cons.inj hi).1.trans is)
      subst ho
      refine ⟨⟨by simp [Term.Is, Shape.read, same], trivial⟩, fun f mem => ?_⟩
      cases List.mem_singleton.mp mem
      exact fun eq => ne (Fin.ext (same.trans eq))


/-! ## One statement -/

variable {J : Join} {P : Excerpt} {F : AirFns} {R : RunContext} {refund : Nat → List Val → Nat}

private theorem allows_right {l : Lib} {i : Impl} {args : List Term} {vs outs : List Val} {b : Nat}
    (heap : C.heap = R.heap) (all : AllIs C args vs) (impl : J.impl l.id 0 = some i) (takes : J.takes l.id = some l.takes)
    (gives : ∀ b ts, l.gives[b]? = some ts → J.gives l.id b = some ts) (h : J.Allows F R l.id vs b outs) :
    (otherOf i l.takes l.gives args b).Right C outs := by
  obtain ⟨site, sem, op, ins, res, ss, ts, raw, here, hs, ht, -, rel, -, -, -, hi, ho⟩ := h
  cases takes.symm.trans hs
  by_cases fixed : steady i = some i
  · cases impl_steady impl fixed here
    have strict := (raw_strict (R := R) (b := b) (ins := ins) (outs := res) raw here (by rintro rfl; cases fixed)).2 rel
    refine otherOf_right heap all (fun us at_ => ?_) ?_ hi ho
    · exact Option.some.inj ((gives _ _ at_).symm.trans ht)
    · cases i <;> first | exact strict | cases fixed
  · unfold otherOf
    split <;> first | trivial | exact (fixed rfl).elim

private theorem outcome_gives {n : Nat} {args ts : List Term} {vs outs : List Val} (all : AllIs C args vs) (h : AllIs C ts outs) :
    AllIs C (List.replicate (min n args.length) .any ++ ts) (vs.take n ++ outs) :=
  allIs_append (allIs_any (by rw [List.length_take, allIs_length all])) h

private theorem act_right {l : Lib} {act_ : Act Val} {args : List Term} {vs outs : List Val} {b m : Nat}
    {mode : Mode} {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {site : Nat} {w w' : Wallet} {es : List Mark}
    (air : C.air = F) (heap : C.heap = R.heap) (all : AllIs C args vs) (decl : J.pair.decl l.id = some l.decl)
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
        refine allows_right (F := F) heap all (impl i some_) (takes (by simp [Lib.plain, Option.some.inj same])) gives ?_
        split at h
        · cases h
        · exact h
  · cases known


/-! ## System calls -/

private theorem sent_is {H : Heap} : ∀ {ss : List Shape} {ts : List Term} {vs : List Val}, AllIs C ts vs →
    Sent C (List.zipWith sent ss ts) (Join.contents H ss vs)
  | [], _, _, _ => trivial
  | _ :: _, [], [], _ => trivial
  | s :: ss, t :: ts, v :: vs, h => by
    refine ⟨fun ns eq => ?_, sent_is h.2⟩
    unfold sent at eq
    split at eq <;> cases eq
    cases (show v = _ from h.1)
    simp [Shape.content, Val.numbers]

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

private theorem ask_right {l : Lib} {op : SystemCall} {act_ : Act Val} {args : List Term} {vs outs : List Val} {b m k : Nat}
    {mode : Mode} {host : EndToEnd.Env Request Reply} {price : Nat → Nat} {site : Nat} {w w' : Wallet} {es : List Mark}
    {ws : List Nat} (heap : C.heap = R.heap) (all : AllIs C args vs) (decl : J.pair.decl l.id = some (.syscall ws))
    (impl : J.impl l.id 0 = some (.syscallFrame op)) (takes : J.takes l.id = some l.takes)
    (gives : ∀ b ts, l.gives[b]? = some ts → J.gives l.id b = some ts) (some_ : ∃ ts, l.gives[0]? = some ts)
    (known : model (J.others F R refund) J.pair.decl l.id = some act_)
    (len : outs.length = m) (does : Does mode host price site act_ w vs es b outs w') :
    ∃ e, asks es = [e] ∧ Ask.Is C ⟨op, List.zipWith sent (l.takes.drop 2) (args.drop 2), b == 0⟩ e ∧
      (C.answers[k]? = some e.response.answer →
        AllIs C (if b = 0 then .any :: .any :: replied k ((l.gives.headD []).drop 2) 0 else List.replicate m .any) outs) := by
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
        refine ⟨⟨sent.1.symm, sent.2 ▸ sent_is (allIs_drop all), fun _ => ⟨_, ans⟩⟩, fun here => ?_⟩
        rw [ite_eq_left rfl]
        exact ⟨trivial, trivial, replied_is heap (here.trans (congrArg some ans)) read
          fun i x at_ => by simpa using at_⟩
      · refine ⟨⟨sent.1.symm, sent.2 ▸ sent_is (allIs_drop all), fun yes => (zero (by simpa using yes)).elim⟩, fun _ => ?_⟩
        rw [ite_eq_right zero]
        exact allIs_any len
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


private theorem libIn_id {libs : List Lib} {id : Nat} {l : Lib} (h : libIn libs id = some l) : l.id = id := by
  simpa using List.find?_some h

private theorem explore_all (reads : Reads J P) (air : C.air = F) (heap : C.heap = R.heap) {mode : Mode}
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
          refine explore_all reads air heap fuel _ ps _ _ _ _ _ o h ?_ rest fin ans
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
            refine explore_all reads air heap fuel _ ps _ _ _ _ _ o h ⟨rfl, ?_, ?_, is.facts, ?_⟩ rest fin ans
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
              refine explore_all reads air heap fuel _ ps _ _ _ _ _ o h ⟨same.1.1, ?_, same.2, is.facts, ?_⟩ rest fin ans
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
            have id_ := libIn_id found
            subst id_
            obtain ⟨decl, impl, takes, gives⟩ := reads.lib _ _ found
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
                obtain ⟨q, mem, more⟩ := explore_all reads air heap fuel _ qs _ _ _ _ _ o go at_ rest fin ans
                exact ⟨q, sub q mem, more⟩
            · cases h
            · rename_i no _
              obtain ⟨qs, go, sub⟩ := branches_mem h br
              rw [Nat.zero_add] at go
              obtain ⟨silent, right⟩ := act_right (F := F) (refund := refund) (m := xs.length) air heap all decl impl takes gives known
                (fun ws eq => by
                  cases f : l.impl with
                  | none => exact no ws eq
                  | some i => exact no ws eq) len does
              rw [silent, List.append_nil] at ans ⊢
              have finish {q : Place} (go : explore P fuel q = some qs) (at_ : q.Is C _ before) :=
                explore_all reads air heap fuel q qs _ _ _ _ _ o go at_ rest fin ans
              split at go
              · rename_i what; rw [what] at right; exact (right nofun).elim
              · rename_i us fs what
                split at go
                · rename_i size
                  rw [what] at right
                  have right := right fun ts fs e => by cases e; exact size
                  obtain ⟨q, mem, more⟩ := finish go ⟨rfl, env_ right.1, is.stack, fun f mem =>
                    (List.mem_append.mp mem).elim (right.2 f) (is.facts f), is.asks⟩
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
    {decode : List Val → Ending} (reads : Reads J P) {fuel : Nat} {args : List Term} {ps : List Path}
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
  exact explore_all (C := C) (before := []) reads rfl rfl fuel _ ps n _ t y.1 y.2 paths at_ steps (fin _ rfl) rfl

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
      obtain ⟨q, mem, vs, is, ending⟩ := explore_sound (reads_sound reads) paths here (fits _) run
      exact each F R decode i first last _ vs sane q mem is ending

end HairyCairoChecker.Improve.Paths
