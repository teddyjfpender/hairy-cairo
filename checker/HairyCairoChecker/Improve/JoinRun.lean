import HairyCairoChecker.Improve.JoinCases

/-! # A raw run is a run on contents

`Join.lifts` is the induction over a raw run, and `joined` the theorem about the CASM. Along a raw run each live variable has its type, the machine of the
comparison holds its reading, a pointer to prices is the one of the runner, and the number in the live
gas counter is the wallet. -/

namespace HairyCairoChecker.Improve

open HairyCairoChecker.Gas.Pointers (strictSem)
open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.EndToEnd HairyCairoSpec.Refine
open HairyCairoSpec.Sierra (RunContext Heap SystemCall)

/-! ## Values of a type -/

/-- What a pointer to prices and a gas counter have to hold. -/
def Carry (R : RunContext) (g : Nat) (s : Shape) (w : Value) : Prop :=
  (s = .prices → w = [R.priceTable]) ∧ (s = .gas → ∃ c, w = [c] ∧ c.val = g)

/-- The same for several values. -/
def Carries (R : RunContext) (g : Nat) : List Shape → List Value → Prop
  | s :: ss, w :: ws => Carry R g s w ∧ Carries R g ss ws
  | _, _ => True

/-- Neither a gas counter nor a pointer to prices. -/
def plain : Shape → Bool
  | .gas | .prices => false
  | _ => true

@[simp] private theorem plain_word (l : Option Nat) : plain (.word l) = true := rfl
@[simp] private theorem plain_due : plain .due = true := rfl
@[simp] private theorem plain_blank (n : Nat) : plain (.blank n) = true := rfl
@[simp] private theorem plain_box (n : Nat) : plain (.box n) = true := rfl
@[simp] private theorem plain_struct (xs : List Shape) : plain (.struct xs) = true := rfl
@[simp] private theorem plain_enum (xs : List Shape) : plain (.enum xs) = true := rfl

private theorem plain_carry {R : RunContext} {g : Nat} {s : Shape} {w : Value} (h : plain s = true) : Carry R g s w :=
  ⟨fun e => (by rw [e] at h; cases h), fun e => (by rw [e] at h; cases h)⟩

private theorem plain_carries {R : RunContext} {g : Nat} : ∀ {ss : List Shape} {ws : List Value},
    ss.all plain = true → Carries R g ss ws
  | [], _, _ | _ :: _, [], _ => trivial
  | _ :: _, _ :: _, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ⟨plain_carry h.1, plain_carries h.2⟩

private theorem closed_plain {s : Shape} (h : s.closed = true) : plain s = true := by
  cases s <;> first | rfl | (simp [Shape.closed] at h)

theorem closedAll_plain : ∀ {ss : List Shape}, Shape.closedAll ss = true → ss.all plain = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [Shape.closedAll, Bool.and_eq_true] at h
    simp [closed_plain h.1, closedAll_plain h.2]

private theorem number_plain {s : Shape} (h : Join.number s = true) : plain s = true := by
  cases s <;> first | rfl | cases h

theorem plain_no_gas {ss : List Shape} (h : ss.all plain = true) : Shape.gas ∉ ss :=
  fun mem => by cases List.all_eq_true.mp h _ mem

variable (J : Join) (R : RunContext)

/-- A cell value of a type, and its reading. -/
def Join.Held (g ty : Nat) (w : Value) (x : Val) : Prop :=
  ∃ s, J.shapes[ty]? = some s ∧ x = s.read w ∧ s.Fits w ∧ Carry R g s w

/-- Several of them. -/
def Join.Helds (g : Nat) : List Nat → List Value → List Val → Prop
  | [], [], [] => True
  | t :: ts, w :: ws, x :: xs => J.Held R g t w x ∧ Join.Helds g ts ws xs
  | _, _, _ => False

variable {J R}

theorem shapesOf_cons {t : Nat} {ts : List Nat} {ss : List Shape} (h : J.shapesOf (t :: ts) = some ss) :
    ∃ s rest, J.shapes[t]? = some s ∧ J.shapesOf ts = some rest ∧ ss = s :: rest := by
  simp only [Join.shapesOf, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨s, a, rest, b, rfl⟩ := h
  exact ⟨s, rest, a, b, rfl⟩

private theorem helds_of {g : Nat} : ∀ {ts : List Nat} {ss : List Shape} {ws : List Value},
    J.shapesOf ts = some ss → AllFit ss ws → Carries R g ss ws → J.Helds R g ts ws (readings ss ws)
  | [], ss, ws, h, fit, _ => by
    cases (show ss = [] by simpa [Join.shapesOf] using h.symm)
    cases ws with
    | nil => trivial
    | cons => cases fit.1
  | t :: ts, ss, ws, h, fit, carry => by
    obtain ⟨s, rest, a, b, rfl⟩ := shapesOf_cons h
    cases ws with
    | nil => cases fit.1
    | cons w ws =>
      have parts : s.Fits w ∧ AllFit rest ws :=
        ⟨fit.2 (s, w) (by simp), by simpa using fit.1, fun p mem => fit.2 p (by simp [mem])⟩
      exact ⟨⟨s, a, rfl, parts.1, carry.1⟩, helds_of b parts.2 carry.2⟩

private theorem helds_to {g : Nat} : ∀ {ts : List Nat} {ws : List Value} {xs : List Val},
    J.Helds R g ts ws xs → ∃ ss, J.shapesOf ts = some ss ∧ AllFit ss ws ∧ Carries R g ss ws ∧ xs = readings ss ws
  | [], [], [], _ => ⟨[], rfl, ⟨rfl, by simp⟩, trivial, rfl⟩
  | t :: ts, w :: ws, x :: xs, ⟨⟨s, a, b, c, d⟩, rest⟩ => by
    obtain ⟨ss, e, f, k, rfl⟩ := helds_to rest
    refine ⟨s :: ss, ?_, ⟨by simp [f.1], ?_⟩, ⟨d, k⟩, by simp [readings, b]⟩
    · simp only [Join.shapesOf] at e
      simp [Join.shapesOf, a, e]
    · intro p mem
      rcases List.mem_cons.mp (by simpa using mem) with rfl | mem
      · exact c
      · exact f.2 p mem
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by cases h

/-! ## Live variables -/

variable (J R) in
/-- The raw variables `V` and the read ones `E` hold values of the types `live`. -/
def Join.Holds (g : Nat) (live : Refine.Env Nat) (V : Refine.Env Value) (E : Refine.Env Val) : Prop :=
  ∀ v ty, live.find? v = some ty → ∃ w x, V.find? v = some w ∧ E.find? v = some x ∧ J.Held R g ty w x

theorem get_cons {α : Type} {e : Refine.Env α} {x : Nat} {xs : List Nat} {ys : List α}
    (h : e.get (x :: xs) = some ys) : ∃ y rest, e.find? x = some y ∧ e.get xs = some rest ∧ ys = y :: rest := by
  simp only [Refine.Env.get, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨s, a, rest, b, rfl⟩ := h
  exact ⟨s, rest, a, b, rfl⟩

theorem get_of {α : Type} {e : Refine.Env α} {x : Nat} {xs : List Nat} {y : α} {ys : List α}
    (h : e.find? x = some y) (t : e.get xs = some ys) : e.get (x :: xs) = some (y :: ys) := by
  simp only [Refine.Env.get] at t ⊢
  simp [h, t]

private theorem holds_get {g : Nat} {live : Refine.Env Nat} {V : Refine.Env Value} {E : Refine.Env Val}
    (h : J.Holds R g live V E) : ∀ {args tys : List Nat}, live.get args = some tys →
      ∃ ws xs, V.get args = some ws ∧ E.get args = some xs ∧ J.Helds R g tys ws xs
  | [], tys, eq => by
    cases (show tys = [] by simpa [Refine.Env.get] using eq.symm)
    exact ⟨[], [], rfl, rfl, trivial⟩
  | a :: args, tys, eq => by
    obtain ⟨ty, rest, one, more, rfl⟩ := get_cons eq
    obtain ⟨w, x, a1, a2, held⟩ := h a ty one
    obtain ⟨ws, xs, b1, b2, helds⟩ := holds_get h more
    exact ⟨w :: ws, x :: xs, get_of a1 b1, get_of a2 b2, held, helds⟩

private theorem holds_set {g : Nat} : ∀ {xs tys : List Nat} {ws : List Value} {ys : List Val}
    {live : Refine.Env Nat} {V : Refine.Env Value} {E : Refine.Env Val}, J.Holds R g live V E →
    J.Helds R g tys ws ys → xs.length = tys.length →
    J.Holds R g (live.setAll xs tys) (V.setAll xs ws) (E.setAll xs ys)
  | [], [], [], [], _, _, _, h, _, _ => h
  | x :: xs, ty :: tys, w :: ws, y :: ys, live, V, E, h, ⟨one, more⟩, len => by
    refine holds_set (xs := xs) ?_ more (by simpa using len)
    intro v t look
    simp only [Refine.Env.find?_set] at look ⊢
    split at look
    · rename_i e; cases look; exact ⟨w, y, by simp [e], by simp [e], one⟩
    · rename_i e; simp only [e, ite_false]; exact h v t look
  | [], _ :: _, _, _, _, _, _, _, _, len | _ :: _, [], _, _, _, _, _, _, _, len => by cases len
  | _ :: _, _ :: _, [], _, _, _, _, _, m, _ | _ :: _, _ :: _, _ :: _, [], _, _, _, _, m, _
  | [], [], _ :: _, _, _, _, _, _, m, _ | [], [], [], _ :: _, _, _, _, _, m, _ => by cases m

private theorem holds_sub {g : Nat} {live have_ : Refine.Env Nat} {V : Refine.Env Value} {E : Refine.Env Val}
    (h : J.Holds R g have_ V E) (sub : (live.all fun (v, ty) => have_.find? v == some ty) = true) :
    J.Holds R g live V E := fun v ty look => by
  have := List.all_eq_true.mp sub (v, ty) (Refine.Env.mem_of_find? look)
  exact h v ty (by simpa using this)

variable (J) in
/-- A variable is a gas counter. -/
def Join.Metered (live : Refine.Env Nat) (v : Nat) : Prop := ∃ ty, live.find? v = some ty ∧ J.shapes[ty]? = some .gas

private theorem beq_gas (s : Option Shape) : (s == some .gas) = true ↔ s = some .gas := by
  constructor
  · intro h
    cases s with
    | none => cases h
    | some s =>
      have h : Shape.beq s .gas = true := h
      cases s <;> first | rfl | (simp [Shape.beq] at h)
  · rintro rfl
    show Shape.beq .gas .gas = true
    simp [Shape.beq]

private theorem count_mem {ts : List Nat} {t : Nat} (mem : t ∈ ts) (gas : J.shapes[t]? = some .gas) : 0 < J.counters ts :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨mem, (beq_gas _).mpr gas⟩)

theorem count_two : ∀ {live : Refine.Env Nat} {a b : Nat}, a ≠ b → J.Metered live a → J.Metered live b →
    2 ≤ J.counters (List.map (·.2) live)
  | [], _, _, _, ⟨_, h, _⟩, _ => by cases h
  | (y, t) :: live, a, b, ne, ⟨ta, ha, ga⟩, ⟨tb, hb, gb⟩ => by
    simp only [Refine.Env.find?] at ha hb
    split at ha <;> split at hb
    · rename_i p q; exact (ne (p.trans q.symm)).elim
    · cases ha
      have := count_mem (J := J) (List.mem_map_of_mem (f := (·.2)) (Refine.Env.mem_of_find? hb)) gb
      simp only [Join.counters, List.map_cons, List.filter_cons, (beq_gas _).mpr ga, ite_true, List.length_cons] at this ⊢
      omega
    · cases hb
      have := count_mem (J := J) (List.mem_map_of_mem (f := (·.2)) (Refine.Env.mem_of_find? ha)) ga
      simp only [Join.counters, List.map_cons, List.filter_cons, (beq_gas _).mpr gb, ite_true, List.length_cons] at this ⊢
      omega
    · have := count_two ne ⟨ta, ha, ga⟩ ⟨tb, hb, gb⟩
      simp only [Join.counters, List.map_cons, List.filter_cons] at this ⊢
      split <;> (try simp only [List.length_cons]) <;> omega

/-- The variables that an operation leaves alone. If it changes the wallet, it takes the only counter. -/
private theorem holds_drop {g g' : Nat} {live : Refine.Env Nat} {V : Refine.Env Value} {E : Refine.Env Val}
    {args : List Nat} (h : J.Holds R g live V E) (one : J.counters (List.map (·.2) live) ≤ 1)
    (move : g' = g ∨ ∃ a ∈ args, J.Metered live a) :
    J.Holds R g' (live.drop args) (V.drop args) (E.drop args) := by
  intro v ty look
  rw [Refine.Env.find?_drop] at look
  split at look
  · cases look
  · rename_i out
    obtain ⟨w, x, a, b, s, c, d, e, f⟩ := h v ty look
    refine ⟨w, x, by simp only [Refine.Env.find?_drop, out]; exact a, by simp only [Refine.Env.find?_drop, out]; exact b,
      s, c, d, e, f.1, fun gas => ?_⟩
    rcases move with rfl | ⟨a', mem, met⟩
    · exact f.2 gas
    · have ne : a' ≠ v := by rintro rfl; exact out (by simpa using mem)
      have := count_two ne met ⟨ty, look, gas ▸ c⟩
      omega

/-! ## Operations on values -/

private theorem beq_shape {s t : Shape} (h : (s == t) = true) : s = t := Shape.eq_of_beq h

private theorem alike_carry {g : Nat} {s t : Shape} {w : Value} (h : Join.alike s t = true) (c : Carry R g s w) :
    Carry R g t w ∧ (t = .gas → s = .gas) := by
  unfold Join.alike at h
  split at h
  · exact ⟨plain_carry rfl, nofun⟩
  · cases beq_shape h; exact ⟨c, id⟩

private theorem alike_plain {s t : Shape} (h : Join.alike s t = true) (c : s.closed = true) : plain t = true := by
  unfold Join.alike at h
  split at h
  · rfl
  · cases beq_shape h; exact closed_plain c

private theorem allAlike_plain : ∀ {ss ts : List Shape}, Join.allAlike ss ts = true → Shape.closedAll ss = true →
    ts.all plain = true
  | _, [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [Join.allAlike] at h
  | s :: ss, t :: ts, h, c => by
    simp only [Join.allAlike, List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq,
      Nat.add_right_cancel_iff] at h
    simp only [Shape.closedAll, Bool.and_eq_true] at c
    have rest := allAlike_plain (ss := ss) (ts := ts) (by simp [Join.allAlike, h.1, h.2.2]) c.2
    simp [alike_plain h.2.1 c.1, rest]

private theorem pick_plain : ∀ {vs : List Shape} {tss : List (List Shape)}, Shape.closedAll vs = true →
    vs.length = tss.length → (∀ x ∈ vs.zip tss, (match x.2 with
      | [t] => Join.alike x.1 t
      | _ => false) = true) → ∀ ts ∈ tss, ts.all plain = true
  | [], [], _, _, _, _, mem => by cases mem
  | [], _ :: _, _, len, _, _, _ | _ :: _, [], _, len, _, _, _ => by cases len
  | v :: vs, ts :: tss, closed, len, all, us, mem => by
    simp only [Shape.closedAll, Bool.and_eq_true] at closed
    rcases List.mem_cons.mp mem with rfl | mem
    · have := all (v, us) (by simp)
      split at this
      · rename_i t eq
        cases eq
        simpa using alike_plain this closed.1
      · cases this
    · exact pick_plain closed.2 (by simpa using len) (fun x m => all x (by simp [m])) us mem

/-- The operations that can take a gas counter or a pointer to prices from one variable to another. -/
def Moves : Op → Bool
  | .keep | .store | .dup | .drop | .withdraw | .refund => true
  | _ => false

private theorem results_plain {site : Nat} {i : Impl} {ss : List Shape} {tss : List (List Shape)} {op : Op}
    (h : J.agrees site i ss tss op = true) (still : Moves op = false) : ∀ ts ∈ tss, ts.all plain = true := by
  cases op <;> simp only [Moves, Bool.true_eq_false] at still <;> unfold Join.agrees at h <;> dsimp only at h
  case split =>
    split at h
    · simp only [Bool.and_eq_true] at h
      simpa using allAlike_plain h.1.2 h.2
    · cases h
  case pick =>
    split at h
    · rename_i vs
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨size, -⟩, -⟩, closed⟩, len⟩, all⟩ := h
      exact pick_plain closed (size.trans len.symm) all
    · cases h
  all_goals
    split at h <;> first
      | exact (Bool.false_ne_true h).elim
      | (simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at h
         simp [h, number_plain, closed_plain])
      | simp

/-- An operation on values keeps what a counter and a pointer to prices hold, and makes no new one. -/
theorem flow {site b g : Nat} {i : Impl} {ss ts : List Shape} {tss : List (List Shape)} {op : Op}
    {ins outs : List Value} (h : J.agrees site i ss tss op = true) (pure : Pure op = true)
    (at_ : tss[b]? = some ts) (rel : (strictSem i R).rel b ins outs) (len : ss.length = ins.length)
    (carry : Carries R g ss ins) : Carries R g ts outs ∧ (.gas ∈ ts → .gas ∈ ss) := by
  by_cases still : Moves op = false
  · have p := results_plain h still ts (List.mem_of_getElem? at_)
    exact ⟨plain_carries p, fun mem => (plain_no_gas p mem).elim⟩
  · cases op
    case keep =>
      unfold Join.agrees at h; dsimp only at h
      split at h
      · obtain ⟨rfl, v, rfl, rfl⟩ := rel; cases at_
        have := alike_carry h carry.1
        exact ⟨⟨this.1, trivial⟩, by simpa [eq_comm] using this.2⟩
      · obtain ⟨rfl, v, rfl, rfl⟩ := rel; cases at_
        have := alike_carry h carry.1
        exact ⟨⟨this.1, trivial⟩, by simpa [eq_comm] using this.2⟩
      · obtain ⟨rfl, rfl⟩ := rel; cases at_
        match outs, len with
        | [v], _ =>
          have := alike_carry h carry.1
          exact ⟨⟨this.1, trivial⟩, by simpa [eq_comm] using this.2⟩
      · exact (Bool.false_ne_true h).elim
    case store =>
      unfold Join.agrees at h; dsimp only at h
      split at h
      · obtain ⟨rfl, u, a, rfl, rfl⟩ := rel; cases at_
        have := alike_carry h carry.2.1
        exact ⟨⟨this.1, trivial⟩, by simpa [eq_comm] using this.2⟩
      · exact (Bool.false_ne_true h).elim
    case dup =>
      unfold Join.agrees at h; dsimp only at h
      split at h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨rfl, v, rfl, rfl⟩ := rel; cases at_
        have one := alike_carry h.1.2 carry.1
        have two := alike_carry h.2 carry.1
        refine ⟨⟨one.1, two.1, trivial⟩, fun mem => ?_⟩
        rcases List.mem_cons.mp mem with e | mem
        · simp [one.2 e.symm]
        · simp [two.2 (List.mem_singleton.mp mem).symm]
      · exact (Bool.false_ne_true h).elim
    case drop =>
      unfold Join.agrees at h; dsimp only at h
      split at h
      · obtain ⟨rfl, -, rfl⟩ := rel; cases at_
        exact ⟨trivial, by simp⟩
      · exact (Bool.false_ne_true h).elim
    all_goals first | exact (still rfl).elim | cases pure

private theorem strict_table (exported : Bool) (k : Impl) : k ≠ .wordWitness → (match k with
      | .mulWitness => fun _ => productDeferred.strong
      | .wordWitness => if exported then Impl.wordWitness.sem else fun _ => wordDeferred.strong
      | .doubleDiv => fun _ => doubleDivDeferred.strong
      | .quadDiv => fun _ => quadDivDeferred.strong
      | .inverse => fun _ => Sierra.guaranteedInverse
      | impl => impl.sem) = strictSem k := by
  intro split
  cases k <;> first | exact (split rfl).elim | rfl

/-- Away from a word split the raw meaning of a statement is the strict relation of its implementation,
with the same precondition. -/
theorem raw_strict {lib site : Nat} {sem : Sierra.ExecSem} {i : Impl} (raw : J.raw lib site = some sem)
    (impl : J.impl lib site = some i) (split : i ≠ .wordWitness) {b : Nat} {ins outs : List Value} :
    ((sem R).pre ins ↔ (strictSem i R).pre ins) ∧ ((sem R).rel b ins outs → (strictSem i R).rel b ins outs) := by
  simp only [Join.raw, Matching.Declarations.operation, Option.map_eq_some_iff, Option.bind_eq_some_iff] at raw
  obtain ⟨s, ⟨d, look, k, found, rfl⟩, rfl⟩ := raw
  have same : k = i := by
    simp only [Join.impl, Option.bind_eq_bind, Option.bind_eq_some_iff] at impl
    obtain ⟨d', look', found'⟩ := impl
    cases (look : J.code.libfuncs.lookup lib = some d).symm.trans look'
    exact Option.some.inj ((found : J.code.implFor d (V1.metaCtx J.md site) = some k).symm.trans found')
  subst same
  have table := congrArg (fun f => (f R).pre ins) (strict_table ((Matching.sitesOf J.code J.md).exported site) _ split)
  exact ⟨(iff_of_eq (congrFun recorded_pre _)).trans (iff_of_eq table),
    fun h => Eq.mp (congrArg (fun f => (f R).rel b ins outs) (strict_table ((Matching.sitesOf J.code J.md).exported site) _ split)) (recorded_rel h)⟩

/-! ## System calls -/

private theorem values_at {H : Heap} : ∀ {ts : List Shape} {data : List Value} {a a' : Nat},
    (∀ n, H (a' + n) = H (a + n)) → H.Groups a data → ts.map (·.size) = data.map List.length →
    Join.valuesAt H a' ts = some data
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, len | _ :: _, [], _, _, _, _, len => by cases len
  | t :: ts, x :: xs, a, a', same, group, len => by
    simp only [List.map_cons, List.cons.injEq] at len
    have one := group.1.readFrom
    have more := values_at (ts := ts) (a := a + x.length) (a' := a' + t.size)
      (fun n => by rw [Nat.add_assoc, same, len.1, Nat.add_assoc]) group.2 len.2
    simp only [Join.valuesAt, same, len.1] at more ⊢
    simp [one, more]

private theorem kept_one (c : Felt) : (Shape.kept [c]).numbers = [c.val] := by
  simp [Shape.kept, Val.list, Val.numbers]

private theorem back (c : Felt) : Felt.ofNat' c.val = c :=
  Fin.ext (by rw [Felt.val_ofNat', Nat.mod_eq_of_lt c.isLt])

/-- The comparison finds the reply where raw Sierra found it. -/
private theorem recorded_reply {op : SystemCall} {H : Heap} (field : FieldMemory H) {ptr : Felt} {a : Nat}
    {r : SystemCall.Reply} (addr : op.Address ptr a) (out : op.OutputAt H a r) {lib : Nat}
    (call : J.call lib = some op) {u v : Shape} {ts : List Shape}
    (gives : J.gives lib r.branch = some (u :: v :: ts)) (sizes : ts.map (·.size) = op.widths r.branch)
    (rest : List Val) :
    J.recorded H lib (.token :: Shape.kept [ptr] :: rest) =
      some (r.branch, .token :: Shape.kept [ptr + Felt.ofNat' (op.cells r.branch)] :: readings ts r.data) := by
  obtain ⟨base, k, rfl, rfl, small⟩ := addr
  obtain ⟨-, flag, len, groups⟩ := out
  have shift : ∀ n, H ((base + Felt.ofInt k).val + n) = H (base.val + k + n) := fun n => by
    rw [field ((base + Felt.ofInt k).val + n), field (base.val + k + n)]
    congr 1
    have : (Felt.ofInt (k : Int)).val = k % PRIME := by
      rw [Felt.ofInt_natCast, Felt.val_ofNat']
    rw [Felt.val_add, this]
    simp [Nat.add_mod]
  have found := values_at (a := base.val + k + op.request + 2) (a' := (base + Felt.ofInt k).val + op.request + 2)
    (fun n => by simpa [Nat.add_assoc] using shift (op.request + 2 + n)) groups (sizes.trans len.symm)
  have flag' : H ((base + Felt.ofInt k).val + op.request + 1) = some r.flag := by
    rw [Nat.add_assoc, shift, ← Nat.add_assoc]; exact flag
  unfold Join.recorded
  simp only [call, kept_one, flag', Option.bind_eq_bind, Option.bind_some]
  rw [show (if r.flag = 0 then 0 else 1) = r.branch from rfl, gives]
  simp only [Option.bind_some, List.drop_succ_cons, List.drop_zero, found, back]
  rfl

/-! ## The gas counter -/

private theorem gas_step {s : Shape} {ss : List Shape} {w : Value} {ws : List Value} (h : s ≠ .gas) :
    gasIn (s :: ss) (w :: ws) = gasIn ss ws := by
  cases s <;> first | exact (h rfl).elim | simp [gasIn]

theorem gas_in {g : Nat} : ∀ {ss : List Shape} {ws : List Value}, Carries R g ss ws →
    ss.length = ws.length → .gas ∈ ss → gasIn ss ws = g
  | [], _, _, _, mem => by cases mem
  | _ :: _, [], _, len, _ => by cases len
  | s :: ss, w :: ws, carry, len, mem => by
    by_cases eq : s = .gas
    · obtain ⟨c, rfl, rfl⟩ := carry.1.2 eq
      subst eq
      simp [gasIn]
    · rw [gas_step eq]
      exact gas_in carry.2 (by simpa using len) (by simpa [Ne.symm eq] using mem)

private theorem gas_none : ∀ {ss : List Shape} {ws : List Value}, .gas ∉ ss → gasIn ss ws = 0
  | [], _, _ => by simp [gasIn]
  | _ :: _, [], _ => by simp [gasIn]
  | s :: ss, w :: ws, no => by
    simp only [List.mem_cons, not_or] at no
    rw [gas_step (Ne.symm no.1), gas_none no.2]

private theorem gas_gas : (Shape.gas == Shape.gas) = true := by
  show Shape.beq _ _ = true
  simp [Shape.beq]

/-- Values of these types hold what they should, if no pointer to prices and at most one counter is there. -/
theorem carry_self : ∀ {ts : List Shape} {ws : List Value}, AllFit ts ws → .prices ∉ ts →
    (ts.filter (· == .gas)).length ≤ 1 → Carries R (gasIn ts ws) ts ws
  | [], _, _, _, _ | _ :: _, [], _, _, _ => trivial
  | t :: ts, w :: ws, fit, no, one => by
    obtain ⟨here, rest⟩ := first fit
    simp only [List.mem_cons, not_or] at no
    by_cases eq : t = .gas
    · subst eq
      simp only [Shape.Fits] at here
      obtain ⟨c, rfl, -⟩ := here
      have gas : (Shape.gas == Shape.gas) = true := by show Shape.beq _ _ = true; simp [Shape.beq]
      simp only [List.filter_cons, gas, ite_true, List.length_cons] at one
      have none : ∀ s ∈ ts, plain s = true := fun s mem => by
        have ng : s ≠ .gas := by
          rintro rfl
          have := List.length_pos_of_mem (List.mem_filter (p := (· == Shape.gas)) |>.mpr ⟨mem, gas⟩)
          omega
        have np : s ≠ .prices := by rintro rfl; exact no.2 mem
        cases s <;> first | rfl | exact (ng rfl).elim | exact (np rfl).elim
      exact ⟨⟨nofun, fun _ => ⟨c, rfl, by simp [gasIn]⟩⟩, plain_carries (List.all_eq_true.mpr none)⟩
    · rw [gas_step eq]
      refine ⟨⟨fun e => (no.1 e.symm).elim, fun e => (eq e).elim⟩, carry_self rest no.2 ?_⟩
      refine Nat.le_trans ?_ one
      rw [List.filter_cons]
      split <;> simp

theorem carries_tabled {g : Nat} : ∀ {ss : List Shape} {ws : List Value}, Carries R g ss ws → Tabled R ss ws
  | [], _, _, _, mem | _ :: _, [], _, _, mem => by simp at mem
  | _ :: _, _ :: _, carry, p, mem => by
    rcases List.mem_cons.mp (by simpa using mem) with rfl | mem
    · exact carry.1.1
    · exact carries_tabled carry.2 p mem

/-! ## One operation -/

theorem refusal_none {lib site : Nat} (h : J.refusal lib site = none) : ∃ d i ss g tss,
    J.pair.decl lib = some d ∧ J.impl lib site = some i ∧ J.takes lib = some ss ∧ J.signature[lib]? = some g ∧
      g.results.mapM J.shapesOf = some tss ∧ J.joinable lib site d i ss tss = true := by
  unfold Join.refusal at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  · cases h
  · cases h
  · rename_i d i ss tss a b c e
    split at h
    · obtain ⟨g, one, two⟩ := Option.bind_eq_some_iff.mp e
      exact ⟨d, i, ss, g, tss, a, b, c, one, two, by assumption⟩
    · cases h

theorem mapM_at {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
    ∀ (n : Nat) {x : α}, xs[n]? = some x → ys[n]? = f x
  | [], _, _, _, _, h => by simp at h
  | x :: xs, ys, h, n, y, at_ => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨z, one, rest, more, rfl⟩ := h
    cases n with
    | zero => cases at_; simp [one]
    | succ n => simpa using mapM_at more n (by simpa using at_)

theorem branch_at {lib b : Nat} {g : Signature} {tss : List (List Shape)} {ts : List Shape}
    (sig : J.signature[lib]? = some g) (all : g.results.mapM J.shapesOf = some tss)
    (gives : J.gives lib b = some ts) : tss[b]? = some ts := by
  simp only [Join.gives, sig, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at gives
  obtain ⟨r, at_, eq⟩ := gives
  rw [mapM_at all b at_, eq]

theorem no_split {site : Nat} {ss : List Shape} {tss : List (List Shape)} {op : Op} {i : Impl}
    (h : J.agrees site i ss tss op = true) : i ≠ .wordWitness := by
  rintro rfl
  cases op <;> unfold Join.agrees at h <;> dsimp only at h <;>
    first | exact Bool.false_ne_true h | (split at h <;> first | exact Bool.false_ne_true h | (simp at h; done) | contradiction)

theorem no_split' {ss : List Shape} {tss : List (List Shape)} {i : Impl}
    (h : Join.computes i ss tss = true) : i ≠ .wordWitness := by
  rintro rfl
  exact Bool.false_ne_true h

theorem function_plain {ss : List Shape} {tss : List (List Shape)} {i : Impl}
    (h : Join.computes i ss tss = true) : ∀ ts ∈ tss, ts.all plain = true := by
  unfold Join.computes at h
  split at h <;> (try split at h) <;> first
    | exact (Bool.false_ne_true h).elim
    | (simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
       simp [h, number_plain])
    | simp [h, number_plain]

theorem withdraw_shapes {site : Nat} {i : Impl} {ss : List Shape} {tss : List (List Shape)}
    (h : J.agrees site i ss tss .withdraw = true) : .gas ∈ ss ∧ ∀ ts ∈ tss, ts = [.blank 1, .gas] := by
  unfold Join.agrees at h
  dsimp only at h
  split at h <;> first | exact (Bool.false_ne_true h).elim | simp

theorem refund_shapes {site : Nat} {i : Impl} {ss : List Shape} {tss : List (List Shape)}
    (h : J.agrees site i ss tss .refund = true) : ss = [.gas] ∧ ∀ ts ∈ tss, ts = [.gas] := by
  unfold Join.agrees at h
  dsimp only at h
  split at h <;> first | exact (Bool.false_ne_true h).elim | simp

variable (J R) in
/-- What the machine of the comparison does for one raw invocation `x`, from the wallet `w`. -/
def Join.Does (F : Trust.AirFns) (refund : Nat → List Val → Nat) (e : EndToEnd.Env Request Reply) (lib : Nat)
    (x : Join.Entry) (ss ts : List Shape) (w : Wallet) : Prop :=
  ∃ act w', model (J.others F R refund) J.pair.decl lib = some act ∧
    Improve.Does ⟨false, false⟩ e (J.pair.new.tariff.price (Join.pricesOf R)) x.1 act w (readings ss x.2.2.1)
      (J.shown R.heap x) x.2.1 (readings ts x.2.2.2) w' ∧
    w'.history = w.history ++ asks (J.shown R.heap x) ∧ Carries R w'.gas ts x.2.2.2 ∧
    (.gas ∈ ts → .gas ∈ ss) ∧ (w'.gas = w.gas ∨ .gas ∈ ss)

section One

variable {F : Trust.AirFns} {refund : Nat → List Val → Nat} {e : EndToEnd.Env Request Reply} {lib i b : Nat}
  {ins outs : List Value} {ss ts : List Shape} {tss : List (List Shape)} {w : Wallet} {k : Impl} {sem : Sierra.ExecSem}

private theorem does_known {op : Op} (named : J.libAt i = some lib) (decl : J.pair.decl lib = some (.known op))
    (join : J.agrees i k ss tss op = true) (at_ : tss[b]? = some ts) (pre : (strictSem k R).pre ins)
    (rel : (strictSem k R).rel b ins outs) (fit : AllFit ss ins) (fits : AllFit ts outs)
    (carry : Carries R w.gas ss ins) (costs : Trust.BuiltinCosts R)
    (post : V1.Provenance.Post k F R.heap b ins outs) :
    J.Does R F refund e lib (i, b, ins, outs) ss ts w := by
  have len := fit.1
  by_cases pure : Pure op = true
  · have act : op.act = .pure op.accept op.run Op.run_accept := by cases op <;> first | rfl | cases pure
    have quiet : J.shown R.heap (i, b, ins, outs) = [] := by
      cases op <;> first | (simp [Join.shown, named, decl]; done) | cases pure
    have move := flow join pure at_ rel len carry
    refine ⟨_, w, by simp only [model, decl, act]; rfl, ?_, by simp [quiet, asks], move.1, move.2, .inl rfl⟩
    rw [quiet]
    exact .pure (J.agrees_pure join pure R F b ins outs ts at_ pre rel fit fits post)
  · cases op <;> first | exact (pure rfl).elim | skip
    · obtain ⟨gas, same⟩ := withdraw_shapes join
      have shape := same ts (List.mem_of_getElem? at_)
      have g := gas_in carry len gas
      obtain ⟨read, move⟩ := J.agrees_withdraw join costs (carries_tabled carry) at_ rel
      rw [g] at move
      have own := carry_self (R := R) fits (by simp [shape]) (by rw [shape]; decide)
      rcases move with ⟨rfl, enough, eq⟩ | ⟨rfl, short, eq⟩
      · refine ⟨.withdraw, { w with gas := w.gas - _ }, by simp only [model, decl, Op.act], ?_, ?_, eq ▸ own, fun _ => gas, .inr gas⟩
        · rw [show J.shown R.heap (i, 0, ins, outs) = [] by simp [Join.shown, named, decl], read]
          exact .paid (.inr enough)
        · simp [Join.shown, named, decl, asks]
      · refine ⟨.withdraw, w, by simp only [model, decl, Op.act], ?_, ?_, eq ▸ own, fun _ => gas, .inr gas⟩
        · rw [show J.shown R.heap (i, 1, ins, outs) = [.short] by simp [Join.shown, named, decl], read]
          exact .short (.inr short)
        · simp [Join.shown, named, decl, asks]
    · obtain ⟨rfl, same⟩ := refund_shapes join
      have shape := same ts (List.mem_of_getElem? at_)
      have g := gas_in carry len (by simp)
      obtain ⟨rfl, read, eq⟩ := J.agrees_refund join costs at_ rel fit
      rw [g] at eq
      have own := carry_self (R := R) fits (by simp [shape]) (by rw [shape]; decide)
      refine ⟨.refund, { w with gas := w.gas + _ }, by simp only [model, decl, Op.act], ?_, ?_, eq ▸ own, by simp, .inr (by simp)⟩
      · rw [show J.shown R.heap (i, 0, ins, outs) = [] by simp [Join.shown, named, decl], read]
        exact .refund
      · simp [Join.shown, named, decl, asks]

private theorem does_function {n : Nat} (named : J.libAt i = some lib) (decl : J.pair.decl lib = some (.function n))
    (join : J.joinable lib i (.function n) k ss tss = true) (at_ : tss[b]? = some ts)
    (rel : (strictSem k R).rel b ins outs) (fit : AllFit ss ins) (post : V1.Provenance.Post k F R.heap b ins outs) :
    J.Does R F refund e lib (i, b, ins, outs) ss ts w := by
  simp only [Join.joinable, Bool.and_eq_true, beq_iff_eq] at join
  obtain ⟨⟨same, computes⟩, rfl⟩ := join
  have quiet : J.shown R.heap (i, b, ins, outs) = [] := by simp [Join.shown, named, decl]
  have p := function_plain computes ts (List.mem_of_getElem? at_)
  refine ⟨_, w, by simp only [model, decl]; rfl, ?_, by simp [quiet, asks], plain_carries p,
    fun mem => (plain_no_gas p mem).elim, .inl rfl⟩
  rw [quiet]
  exact .pure (J.agrees_function same computes at_ rel fit post)

private theorem does_other (named : J.libAt i = some lib) (decl : J.pair.decl lib = some .other)
    (join : J.joinable lib i .other k ss tss = true) (at_ : tss[b]? = some ts) (raw : J.raw lib i = some sem)
    (impl : J.impl lib i = some k) (takes : J.takes lib = some ss) (gives : J.gives lib b = some ts)
    (pre : (sem R).pre ins) (rel : (sem R).rel b ins outs) (fit : AllFit ss ins) (fits : AllFit ts outs)
    (post : V1.Provenance.Post k F R.heap b ins outs) :
    J.Does R F refund e lib (i, b, ins, outs) ss ts w := by
  simp only [Join.joinable, Bool.and_eq_true, Bool.or_eq_true] at join
  have quiet : J.shown R.heap (i, b, ins, outs) = [] := by simp [Join.shown, named, decl]
  have result : Carries R w.gas ts outs ∧ .gas ∉ ts := by
    rcases join.2 with closed | price
    · have p := closedAll_plain (List.all_eq_true.mp closed ts (List.mem_of_getElem? at_))
      exact ⟨plain_carries p, plain_no_gas p⟩
    · split at price
      · obtain ⟨rfl, -, rfl⟩ := (raw_strict (R := R) raw impl (by simp)).2 rel
        cases at_
        exact ⟨⟨⟨fun _ => rfl, nofun⟩, trivial⟩, by simp⟩
      · exact (Bool.false_ne_true price).elim
  refine ⟨_, w, by simp only [model, decl]; rfl, ?_, by simp [quiet, asks], result.1,
    fun mem => (result.2 mem).elim, .inl rfl⟩
  rw [quiet]
  exact .pure ⟨i, sem, k, ins, outs, ss, ts, raw, impl, takes, gives, pre, rel, fit, fits, post, rfl, rfl⟩

private theorem does_squash (named : J.libAt i = some lib) (decl : J.pair.decl lib = some .squash)
    (join : J.joinable lib i .squash k ss tss = true) (at_ : tss[b]? = some ts) (raw : J.raw lib i = some sem)
    (impl : J.impl lib i = some k) (takes : J.takes lib = some ss) (gives : J.gives lib b = some ts)
    (pre : (sem R).pre ins) (rel : (sem R).rel b ins outs) (fit : AllFit ss ins) (fits : AllFit ts outs)
    (carry : Carries R w.gas ss ins) (post : V1.Provenance.Post k F R.heap b ins outs)
    (refunds : gasIn ts outs = gasIn ss ins + refund lib (readings ss ins)) :
    J.Does R F refund e lib (i, b, ins, outs) ss ts w := by
  simp only [Join.joinable, Bool.and_eq_true] at join
  have quiet : J.shown R.heap (i, b, ins, outs) = [] := by simp [Join.shown, named, decl]
  have shapes : .gas ∈ ss ∧ .prices ∉ ts ∧ (ts.filter (· == .gas)).length ≤ 1 := by
    have closed := join.2
    split at closed
    · simp only [Shape.closedAll, Bool.and_eq_true, Bool.and_true] at closed
      obtain ⟨-, -, -, hx, hy, hz⟩ := closed
      have ng : ∀ {s : Shape}, s.closed = true → (s == Shape.gas) = false ∧ s ≠ .prices := fun {s} h => by
        have p := closed_plain h
        refine ⟨Bool.eq_false_iff.mpr fun eq => ?_, ?_⟩
        · cases beq_shape eq; cases p
        · rintro rfl; cases p
      have : b = 0 := by
        cases b with
        | zero => rfl
        | succ => simp at at_
      subst this
      cases at_
      refine ⟨by simp, ?_, ?_⟩
      · simp [Ne.symm (ng hx).2, Ne.symm (ng hy).2, Ne.symm (ng hz).2]
      · simp [(ng hx).1, (ng hy).1, (ng hz).1, gas_gas]
    · exact (Bool.false_ne_true closed).elim
  rw [gas_in carry fit.1 shapes.1] at refunds
  refine ⟨_, { w with gas := w.gas + refund lib (readings ss ins) }, by simp only [model, decl]; rfl, ?_,
    by simp [quiet, asks], refunds ▸ carry_self fits shapes.2.1 shapes.2.2, fun _ => shapes.1, .inr shapes.1⟩
  rw [quiet]
  exact .earn ⟨i, sem, k, ins, outs, ss, ts, raw, impl, takes, gives, pre, rel, fit, fits, post, rfl, rfl⟩

private theorem does_syscall {ws : List Nat} (named : J.libAt i = some lib) (decl : J.pair.decl lib = some (.syscall ws))
    (join : J.joinable lib i (.syscall ws) k ss tss = true) (at_ : tss[b]? = some ts)
    (takes : J.takes lib = some ss) (gives : J.gives lib b = some ts)
    (rel : (strictSem k R).rel b ins outs) (fit : AllFit ss ins) (fits : AllFit ts outs)
    (carry : Carries R w.gas ss ins) (field : FieldMemory R.heap)
    (host : EndToEnd.Follows e w.history (asks (J.shown R.heap (i, b, ins, outs)))) :
    J.Does R F refund e lib (i, b, ins, outs) ss ts w := by
  simp only [Join.joinable] at join
  split at join
  · rename_i op as ds f
    simp only [Bool.and_eq_true, beq_iff_eq] at join
    obtain ⟨⟨⟨⟨⟨⟨⟨call, -⟩, sizes⟩, two⟩, -⟩, dclosed⟩, fclosed⟩, rfl⟩ := join
    obtain ⟨g, ptr, args, a, r, rfl, addr, input, out, rfl, rfl⟩ := rel
    have shape : ∃ us, ts = .gas :: .system :: us ∧ Shape.closedAll us = true ∧
        us.map (·.size) = op.widths r.branch ∧ [ds.length + 2, 3][r.branch]? = some (us.length + 2) := by
      rcases (by unfold SystemCall.Reply.branch; split <;> simp : r.branch = 0 ∨ r.branch = 1) with z | z <;>
        rw [z] at at_ ⊢ <;> cases at_
      · exact ⟨ds, rfl, dclosed, by simp [SystemCall.widths, sizes], rfl⟩
      · exact ⟨[f], rfl, by simp [Shape.closedAll, fclosed], by simp [SystemCall.widths, two], rfl⟩
    obtain ⟨us, rfl, closed, widths, number⟩ := shape
    have found := recorded_reply field addr out call gives widths (readings as args)
    have read : readings (.gas :: .system :: as) ([g] :: [ptr] :: args) = .token :: Shape.kept [ptr] :: readings as args := by
      simp [readings, Shape.read]
    have wrote : readings (.gas :: .system :: us) (op.results ptr r) =
        .token :: Shape.kept [ptr + Felt.ofNat' (op.cells r.branch)] :: readings us r.data := by
      simp [readings, Shape.read, SystemCall.results]
    have asked : J.request R.heap lib (readings (.gas :: .system :: as) ([g] :: [ptr] :: args)) =
        some (Felt.ofInt op.selector, Join.contents R.heap as (readings as args)) := by
      simp [Join.request, call, takes, decl, read]
    have seen : J.shown R.heap (i, r.branch, [g] :: [ptr] :: args, op.results ptr r) =
        [.ask ⟨Felt.ofInt op.selector, gasIn (.gas :: .system :: as) ([g] :: [ptr] :: args),
            Join.contents R.heap as (readings as args)⟩
          ⟨gasIn (.gas :: .system :: us) (op.results ptr r),
            Join.answer R.heap us r.branch (readings us r.data)⟩] := by
      simp only [Join.shown, named, decl, takes, gives, asked, wrote, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.getD_some, List.drop_succ_cons, List.drop_zero]
    have g_in := gas_in carry fit.1 (by simp)
    have p := closedAll_plain closed
    have own := carry_self (R := R) fits (fun mem => by
        have := List.all_eq_true.mp p .prices (by simpa using mem); cases this) (by
        have none : us.filter (· == Shape.gas) = [] := List.filter_eq_nil_iff.mpr fun s mem eq => by
          cases beq_shape eq; exact plain_no_gas p mem
        have a : (Shape.gas == Shape.gas) = true := by show Shape.beq _ _ = true; simp [Shape.beq]
        have b : (Shape.system == Shape.gas) = false := by show Shape.beq _ _ = false; simp [Shape.beq]
        simp [a, b, none])
    rw [seen] at host
    simp only [asks, EndToEnd.Follows, and_true] at host
    have len : (readings us r.data).length = us.length := by
      have := fits.1
      simp only [SystemCall.results, List.length_cons] at this
      simp only [readings, List.length_zipWith]; omega
    have replied : J.reply R.heap lib (readings (.gas :: .system :: as) ([g] :: [ptr] :: args))
        (Join.answer R.heap us r.branch (readings us r.data)) =
          some (r.branch, readings (.gas :: .system :: us) (op.results ptr r)) := by
      unfold Join.reply
      simp only [decl, read, found, gives, wrote, List.length_cons, len, number, List.drop_succ_cons, List.drop_zero,
        and_self, ite_true, Option.pure_def]
    refine ⟨_, ⟨gasIn (.gas :: .system :: us) (op.results ptr r), w.history ++ [⟨_, _⟩]⟩,
      by simp only [model, decl]; rfl, ?_, by rw [seen]; rfl, own, fun _ => by simp, .inr (by simp)⟩
    rw [seen]
    have step := Improve.Does.ask (m := ⟨false, false⟩) (host := e) (price := J.pair.new.tariff.price (Join.pricesOf R))
      (site := i) (w := w) (h := w.history) (reply := J.reply R.heap lib)
      (q := ⟨Felt.ofInt op.selector, gasIn (.gas :: .system :: as) ([g] :: [ptr] :: args),
        Join.contents R.heap as (readings as args)⟩) asked (.inl ⟨g_in, rfl⟩)
      (b := r.branch) (outs := readings (.gas :: .system :: us) (op.results ptr r)) (by rw [← host]; exact replied)
    rw [← host] at step
    exact step
  · exact (Bool.false_ne_true join).elim

end One

/-- **One raw invocation of a statement that the check accepts is one move of the comparison.** -/
private theorem operation {F : Trust.AirFns} {refund : Nat → List Val → Nat} {e : EndToEnd.Env Request Reply}
    {lib i b : Nat} {ins outs : List Value} {ss ts : List Shape} {w : Wallet} {sem : Sierra.ExecSem}
    (ok : J.refusal lib i = none) (named : J.libAt i = some lib) (raw : J.raw lib i = some sem)
    (takes : J.takes lib = some ss) (gives : J.gives lib b = some ts) (pre : (sem R).pre ins)
    (rel : (sem R).rel b ins outs) (fit : AllFit ss ins) (fits : AllFit ts outs) (carry : Carries R w.gas ss ins)
    (field : FieldMemory R.heap) (costs : Trust.BuiltinCosts R)
    (post : ∀ k, J.impl lib i = some k → V1.Provenance.Post k F R.heap b ins outs)
    (refunds : J.pair.decl lib = some .squash → gasIn ts outs = gasIn ss ins + refund lib (readings ss ins))
    (host : EndToEnd.Follows e w.history (asks (J.shown R.heap (i, b, ins, outs)))) :
    J.Does R F refund e lib (i, b, ins, outs) ss ts w := by
  obtain ⟨d, k, ss', g, tss, decl, impl, takes', sig, all, join⟩ := refusal_none ok
  cases takes.symm.trans takes'
  have at_ := branch_at sig all gives
  have post := post k impl
  cases d with
  | known op =>
    have strict := raw_strict (R := R) (b := b) (ins := ins) (outs := outs) raw impl (no_split join)
    exact does_known named decl join at_ (strict.1.mp pre) (strict.2 rel) fit fits carry costs post
  | function n =>
    have nw : k ≠ .wordWitness := by
      simp only [Join.joinable, Bool.and_eq_true] at join
      obtain ⟨⟨_, computes⟩, _⟩ := join
      exact no_split' computes
    exact does_function named decl join at_ ((raw_strict raw impl nw).2 rel) fit post
  | total => exact (Bool.false_ne_true join).elim
  | squash => exact does_squash named decl join at_ raw impl takes gives pre rel fit fits carry post (refunds decl)
  | other => exact does_other named decl join at_ raw impl takes gives pre rel fit fits post
  | syscall ws =>
    have nw : k ≠ .wordWitness := by
      rintro rfl
      simp [Join.joinable] at join
    exact does_syscall named decl join at_ takes gives ((raw_strict raw impl nw).2 rel) fit fits carry field host

/-! ## The rows -/

private theorem row_op {p : V1.Sierra} {i lib site : Nat} {st : V1.SStmt} {args : List Nat} {brs : List (Nat × List Nat)}
    (h : Matching.row p i st = .op lib site args brs) : ∃ brs', st = .invoke lib args brs' ∧ site = i := by
  cases st with
  | ret => cases h
  | invoke lf as bs =>
    simp only [Matching.row] at h
    split at h
    · cases h; exact ⟨_, rfl, rfl⟩
    · split at h <;> split at h <;> cases h <;> exact ⟨_, rfl, rfl⟩

/-- An invocation of the raw program is an operation of the listing or a silent move. -/
theorem program_invoke (same : J.pair.new.listing.rows = (Matching.listing J.code).rows) {i : Nat}
    {sem : Sierra.ExecSem} {args : List Nat} {brs : List (Nat × List Nat)}
    (h : J.program i = some (.invoke sem args brs)) :
    (∃ lib, J.pair.new.listing.rows[i]? = some (.op lib i args brs) ∧ J.raw lib i = some sem) ∨
      ∃ to, J.pair.new.listing.rows[i]? = some (.skip to) ∧ args = [] ∧ brs = [(to, [])] ∧
        (∀ b ins outs, (sem R).rel b ins outs → b = 0 ∧ outs = []) ∧ (sem R).pre [] := by
  simp only [Join.program, V1.recordedStrict, recordedProgram, ← Matching.listing_code, Simulation.Listing.code,
    ← same] at h
  obtain ⟨st, code, eq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨row, at_, code⟩ := Option.bind_eq_some_iff.mp code
  cases row with
  | op lib site as bs =>
    obtain ⟨s, raw, rfl⟩ := Option.map_eq_some_iff.mp code
    simp only [PStmt.recorded, PStmt.invoke.injEq] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    have found : ∃ st, J.code.stmts[i]? = some st ∧ Matching.row J.code i st = .op lib site as bs := by
      rw [same] at at_
      simpa [Matching.listing] using at_
    obtain ⟨st, stmt, eq⟩ := found
    obtain ⟨brs', rfl, rfl⟩ := row_op eq
    refine .inl ⟨lib, at_, ?_⟩
    simp only [Join.raw, raw, Option.map_some, V1.appendsAt, stmt]
  | call => cases code; cases eq
  | ret => cases code; cases eq
  | skip to =>
    cases code
    simp only [PStmt.recorded, PStmt.invoke.injEq] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    refine .inr ⟨to, at_, rfl, rfl, fun b ins outs rel => ?_, (iff_of_eq (congrFun recorded_pre _)).mpr rfl⟩
    have := recorded_rel rel
    exact ⟨this.1, this.2.2⟩

theorem program_call (same : J.pair.new.listing.rows = (Matching.listing J.code).rows) {i entry : Nat}
    {ps args xs : List Nat} (h : J.program i = some (.call entry ps args xs)) :
    J.pair.new.listing.rows[i]? = some (.call entry ps args xs) := by
  simp only [Join.program, V1.recordedStrict, recordedProgram, ← Matching.listing_code, Simulation.Listing.code,
    ← same] at h
  obtain ⟨st, code, eq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨row, at_, code⟩ := Option.bind_eq_some_iff.mp code
  cases row with
  | op => obtain ⟨s, raw, rfl⟩ := Option.map_eq_some_iff.mp code; cases eq
  | call => cases code; cases eq; exact at_
  | ret => cases code; cases eq
  | skip => cases code; cases eq

theorem program_ret (same : J.pair.new.listing.rows = (Matching.listing J.code).rows) {i : Nat}
    {args : List Nat} (h : J.program i = some (.ret args)) : J.pair.new.listing.rows[i]? = some (.ret args) := by
  simp only [Join.program, V1.recordedStrict, recordedProgram, ← Matching.listing_code, Simulation.Listing.code,
    ← same] at h
  obtain ⟨st, code, eq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨row, at_, code⟩ := Option.bind_eq_some_iff.mp code
  cases row with
  | op => obtain ⟨s, raw, rfl⟩ := Option.map_eq_some_iff.mp code; cases eq
  | call => cases code; cases eq
  | ret => cases code; cases eq; exact at_
  | skip => cases code; cases eq

/-! ## The induction -/

private theorem asks_append : ∀ (a b : List Mark), asks (a ++ b) = asks a ++ asks b
  | [], _ => rfl
  | .ask _ _ :: a, b => by simp [asks, asks_append a b]
  | .short :: a, b => by simp [asks, asks_append a b]

private theorem follows_append {Q A : Type} {e : EndToEnd.Env Q A} : ∀ {a b h : Trace Q A},
    EndToEnd.Follows e h (a ++ b) → EndToEnd.Follows e h a ∧ EndToEnd.Follows e (h ++ a) b
  | [], _, _, f => ⟨trivial, by simpa using f⟩
  | x :: a, b, h, f => by
    obtain ⟨one, rest⟩ := (show _ ∧ _ from f)
    have := follows_append (a := a) (b := b) rest
    exact ⟨⟨one, this.1⟩, by simpa using this.2⟩

theorem lands_to {T : Array (Option Join.Typing)} {fn t : Nat} {have_ : Refine.Env Nat}
    (h : J.lands T fn have_ t = true) : ∃ live, T[t]? = some (some (fn, live)) ∧
      (live.all fun (v, ty) => have_.find? v == some ty) = true ∧ J.counters (List.map (·.2) live) ≤ 1 := by
  unfold Join.lands at h
  split at h
  · rename_i g live eq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, sub⟩, one⟩ := h
    exact ⟨live, eq, sub, one⟩
  · cases h

theorem metered_get {live : Refine.Env Nat} : ∀ {args tys : List Nat}, live.get args = some tys →
    (∃ t ∈ tys, J.shapes[t]? = some .gas) → ∃ a ∈ args, J.Metered live a
  | [], tys, h, ⟨t, mem, _⟩ => by
    cases (show tys = [] by simpa [Refine.Env.get] using h.symm)
    cases mem
  | a :: args, tys, h, ⟨t, mem, gas⟩ => by
    obtain ⟨ty, rest, one, more, rfl⟩ := get_cons h
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨a, by simp, t, one, gas⟩
    · obtain ⟨a', m, met⟩ := metered_get more ⟨t, mem, gas⟩
      exact ⟨a', by simp [m], met⟩

theorem metered_set {v : Nat} : ∀ {xs tys : List Nat} {live : Refine.Env Nat}, J.Metered (live.setAll xs tys) v →
    J.Metered live v ∨ ∃ t ∈ tys, J.shapes[t]? = some .gas
  | [], _, _, h | _ :: _, [], _, h => .inl h
  | x :: xs, ty :: tys, live, h => by
    rcases metered_set (xs := xs) (tys := tys) h with ⟨t, look, gas⟩ | ⟨t, mem, gas⟩
    · rw [Refine.Env.find?_set] at look
      split at look
      · cases look; exact .inr ⟨ty, by simp, gas⟩
      · exact .inl ⟨t, look, gas⟩
    · exact .inr ⟨t, by simp [mem], gas⟩

theorem metered_drop {live : Refine.Env Nat} {args : List Nat} {v : Nat} (h : J.Metered (live.drop args) v) :
    J.Metered live v := by
  obtain ⟨t, look, gas⟩ := h
  rw [Refine.Env.find?_drop] at look
  split at look
  · cases look
  · exact ⟨t, look, gas⟩

theorem metered_sub {live have_ : Refine.Env Nat} {v : Nat}
    (sub : (live.all fun (v, ty) => have_.find? v == some ty) = true) (h : J.Metered live v) : J.Metered have_ v := by
  obtain ⟨t, look, gas⟩ := h
  exact ⟨t, by simpa using List.all_eq_true.mp sub (v, t) (Refine.Env.mem_of_find? look), gas⟩

theorem gas_types : ∀ {ts : List Nat} {ss : List Shape}, J.shapesOf ts = some ss →
    (.gas ∈ ss ↔ ∃ t ∈ ts, J.shapes[t]? = some .gas)
  | [], ss, h => by
    cases (show ss = [] by simpa [Join.shapesOf] using h.symm)
    simp
  | t :: ts, ss, h => by
    obtain ⟨s, rest, a, b, rfl⟩ := shapesOf_cons h
    have := gas_types b
    simp only [List.mem_cons, this, exists_eq_or_imp, a, Option.some.injEq]
    exact or_congr eq_comm Iff.rfl

theorem shape_type : ∀ {ts : List Nat} {ss : List Shape} {s : Shape}, J.shapesOf ts = some ss → s ∈ ss →
    ∃ t ∈ ts, J.shapes[t]? = some s
  | [], ss, _, h, mem => by
    cases (show ss = [] by simpa [Join.shapesOf] using h.symm)
    cases mem
  | t :: ts, ss, s, h, mem => by
    obtain ⟨s', rest, a, b, rfl⟩ := shapesOf_cons h
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨t, by simp, a⟩
    · obtain ⟨t', m, is⟩ := shape_type b mem
      exact ⟨t', by simp [m], is⟩

theorem counters_zero {ts : List Nat} : J.counters ts = 0 ↔ ¬ ∃ t ∈ ts, J.shapes[t]? = some .gas := by
  simp only [Join.counters, List.length_eq_zero_iff, List.filter_eq_nil_iff, beq_gas]
  simp

theorem mapM_some {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} (h : xs.mapM f = some ys)
    {n : Nat} {x : α} (at_ : xs[n]? = some x) : ∃ y, f x = some y ∧ ys[n]? = some y := by
  have len := HairyCairoSpec.Refine.mapM_length h
  have eq := mapM_at h n at_
  have lt : n < ys.length := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    omega
  exact ⟨ys[n], by rw [← eq, List.getElem?_eq_getElem lt], List.getElem?_eq_getElem lt⟩

variable (J R) in
/-- `Join.Honest` about some invocations of a run, without the host. -/
private def Clean (F : Trust.AirFns) (refund : Nat → List Val → Nat) (L : List Join.Entry) : Prop :=
  ∀ x ∈ L, (∀ lib ts, J.libAt x.1 = some lib → J.gives lib x.2.1 = some ts → AllFit ts x.2.2.2) ∧
    (∀ lib op, J.libAt x.1 = some lib → J.impl lib x.1 = some op →
      V1.Provenance.Post op F R.heap x.2.1 x.2.2.1 x.2.2.2) ∧
    ∀ lib ss ts, J.libAt x.1 = some lib → J.pair.decl lib = some .squash → J.takes lib = some ss →
      J.gives lib x.2.1 = some ts → gasIn ts x.2.2.2 = gasIn ss x.2.2.1 + refund lib (readings ss x.2.2.1)

variable (J) in
/-- What `Join.ok` says about the types `T`. -/
structure Checked (T : Array (Option Join.Typing)) : Prop where
  /-- The compared rows are those of the program that the CASM checker accepted. -/
  rows : J.pair.new.listing.rows = (Matching.listing J.code).rows
  /-- Each function starts with its parameters. -/
  starts : J.starts T = true
  /-- Each statement gets and leaves variables of the types in `T`. -/
  types : ∀ i < J.pair.new.listing.rows.size, J.types T i = true
  /-- Each interpreted operation agrees with its raw relation. -/
  joins : ∀ i < J.pair.new.listing.rows.size, J.joins T i = true

variable (J R) in
/-- What a raw run from a statement of function `f` becomes on the machine of the comparison. -/
private def Runs (F : Trust.AirFns) (refund : Nat → List Val → Nat) (e : EndToEnd.Env Request Reply)
    (decode : List Val → Ending) (f : V1.SFunc) (live : Refine.Env Nat) (i : Nat) (vs : List Value)
    (L : List Join.Entry) (E : Refine.Env Val) (stack : List (Improve.Frame Val)) (w : Wallet) : Prop :=
  ∃ n pc env w' args xs, (values (model (J.others F R refund) J.pair.decl) decode ⟨false, false⟩ e
      (J.pair.new.tariff.price (Join.pricesOf R)) J.pair.new.listing).Steps n ⟨i, E, stack, w⟩ (J.marks R.heap L)
        ⟨pc, env, stack, w'⟩ ∧
    J.pair.new.listing.rows[pc]? = some (.ret args) ∧ env.get args = some xs ∧ J.Helds R w'.gas f.rets vs xs ∧
    w'.history = w.history ++ asks (J.marks R.heap L) ∧ ((∀ v, ¬ J.Metered live v) → w'.gas = w.gas)

private theorem lifted {T : Array (Option Join.Typing)} (ok : Checked J T) (field : FieldMemory R.heap)
    (costs : Trust.BuiltinCosts R) {F : Trust.AirFns} {refund : Nat → List Val → Nat}
    {e : EndToEnd.Env Request Reply} {decode : List Val → Ending} {i : Nat} {V : Refine.Env Value}
    {vs : List Value} {L : List Join.Entry} (run : V1.Host.Traced J.program Join.all R i V vs L) :
    ∀ {fn : Nat} {live : Refine.Env Nat} {f : V1.SFunc} {E : Refine.Env Val} {stack : List (Improve.Frame Val)}
      {w : Wallet}, T[i]? = some (some (fn, live)) → J.code.funcs[fn]? = some f →
      J.counters (List.map (·.2) live) ≤ 1 → J.Holds R w.gas live V E → Clean J R F refund L →
      EndToEnd.Follows e w.history (asks (J.marks R.heap L)) → Runs J R F refund e decode f live i vs L E stack w := by
  induction run with
  | @ret i V args vs stmt get =>
    intro fn live f E stack w at_ fun_ one holds clean host
    have row := program_ret ok.rows stmt
    have typed := ok.types i (Array.getElem?_eq_some_iff.mp row).1
    simp only [Join.types, at_, row, fun_, Option.any_some, beq_iff_eq] at typed
    obtain ⟨ws, xs, a, b, helds⟩ := holds_get holds typed
    cases a.symm.trans get
    exact ⟨0, i, E, w, args, xs, .refl _, row, b, helds, by simp [Join.marks, asks], fun _ => rfl⟩
  | @invoke i V sem args brs b vals outs t xs vs L stmt get pre rel target len tail ih =>
    intro fn live f E stack w at_ fun_ one holds clean host
    simp only [Join.all, Option.isSome_some, ite_true, List.singleton_append] at clean host ⊢
    have here := clean _ List.mem_cons_self
    have later : Clean J R F refund L := fun x mem => clean x (List.mem_cons_of_mem _ mem)
    have marks : J.marks R.heap ((i, b, vals, outs) :: L) = J.shown R.heap (i, b, vals, outs) ++ J.marks R.heap L := by
      simp [Join.marks]
    rw [marks, asks_append] at host
    obtain ⟨now, after⟩ := follows_append host
    rcases program_invoke (R := R) ok.rows stmt with ⟨lib, row, raw⟩ | ⟨to, row, rfl, rfl, silent, -⟩
    · have lt := (Array.getElem?_eq_some_iff.mp row).1
      have named : J.libAt i = some lib := by simp [Join.libAt, row]
      have refused : J.refusal lib i = none := by
        have := ok.joins i lt
        simpa [Join.joins, at_, row] using this
      obtain ⟨d, k, ss, g, tss, decl, impl, takes, sig, all, join⟩ := refusal_none refused
      have typed := ok.types i lt
      simp only [Join.types, at_, row, sig, Bool.and_eq_true, beq_iff_eq] at typed
      obtain ⟨⟨⟨-, args_⟩, width⟩, each⟩ := typed
      obtain ⟨ws, ins, a1, a2, helds⟩ := holds_get holds args_
      cases a1.symm.trans get
      obtain ⟨ss', shapes, fit, carry, rfl⟩ := helds_to helds
      cases (show ss' = ss by
        have : J.takes lib = J.shapesOf g.params := by simp [Join.takes, sig]
        exact Option.some.inj ((shapes.symm.trans this.symm).trans takes))
      have bound : b < g.results.length := by
        have := (List.getElem?_eq_some_iff.mp target).1
        omega
      have result := List.getElem?_eq_getElem bound
      obtain ⟨ts, tshapes, tat⟩ := mapM_some all result
      have gives : J.gives lib b = some ts := by simp [Join.gives, sig, result, tshapes]
      have fits := here.1 lib ts named gives
      have edge := List.all_eq_true.mp each ((t, xs), g.results[b]) (List.mem_of_getElem? (i := b) (by
        simp [List.getElem?_zip_eq_some, target, result]))
      simp only [Bool.and_eq_true, beq_iff_eq] at edge
      obtain ⟨live', at', sub, one'⟩ := lands_to edge.2
      obtain ⟨act, w', model_, does, history, carry', fresh, move⟩ := operation (F := F) (refund := refund) (e := e)
        refused named raw takes gives pre rel fit fits carry field costs (fun k => here.2.1 lib k named)
        (fun sq => here.2.2 lib ss ts named sq takes gives) now
      have counter : .gas ∈ ss → ∃ a ∈ args, J.Metered live a := fun mem =>
        metered_get args_ ((gas_types shapes).mp mem)
      have holds' := holds_sub (holds_set (holds_drop holds one (move.imp id counter))
        (helds_of tshapes fits carry') edge.1) sub
      rw [← history] at after
      obtain ⟨n, pc, env, w₂, as, ys, steps, ret, get₂, out, hist, still⟩ :=
        ih at' fun_ one' (stack := stack) (w := w') holds' later after
      refine ⟨n + 1, pc, env, w₂, as, ys, ?_, ret, get₂, out, ?_, fun none => ?_⟩
      · rw [marks]
        refine .cons (.op row model_ a2 does target ?_) steps
        rw [← len]
        simp [readings, fits.1]
      · rw [marks, asks_append, hist, history, List.append_assoc]
      · have no : .gas ∉ ss := fun mem => (counter mem).elim fun a h => none a h.2
        rw [still fun v met => ?_, move.resolve_right no]
        rcases metered_set (metered_sub sub met) with met | gas
        · exact none v (metered_drop met)
        · exact no (fresh ((gas_types tshapes).mpr gas))
    · obtain ⟨rfl, rfl⟩ := silent _ _ _ rel
      cases target
      have lt := (Array.getElem?_eq_some_iff.mp row).1
      have typed := ok.types i lt
      simp only [Join.types, at_, row] at typed
      obtain ⟨live', at', sub, one'⟩ := lands_to typed
      have quiet : J.shown R.heap (i, 0, vals, []) = [] := by simp [Join.shown, Join.libAt, row]
      have keep : (V.drop []).setAll [] [] = V := by simp [Refine.Env.drop, Refine.Env.setAll]
      rw [keep] at ih
      simp only [quiet, asks, List.append_nil] at after
      obtain ⟨n, pc, env, w₂, as, ys, steps, ret, get₂, out, hist, still⟩ :=
        ih at' fun_ one' (stack := stack) (holds_sub holds sub) later after
      refine ⟨n + 1, pc, env, w₂, as, ys, ?_, ret, get₂, out, ?_, fun none => still fun v met => none v (metered_sub sub met)⟩
      · rw [marks, quiet]
        exact .cons (.skip row) steps
      · rw [marks, quiet, hist]; rfl
  | @call i V entry ps args xs vals rets vs L₁ L₂ stmt get first len rest ih₁ ih₂ =>
    intro fn live f E stack w at_ fun_ one holds clean host
    have row := program_call ok.rows stmt
    have lt := (Array.getElem?_eq_some_iff.mp row).1
    have marks : J.marks R.heap (L₁ ++ L₂) = J.marks R.heap L₁ ++ J.marks R.heap L₂ := by simp [Join.marks]
    rw [marks, asks_append] at host
    obtain ⟨now, after⟩ := follows_append host
    have typed := ok.types i lt
    simp only [Join.types, at_, row] at typed
    split at typed
    · rename_i callee found
      simp only [Bool.and_eq_true, beq_iff_eq] at typed
      obtain ⟨⟨args_, width⟩, next⟩ := typed
      have is := List.find?_some found
      simp only [Bool.and_eq_true, beq_iff_eq] at is
      obtain ⟨rfl, rfl⟩ := is
      obtain ⟨k, inside⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some found)
      have begins := ok.starts
      simp only [Join.starts, Bool.and_eq_true] at begins
      have begins := List.all_eq_true.mp begins.2 (callee, k) (List.mem_zipIdx_iff_getElem?.mpr inside)
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at begins
      obtain ⟨⟨⟨enter, -⟩, -⟩, balance⟩ := begins
      obtain ⟨live₁, at₁, sub₁, one₁⟩ := lands_to enter
      obtain ⟨live₂, at₂, sub₂, one₂⟩ := lands_to next
      obtain ⟨ws, ins, a1, a2, helds⟩ := holds_get holds args_
      cases a1.symm.trans get
      have nil : J.Holds R w.gas [] [] [] := fun v ty look => by cases look
      have start := holds_sub (holds_set (xs := callee.params.map (·.1)) nil helds (by simp)) sub₁
      obtain ⟨n₁, pc₁, env₁, w₁, as₁, ys₁, steps₁, ret₁, get₁, out₁, hist₁, still₁⟩ :=
        ih₁ at₁ inside one₁ (stack := ⟨i + 1, E.drop args, xs⟩ :: stack) (w := w) start
          (fun x mem => clean x (List.mem_append_left _ mem)) now
      have unmetered : (¬ ∃ t ∈ callee.params.map (·.2), J.shapes[t]? = some .gas) → w₁.gas = w.gas := fun none =>
        still₁ fun v met => by
          rcases metered_set (metered_sub sub₁ met) with ⟨_, look, _⟩ | gas
          · cases look
          · exact none gas
      have move : w₁.gas = w.gas ∨ ∃ a ∈ args, J.Metered live a := by
        by_cases gas : ∃ t ∈ callee.params.map (·.2), J.shapes[t]? = some .gas
        · exact .inr (metered_get args_ gas)
        · exact .inl (unmetered gas)
      have back := holds_sub (holds_set (holds_drop holds one move) out₁ width) sub₂
      rw [← hist₁] at after
      obtain ⟨n₂, pc₂, env₂, w₂, as₂, ys₂, steps₂, ret₂, get₂, out₂, hist₂, still₂⟩ :=
        ih₂ at₂ fun_ one₂ (stack := stack) (w := w₁) back (fun x mem => clean x (List.mem_append_right _ mem)) after
      have lens : ins.length = (callee.params.map (·.1)).length := by
        obtain ⟨ss, sh, fit, -, rfl⟩ := helds_to helds
        have a := HairyCairoSpec.Refine.mapM_length sh
        simp only [List.length_map] at a ⊢
        simp [readings, ← fit.1, a]
      have outs : ys₁.length = xs.length := by
        obtain ⟨ss, sh, fit, -, rfl⟩ := helds_to out₁
        have a := HairyCairoSpec.Refine.mapM_length sh
        simp [readings, ← fit.1, a, width]
      refine ⟨n₁ + (n₂ + 1) + 1, pc₂, env₂, w₂, as₂, ys₂, ?_, ret₂, get₂, out₂, ?_, fun none => ?_⟩
      · rw [marks]
        exact .cons (e := []) (.call row a2 lens) (steps₁.trans (.cons (e := []) (.ret ret₁ get₁ rfl outs) steps₂))
      · rw [marks, asks_append, hist₂, hist₁, List.append_assoc]
      · have no : ¬ ∃ t ∈ callee.params.map (·.2), J.shapes[t]? = some .gas := fun gas =>
          (metered_get args_ gas).elim fun a h => none a h.2
        rw [still₂ fun v met => ?_, unmetered no]
        rcases metered_set (metered_sub sub₂ met) with met | gas
        · exact none v (metered_drop met)
        · exact counters_zero.mp (balance ▸ counters_zero.mpr no) gas
    · cases typed

theorem checked (ok : J.ok = true) : Checked J J.typing := by
  simp only [Join.ok, Bool.and_eq_true, beq_iff_eq] at ok
  have each : ∀ i < J.pair.new.listing.rows.size, _ ∧ _ := fun i lt => by
    simpa using List.all_eq_true.mp ok.2 i (List.mem_range.mpr lt)
  exact ⟨ok.1.1, ok.1.2, fun i lt => (each i lt).1, fun i lt => (each i lt).2⟩

theorem counters_shapes : ∀ {ts : List Nat} {ss : List Shape}, J.shapesOf ts = some ss →
    J.counters ts = (ss.filter (· == .gas)).length
  | [], ss, h => by
    cases (show ss = [] by simpa [Join.shapesOf] using h.symm)
    rfl
  | t :: ts, ss, h => by
    obtain ⟨s, rest, a, b, rfl⟩ := shapesOf_cons h
    have := counters_shapes b
    have same : ((some s : Option Shape) == some .gas) = (s == .gas) := rfl
    simp only [Join.counters, List.filter_cons, a, same] at this ⊢
    split <;> simp [this]

/-- A function has at most one gas counter among its parameters. -/
theorem entry_counters (ok : Checked J J.typing) {f : V1.SFunc} {k : Nat} (inside : J.code.funcs[k]? = some f) :
    J.counters (f.params.map (·.2)) ≤ 1 := by
  have begins := ok.starts
  simp only [Join.starts, Bool.and_eq_true] at begins
  have begins := List.all_eq_true.mp begins.2 (f, k) (List.mem_zipIdx_iff_getElem?.mpr inside)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at begins
  exact begins.1.1.2

/-- An entry point takes no pointer to prices. -/
theorem entry_prices (ok : Checked J J.typing) {f : V1.SFunc} {j : Nat} {ss : List Shape} (member : f ∈ J.code.funcs)
    (named : J.pair.new.listing.funcs[j]? = some (f.entry, f.params.map (·.1)))
    (takes : J.shapesOf (f.params.map (·.2)) = some ss) : .prices ∉ ss := fun mem => by
  have begins := ok.starts
  simp only [Join.starts, Bool.and_eq_true] at begins
  have open_ := List.all_eq_true.mp begins.1 f member
  have listed : J.pair.new.listing.funcs.contains (f.entry, f.params.map (·.1)) = true :=
    Array.contains_iff_mem.mpr (Array.mem_of_getElem? named)
  simp only [Join.entrance, listed, Bool.not_true, Bool.false_or, List.all_eq_true] at open_
  obtain ⟨t, mem, is⟩ := shape_type takes mem
  obtain ⟨x, param, rfl⟩ := List.mem_map.mp mem
  have := open_ x param
  rw [is] at this
  exact absurd this (by decide)

/-- **A raw run is a run on contents.** -/
theorem Join.lifts (J : Join) (ok : J.ok = true) : J.Lifts := by
  intro R F refund e f j ss ts args vs L decode member named takes gives fit field traced honest
  have good := checked ok
  obtain ⟨k, inside⟩ := List.getElem?_of_mem member
  have begins := good.starts
  simp only [Join.starts, Bool.and_eq_true] at begins
  have begins := List.all_eq_true.mp begins.2 (f, k) (List.mem_zipIdx_iff_getElem?.mpr inside)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at begins
  obtain ⟨⟨⟨enter, few⟩, -⟩, balance⟩ := begins
  obtain ⟨live, at_, sub, one⟩ := lands_to enter
  have carry := carry_self (R := R) fit (entry_prices good member named takes) (counters_shapes takes ▸ few)
  have nil : J.Holds R (gasIn ss args) [] [] [] := fun v ty look => by cases look
  have start := holds_sub (holds_set (xs := f.params.map (·.1)) nil (helds_of takes fit carry) (by simp)) sub
  obtain ⟨n, pc, env, w, as, xs, steps, ret, get, out, -, still⟩ :=
    lifted good field honest.costs (e := e) (decode := decode) traced at_ inside one (stack := [])
      (w := ⟨gasIn ss args, []⟩) start
      (fun x mem => ⟨honest.typed x mem, honest.builtins x mem, honest.refunds x mem⟩) honest.host
  obtain ⟨ts', gives', fits, carry', rfl⟩ := helds_to out
  cases gives.symm.trans gives'
  have lens : (readings ss args).length = (f.params.map (·.1)).length := by
    have a := HairyCairoSpec.Refine.mapM_length takes
    simp only [List.length_map] at a ⊢
    simp [readings, ← fit.1, a]
  refine ⟨false, _, ⟨_, named, lens, rfl⟩, n, _, steps, ?_⟩
  rintro _ ⟨⟩
  refine ⟨as, _, ret, get, rfl, ?_⟩
  congr 1
  by_cases gas : .gas ∈ ts
  · exact gas_in carry' fits.1 gas
  · have none : ¬ ∃ t ∈ f.params.map (·.2), J.shapes[t]? = some .gas :=
      counters_zero.mp (balance.trans (counters_zero.mpr fun h => gas ((gas_types gives).mpr h)))
    rw [gas_none gas, still fun v met => ?_]
    · exact (gas_none fun mem => none ((gas_types takes).mp mem)).symm
    · rcases metered_set (metered_sub sub met) with ⟨_, look, _⟩ | gas
      · cases look
      · exact none gas

/-- **The CASM of an accepted new program does what the old Sierra program does, for no more gas.** -/
theorem joined : Joined := joined_of_lifts fun J ok => J.lifts ok

end HairyCairoChecker.Improve
