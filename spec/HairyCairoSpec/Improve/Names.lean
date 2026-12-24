import HairyCairoSpec.Improve.Facts

/-!
# Which values are equal

A class of values can have a name: a constant, or the operation and the operands that gave it.
A second computation with the same name gives the same value, so one program may keep the first
result where the other one computes it again. The operations are constants, structs, field
arithmetic and the functions in `Decl.function`, such as hashes. Their successful first run shows
that the second one succeeds too.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.EndToEnd

/-! ## Operations with one possible outcome -/

/-- What computes a value. -/
inductive Head where
  /-- A function that the verifier does not interpret. -/
  | lib (id : Nat)
  /-- An operation with a known meaning. -/
  | known (op : Op)
  /-- The value inside a variant. -/
  | payload
  /-- The function of a declaration in `Decl.total`. -/
  | full (lib results : Nat)
deriving DecidableEq, Repr

/-- Operations with one branch and no builtin. -/
def Op.plain : Op → Bool
  | .feltAdd | .feltMul | .limbs | .split _ | .init _ => true
  | _ => false

theorem Op.plain_act {op : Op} (h : op.plain = true) :
    op.act = .pure (fun vs b outs => op.run vs = some (b, outs)) op.run id := by
  cases op <;> first | rfl | (cases h)

theorem Op.plain_zero {op : Op} (h : op.plain = true) {vs : List Val} {b : Nat} {outs : List Val}
    (r : op.run vs = some (b, outs)) : b = 0 := by
  unfold run at r
  split at r
  all_goals
    first
    | (cases h; done)
    | (cases r; rfl)
    | (contradiction)
    | (obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp r; cases e; rfl)

/-- The results. -/
def Head.compute (o : Others) : Head → List Val → Option (List Val)
  | .lib i, vs => o.apply i vs
  | .known op, vs => match op.run vs with
    | some (0, outs) => some outs
    | _ => none
  | .payload, [.variant _ v] => some [v]
  | .payload, _ => none
  | .full i n, vs => some (fit n (o.apply i vs))

/-- The number of cursors, and what computes the other results. -/
def Decl.head (lib : Nat) : Decl → Option (Nat × Head)
  | .function k => some (k, .lib lib)
  | .total k n => some (k, .full lib n)
  | .known op => if op.plain then some (0, .known op) else none
  | _ => none

theorem Decl.head_gives {o : Others} {decl : Nat → Option Decl} {lib k : Nat} {d : Decl} {h : Head}
    (hd : decl lib = some d) (e : d.head lib = some (k, h)) {pre vs ys : List Val}
    (len : pre.length = k) (c : h.compute o vs = some ys) :
    ∃ act, model o decl lib = some act ∧ act.Gives (pre ++ vs) 0 (pre ++ ys) := by
  unfold head at e
  split at e
  · cases e
    refine ⟨_, by simp only [model, hd]; rfl, ?_⟩
    have : o.call lib k (pre ++ vs) = some (0, pre ++ ys) := by
      simp only [Head.compute] at c
      simp [Others.call, ← len, c]
    exact ⟨this, fun b outs g => by cases this.symm.trans g; exact ⟨rfl, rfl⟩⟩
  · rename_i n
    cases e
    refine ⟨_, by simp only [model, hd]; rfl, ?_⟩
    have : (o.full n).call lib k (pre ++ vs) = some (0, pre ++ ys) := by
      simp only [Head.compute, Option.some.injEq] at c
      simp [Others.call, Others.full, ← len, c]
    exact ⟨this, fun b outs g => by cases this.symm.trans g; exact ⟨rfl, rfl⟩⟩
  · split at e
    · rename_i op plain
      cases e
      refine ⟨op.act, by simp only [model, hd], ?_⟩
      have run : op.run vs = some (0, ys) := by
        simp only [Head.compute] at c
        split at c
        · cases c; assumption
        · cases c
      rw [List.length_eq_zero_iff.mp len, List.nil_append, List.nil_append]
      rw [Op.plain_act plain]
      exact ⟨run, fun b outs g => by cases run.symm.trans g; exact ⟨rfl, rfl⟩⟩
    · cases e
  · cases e

/-! ## Names -/

/-- How a value came about. -/
inductive Ex where
  /-- The value of a class. -/
  | cls (c : Nat)
  /-- A constant. -/
  | lit (v : Val)
  /-- `Val.nil`. -/
  | nil
  /-- `Val.cons`. -/
  | cons (head tail : Ex)
  /-- Result `j` of the `n` results for a list of operands. -/
  | app (head : Head) (n j : Nat) (args : Ex)
deriving DecidableEq, Repr

/-- The members of a list of values. -/
def Val.items : Val → List Val
  | .cons x xs => x :: xs.items
  | _ => []

theorem Val.items_list : ∀ vs : List Val, (Val.list vs).items = vs
  | [] => rfl
  | v :: vs => by simp only [list, items, items_list vs]

/-- It has `n` results for all operands. -/
def Head.sure (n : Nat) : Head → Bool
  | .full _ m => m = n
  | _ => false

theorem Head.sure_sound {o : Others} {n : Nat} {h : Head} (s : h.sure n = true) (vs : List Val) :
    ∃ ys, h.compute o vs = some ys ∧ ys.length = n := by
  unfold sure at s; split at s
  · cases of_decide_eq_true s
    exact ⟨_, rfl, fit_length ..⟩
  · cases s

/-- Its value, if the computation succeeds. -/
def Ex.eval (o : Others) (φ : Nat → Val) : Ex → Option Val
  | .cls c => some (φ c)
  | .lit v => some v
  | .nil => some .nil
  | .cons x y => (x.eval o φ).bind fun a => (y.eval o φ).map (.cons a)
  | .app h n j args => (args.eval o φ).bind fun a => (h.compute o a.items).bind fun ys =>
    if ys.length = n then ys[j]? else none

/-- `Val.cons`, where a constant stays one constant. -/
def Ex.pair : Ex → Ex → Ex
  | .lit a, .lit b => .lit (.cons a b)
  | x, y => .cons x y

theorem Ex.pair_eval {o : Others} {φ : Nat → Val} {x y : Ex} :
    (x.pair y).eval o φ = (x.eval o φ).bind fun a => (y.eval o φ).map (.cons a) := by
  unfold pair; split <;> rfl

/-- A list of operands. -/
def Ex.list : List Ex → Ex
  | [] => .lit .nil
  | x :: xs => .pair x (.list xs)

theorem Ex.list_eval {o : Others} {φ : Nat → Val} : ∀ {es : List Ex} {vs : List Val},
    es.map (·.eval o φ) = vs.map some → (Ex.list es).eval o φ = some (.list vs)
  | [], [], _ => rfl
  | e :: es, v :: vs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [Ex.list, pair_eval, h.1, list_eval h.2, Option.bind_some, Option.map_some, Val.list]

/-- Number of parts. -/
def Ex.size : Ex → Nat
  | .cons x y => x.size + y.size
  | .app _ _ _ x => x.size + 1
  | _ => 1

/-- The classes in it are below `n`. -/
def Ex.under (n : Nat) : Ex → Bool
  | .cls c => c < n
  | .cons x y => x.under n && y.under n
  | .app _ _ _ x => x.under n
  | _ => true

theorem Ex.list_under {n : Nat} : ∀ {es : List Ex}, (∀ e ∈ es, e.under n = true) →
    (Ex.list es).under n = true
  | [], _ => rfl
  | e :: es, h => by
    have a := h e (by simp)
    have b := list_under (es := es) fun x m => h x (by simp [m])
    simp only [Ex.list, pair]
    split
    · rfl
    · simp only [under, a, b, Bool.and_self]

theorem Ex.eval_congr {o : Others} {φ ψ : Nat → Val} {n : Nat} (same : ∀ c < n, ψ c = φ c) :
    ∀ {e : Ex}, e.under n = true → e.eval o ψ = e.eval o φ
  | .cls c, h => by simp only [under, decide_eq_true_eq] at h; simp only [eval, same c h]
  | .lit _, _ | .nil, _ => rfl
  | .cons x y, h => by
    simp only [under, Bool.and_eq_true] at h
    simp only [eval, eval_congr same h.1, eval_congr same h.2]
  | .app _ _ _ x, h => by simp only [eval, eval_congr same (e := x) h]

/-- Rename the classes. -/
def Ex.rename (f : Nat → Option Nat) : Ex → Option Ex
  | .cls c => (f c).map .cls
  | .cons x y => (x.rename f).bind fun a => (y.rename f).map (.cons a)
  | .app h n j x => (x.rename f).map (.app h n j)
  | e => some e

theorem Ex.rename_eval {o : Others} {φ ψ : Nat → Val} {f : Nat → Option Nat}
    (same : ∀ c d, f c = some d → ψ c = φ d) :
    ∀ {e e' : Ex}, e.rename f = some e' → e.eval o ψ = e'.eval o φ
  | .cls c, _, h => by
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [eval, same c d hd]
  | .lit _, _, h | .nil, _, h => by cases h; rfl
  | .cons x y, _, h => by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [eval, rename_eval same ha, rename_eval same hb]
  | .app .., _, h => by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [eval, rename_eval same ha]

/-- An application, where a variant of a constant stays one constant. -/
def Ex.apply (h : Head) (n j : Nat) (x : Ex) : Ex :=
  match h, n, j, x with
  | .known (.init i), 1, 0, .lit (.cons v .nil) => .lit (.variant i v)
  | h, n, j, x => .app h n j x

theorem Ex.apply_eval {o : Others} {φ : Nat → Val} {h : Head} {n j : Nat} {x : Ex} :
    (Ex.apply h n j x).eval o φ = (Ex.app h n j x).eval o φ := by
  unfold apply; split
  · rfl
  · rfl

/-- Put expressions for the classes. -/
def Ex.subst (f : Nat → Option Ex) : Ex → Option Ex
  | .cls c => f c
  | .cons x y => (x.subst f).bind fun a => (y.subst f).map a.pair
  | .app h n j x => (x.subst f).map (.apply h n j)
  | e => some e

/-- If the result has a value, so has every expression that was put in, and the classes may stand for
these values. -/
theorem Ex.subst_eval {o : Others} {φ ψ : Nat → Val} {f : Nat → Option Ex}
    (same : ∀ c d v, f c = some d → d.eval o φ = some v → ψ c = v) :
    ∀ {e e' : Ex} {v : Val}, e.subst f = some e' → e'.eval o φ = some v → e.eval o ψ = some v
  | .cls c, _, _, h, ev => by simp only [eval, same c _ _ h ev]
  | .lit _, _, _, h, ev | .nil, _, _, h, ev => by cases h; exact ev
  | .cons x y, _, _, h, ev => by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [pair_eval] at ev
    obtain ⟨u, hu, ev⟩ := Option.bind_eq_some_iff.mp ev
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp ev
    simp [eval, subst_eval same ha hu, subst_eval same hb hw]
  | .app .., _, _, h, ev => by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [apply_eval] at ev
    obtain ⟨u, hu, ev⟩ := Option.bind_eq_some_iff.mp ev
    simp only [eval, subst_eval same ha hu]
    exact ev

/-- Bind the free classes of the first expression so that it becomes the second one. This is only a
proposal: the result is checked. -/
def Ex.unify (μ : List (Nat × Ex)) : Ex → Ex → List (Nat × Ex)
  | .cls c, e => if (μ.lookup c).isSome then μ else (c, e) :: μ
  | .cons x y, .cons a b => y.unify (x.unify μ a) b
  | .cons x y, .lit (.cons a b) => y.unify (x.unify μ (.lit a)) (.lit b)
  | .app (.known (.init i)) _ _ (.cons x _), .lit (.variant k v) =>
    if i = k then x.unify μ (.lit v) else μ
  | .app h _ _ x, .app k _ _ y => if h = k then x.unify μ y else μ
  | _, _ => μ

/-- It contains the application of `h` to `args`. -/
def Ex.knows (h : Head) (n : Nat) : Ex → Ex → Bool
  | .cons x y, args => x.knows h n args || y.knows h n args
  | .app h' n' _ x, args => (h' = h ∧ n' = n ∧ x = args) || x.knows h n args
  | _, _ => false

theorem Ex.knows_sound {o : Others} {φ : Nat → Val} {h : Head} {n : Nat} {args : Ex} :
    ∀ {e : Ex} {v : Val}, e.knows h n args = true → e.eval o φ = some v →
      ∃ a ys, args.eval o φ = some a ∧ h.compute o a.items = some ys ∧ ys.length = n
  | .cons x y, _, k, e => by
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨b, hb, _⟩ := Option.map_eq_some_iff.mp e
    simp only [knows, Bool.or_eq_true] at k
    rcases k with k | k
    · exact knows_sound k ha
    · exact knows_sound k hb
  | .app .., _, k, e => by
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨ys, hy, e⟩ := Option.bind_eq_some_iff.mp e
    simp only [knows, Bool.or_eq_true, decide_eq_true_eq] at k
    rcases k with ⟨rfl, rfl, rfl⟩ | k
    · split at e
      · exact ⟨a, ys, ha, hy, by assumption⟩
      · cases e
    · exact knows_sound k ha
  | .cls _, _, k, _ | .lit _, _, k, _ | .nil, _, k, _ => by simp [knows] at k

/-- Names by class. -/
abbrev Names := List (Nat × Ex)

/-- They are right. -/
def Names.Hold (o : Others) (φ : Nat → Val) (ns : Names) : Prop :=
  ∀ x ∈ ns, x.2.eval o φ = some (φ x.1)

theorem Names.hold_nil {o : Others} {φ : Nat → Val} : Names.Hold o φ [] := nofun

/-- It contains the class. -/
def Ex.mentions (c : Nat) : Ex → Bool
  | .cls d => d = c
  | .cons x y => x.mentions c || y.mentions c
  | .app _ _ _ x => x.mentions c
  | _ => false

/-- The name of a class, or the class itself. A name that contains the class only describes its
parts (`Decl.forms`). -/
def Names.of (ns : Names) (c : Nat) : Ex :=
  match ns.find? (fun x => x.1 = c ∧ !x.2.mentions c) with
  | some x => x.2
  | none => .cls c

theorem Names.of_eval {o : Others} {φ : Nat → Val} {ns : Names} (h : ns.Hold o φ) (c : Nat) :
    (ns.of c).eval o φ = some (φ c) := by
  unfold of; split
  · rename_i x hx
    have := List.find?_some hx
    simp only [decide_eq_true_eq] at this
    rw [h _ (List.mem_of_find?_eq_some hx), this.1]
  · rfl

/-- Put expressions in place of the classes. -/
def Ex.put (g : Nat → Ex) : Ex → Ex
  | .cls c => g c
  | .cons x y => (x.put g).pair (y.put g)
  | .app h n j x => .apply h n j (x.put g)
  | e => e

theorem Ex.put_eval {o : Others} {φ : Nat → Val} {g : Nat → Ex}
    (h : ∀ c, (g c).eval o φ = some (φ c)) : ∀ e : Ex, (e.put g).eval o φ = e.eval o φ
  | .cls c => h c
  | .lit _ | .nil => rfl
  | .cons x y => by simp only [put, Ex.pair_eval, eval, put_eval h x, put_eval h y]
  | .app _ _ _ x => by rw [put, Ex.apply_eval]; simp only [eval, put_eval h x]

/-- Put the names of the classes in. -/
def Ex.expand (ns : Names) : Ex → Ex := .put ns.of

theorem Ex.expand_eval {o : Others} {φ : Nat → Val} {ns : Names} (h : ns.Hold o φ) (e : Ex) :
    (e.expand ns).eval o φ = e.eval o φ := put_eval (Names.of_eval h) e

/-- It is a struct, a variant or a constant. -/
def Ex.shaped : Ex → Bool
  | .lit _ | .cons .. | .app (.known (.init _)) .. => true
  | _ => false

/-- The struct or variant that a class is, whose parts may be described by the class itself. -/
def Names.shape (ns : Names) (c : Nat) : Ex :=
  match ns.find? (fun x => x.1 = c ∧ x.2.shaped) with
  | some x => x.2
  | none => .cls c

theorem Names.shape_eval {o : Others} {φ : Nat → Val} {ns : Names} (h : ns.Hold o φ) (c : Nat) :
    (ns.shape c).eval o φ = some (φ c) := by
  unfold shape; split
  · rename_i x hx
    have := List.find?_some hx
    simp only [decide_eq_true_eq] at this
    rw [h _ (List.mem_of_find?_eq_some hx), this.1]
  · rfl

/-- Put the shapes of the classes in. -/
def Ex.reveal (ns : Names) : Ex → Ex := .put ns.shape

/-- Class `c` has the name `e`, perhaps in another form. -/
def Names.gives (ns : Names) (c : Nat) (e : Ex) : Bool :=
  ns.any fun x => x.1 = c ∧ (x.2 = e ∨ x.2 = e.expand ns ∨ x.2.expand ns = e.expand ns ∨ x.2.reveal ns = e)

theorem Names.gives_eval {o : Others} {φ : Nat → Val} {ns : Names} (h : ns.Hold o φ) {c : Nat} {e : Ex}
    (g : ns.gives c e = true) : e.eval o φ = some (φ c) := by
  obtain ⟨x, m, ok⟩ := List.any_eq_true.mp g
  simp only [decide_eq_true_eq] at ok
  obtain ⟨rfl, eq⟩ := ok
  rcases eq with rfl | eq | eq | rfl
  · exact h x m
  · rw [← Ex.expand_eval h e, ← eq, h x m]
  · rw [← Ex.expand_eval h e, ← eq, Ex.expand_eval h, h x m]
  · rw [Ex.reveal, Ex.put_eval (shape_eval h), h x m]

/-- Both classes have the same value, because they are one class or share a name. -/
def Names.equal (ns : Names) (c d : Nat) : Bool :=
  c = d ∨ ns.any fun x => x.1 = c ∧ ns.gives d x.2

theorem Names.equal_eq {o : Others} {φ : Nat → Val} {ns : Names} (h : ns.Hold o φ) {c d : Nat}
    (e : ns.equal c d = true) : φ c = φ d := by
  simp only [equal, decide_eq_true_eq] at e
  rcases e with rfl | e
  · rfl
  · obtain ⟨x, m, ok⟩ := List.any_eq_true.mp e
    simp only [decide_eq_true_eq] at ok
    obtain ⟨rfl, g⟩ := ok
    exact Option.some.inj ((h x m).symm.trans (Names.gives_eval h g))

/-- Class `c`, or a class with the same value, has the name `e`. -/
def Names.tells (ns : Names) (c : Nat) (e : Ex) : Bool :=
  ns.gives c e || ns.any fun x => ns.equal x.1 c && ns.gives x.1 e

theorem Names.tells_eval {o : Others} {φ : Nat → Val} {ns : Names} (h : ns.Hold o φ) {c : Nat} {e : Ex}
    (g : ns.tells c e = true) : e.eval o φ = some (φ c) := by
  simp only [tells, Bool.or_eq_true] at g
  rcases g with g | g
  · exact gives_eval h g
  · obtain ⟨x, _, ok⟩ := List.any_eq_true.mp g
    simp only [Bool.and_eq_true] at ok
    rw [gives_eval h ok.2, equal_eq h ok.1]

theorem Names.list_eval {o : Others} {φ : Nat → Val} {ns : Names} (h : ns.Hold o φ) :
    ∀ cs : List Nat, (Ex.list (cs.map ns.of)).eval o φ = some (.list (cs.map φ))
  | [] => rfl
  | c :: cs => by
    simp only [List.map_cons, Ex.list, Ex.pair_eval, of_eval h, list_eval h cs, Option.bind_some,
      Option.map_some, Val.list]

/-- The class with this name, perhaps in another form, or a new one. -/
def Names.class (ns : Names) (fresh : Nat) : Ex → Nat
  | .cls c => c
  | e => match ns.find? (fun x => x.2 = e ∨ x.2.expand ns = e.expand ns) with
    | some x => x.1
    | none => fresh

theorem Names.class_cases {o : Others} {φ : Nat → Val} {ns : Names} (h : ns.Hold o φ)
    (fresh : Nat) {n : Nat} (below : ∀ x ∈ ns, x.1 < n ∧ x.2.under n = true) {e : Ex}
    (small : e.under n = true) {v : Val} (ev : e.eval o φ = some v) :
    ns.class fresh e = fresh ∨ (ns.class fresh e < n ∧ φ (ns.class fresh e) = v) := by
  unfold Names.class; split
  · exact .inr ⟨by simpa [Ex.under] using small, Option.some.inj ev⟩
  · split
    · rename_i x hx
      have := List.find?_some hx
      simp only [decide_eq_true_eq] at this
      have a := h _ (List.mem_of_find?_eq_some hx)
      have same : x.2.eval o φ = e.eval o φ := by
        rcases this with rfl | this
        · rfl
        · rw [← Ex.expand_eval h x.2, this, Ex.expand_eval h e]
      rw [same, ev] at a
      exact .inr ⟨(below _ (List.mem_of_find?_eq_some hx)).1, (Option.some.inj a).symm⟩
    · exact .inl rfl

/-- Names are only worth their size while they are small. -/
def Names.new (c : Nat) (e : Ex) : Names := if e.size ≤ 64 then [(c, e)] else []

theorem Names.new_hold {o : Others} {φ : Nat → Val} {c : Nat} {e : Ex} (h : e.eval o φ = some (φ c)) :
    (Names.new c e).Hold o φ := by
  unfold Names.new; split
  · intro x m; rcases List.mem_singleton.mp m with rfl; exact h
  · exact hold_nil

/-- Variant `i` with this value. -/
def Ex.wrap (i : Nat) : Ex → Ex
  | .lit v => .lit (.variant i v)
  | e => .app (.known (.init i)) 1 0 (.list [e])

theorem Ex.wrap_eval {o : Others} {φ : Nat → Val} {i : Nat} {e : Ex} {v : Val}
    (h : e.eval o φ = some v) : (e.wrap i).eval o φ = some (.variant i v) := by
  unfold wrap; split
  · cases h; rfl
  · have := list_eval (o := o) (φ := φ) (es := [e]) (vs := [v]) (by simp [h])
    simp only [eval, this, Option.bind_some, Val.items_list]
    rfl

theorem Ex.wrap_under {n i : Nat} {e : Ex} (h : e.under n = true) : (e.wrap i).under n = true := by
  unfold wrap; split
  · rfl
  · exact list_under (es := [e]) (by simpa using h)

/-! ## What an operation of both programs adds -/

/-- Names for the results of an operation on the classes `cs`. New classes start at `fresh`. -/
def Decl.names (d : Decl) (lib : Nat) (cs : List Nat) (ns : Names) (fresh n : Nat) : Names :=
  match d, cs with
  | .known (.const v), [] => Names.new fresh (.lit v)
  | .known (.build _), cs => Names.new fresh (.list (cs.map ns.of))
  | .known (.init i), [c] => Names.new fresh ((ns.of c).wrap i)
  | d, cs => match d.head lib with
    | some (k, h) => if cs.length < k then [] else (List.range (n - k)).flatMap fun j =>
        Names.new (fresh + k + j) (.app h (n - k) j (.list ((cs.drop k).map ns.of)))
    | none => []

/-! ## Moves of one program -/

/-- The results of an operation that one program runs alone, on the classes `cs`: their classes,
the names and facts of new classes from `fresh`. `none` if it could fail or a prover could choose. -/
def Decl.solo (d : Decl) (lib : Nat) (cs : List Nat) (ns : Names) (fs : Facts) (fresh n : Nat) :
    Option (List Nat × Names × Facts) :=
  match d, cs with
  | .known .keep, [c] | .known .store, [_, c] => some ([c], [], [])
  | .known .nothing, [] | .known .drop, [_] => some ([], [], [])
  | .known .dup, [c] => some ([c, c], [], [])
  | .known (.const v), [] =>
    some ([ns.class fresh (.lit v)], Names.new fresh (.lit v), v.facts fresh)
  | .known (.build k), cs => if cs.length = k then
      let e := Ex.list (cs.map ns.of)
      some ([ns.class fresh e], Names.new fresh e, ((Op.build k).learn cs fs fresh 0 1).2) else none
  | d, cs => match d.head lib with
    | some (k, h) =>
      let args := Ex.list ((cs.drop k).map ns.of)
      if k ≤ cs.length ∧ k ≤ n ∧ (h.sure (n - k) || ns.any (·.2.knows h (n - k) args)) then
        some (cs.take k ++ (List.range (n - k)).map fun j => ns.class (fresh + j) (.app h (n - k) j args),
          (List.range (n - k)).flatMap fun j => Names.new (fresh + j) (.app h (n - k) j args), [])
      else none
    | none => none

variable {o : Others} {decl : Nat → Option Decl} {φ : Nat → Val} {ns : Names} {fresh : Nat}

private theorem flat_hold {ψ : Nat → Val} {n : Nat} {f : Nat → Names}
    (h : ∀ j < n, (f j).Hold o ψ) : Names.Hold o ψ ((List.range n).flatMap f) := by
  intro x m
  obtain ⟨j, mj, m⟩ := List.mem_flatMap.mp m
  exact h j (List.mem_range.mp mj) x m

private theorem names_below {cs : List Nat} (small : ∀ c ∈ cs, c < fresh)
    (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true) :
    (Ex.list (cs.map ns.of)).under fresh = true := by
  refine Ex.list_under fun e m => ?_
  obtain ⟨c, mc, rfl⟩ := List.mem_map.mp m
  unfold Names.of; split
  · rename_i x hx; exact (below _ (List.mem_of_find?_eq_some hx)).2
  · simpa [Ex.under] using small c mc

/-- **A move of one program is possible and gives values that are known.** -/
theorem Decl.solo_sound {d : Decl} {lib n : Nat} {cs rs : List Nat} {new : Names} {fs more : Facts}
    (hd : decl lib = some d) (h : d.solo lib cs ns fs fresh n = some (rs, new, more))
    (hold : ns.Hold o φ) (facts : fs.Hold φ)
    (belowFs : ∀ x ∈ fs, x.1 < fresh ∧ x.2.below fresh = true)
    (small : ∀ c ∈ cs, c < fresh) (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true)
    (len : rs.length = n) :
    ∃ act outs ψ, model o decl lib = some act ∧ act.Gives (cs.map φ) 0 outs ∧ rs.map ψ = outs ∧
      (∀ c < fresh, ψ c = φ c) ∧ new.Hold o ψ ∧ more.Hold ψ := by
  have known {op} (e : d = .known op) : model o decl lib = some op.act := by simp [model, hd, e]
  have one {e : Ex} {v : Val} (ev : e.eval o φ = some v) (b : e.under fresh = true) :
      extend φ fresh [v] (ns.class fresh e) = v ∧ (Names.new fresh e).Hold o (extend φ fresh [v]) := by
    have here : extend φ fresh [v] fresh = v := extend_new (j := 0) rfl
    refine ⟨?_, Names.new_hold (by rw [Ex.eval_congr (fun c lt => extend_old lt) b, ev, here])⟩
    rcases Names.class_cases hold fresh below b ev with e | ⟨lt, e⟩
    · rw [e, here]
    · rw [extend_old lt, e]
  have args (cs : List Nat) (small : ∀ c ∈ cs, c < fresh) :
      (Ex.list (cs.map ns.of)).under fresh = true := names_below small below
  unfold solo at h
  split at h
  · cases h
    exact ⟨_, _, φ, known rfl, ⟨rfl, fun _ _ g => by cases g; exact ⟨rfl, rfl⟩⟩, rfl, fun _ _ => rfl,
      Names.hold_nil, Facts.hold_nil⟩
  · cases h
    exact ⟨_, _, φ, known rfl, ⟨rfl, fun _ _ g => by cases g; exact ⟨rfl, rfl⟩⟩, rfl, fun _ _ => rfl,
      Names.hold_nil, Facts.hold_nil⟩
  · cases h
    exact ⟨_, _, φ, known rfl, ⟨rfl, fun _ _ g => by cases g; exact ⟨rfl, rfl⟩⟩, rfl, fun _ _ => rfl,
      Names.hold_nil, Facts.hold_nil⟩
  · cases h
    exact ⟨_, _, φ, known rfl, ⟨rfl, fun _ _ g => by cases g; exact ⟨rfl, rfl⟩⟩, rfl, fun _ _ => rfl,
      Names.hold_nil, Facts.hold_nil⟩
  · cases h
    exact ⟨_, _, φ, known rfl, ⟨rfl, fun _ _ g => by cases g; exact ⟨rfl, rfl⟩⟩, rfl, fun _ _ => rfl,
      Names.hold_nil, Facts.hold_nil⟩
  · rename_i v
    cases h
    obtain ⟨a, b⟩ := one (e := .lit v) (v := v) rfl rfl
    exact ⟨_, _, _, known rfl, ⟨rfl, fun _ _ g => by cases g; exact ⟨rfl, rfl⟩⟩,
      by simp only [List.map_cons, List.map_nil, a], fun c lt => extend_old lt, b,
      (Op.learn_sound (op := .const v) (cs := []) (b := 0) (n := 1) facts nofun belowFs rfl rfl).2⟩
  · rename_i k
    split at h
    · rename_i width
      cases h
      obtain ⟨a, b⟩ := one (Names.list_eval hold cs) (args cs small)
      have run : Op.run (.build k) (cs.map φ) = some (0, [.list (cs.map φ)]) := by
        simp [Op.run, width]
      exact ⟨_, _, _, known rfl, ⟨run, fun _ _ g => by cases run.symm.trans g; exact ⟨rfl, rfl⟩⟩,
        by simp only [List.map_cons, List.map_nil, a], fun c lt => extend_old lt, b,
        (Op.learn_sound (op := .build k) facts small belowFs run rfl).2⟩
    · cases h
  · split at h
    · rename_i k hh he
      simp only at h
      split at h
      · rename_i c
        obtain ⟨k1, k2, c⟩ := c
        cases h
        obtain ⟨ys, hy, width⟩ : ∃ ys, hh.compute o ((cs.drop k).map φ) = some ys ∧ ys.length = n - k := by
          rcases Bool.or_eq_true _ _ ▸ c with c | c
          · exact Head.sure_sound c _
          · obtain ⟨x, mx, kn⟩ := List.any_eq_true.mp c
            obtain ⟨a, ys, ha, hy, width⟩ := Ex.knows_sound kn (hold x mx)
            rw [Names.list_eval hold] at ha
            cases ha
            rw [Val.items_list] at hy
            exact ⟨ys, hy, width⟩
        obtain ⟨act, hact, gives⟩ := Decl.head_gives hd he (pre := (cs.take k).map φ)
          (by simp [k1]) hy
        have bel := args (cs.drop k) fun c m => small c (List.mem_of_mem_drop m)
        have value j (lt : j < n - k) : (Ex.app hh (n - k) j (.list ((cs.drop k).map ns.of))).eval o φ =
            some (ys[j]'(width ▸ lt)) := by
          simp only [Ex.eval, Names.list_eval hold, Option.bind_some, Val.items_list, hy, width,
            ite_true, List.getElem?_eq_getElem (width ▸ lt)]
        refine ⟨act, _, extend φ fresh ys, hact, by simpa only [← List.map_append, List.take_append_drop] using gives,
          ?_, fun c lt => extend_old lt, flat_hold fun j lt => Names.new_hold ?_, Facts.hold_nil⟩
        · rw [List.map_append]
          congr 1
          · exact List.map_congr_left fun c m => extend_old (small c (List.mem_of_mem_take m))
          · refine List.ext_getElem (by simp [width]) fun j l1 l2 => ?_
            have lt : j < n - k := by simpa using l1
            simp only [List.getElem_map, List.getElem_range]
            rcases Names.class_cases hold (fresh + j) below (e := .app ..) bel (value j lt) with e | ⟨lt, e⟩
            · rw [e, extend_new (List.getElem?_eq_getElem l2)]
            · rw [extend_old lt, e]
        · rw [Ex.eval_congr (fun c lt => extend_old lt) (e := .app ..) bel, value j lt,
            extend_new (List.getElem?_eq_getElem (width ▸ lt))]
      · cases h
    · cases h

/-- **Names of the results of an operation are right**, whoever proves the run. -/
theorem Decl.names_sound {d : Decl} {lib n b : Nat} {cs : List Nat} (hd : decl lib = some d)
    {act : Act Val} (hact : model o decl lib = some act) (hold : ns.Hold o φ)
    (small : ∀ c ∈ cs, c < fresh) (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true)
    {outs : List Val} (may : May act (cs.map φ) b outs) (len : outs.length = n) :
    (d.names lib cs ns fresh n).Hold o (extend φ fresh outs) := by
  obtain ⟨m, _, _, _, _, _, _, does⟩ := may
  have shown {op : Op} (e : d = .known op)
      (h : op.act = .pure (fun vs b outs => op.run vs = some (b, outs)) op.run id) :
      op.run (cs.map φ) = some (b, outs) := by
    subst e
    simp only [model, hd, Option.some.injEq] at hact
    subst hact
    rw [h] at does
    cases does with
    | pure g => split at g <;> exact g
  have args : (Ex.list (cs.map ns.of)).under fresh = true := names_below small below
  have first (v : Val) : extend φ fresh [v] fresh = v := extend_new (j := 0) rfl
  unfold names
  split
  · have := shown rfl rfl
    cases this
    exact Names.new_hold (by rw [first]; rfl)
  · rename_i k
    have := shown rfl rfl
    simp only [Op.run] at this
    split at this
    · cases this
      exact Names.new_hold (by
        rw [first, Ex.eval_congr (fun c lt => extend_old lt) args,
          Names.list_eval hold])
    · cases this
  · rename_i i c
    have := shown rfl rfl
    cases this
    refine Names.new_hold ?_
    have under : (ns.of c).under fresh = true := by
      unfold Names.of; split
      · rename_i x hx; exact (below _ (List.mem_of_find?_eq_some hx)).2
      · simpa [Ex.under] using small c (by simp)
    rw [first, Ex.eval_congr (fun c lt => extend_old lt) (Ex.wrap_under under),
      Ex.wrap_eval (Names.of_eval hold c)]
  · split
    · rename_i k h he
      have ran : ∃ ys, outs = (cs.take k).map φ ++ ys ∧ h.compute o ((cs.drop k).map φ) = some ys := by
        unfold head at he
        split at he
        · rename_i k'
          cases he
          simp only [model, hd, Option.some.injEq] at hact
          subst hact
          have call : o.call lib k (cs.map φ) = some (b, outs) := by
            cases does with
            | pure g => split at g <;> exact g
          obtain ⟨ys, hy, e⟩ := Option.map_eq_some_iff.mp call
          cases e
          exact ⟨ys, by rw [List.map_take], by rw [List.map_drop]; exact hy⟩
        · cases he
          simp only [model, hd, Option.some.injEq] at hact
          subst hact
          obtain ⟨ys, hy, e⟩ := Option.map_eq_some_iff.mp (show Others.call _ lib k (cs.map φ) = some (b, outs) by
            cases does with
            | pure g => split at g <;> exact g)
          cases e
          exact ⟨ys, by rw [List.map_take], by rw [List.map_drop]; exact hy⟩
        · split at he
          · rename_i plain
            cases he
            have run := shown rfl (Op.plain_act plain)
            have zero : b = 0 := Op.plain_zero plain run
            subst zero
            exact ⟨outs, by simp, by simp [Head.compute, run]⟩
          · cases he
        · cases he
      obtain ⟨ys, rfl, hy⟩ := ran
      have bel : (Ex.list ((cs.drop k).map ns.of)).under fresh = true :=
        names_below (fun c m => small c (List.mem_of_mem_drop m)) below
      split
      · exact Names.hold_nil
      · rename_i kl
        refine flat_hold fun j lt => Names.new_hold ?_
        have width : ((cs.take k).map φ).length = k := by simp; omega
        have wy : ys.length = n - k := by rw [← len, List.length_append, width]; omega
        rw [Ex.eval_congr (fun c lt => extend_old lt) (e := .app ..) bel]
        simp only [Ex.eval, Names.list_eval hold, Option.bind_some, Val.items_list, hy, wy, ite_true]
        rw [Nat.add_assoc, extend_new (v := ys[j]'(wy ▸ lt))]
        · rw [List.getElem?_eq_getElem (wy ▸ lt)]
        · rw [List.getElem?_append_right (by omega), width, Nat.add_sub_cancel_left,
            List.getElem?_eq_getElem (wy ▸ lt)]
    · exact Names.hold_nil

end HairyCairoSpec.Improve
