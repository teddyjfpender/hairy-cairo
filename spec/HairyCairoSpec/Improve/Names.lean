import HairyCairoSpec.Improve.Facts

/-!
# Which values are equal

A class of values can have a name: a constant, or the operation and the operands that gave it.
A second computation with the same name gives the same value, so one program may keep the first
result where the other one computes it again. The operations are constants, structs, field
and word arithmetic, short divisions, bitwise operations and the functions in `Decl.function`, such as hashes. Their successful first
run shows that the second one succeeds too and takes the same branch. An operation on constants
runs in the checker.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.EndToEnd

/-! ## Operations with one possible outcome -/

/-- What computes the results on one branch. -/
inductive Head where
  /-- A function that the verifier does not interpret, where it takes branch `branch`. -/
  | lib (id branch : Nat)
  /-- An operation with a known meaning, where it takes branch `branch`. -/
  | known (op : Op) (branch : Nat)
deriving DecidableEq, Repr

/-- Operations that leave the prover no choice and touch neither gas nor host, apart from moves
and constants. -/
def Op.settled : Op → Bool
  | .feltAdd | .feltMul | .limbs | .split _ | .init _ | .addOver | .subOver | .addWord _ | .subWord _
  | .isZero | .wideZero | .divRem | .bits | .feltSplit => true
  | _ => false

/-- The number of builtin cursors, which come first and come back first. -/
def Op.cursors : Op → Nat
  | .addOver | .subOver | .addWord _ | .subWord _ | .divRem | .bits | .feltSplit => 1
  | _ => 0

theorem Op.settled_act {op : Op} (h : op.settled = true) :
    op.act = .pure (fun vs b outs => op.run vs = some (b, outs)) op.run id := by
  cases op <;> first | rfl | (cases h)

/-- The cursors come back, and nothing else depends on them. -/
theorem Op.cursors_run {op : Op} (h : op.settled = true) {pre pre' vs : List Val} {b : Nat}
    {outs : List Val} (len : pre.length = op.cursors) (len' : pre'.length = op.cursors)
    (r : op.run (pre ++ vs) = some (b, outs)) :
    ∃ ys, outs = pre ++ ys ∧ op.run (pre' ++ vs) = some (b, pre' ++ ys) := by
  have none_ (z : op.cursors = 0) :
      ∃ ys, outs = pre ++ ys ∧ op.run (pre' ++ vs) = some (b, pre' ++ ys) := by
    rw [z] at len len'
    rw [List.length_eq_zero_iff.mp len] at r
    rw [List.length_eq_zero_iff.mp len, List.length_eq_zero_iff.mp len']
    exact ⟨outs, rfl, r⟩
  have one (z : op.cursors = 1) : ∃ x y, pre = [x] ∧ pre' = [y] := by
    rw [z] at len len'
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp len'
    exact ⟨x, y, rfl, rfl⟩
  cases op
  case addOver | subOver | addWord | subWord | divRem | bits | feltSplit =>
    obtain ⟨x, y, rfl, rfl⟩ := one rfl
    simp only [List.cons_append, List.nil_append] at r ⊢
    unfold run at r
    split at r
    all_goals
      first
      | contradiction
      | (rename_i e eq; cases e; simp only [List.cons.injEq] at eq; obtain ⟨rfl, rfl⟩ := eq
         simp only [run]
         split at r
         all_goals
           first
           | contradiction
           | (rename_i c; try simp only [c, ↓reduceIte, and_self]
              first
              | (cases r; exact ⟨_, rfl, rfl⟩)
              | (split at r <;> rename_i z <;> cases r <;> exact ⟨_, rfl, by simp only [z, ↓reduceIte]⟩)))
  all_goals first | exact none_ rfl | (cases h)

/-- The results on this branch, without the cursors. -/
def Head.compute (o : Others) : Head → List Val → Option (List Val)
  | .lib i b, vs => match o.apply i vs with
    | some (b', ys) => if b' = b then some ys else none
    | none => none
  | .known op b, vs => match op.run (List.replicate op.cursors .token ++ vs) with
    | some (b', outs) => if b' = b then some (outs.drop op.cursors) else none
    | none => none

/-- The number of cursors, and what computes the other results on branch `b`. -/
def Decl.head (lib b : Nat) : Decl → Option (Nat × Head)
  | .function k => some (k, .lib lib b)
  | .known op => if op.settled then some (op.cursors, .known op b) else none
  | _ => none

theorem Decl.head_gives {o : Others} {decl : Nat → Option Decl} {lib b k : Nat} {d : Decl} {h : Head}
    (hd : decl lib = some d) (e : d.head lib b = some (k, h)) {pre vs ys : List Val}
    (len : pre.length = k) (c : h.compute o vs = some ys) :
    ∃ act, model o decl lib = some act ∧ act.Gives (pre ++ vs) b (pre ++ ys) := by
  unfold head at e
  split at e
  · cases e
    refine ⟨_, by simp only [model, hd]; rfl, ?_⟩
    have : o.call lib k (pre ++ vs) = some (b, pre ++ ys) := by
      simp only [Head.compute] at c
      split at c
      · rename_i eq
        split at c
        · rename_i same; subst same; cases c
          simp [Others.call, ← len, eq]
        · cases c
      · cases c
    exact ⟨this, fun b outs g => by cases this.symm.trans g; exact ⟨rfl, rfl⟩⟩
  · split at e
    · rename_i op settled
      cases e
      refine ⟨op.act, by simp only [model, hd], ?_⟩
      have run : op.run (pre ++ vs) = some (b, pre ++ ys) := by
        simp only [Head.compute] at c
        split at c
        · rename_i eq
          split at c
          · rename_i same; subst same
            obtain ⟨zs, rfl, run⟩ := Op.cursors_run settled (List.length_replicate ..) len eq
            simp only [List.drop_left' (List.length_replicate ..), Option.some.injEq] at c
            subst c; exact run
          · cases c
        · cases c
      rw [Op.settled_act settled]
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

/-- Its value, if the computation succeeds. -/
def Ex.eval (o : Others) (φ : Nat → Val) : Ex → Option Val
  | .cls c => some (φ c)
  | .lit v => some v
  | .nil => some .nil
  | .cons x y => (x.eval o φ).bind fun a => (y.eval o φ).map (.cons a)
  | .app h n j args => (args.eval o φ).bind fun a => (h.compute o a.items).bind fun ys =>
    if ys.length = n then ys[j]? else none

/-- A list of operands. -/
def Ex.list : List Ex → Ex
  | [] => .nil
  | x :: xs => .cons x (.list xs)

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

/-- The name of a class, or the class itself. -/
def Names.of (ns : Names) (c : Nat) : Ex :=
  match ns.find? (·.1 = c) with
  | some x => x.2
  | none => .cls c

theorem Names.of_eval {o : Others} {φ : Nat → Val} {ns : Names} (h : ns.Hold o φ) (c : Nat) :
    (ns.of c).eval o φ = some (φ c) := by
  unfold of; split
  · rename_i x hx
    have := List.find?_some hx
    simp only [decide_eq_true_eq] at this
    rw [h _ (List.mem_of_find?_eq_some hx), this]
  · rfl

/-- Put the names of the classes in. -/
def Ex.expand (ns : Names) : Ex → Ex
  | .cls c => ns.of c
  | .cons x y => .cons (x.expand ns) (y.expand ns)
  | .app h n j x => .app h n j (x.expand ns)
  | e => e

theorem Ex.expand_eval {o : Others} {φ : Nat → Val} {ns : Names} (h : ns.Hold o φ) :
    ∀ e : Ex, (e.expand ns).eval o φ = e.eval o φ
  | .cls c => Names.of_eval h c
  | .lit _ | .nil => rfl
  | .cons x y => by simp only [expand, eval, expand_eval h x, expand_eval h y]
  | .app _ _ _ x => by simp only [expand, eval, expand_eval h x]

/-- Class `c` has the name `e`, perhaps in another form. -/
def Names.gives (ns : Names) (c : Nat) (e : Ex) : Bool :=
  ns.any fun x => x.1 = c ∧ (x.2 = e ∨ x.2 = e.expand ns ∨ x.2.expand ns = e.expand ns)

theorem Names.gives_eval {o : Others} {φ : Nat → Val} {ns : Names} (h : ns.Hold o φ) {c : Nat} {e : Ex}
    (g : ns.gives c e = true) : e.eval o φ = some (φ c) := by
  obtain ⟨x, m, ok⟩ := List.any_eq_true.mp g
  simp only [decide_eq_true_eq] at ok
  obtain ⟨rfl, eq⟩ := ok
  rcases eq with rfl | eq | eq
  · exact h x m
  · rw [← Ex.expand_eval h e, ← eq, h x m]
  · rw [← Ex.expand_eval h e, ← eq, Ex.expand_eval h, h x m]

theorem Names.list_eval {o : Others} {φ : Nat → Val} {ns : Names} (h : ns.Hold o φ) :
    ∀ cs : List Nat, (Ex.list (cs.map ns.of)).eval o φ = some (.list (cs.map φ))
  | [] => rfl
  | c :: cs => by
    simp only [List.map_cons, Ex.list, Ex.eval, of_eval h, list_eval h cs, Option.bind_some,
      Option.map_some, Val.list]

/-- The class with this name, or a new one. -/
def Names.class (ns : Names) (fresh : Nat) (e : Ex) : Nat :=
  match ns.find? (·.2 = e) with
  | some x => x.1
  | none => fresh

theorem Names.class_cases {o : Others} {φ : Nat → Val} {ns : Names} (h : ns.Hold o φ) (fresh : Nat)
    {e : Ex} {v : Val} (ev : e.eval o φ = some v) :
    ns.class fresh e = fresh ∨ (∃ x ∈ ns, x.1 = ns.class fresh e) ∧ φ (ns.class fresh e) = v := by
  unfold Names.class; split
  · rename_i x hx
    have := List.find?_some hx
    simp only [decide_eq_true_eq] at this
    refine .inr ⟨⟨x, List.mem_of_find?_eq_some hx, rfl⟩, ?_⟩
    have a := h _ (List.mem_of_find?_eq_some hx)
    rw [this, ev] at a
    exact (Option.some.inj a).symm
  · exact .inl rfl

/-- Names are only worth their size while they are small. -/
def Names.new (c : Nat) (e : Ex) : Names := if e.size ≤ 64 then [(c, e)] else []

theorem Names.new_hold {o : Others} {φ : Nat → Val} {c : Nat} {e : Ex} (h : e.eval o φ = some (φ c)) :
    (Names.new c e).Hold o φ := by
  unfold Names.new; split
  · intro x m; rcases List.mem_singleton.mp m with rfl; exact h
  · exact hold_nil

/-! ## Names of constants -/

/-- The value of a name that is made of constants. -/
def Ex.value : Ex → Option Val
  | .lit v => some v
  | .nil => some .nil
  | .cons x y => x.value.bind fun a => y.value.map (.cons a)
  | _ => none

theorem Ex.value_eval {o : Others} {φ : Nat → Val} :
    ∀ {e : Ex} {v : Val}, e.value = some v → e.eval o φ = some v
  | .lit _, _, h | .nil, _, h => h
  | .cons x y, _, h => by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [eval, value_eval ha, value_eval hb, Option.bind_some, Option.map_some]

/-- Member `j` of a list. -/
def Ex.part : Ex → Nat → Option Ex
  | .cons x _, 0 => some x
  | .cons _ y, j + 1 => y.part j
  | _, _ => none

theorem Ex.part_eval {o : Others} {φ : Nat → Val} : ∀ {e x : Ex} {j k : Nat} {v : Val} {ys : List Val},
    e.part j = some x → e.eval o φ = some v → v.members k = some ys → j < k → x.eval o φ = ys[j]?
  | .cons a b, _, j, k, _, _, p, e, m, lt => by
    obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp e
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.mp m
      cases j with
      | zero => cases p; simpa using hu
      | succ j => simpa using part_eval (e := b) (j := j) p hw hz (by omega)
  | .cls _, _, _, _, _, _, p, _, _, _ | .lit _, _, _, _, _, _, p, _, _, _
  | .nil, _, _, _, _, _, p, _, _, _ | .app .., _, _, _, _, _, p, _, _, _ => by simp [part] at p

/-- A member of a struct that is a constant, though others may not be. -/
def Ex.member : Ex → Option Val
  | .app (.known (.split k) _) _ j (.cons s .nil) => if j < k then (s.part j).bind value else none
  | _ => none

/-- The result of an operation on constants. -/
def Ex.result : Ex → Option Val
  | .app (.known op b) _ j args => args.value.bind fun a =>
    match op.run (List.replicate op.cursors .token ++ a.items) with
    | some (b', outs) => if b' = b then (outs.drop op.cursors)[j]? else none
    | none => none
  | _ => none

/-- The value of a name, if it is a constant. -/
def Ex.constant (e : Ex) : Option Val := e.member.or e.result

theorem Ex.constant_eval {o : Others} {φ : Nat → Val} {e : Ex} {v w : Val} (c : e.constant = some v)
    (h : e.eval o φ = some w) : v = w := by
  rcases Option.or_eq_some_iff.mp c with c | ⟨_, c⟩
  · unfold member at c
    split at c
    · rename_i k b n j s _
      split at c
      · rename_i lt
        obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.mp c
        obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨ys, hy, e⟩ := Option.bind_eq_some_iff.mp h
        clear h
        obtain ⟨u, hu, ha⟩ := Option.bind_eq_some_iff.mp ha
        cases ha
        simp only [Head.compute, Op.cursors, List.replicate_zero, List.nil_append, Val.items, Op.run,
          List.drop_zero] at hy
        cases hm : u.members k with
        | none => simp [hm] at hy
        | some zs =>
          simp only [hm, Option.map_some] at hy
          split at hy
          · cases hy
            split at e
            · rw [← part_eval hx hu hm lt, value_eval hv] at e
              exact Option.some.inj e
            · cases e
          · cases hy
      · cases c
    · cases c
  · unfold result at c
    split at c
    · rename_i op b n j args _
      obtain ⟨a, ha, c⟩ := Option.bind_eq_some_iff.mp c
      simp only [eval, value_eval ha, Option.bind_some, Head.compute] at h
      split at c
      · rename_i eq
        split at c
        · rename_i same
          simp only [eq, same, ite_true, Option.bind_some] at h
          split at h
          · rw [c] at h; exact Option.some.inj h
          · cases h
        · cases c
      · cases c
    · cases c

/-- The names that are constants, as such. -/
def Names.constants (ns : Names) : Names :=
  ns.filterMap fun x => x.2.constant.map fun v => (x.1, .lit v)

theorem Names.constants_hold {o : Others} {φ : Nat → Val} {ns : Names} (h : ns.Hold o φ) :
    ns.constants.Hold o φ := by
  intro x m
  obtain ⟨y, my, e⟩ := List.mem_filterMap.mp m
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e
  simp only [Ex.eval, Ex.constant_eval hv (h y my)]

/-! ## What an operation of both programs adds -/

/-- Names for the results on branch `b` of an operation on the classes `cs`, as they are made. New
classes start at `fresh`. -/
def Decl.made (d : Decl) (lib b : Nat) (cs : List Nat) (ns : Names) (fresh n : Nat) : Names :=
  match d, cs with
  | .known (.const v), [] => Names.new fresh (.lit v)
  | .known (.build _), cs => Names.new fresh (.list (cs.map ns.of))
  | d, cs => match d.head lib b with
    | some (k, h) => if cs.length < k then [] else (List.range (n - k)).flatMap fun j =>
        Names.new (fresh + k + j) (.app h (n - k) j (.list ((cs.drop k).map ns.of)))
    | none => []

/-- The same, and before them those that are constants. -/
def Decl.names (d : Decl) (lib b : Nat) (cs : List Nat) (ns : Names) (fresh n : Nat) : Names :=
  let new := d.made lib b cs ns fresh n
  new.constants ++ new

/-! ## Moves of one program -/

section Content
variable {o : Others} {decl : Nat → Option Decl} {φ : Nat → Val} {ns : Names} {fresh : Nat}

/-- A value that is known to be a variant: its index and its content. -/
def Ex.variant : Ex → Option (Nat × Ex)
  | .app (.known (.init i) 0) 1 0 (.cons x .nil) => some (i, x)
  | .lit (.variant i v) => some (i, .lit v)
  | _ => none

theorem Ex.variant_eval {e x : Ex} {i : Nat} (h : e.variant = some (i, x)) {v : Val}
    (ev : e.eval o φ = some v) : ∃ w, x.eval o φ = some w ∧ v = .variant i w := by
  unfold variant at h
  split at h
  · cases h
    simp only [eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ev
    obtain ⟨_, ⟨w, hw, _, none, rfl⟩, ys, hy, ev⟩ := ev
    cases none
    simp only [Head.compute, Op.cursors, List.replicate_zero, List.nil_append, Val.items, Op.run,
      ite_true, List.drop_zero, Option.some.injEq] at hy
    subst hy
    simp only [List.length_cons, List.length_nil, ite_true, List.getElem?_cons_zero,
      Option.some.injEq] at ev
    exact ⟨w, hw, ev.symm⟩
  · cases h; cases ev; exact ⟨_, rfl, rfl⟩
  · cases h

theorem Ex.variant_under {e x : Ex} {i : Nat} (h : e.variant = some (i, x))
    (u : e.under fresh = true) : x.under fresh = true := by
  unfold variant at h
  split at h
  · cases h
    simp only [under, Bool.and_eq_true] at u
    exact u.1
  · cases h; rfl
  · cases h

theorem Names.of_under {c : Nat} (small : c < fresh)
    (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true) : (ns.of c).under fresh = true := by
  unfold of; split
  · rename_i x hx; exact (below _ (List.mem_of_find?_eq_some hx)).2
  · simpa [Ex.under] using small

/-- A class for the value of `x`, and names for a new one. -/
def Names.content (ns : Names) (fresh : Nat) : Ex → Nat × Names
  | .cls c => (c, [])
  | x => (ns.class fresh x, Names.new fresh x)

theorem Names.content_sound (hold : ns.Hold o φ)
    (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true) {x : Ex} {v : Val} {vs : List Val}
    {j : Nat} (ev : x.eval o φ = some v) (u : x.under fresh = true) (here : vs[j]? = some v) :
    extend φ fresh vs (ns.content (fresh + j) x).1 = v ∧
      (ns.content (fresh + j) x).2.Hold o (extend φ fresh vs) := by
  have here : extend φ fresh vs (fresh + j) = v := extend_new here
  unfold content; split
  · rename_i c
    simp only [Ex.under, decide_eq_true_eq] at u
    cases ev
    exact ⟨extend_old u, hold_nil⟩
  · refine ⟨?_, Names.new_hold (by rw [Ex.eval_congr (fun c lt => extend_old lt) u, ev, here])⟩
    rcases Names.class_cases hold (fresh + j) ev with e | ⟨⟨y, m, e⟩, e'⟩
    · rw [e, here]
    · rw [extend_old (e ▸ (below y m).1), e']

/-- The members of a struct that was built from `n` values. -/
def Ex.members : Nat → Ex → Option (List Ex)
  | 0, .nil => some []
  | n + 1, .cons x xs => (xs.members n).map (x :: ·)
  | _, _ => none

/-- `xs` stand for the values `vs`. -/
def Ex.Gives (o : Others) (φ : Nat → Val) (fresh : Nat) : List Ex → List Val → Prop
  | [], [] => True
  | x :: xs, v :: vs => x.eval o φ = some v ∧ x.under fresh = true ∧ Ex.Gives o φ fresh xs vs
  | _, _ => False

theorem Ex.Gives.at {xs : List Ex} : ∀ {vs : List Val}, Ex.Gives o φ fresh xs vs →
    xs.length = vs.length ∧ ∀ (j : Nat) (x : Ex), xs[j]? = some x → ∃ v, vs[j]? = some v ∧ x.eval o φ = some v ∧
      x.under fresh = true := by
  induction xs with
  | nil =>
    intro vs h
    cases vs with
    | nil => exact ⟨rfl, nofun⟩
    | cons => cases h
  | cons y ys ih =>
    intro vs h
    cases vs with
    | nil => cases h
    | cons v vs =>
      obtain ⟨ev, u, h⟩ := h
      obtain ⟨len, all⟩ := ih h
      refine ⟨by simp [len], fun j x hx => ?_⟩
      cases j with
      | zero => cases hx; exact ⟨v, rfl, ev, u⟩
      | succ j => exact all j x hx

theorem Ex.members_eval : ∀ {n : Nat} {e : Ex} {xs : List Ex} {v : Val}, e.members n = some xs →
    e.eval o φ = some v → e.under fresh = true →
    ∃ vs, v.members n = some vs ∧ Ex.Gives o φ fresh xs vs
  | 0, .nil, _, _, h, ev, _ => by cases h; cases ev; exact ⟨[], rfl, trivial⟩
  | n + 1, .cons x e, _, _, h, ev, u => by
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ev
    obtain ⟨a, ha, b, hb, rfl⟩ := ev
    simp only [under, Bool.and_eq_true] at u
    obtain ⟨vs, hv, g⟩ := members_eval hx hb u.2
    exact ⟨a :: vs, by simp [Val.members, hv], ha, u.1, g⟩

/-- The branch and the results of an operation that never fails on these operands: the members of a
struct that was built before, a variant, or the content of a value that is known to be a variant. -/
def Decl.parts (d : Decl) (cs : List Nat) (ns : Names) : Option (Nat × List Ex) :=
  match d, cs with
  | .known (.split n), [c] => ((ns.of c).members n).map (0, ·)
  | .known (.init i), [c] => some (0, [.app (.known (.init i) 0) 1 0 (.cons (ns.of c) .nil)])
  | .known (.pick n), [c] => (ns.of c).variant.bind fun r => if r.1 < n then some (r.1, [r.2]) else none
  | _, _ => none

theorem Decl.parts_sound {d : Decl} {lib b : Nat} {cs : List Nat} {xs : List Ex}
    (hd : decl lib = some d) (h : d.parts cs ns = some (b, xs)) (hold : ns.Hold o φ)
    (small : ∀ c ∈ cs, c < fresh) (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true) :
    ∃ act vs, model o decl lib = some act ∧ act.Gives (cs.map φ) b vs ∧ Ex.Gives o φ fresh xs vs := by
  have gives {op : Op} {vs outs : List Val} (e : op.act = .pure op.accept op.run Op.run_accept)
      (plain : op.accept = fun vs b outs => op.run vs = some (b, outs))
      (run : op.run vs = some (b, outs)) : op.act.Gives vs b outs := by
    rw [e]; exact ⟨run, fun b' outs' g => by
      rw [plain] at g; cases run.symm.trans g; exact ⟨rfl, rfl⟩⟩
  unfold parts at h
  split at h
  · rename_i n c
    obtain ⟨ys, h, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    obtain ⟨vs, hv, g⟩ := Ex.members_eval h (Names.of_eval hold c)
      (Names.of_under (small c (by simp)) below)
    exact ⟨_, vs, by simp only [model, hd]; rfl, gives rfl rfl (by simp [Op.run, hv]), g⟩
  · rename_i i c
    cases h
    refine ⟨_, [.variant i (φ c)], by simp only [model, hd]; rfl, gives rfl rfl rfl, ?_, ?_, trivial⟩
    · simp [Ex.eval, Names.of_eval hold, Head.compute, Op.cursors, Val.items, Op.run]
    · simp [Ex.under, Names.of_under (small c (by simp)) below]
  · rename_i n c
    obtain ⟨⟨i, x⟩, hx, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i lt
      cases h
      obtain ⟨w, hw, value⟩ := Ex.variant_eval hx (Names.of_eval hold c)
      exact ⟨_, [w], by simp only [model, hd]; rfl,
        gives rfl rfl (by simp only at lt; simp [value, Op.run, lt]), hw,
        Ex.variant_under hx (Names.of_under (small c (by simp)) below), trivial⟩
    · cases h
  · cases h

/-- The same as a move, with a class for each result. -/
def Decl.parted (d : Decl) (cs : List Nat) (ns : Names) (fresh : Nat) :
    Option (Nat × List Nat × Names × Facts) :=
  (d.parts cs ns).map fun r =>
    let ys := r.2.mapIdx fun j x => ns.content (fresh + j) x
    (r.1, ys.map (·.1), ys.flatMap (·.2), [])

end Content

/-- An operation that a live value records: its branch, the classes and names of its results. The
branch of the first run is the branch of this one. -/
def Decl.again (d : Decl) (lib : Nat) (cs : List Nat) (ns : Names) (fresh : Nat) (widths : List Nat) :
    Option (Nat × List Nat × Names × Facts) :=
  widths.zipIdx.findSome? fun (n, b) => match d.head lib b with
    | some (k, h) =>
      let args := Ex.list ((cs.drop k).map ns.of)
      if k ≤ cs.length ∧ k ≤ n ∧ ns.any (·.2.knows h (n - k) args) then
        some (b, cs.take k ++ (List.range (n - k)).map fun j => ns.class (fresh + j) (.app h (n - k) j args),
          (List.range (n - k)).flatMap fun j => Names.new (fresh + j) (.app h (n - k) j args), [])
      else none
    | none => none

/-- The values of the classes, if all are constants. -/
def Names.literals (ns : Names) (cs : List Nat) : Option (List Val) :=
  cs.mapM fun c => match ns.of c with
    | .lit v => some v
    | _ => none

/-- An operation on constants: its branch and results are computed here. -/
def Decl.folded (d : Decl) (cs : List Nat) (ns : Names) (fresh : Nat) :
    Option (Nat × List Nat × Names × Facts) :=
  match d with
  | .known op =>
    if op.settled ∧ op.cursors ≤ cs.length then
      (ns.literals (cs.drop op.cursors)).bind fun vs =>
        (op.run (List.replicate op.cursors .token ++ vs)).map fun r =>
          let ys := r.2.drop op.cursors
          (r.1, cs.take op.cursors ++ ys.zipIdx.map (fun y => ns.class (fresh + y.2) (.lit y.1)),
            ys.zipIdx.flatMap (fun y => Names.new (fresh + y.2) (.lit y.1)),
            ys.zipIdx.flatMap fun y => y.1.facts (fresh + y.2))
    else none
  | _ => none

/-- The results of an operation that one program runs alone, on the classes `cs`: the branch, the
classes of the results, the names and facts of new classes from `fresh`. `widths` are the numbers
of results of its branches. `none` if it could fail or a prover could choose. -/
def Decl.solo (d : Decl) (lib : Nat) (cs : List Nat) (ns : Names) (fs : Facts) (fresh : Nat)
    (widths : List Nat) : Option (Nat × List Nat × Names × Facts) :=
  match d, cs with
  | .known .keep, [c] | .known .store, [_, c] => some (0, [c], [], [])
  | .known .nothing, [] | .known .drop, [_] => some (0, [], [], [])
  | .known .dup, [c] => some (0, [c, c], [], [])
  | .known (.const v), [] =>
    some (0, [ns.class fresh (.lit v)], Names.new fresh (.lit v), v.facts fresh)
  | .known (.build k), cs => if cs.length = k then
      let e := Ex.list (cs.map ns.of)
      some (0, [ns.class fresh e], Names.new fresh e, ((Op.build k).learn cs fs fresh 0 1).2) else none
  | d, cs => (d.folded cs ns fresh).or ((d.parted cs ns fresh).or (d.again lib cs ns fresh widths))

variable {o : Others} {decl : Nat → Option Decl} {φ : Nat → Val} {ns : Names} {fresh : Nat}

private theorem flat_hold {ψ : Nat → Val} {n : Nat} {f : Nat → Names}
    (h : ∀ j < n, (f j).Hold o ψ) : Names.Hold o ψ ((List.range n).flatMap f) := by
  intro x m
  obtain ⟨j, mj, m⟩ := List.mem_flatMap.mp m
  exact h j (List.mem_range.mp mj) x m

private theorem names_below {cs : List Nat} (small : ∀ c ∈ cs, c < fresh)
    (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true) :
    (Ex.list (cs.map ns.of)).under fresh = true := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, Ex.list, Ex.under, Bool.and_eq_true]
    refine ⟨?_, ih fun x m => small x (by simp [m])⟩
    unfold Names.of; split
    · rename_i x hx; exact (below _ (List.mem_of_find?_eq_some hx)).2
    · simpa [Ex.under] using small c (by simp)

private theorem facts_flat {ψ : Nat → Val} {ys : List Val} {f : Val × Nat → Facts}
    (h : ∀ y ∈ ys.zipIdx, (f y).Hold ψ) : Facts.Hold ψ (ys.zipIdx.flatMap f) := by
  intro x m
  obtain ⟨y, my, m⟩ := List.mem_flatMap.mp m
  exact h y my x m

/-- What a move of one program has to show. -/
private abbrev Alright (o : Others) (decl : Nat → Option Decl) (lib : Nat) (φ : Nat → Val)
    (fresh : Nat) (cs : List Nat) (r : Nat × List Nat × Names × Facts) : Prop :=
  ∃ act outs ψ, model o decl lib = some act ∧ act.Gives (cs.map φ) r.1 outs ∧ r.2.1.map ψ = outs ∧
    (∀ c < fresh, ψ c = φ c) ∧ r.2.2.1.Hold o ψ ∧ r.2.2.2.Hold ψ

/-- The classes of new values after the cursors have these values. -/
private theorem classes_sound (hold : ns.Hold o φ)
    (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true) {cs : List Nat} {k : Nat}
    (small : ∀ c ∈ cs, c < fresh) {ys : List Val} {f : Nat → Ex}
    (value : ∀ j (lt : j < ys.length), (f j).eval o φ = some ys[j]) :
    (cs.take k ++ (List.range ys.length).map fun j => ns.class (fresh + j) (f j)).map
      (extend φ fresh ys) = (cs.take k).map φ ++ ys := by
  rw [List.map_append]
  congr 1
  · exact List.map_congr_left fun c m => extend_old (small c (List.mem_of_mem_take m))
  · refine List.ext_getElem (by simp) fun j l1 l2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    rcases Names.class_cases hold (fresh + j) (value j l2) with e | ⟨⟨x, m, e⟩, e'⟩
    · rw [e, extend_new (List.getElem?_eq_getElem l2)]
    · rw [extend_old (e ▸ (below x m).1), e']

private theorem again_sound {d : Decl} {lib : Nat} {cs widths : List Nat}
    {r : Nat × List Nat × Names × Facts} (hd : decl lib = some d)
    (h : d.again lib cs ns fresh widths = some r) (hold : ns.Hold o φ) (small : ∀ c ∈ cs, c < fresh)
    (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true) : Alright o decl lib φ fresh cs r := by
  obtain ⟨⟨n, b⟩, _, h⟩ := List.exists_of_findSome?_eq_some h
  simp only at h
  split at h
  · rename_i k hh he
    split at h
    · rename_i c
      obtain ⟨k1, k2, c⟩ := c
      cases h
      obtain ⟨x, mx, kn⟩ := List.any_eq_true.mp c
      obtain ⟨a, ys, ha, hy, width⟩ := Ex.knows_sound kn (hold x mx)
      rw [Names.list_eval hold] at ha
      cases ha
      rw [Val.items_list] at hy
      obtain ⟨act, hact, gives⟩ := Decl.head_gives hd he (pre := (cs.take k).map φ) (by simp [k1]) hy
      have bel : (Ex.list ((cs.drop k).map ns.of)).under fresh = true :=
        names_below (fun c m => small c (List.mem_of_mem_drop m)) below
      have value j (lt : j < ys.length) : (Ex.app hh (n - k) j (.list ((cs.drop k).map ns.of))).eval o φ =
          some ys[j] := by
        simp only [Ex.eval, Names.list_eval hold, Option.bind_some, Val.items_list, hy, width,
          ite_true, List.getElem?_eq_getElem lt]
      refine ⟨act, _, extend φ fresh ys, hact,
        by simpa only [← List.map_append, List.take_append_drop] using gives, ?_,
        fun c lt => extend_old lt, flat_hold fun j lt => Names.new_hold ?_, Facts.hold_nil⟩
      · simp only [← width]
        exact classes_sound hold below small (by simpa only [width] using value)
      · have lt := width ▸ lt
        rw [Ex.eval_congr (fun c lt => extend_old lt) (e := .app ..) bel, value j lt,
          extend_new (List.getElem?_eq_getElem lt)]
    · cases h
  · cases h

private theorem literals_sound (hold : ns.Hold o φ) : ∀ {cs : List Nat} {vs : List Val},
    ns.literals cs = some vs → cs.map φ = vs
  | [], _, h => by cases h; rfl
  | c :: cs, _, h => by
    simp only [Names.literals, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, ws, hw, e⟩ := h
    cases e
    split at hv
    · rename_i eq
      cases hv
      have := Names.of_eval hold c
      rw [eq] at this
      simp only [Ex.eval, Option.some.injEq] at this
      rw [List.map_cons, ← this, literals_sound hold hw]
    · cases hv

private theorem folded_sound {d : Decl} {lib : Nat} {cs : List Nat} {r : Nat × List Nat × Names × Facts}
    (hd : decl lib = some d) (h : d.folded cs ns fresh = some r) (hold : ns.Hold o φ)
    (small : ∀ c ∈ cs, c < fresh) (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true) :
    Alright o decl lib φ fresh cs r := by
  unfold Decl.folded at h
  split at h
  · rename_i op
    split at h
    · rename_i c
      obtain ⟨settled, le⟩ := c
      obtain ⟨vs, hv, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨b, outs⟩, run, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ys, rfl, ran⟩ := Op.cursors_run settled (List.length_replicate ..)
        (pre' := (cs.take op.cursors).map φ) (by simp [le]) run
      rw [← literals_sound hold hv, ← List.map_append, List.take_append_drop] at ran
      simp only [Alright, List.drop_left' (List.length_replicate ..)]
      have here y (m : y ∈ ys.zipIdx) : extend φ fresh ys (fresh + y.2) = y.1 :=
        extend_new (List.mk_mem_zipIdx_iff_getElem?.mp m)
      refine ⟨op.act, (cs.take op.cursors).map φ ++ ys, extend φ fresh ys, by simp only [model, hd], ?_, ?_,
        fun c lt => extend_old lt, ?_, facts_flat fun y m => Val.facts_hold (here y m)⟩
      · rw [Op.settled_act settled]
        exact ⟨ran, fun b outs g => by cases ran.symm.trans g; exact ⟨rfl, rfl⟩⟩
      · have same : ys.zipIdx.map (fun y => ns.class (fresh + y.2) (.lit y.1)) =
            (List.range ys.length).map fun j => ns.class (fresh + j) (.lit (ys[j]?.getD .token)) := by
          refine List.ext_getElem (by simp) fun j l1 l2 => ?_
          have lt : j < ys.length := by simpa using l2
          simp [List.getElem?_eq_getElem lt]
        rw [same]
        exact classes_sound hold below small fun j lt => by simp [Ex.eval, List.getElem?_eq_getElem lt]
      · intro x m
        obtain ⟨y, my, m⟩ := List.mem_flatMap.mp m
        exact Names.new_hold (by rw [here y my]; rfl) x m
    · cases h
  · cases h

private theorem parted_sound {d : Decl} {lib : Nat} {cs : List Nat} {r : Nat × List Nat × Names × Facts}
    (hd : decl lib = some d) (h : d.parted cs ns fresh = some r) (hold : ns.Hold o φ)
    (small : ∀ c ∈ cs, c < fresh) (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true) :
    Alright o decl lib φ fresh cs r := by
  obtain ⟨⟨b, xs⟩, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨act, vs, hact, gives, g⟩ := Decl.parts_sound hd hx hold small below
  obtain ⟨width, all⟩ := g.at
  refine ⟨act, vs, extend φ fresh vs, hact, gives, ?_, fun c lt => extend_old lt, ?_, Facts.hold_nil⟩
  · refine List.ext_getElem? fun j => ?_
    simp only [List.map_map, List.getElem?_map, List.getElem?_mapIdx]
    cases hj : xs[j]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp hj
      simp [List.getElem?_eq_none (show vs.length ≤ j by omega)]
    | some x =>
      obtain ⟨v, hv, ev, u⟩ := all j x hj
      simp [hv, (Names.content_sound hold below ev u hv).1]
  · intro y m
    obtain ⟨z, mz, m⟩ := List.mem_flatMap.mp m
    obtain ⟨j, hj⟩ := List.getElem?_of_mem mz
    rw [List.getElem?_mapIdx, Option.map_eq_some_iff] at hj
    obtain ⟨x, hx, rfl⟩ := hj
    obtain ⟨v, hv, ev, u⟩ := all j x hx
    exact (Names.content_sound hold below ev u hv).2 y m

/-- **A move of one program is possible and gives values that are known.** -/
theorem Decl.solo_sound {d : Decl} {lib b : Nat} {cs rs widths : List Nat} {new : Names} {fs more : Facts}
    (hd : decl lib = some d) (h : d.solo lib cs ns fs fresh widths = some (b, rs, new, more))
    (hold : ns.Hold o φ) (facts : fs.Hold φ)
    (belowFs : ∀ x ∈ fs, x.1 < fresh ∧ x.2.below fresh = true)
    (small : ∀ c ∈ cs, c < fresh) (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true) :
    ∃ act outs ψ, model o decl lib = some act ∧ act.Gives (cs.map φ) b outs ∧ rs.map ψ = outs ∧
      (∀ c < fresh, ψ c = φ c) ∧ new.Hold o ψ ∧ more.Hold ψ := by
  have known {op} (e : d = .known op) : model o decl lib = some op.act := by simp [model, hd, e]
  have one {e : Ex} {v : Val} (ev : e.eval o φ = some v) (b : e.under fresh = true) :
      extend φ fresh [v] (ns.class fresh e) = v ∧ (Names.new fresh e).Hold o (extend φ fresh [v]) := by
    have here : extend φ fresh [v] fresh = v := extend_new (j := 0) rfl
    refine ⟨?_, Names.new_hold (by rw [Ex.eval_congr (fun c lt => extend_old lt) b, ev, here])⟩
    rcases Names.class_cases hold fresh ev with e | ⟨⟨x, m, e⟩, e'⟩
    · rw [e, here]
    · rw [extend_old (e ▸ (below x m).1), e']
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
      obtain ⟨a, b⟩ := one (Names.list_eval hold cs) (names_below small below)
      have run : Op.run (.build k) (cs.map φ) = some (0, [.list (cs.map φ)]) := by
        simp [Op.run, width]
      exact ⟨_, _, _, known rfl, ⟨run, fun _ _ g => by cases run.symm.trans g; exact ⟨rfl, rfl⟩⟩,
        by simp only [List.map_cons, List.map_nil, a], fun c lt => extend_old lt, b,
        (Op.learn_sound (op := .build k) facts small belowFs run rfl).2⟩
    · cases h
  · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · exact folded_sound hd h hold small below
    · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
      · exact parted_sound hd h hold small below
      · exact again_sound hd h hold small below

private theorem made_sound {d : Decl} {lib n b : Nat} {cs : List Nat} (hd : decl lib = some d)
    {act : Act Val} (hact : model o decl lib = some act) (hold : ns.Hold o φ)
    (small : ∀ c ∈ cs, c < fresh) (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true)
    {outs : List Val} (may : May act (cs.map φ) b outs) (len : outs.length = n) :
    (d.made lib b cs ns fresh n).Hold o (extend φ fresh outs) := by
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
  unfold Decl.made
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
  · split
    · rename_i k h he
      split
      · exact Names.hold_nil
      rename_i kl
      have ran : ∃ ys, outs = (cs.take k).map φ ++ ys ∧ h.compute o ((cs.drop k).map φ) = some ys := by
        unfold Decl.head at he
        split at he
        · rename_i k'
          cases he
          simp only [model, hd, Option.some.injEq] at hact
          subst hact
          have call : o.call lib k (cs.map φ) = some (b, outs) := by
            cases does with
            | pure g => split at g <;> exact g
          obtain ⟨⟨b', ys⟩, hy, e⟩ := Option.map_eq_some_iff.mp call
          cases e
          exact ⟨ys, by rw [List.map_take], by simp only [Head.compute, List.map_drop, hy, ite_true]⟩
        · rename_i op _ _
          split at he
          · rename_i settled
            cases he
            have run := shown rfl (Op.settled_act settled)
            rw [← List.take_append_drop op.cursors cs, List.map_append] at run
            obtain ⟨ys, e, run⟩ := Op.cursors_run settled (pre' := List.replicate op.cursors .token)
              (by simp; omega) (List.length_replicate ..) run
            exact ⟨ys, e, by
              simp only [Head.compute, run, ite_true, List.drop_left' (List.length_replicate ..)]⟩
          · cases he
        · cases he
      obtain ⟨ys, rfl, hy⟩ := ran
      have bel : (Ex.list ((cs.drop k).map ns.of)).under fresh = true :=
        names_below (fun c m => small c (List.mem_of_mem_drop m)) below
      · refine flat_hold fun j lt => Names.new_hold ?_
        have width : ((cs.take k).map φ).length = k := by simp; omega
        have wy : ys.length = n - k := by rw [← len, List.length_append, width]; omega
        rw [Ex.eval_congr (fun c lt => extend_old lt) (e := .app ..) bel]
        simp only [Ex.eval, Names.list_eval hold, Option.bind_some, Val.items_list, hy, wy, ite_true]
        rw [Nat.add_assoc, extend_new (v := ys[j]'(wy ▸ lt))]
        · rw [List.getElem?_eq_getElem (wy ▸ lt)]
        · rw [List.getElem?_append_right (by omega), width, Nat.add_sub_cancel_left,
            List.getElem?_eq_getElem (wy ▸ lt)]
    · exact Names.hold_nil

/-- **Names of the results of an operation are right**, whoever proves the run. -/
theorem Decl.names_sound {d : Decl} {lib n b : Nat} {cs : List Nat} (hd : decl lib = some d)
    {act : Act Val} (hact : model o decl lib = some act) (hold : ns.Hold o φ)
    (small : ∀ c ∈ cs, c < fresh) (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true)
    {outs : List Val} (may : May act (cs.map φ) b outs) (len : outs.length = n) :
    (d.names lib b cs ns fresh n).Hold o (extend φ fresh outs) := by
  have made := made_sound hd hact hold small below may len
  intro x m
  rcases List.mem_append.mp m with m | m
  · exact Names.constants_hold made x m
  · exact made x m

end HairyCairoSpec.Improve
