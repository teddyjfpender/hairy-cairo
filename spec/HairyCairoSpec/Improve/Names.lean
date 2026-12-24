import HairyCairoSpec.Improve.Facts

/-!
# Which values are equal

A class of values can have a name: a constant, or the operation and the operands that gave it.
A second computation with the same name gives the same value, so one program may keep the first
result where the other one computes it again. The operations are constants, structs, field
arithmetic, short divisions, bitwise operations and the functions in `Decl.function`, such as hashes. Their successful first run shows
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

/-- Operations with one branch that return the cursor of a builtin first. The checks of the builtin
fix the other results. -/
def Op.checked : Op → Bool
  | .divRem | .bits => true
  | _ => false

theorem Op.plain_unchecked {op : Op} (h : op.plain = true) : op.checked = false := by
  cases op <;> first | rfl | (cases h)

theorem Op.checked_act {op : Op} (h : op.checked = true) :
    op.act = .pure (fun vs b outs => op.run vs = some (b, outs)) op.run id := by
  cases op <;> first | rfl | (cases h)

/-- The cursor is the first operand and the first result, and nothing depends on it. -/
theorem Op.checked_run {op : Op} (h : op.checked = true) {vs : List Val} {b : Nat} {outs : List Val}
    (r : op.run vs = some (b, outs)) :
    b = 0 ∧ ∃ rc xs ys, vs = rc :: xs ∧ outs = rc :: ys ∧
      ∀ rc', op.run (rc' :: xs) = some (0, rc' :: ys) := by
  cases op <;> first | (cases h; done) | skip
  all_goals
    unfold run at r
    split at r <;> try contradiction
    all_goals
      split at r <;> cases r
      refine ⟨rfl, _, _, _, rfl, rfl, fun _ => ?_⟩
      simp only [run]
      split <;> first | rfl | contradiction

/-- The results without the cursors. -/
def Head.compute (o : Others) : Head → List Val → Option (List Val)
  | .lib i, vs => o.apply i vs
  | .known op, vs => if op.checked then match op.run (.token :: vs) with
      | some (0, _ :: outs) => some outs
      | _ => none
    else match op.run vs with
      | some (0, outs) => some outs
      | _ => none

/-- The number of cursors, and what computes the other results. -/
def Decl.head (lib : Nat) : Decl → Option (Nat × Head)
  | .function k => some (k, .lib lib)
  | .known op => if op.plain then some (0, .known op) else
    if op.checked then some (1, .known op) else none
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
  · split at e
    · rename_i op plain
      cases e
      refine ⟨op.act, by simp only [model, hd], ?_⟩
      have run : op.run vs = some (0, ys) := by
        have bare := Op.plain_unchecked plain
        simp only [Head.compute, bare, Bool.false_eq_true, ite_false] at c
        split at c
        · cases c; assumption
        · cases c
      rw [List.length_eq_zero_iff.mp len, List.nil_append, List.nil_append]
      rw [Op.plain_act plain]
      exact ⟨run, fun b outs g => by cases run.symm.trans g; exact ⟨rfl, rfl⟩⟩
    · split at e
      · rename_i op _ checked
        cases e
        refine ⟨op.act, by simp only [model, hd], ?_⟩
        obtain ⟨rc, rfl⟩ := List.length_eq_one_iff.mp len
        have run : op.run (rc :: vs) = some (0, rc :: ys) := by
          simp only [Head.compute, checked, ite_true] at c
          split at c
          · rename_i r
            cases c
            obtain ⟨_, _, _, _, e, e', all⟩ := Op.checked_run checked r
            cases e; cases e'
            exact all rc
          · cases c
        rw [Op.checked_act checked]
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

/-! ## What an operation of both programs adds -/

/-- Names for the results of an operation on the classes `cs`. New classes start at `fresh`. -/
def Decl.names (d : Decl) (lib : Nat) (cs : List Nat) (ns : Names) (fresh n : Nat) : Names :=
  match d, cs with
  | .known (.const v), [] => Names.new fresh (.lit v)
  | .known (.build _), cs => Names.new fresh (.list (cs.map ns.of))
  | d, cs => match d.head lib with
    | some (k, h) => if cs.length < k then [] else (List.range (n - k)).flatMap fun j =>
        Names.new (fresh + k + j) (.app h (n - k) j (.list ((cs.drop k).map ns.of)))
    | none => []

/-! ## Moves of one program -/

section Content
variable {o : Others} {decl : Nat → Option Decl} {φ : Nat → Val} {ns : Names} {fresh : Nat}

/-- A value that is known to be a variant: its index and its content. -/
def Ex.variant : Ex → Option (Nat × Ex)
  | .app (.known (.init i)) 1 0 (.cons x .nil) => some (i, x)
  | _ => none

theorem Ex.variant_eval {e x : Ex} {i : Nat} (h : e.variant = some (i, x)) {v : Val}
    (ev : e.eval o φ = some v) : ∃ w, x.eval o φ = some w ∧ v = .variant i w := by
  unfold variant at h
  split at h
  · cases h
    simp only [eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ev
    obtain ⟨_, ⟨w, hw, _, none, rfl⟩, ys, hy, ev⟩ := ev
    cases none
    simp only [Head.compute, Op.checked, Bool.false_eq_true, ite_false, Val.items, Op.run,
      Option.some.injEq] at hy
    subst hy
    simp only [List.length_cons, List.length_nil, ite_true, List.getElem?_cons_zero,
      Option.some.injEq] at ev
    exact ⟨w, hw, ev.symm⟩
  · cases h

theorem Ex.variant_under {e x : Ex} {i : Nat} (h : e.variant = some (i, x))
    (u : e.under fresh = true) : x.under fresh = true := by
  unfold variant at h
  split at h
  · cases h
    simp only [under, Bool.and_eq_true] at u
    exact u.1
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

/-- What an operation gives that never fails on these operands: the members of a struct that was
built before, or a variant. -/
def Decl.parts (d : Decl) (cs : List Nat) (ns : Names) : Option (List Ex) :=
  match d, cs with
  | .known (.split n), [c] => (ns.of c).members n
  | .known (.init i), [c] => some [.app (.known (.init i)) 1 0 (.cons (ns.of c) .nil)]
  | _, _ => none

theorem Decl.parts_sound {d : Decl} {lib : Nat} {cs : List Nat} {xs : List Ex}
    (hd : decl lib = some d) (h : d.parts cs ns = some xs) (hold : ns.Hold o φ)
    (small : ∀ c ∈ cs, c < fresh) (below : ∀ x ∈ ns, x.1 < fresh ∧ x.2.under fresh = true) :
    ∃ act vs, model o decl lib = some act ∧ act.Gives (cs.map φ) 0 vs ∧ Ex.Gives o φ fresh xs vs := by
  have gives {op : Op} {vs outs : List Val} (e : op.act = .pure op.accept op.run Op.run_accept)
      (plain : op.accept = fun vs b outs => op.run vs = some (b, outs))
      (run : op.run vs = some (0, outs)) : op.act.Gives vs 0 outs := by
    rw [e]; exact ⟨run, fun b' outs' g => by
      rw [plain] at g; cases run.symm.trans g; exact ⟨rfl, rfl⟩⟩
  unfold parts at h
  split at h
  · rename_i n c
    obtain ⟨vs, hv, g⟩ := Ex.members_eval h (Names.of_eval hold c)
      (Names.of_under (small c (by simp)) below)
    exact ⟨_, vs, by simp only [model, hd]; rfl, gives rfl rfl (by simp [Op.run, hv]), g⟩
  · rename_i i c
    cases h
    refine ⟨_, [.variant i (φ c)], by simp only [model, hd]; rfl, gives rfl rfl rfl, ?_, ?_, trivial⟩
    · simp [Ex.eval, Names.of_eval hold, Head.compute, Op.checked, Val.items, Op.run]
    · simp [Ex.under, Names.of_under (small c (by simp)) below]
  · cases h

end Content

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
  | d, cs => if let some xs := d.parts cs ns then
      let ys := xs.mapIdx fun j x => ns.content (fresh + j) x
      some (ys.map (·.1), ys.flatMap (·.2), [])
    else match d.head lib with
    | some (k, h) =>
      let args := Ex.list ((cs.drop k).map ns.of)
      if k ≤ cs.length ∧ k ≤ n ∧ ns.any (·.2.knows h (n - k) args) then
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
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, Ex.list, Ex.under, Bool.and_eq_true]
    refine ⟨?_, ih fun x m => small x (by simp [m])⟩
    unfold Names.of; split
    · rename_i x hx; exact (below _ (List.mem_of_find?_eq_some hx)).2
    · simpa [Ex.under] using small c (by simp)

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
    rcases Names.class_cases hold fresh ev with e | ⟨⟨x, m, e⟩, e'⟩
    · rw [e, here]
    · rw [extend_old (e ▸ (below x m).1), e']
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
    · rename_i xs hx
      cases h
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
    split at h
    · rename_i k hh he
      simp only at h
      split at h
      · rename_i c
        obtain ⟨k1, k2, c⟩ := c
        cases h
        obtain ⟨x, mx, kn⟩ := List.any_eq_true.mp c
        obtain ⟨a, ys, ha, hy, width⟩ := Ex.knows_sound kn (hold x mx)
        rw [Names.list_eval hold] at ha
        cases ha
        rw [Val.items_list] at hy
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
            rcases Names.class_cases hold (fresh + j) (value j lt) with e | ⟨⟨x, m, e⟩, e'⟩
            · rw [e, extend_new (List.getElem?_eq_getElem l2)]
            · rw [extend_old (e ▸ (below x m).1), e']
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
        · split at he
          · rename_i plain
            cases he
            have run := shown rfl (Op.plain_act plain)
            have zero : b = 0 := Op.plain_zero plain run
            subst zero
            have bare := Op.plain_unchecked plain
            exact ⟨outs, by simp, by simp [Head.compute, run, bare]⟩
          · split at he
            · rename_i checked
              cases he
              have run := shown rfl (Op.checked_act checked)
              obtain ⟨rfl, rc, xs, ys, e, rfl, all⟩ := Op.checked_run checked run
              refine ⟨ys, by rw [List.map_take, e]; rfl, ?_⟩
              rw [List.map_drop, e]
              simp [Head.compute, checked, all .token]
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
