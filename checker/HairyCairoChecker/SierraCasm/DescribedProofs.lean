import HairyCairoChecker.SierraCasm.DescribedGoals

/-! # Lemmas for proving generated goals

A goal is closed by a rule of the safe typing checker or of the deterministic
fragment, compared with the described shapes. The enum lemmas work for any number of
variants with any payloads.
-/

namespace HairyCairoChecker.V1.Described

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.TypedFlow.Safe

/-- A proved goal that says something: the operation has a meaning at some arguments. -/
structure Done (goal applies : Prop) : Prop where
  /-- The proof of the goal. -/
  holds : goal
  /-- An implementation that the goal is about. -/
  applies : applies

/-! ## From a rule to a signature -/

/-- Each branch of the first list has the shapes of the same branch of the second. -/
def within : List (List Shape) → List (List Shape) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => subs a b && within as bs

theorem within_get : ∀ {as bs : List (List Shape)} {b : Nat} {ts : List Shape}, within as bs →
    as[b]? = some ts → ∃ us, bs[b]? = some us ∧ subs ts us
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, h, _ => by cases h
  | _ :: _, c :: _, 0, _, h, e => by
    simp only [within, Bool.and_eq_true] at h
    cases e
    exact ⟨c, rfl, h.1⟩
  | _ :: as, _ :: cs, b + 1, _, h, e => by
    simp only [within, Bool.and_eq_true] at h
    exact within_get (as := as) (bs := cs) (b := b) h.2 e

variable {sem : ExecSem} {s : Signature}

/-- A rule that admits at least the described operands and promises at least the described
results. -/
theorem Signature.Holds.of (r : SRule sem) (hi : subs s.inputs r.inputs = true)
    (ho : within r.outputs s.outputs = true) : s.Holds sem := fun n small vs H h => by
  obtain ⟨pre, all⟩ := r.valid n small vs H (subs_valid hi h)
  refine ⟨pre, fun b ys rel => ?_⟩
  obtain ⟨ts, e, good⟩ := all b ys rel
  obtain ⟨us, eq, sub⟩ := within_get ho e
  exact ⟨us, eq, subs_valid sub good⟩

/-- A rule with exactly the described shapes. -/
theorem Signature.Holds.eq (r : SRule sem) (hi : s.inputs = r.inputs) (ho : s.outputs = r.outputs) :
    s.Holds sem := by
  obtain ⟨_, _⟩ := s
  cases hi
  cases ho
  exact r.valid

/-- A rule of the deterministic fragment. -/
abbrev det (r : Rule sem) : SRule sem := ofRelational r.relational

theorem toCells {s : Shape} (u : s.uniform) : s.sub (.cells s.size) := by
  have : s.covers (.cells s.size) := by simp [Shape.covers, Shape.free, u, Shape.size]
  cases s <;> first | exact this | simpa only [Shape.sub] using this

/-! ## From a signature to a goal -/

section

variable {g : Grade} {name : String} {f : Family} {sizes : List Nat} {values : List Int}

theorem meets (hf : families.lookup name = some f)
    (h : ∀ i, Chosen name f sizes values i → (s.at g).Holds i.sem) : Meets g name sizes values s := by
  rintro i ⟨f', hf', c⟩
  cases Option.some.inj (hf.symm.trans hf')
  exact h i c

theorem means {i : Impl} (hf : families.lookup name = some f) (c : Chosen name f sizes values i) :
    Means name sizes values := ⟨i, f, hf, c⟩

/-- One implementation, which does not depend on anything outside the declaration. -/
theorem only (i : Impl) (hf : families.lookup name = some f)
    (hc : Chosen name f sizes values = (· = i)) (h : (s.at g).Holds i.sem) :
    Done (Meets g name sizes values s) (Means name sizes values) :=
  ⟨meets hf fun j c => by rw [hc] at c; exact c ▸ h, means (i := i) hf (by rw [hc])⟩

/-- As `only`, for a signature that mentions nominal types. -/
theorem named {s : (String → Nat) → Signature} (i : Impl) (hf : families.lookup name = some f)
    (hc : Chosen name f sizes values = (· = i)) (h : ∀ id, ((s id).at g).Holds i.sem) :
    Done (∀ id : String → Nat, Meets g name sizes values (s id)) (Means name sizes values) :=
  ⟨fun id => (only i hf hc (h id)).holds, (only i hf hc (h fun _ => 0)).applies⟩

/-- One type argument. -/
theorem generic {s : Shape → Signature} {k : Shape → List Nat} (i : Shape → Impl)
    (hf : families.lookup name = some f)
    (hc : ∀ T, Chosen name f (k T) values = (· = i T))
    (h : ∀ T, T.uniform → ((s T).at g).Holds (i T).sem) :
    Done (∀ T : Shape, T.uniform → Meets g name (k T) values (s T))
      (∃ T : Shape, T.uniform ∧ Means name (k T) values) :=
  ⟨fun T u => (only (i T) hf (hc T) (h T u)).holds, felt, rfl,
    (only (i felt) hf (hc felt) (h felt rfl)).applies⟩

/-- One integer argument with a requirement. -/
theorem valued {s : Signature} {need : Int → Prop} (i : Int → Impl) (v : Int) (hv : need v)
    (hf : families.lookup name = some f) (hc : ∀ c, Chosen name f sizes [c] = (· = i c))
    (h : ∀ c, need c → (s.at g).Holds (i c).sem) :
    Done (∀ c : Int, need c → Meets g name sizes [c] s) (∃ c : Int, need c ∧ Means name sizes [c]) :=
  ⟨fun c n => (only (i c) hf (hc c) (h c n)).holds, v, hv, (only (i v) hf (hc v) (h v hv)).applies⟩

/-- One integer argument. -/
theorem free {s : Signature} (i : Int → Impl) (hf : families.lookup name = some f)
    (hc : ∀ c, Chosen name f sizes [c] = (· = i c)) (h : ∀ c, (s.at g).Holds (i c).sem) :
    Done (∀ c : Int, Meets g name sizes [c] s) (∃ c : Int, Means name sizes [c]) :=
  ⟨fun c => (only (i c) hf (hc c) (h c)).holds, 0, (only (i 0) hf (hc 0) (h 0)).applies⟩

end

/-- The entry of an operation in the registry. The table is long. -/
macro "family" : term => `(set_option maxRecDepth 4000 in rfl)

/-! ## Any payload -/

theorem mem_uniform {Ts : List Shape} {k : Nat} {x : Shape} (u : Ts.all Shape.uniform)
    (h : Ts[k]? = some x) : x.uniform :=
  List.all_eq_true.mp u x (List.mem_of_getElem? h)

theorem subsCons {a b : Shape} {as bs : List Shape} (h : a.sub b) (t : subs as bs) :
    subs (a :: as) (b :: bs) := by simp only [subs, h, t, Bool.and_self]

theorem nonzero_valid {n : Nat} {s : Shape} {v : Refine.Value} (h : (nonzero s).Valid n v) :
    s.Valid n v := by
  unfold nonzero at h
  split at h
  · obtain ⟨x, rfl, _⟩ := cell_of h
    exact .cons trivial .nil
  · split at h
    · obtain ⟨x, rfl, hx⟩ := cell_of h
      exact .cons hx.2 .nil
    · exact h
  · obtain ⟨x, rfl, hx⟩ := cell_of h
    exact .cons hx.2 .nil
  · exact Ty.Valid.good h
  · exact h

/-! ## Enums with any number of variants -/

section

variable {n size : Nat} {Ts : List Shape}

theorem alternatives_valid {count : Nat} : ∀ {k : Nat} {ss : List Shape} {v : Refine.Value},
    (AutomaticSafe.alternatives count size k ss).Valid n v → ∃ j x q w, ss[j]? = some x ∧
      q.length = size - x.size ∧ v = tag count (k + j) :: (q ++ w) ∧ x.Valid n w
  | _, [], _, h => h.elim
  | k, s :: ss, v, h => by
    rcases h with ⟨q, w, hq, e, hw⟩ | h
    · exact ⟨0, s, q, w, rfl, hq, e, hw⟩
    · obtain ⟨j, x, q, w, hj, hq, e, hw⟩ := alternatives_valid h
      exact ⟨j + 1, x, q, w, hj, hq, by rw [e, Nat.add_assoc, Nat.add_comm 1], hw⟩

theorem alternatives_intro {count : Nat} : ∀ {k j : Nat} {ss : List Shape} {x : Shape} {q w : Refine.Value},
    ss[j]? = some x → q.length = size - x.size → x.Valid n w →
      (AutomaticSafe.alternatives count size k ss).Valid n (tag count (k + j) :: (q ++ w))
  | _, _, [], _, _, _, h, _, _ => by simp at h
  | _, 0, _ :: _, _, q, w, h, hq, hw => by cases h; exact .inl ⟨q, w, hq, rfl, hw⟩
  | k, j + 1, _ :: ss, _, _, _, h, hq, hw => by
    have rest := alternatives_intro (count := count) (k := k + 1) (j := j) (ss := ss) h hq hw
    rw [Nat.add_assoc, Nat.add_comm 1] at rest
    exact .inr rest

theorem le_foldl : ∀ (xs : List Nat) (a : Nat), a ≤ xs.foldl max a ∧ ∀ x ∈ xs, x ≤ xs.foldl max a
  | [], a => ⟨Nat.le_refl _, by simp⟩
  | y :: ys, a => by
    have ⟨h, all⟩ := le_foldl ys (max a y)
    refine ⟨Nat.le_trans (Nat.le_max_left ..) h, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right ..) h
    · exact all x hx

theorem tag_eq (count k : Nat) : tag count k = variantTag count k := by
  unfold tag variantTag
  split <;> rfl

/-- A match on an enum with any payloads, in terms of what its relation does with a value of a
declared variant. -/
theorem matched {sem : LibfuncSem} (small : Ts.length < 2 ^ 30) (u : Ts.all Shape.uniform)
    (sel : Selects sem ((Ts.map Shape.size).foldl max 0) (Ts.map Shape.size)) :
    Signature.Holds ⟨[oneOf Ts], Ts.map fun x => [x]⟩ fun _ => sem := by
  intro n _ vs _ h
  obtain ⟨v, rfl, hv⟩ := Safe.one h
  obtain ⟨j, x, q, w, hj, hq, rfl, hw⟩ := alternatives_valid hv
  have lt : j < Ts.length := (List.getElem?_eq_some_iff.mp hj).1
  have hx : x.size ≤ (Ts.map Shape.size).foldl max 0 :=
    (le_foldl _ 0).2 _ (List.mem_map_of_mem (List.mem_of_getElem? hj))
  have wl := hw.length (mem_uniform u hj)
  simp only [Nat.zero_add] at sel ⊢
  obtain ⟨pre, all⟩ := sel j (tag Ts.length j) (q ++ w) (by simpa using lt) (by simp)
    (by rw [List.length_append]; omega)
  refine ⟨pre, fun b ys rel => ?_⟩
  obtain ⟨hb, eq, rfl⟩ := all b ys rel
  rw [List.length_map] at hb eq
  cases variantTag_injective small lt hb (by simpa only [tag_eq] using eq)
  refine ⟨[x], by rw [List.getElem?_map, hj]; rfl, ?_⟩
  have size : (Ts.map Shape.size).getD j 0 = x.size := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hj]; rfl
  rw [size, show (Ts.map Shape.size).foldl max 0 - x.size = q.length by omega, List.drop_left]
  exact .cons hw .nil

theorem emptyMatch {sem : LibfuncSem} :
    Signature.Holds ⟨[oneOf []], []⟩ fun _ => sem := by
  intro n _ vs _ h
  obtain ⟨_, _, h⟩ := Safe.one h
  exact h.elim

/-- `enum_init`: the payload with its selector and padding is a value of the enum. -/
theorem injected {i : Int} {sz : Nat} (pos : 0 ≤ i) (h : (Ts.map Shape.size)[i.toNat]? = some sz) :
    Signature.Holds ⟨[Ts.getD i.toNat .none], [[oneOf Ts]]⟩ fun _ => Sierra.enumInit
      (if (Ts.map Shape.size).length ≤ 2 then i
        else longSelector (Ts.map Shape.size).length i.toNat)
      ((Ts.map Shape.size).foldl max 0 - sz) := by
  intro n _ vs _ hv
  obtain ⟨v, rfl, good⟩ := Safe.one hv
  rw [List.getElem?_map] at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.getD_eq_getElem?_getD, hx] at good
  refine ⟨⟨v, rfl⟩, ?_⟩
  rintro _ _ ⟨rfl, _, eq, rfl⟩
  cases eq
  refine ⟨_, rfl, .cons ?_ .nil⟩
  have := alternatives_intro (count := Ts.length) (k := 0) hx
    (List.length_replicate (n := (Ts.map Shape.size).foldl max 0 - x.size) (a := (0 : Felt))) good
  rw [Nat.zero_add] at this
  simp only [List.length_map]
  have e : Felt.ofInt (if Ts.length ≤ 2 then i else longSelector Ts.length i.toNat) =
      tag Ts.length i.toNat := by
    unfold tag
    split <;> simp only [Int.toNat_of_nonneg pos]
  rw [e]
  exact this

/-- The matches of the older registry entries, by number of variants. -/
theorem chosenMatch {name : String} (u : Ts.all Shape.uniform) (i : Impl)
    (c : Chosen name .enumMatch (Ts.map Shape.size) [] i) :
    Signature.Holds ⟨[oneOf Ts], Ts.map fun x => [x]⟩ i.sem := by
  match Ts, u, c with
  | [], _, ⟨_, e⟩ => exact e ▸ emptyMatch
  | [a], u, e =>
    refine e ▸ matched (sem := enumMatchOne a.size) (by simp) u ?_
    exact (Nat.zero_max a.size).symm ▸ one_selects a.size
  | [a, b], u, e =>
    exact e ▸ matched (sem := enumMatch2 (max a.size b.size) a.size b.size) (by simp) u
      (by simpa using two_selects a.size b.size)
  | a :: b :: c :: rest, u, ⟨small, _, e⟩ =>
    refine e ▸ matched ?_ u (many_selects _ _ (by simp))
    have := small
    simp only [List.map_cons, List.length_cons, List.length_map] at this ⊢
    omega

/-- The match of Sierra 1.10 on a value that is not boxed. -/
theorem chosenMatchV2 {t : Array Int} (small : Ts.length < 2 ^ 30) (u : Ts.all Shape.uniform) :
    Signature.Holds ⟨[oneOf Ts], Ts.map fun x => [x]⟩
      (Impl.enumV2 false (Ts.map Shape.size) t).sem := by
  match Ts, small, u with
  | [], _, _ => exact emptyMatch
  | [a], small, u =>
    refine matched (sem := enumMatchOne a.size) small u ?_
    exact (Nat.zero_max a.size).symm ▸ one_selects a.size
  | [a, b], small, u =>
    exact matched (sem := enumMatch2 (max a.size b.size) a.size b.size) small u
      (by simpa using two_selects a.size b.size)
  | a :: b :: c :: rest, small, u =>
    exact matched (sem := enumMatchN _ (a.size :: b.size :: c.size :: rest.map Shape.size)) small u
      (many_selects _ _ (by simp))

end

/-! ## Rules that only the goals need -/

theorem index_valid {n k : Nat} {v : Refine.Value} (pos : 0 < k)
    (h : (bounded 0 ((k : Int) - 1)).Valid n v) : ∃ x : Felt, v = [x] ∧ x.val < k := by
  unfold bounded at h
  split at h
  · omega
  split at h
  · obtain ⟨x, rfl, hx⟩ := cell_of h
    refine ⟨x, rfl, ?_⟩
    change x.val ≤ _ at hx
    omega
  split at h
  · obtain ⟨x, rfl, hx⟩ := cell_of h
    refine ⟨x, rfl, ?_⟩
    have low : 0 ≤ nonpositiveInt x := hx.1
    have := x.isLt
    unfold nonpositiveInt at low
    split at low <;> omega
  · exact h.elim

theorem nonzero_size (s : Shape) : (nonzero s).size = s.size := by
  unfold nonzero
  split <;> first | rfl | (split <;> rfl)

/-- `NonZero` keeps the cells and only forgets that they are not all zero. -/
def unwrapped (T : Shape) : SRule (fun _ => Sierra.passthrough) where
  inputs := [nonzero T]
  outputs := [[T]]
  valid _ _ _ _ h := by
    refine ⟨trivial, ?_⟩
    rintro _ _ ⟨rfl, rfl⟩
    obtain ⟨_, rfl, hv⟩ := Safe.one h
    exact ⟨_, rfl, .cons (nonzero_valid hv) .nil⟩

/-- The number of cells of a value of any shape. -/
def sizeOnly (T : Shape) (u : T.uniform) : SRule (fun _ => Sierra.passthrough) where
  inputs := [T]
  outputs := [[.cells T.size]]
  valid _ _ _ _ h := by
    refine ⟨trivial, ?_⟩
    rintro _ _ ⟨rfl, rfl⟩
    obtain ⟨_, rfl, hv⟩ := Safe.one h
    exact ⟨_, rfl, .cons (hv.length u) .nil⟩

/-- A refund adds an amount that the described counter leaves open. -/
def refunded (k : Nat) : SRule (fun _ => Sierra.redepositGas k) := counted _ [1] [[1]] fun _ _ h => by
  obtain ⟨a, rfl, ha⟩ := lengths_one h
  exact ⟨⟨a, rfl⟩, by rintro _ _ ⟨rfl, _, _, rfl⟩; rfl⟩

/-- The balance of `get_unspent_gas`. -/
def queried (k : Nat) : SRule (fun _ => Sierra.unspentGas k) := counted _ [1] [[1, 1]] fun _ _ h => by
  obtain ⟨a, rfl, ha⟩ := lengths_one h
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp ha
  exact ⟨⟨x, rfl⟩, by rintro _ _ ⟨rfl, _, _, rfl⟩; rfl⟩

theorem within_gas (k : Nat) :
    within (withdraw k 0).outputs [[rc, gas], [rc, gas]] = true := by
  simp [within, withdraw, subs, Shape.sub, Shape.covers, Shape.free, Shape.uniform, Shape.size, rc,
    gas, scalar, Ty.cells]

/-- Both refunds at a statement that charges builtins. -/
def pricedRefunded (query : Bool) (k : Nat) (counts : List Nat) :
    SRule (Sierra.pricedRefund query k counts) :=
  counted _ [1] [if query then [1, 1] else [1]] fun _ _ h => by
    obtain ⟨a, rfl, ha⟩ := lengths_one h
    refine ⟨⟨a, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, _, _, rfl⟩
    cases query <;> rfl

/-- `enum_from_bounded_int`. A payload without cells may still have no value, so only the
size of the result is known. -/
theorem indexed {Ts : List Shape} (pos : 0 < Ts.length) (empty : ∀ n ∈ Ts.map Shape.size, n = 0) :
    Signature.Holds ⟨[bounded 0 ((Ts.length : Int) - 1)], [[count (oneOf Ts)]]⟩
      fun _ => indexEnum (Ts.map Shape.size).length := by
  intro n _ vs _ h
  obtain ⟨v, rfl, hv⟩ := Safe.one h
  obtain ⟨x, rfl, hx⟩ := index_valid pos hv
  refine ⟨⟨x, rfl, by simpa using hx⟩, ?_⟩
  rintro _ _ ⟨rfl, _, _, rfl⟩
  refine ⟨_, rfl, .cons ?_ .nil⟩
  have zero : (Ts.map Shape.size).foldl max 0 = 0 := by
    have : ∀ (xs : List Nat), (∀ x ∈ xs, x = 0) → xs.foldl max 0 = 0 := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons y ys ih =>
        intro all
        rw [List.foldl_cons, all y (by simp)]
        exact ih fun x hx => all x (by simp [hx])
    exact this _ empty
  match Ts, pos, empty, zero with
  | T :: Ts, _, empty, zero =>
    have : T.size = 0 := empty _ (by simp)
    change _ = 1 + ((((T :: Ts).map Shape.size).foldl max 0) - T.size) + T.size
    rw [zero, this]
    rfl

theorem boxedFields (Ts : List Shape) : Signature.Holds
    ⟨[.cells 1], [Ts.map fun _ => .cells 1]⟩ (Impl.boxedStruct (Ts.map Shape.size)).sem :=
  Signature.Holds.eq (fields (Ts.map Shape.size)) rfl (by simp [fields, counted, List.map_const'])

/-- Dictionary operations have a meaning only for values of one cell. -/
theorem unit {g : Grade} {name : String} {i : Impl} {s : Shape → Signature}
    (hf : families.lookup name = some (.unitElem i))
    (h : ∀ T, T.size = 1 → T.uniform → ((s T).at g).Holds i.sem) :
    Done (∀ T : Shape, T.uniform → Meets g name [T.size] [] (s T))
      (∃ T : Shape, T.uniform ∧ Means name [T.size] []) :=
  ⟨fun T u => meets hf fun _ ⟨size, e⟩ => e ▸ h T size u, felt, rfl,
    means (i := i) hf ⟨rfl, rfl⟩⟩

/-- A field addition that is only counted. -/
def addCells {op : Felt → Felt → Felt} : SRule (fun _ => felt252BinOp op) :=
  counted _ [1, 1] [[1]] fun _ _ h => by
    obtain ⟨a, _, rfl, ha, h⟩ := lengths_cons h
    obtain ⟨b, rfl, hb⟩ := lengths_one h
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp ha
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hb
    exact ⟨⟨x, y, rfl⟩, by rintro _ _ ⟨rfl, _, _, _, rfl⟩; rfl⟩

/-- A point is its two coordinates. -/
def pointCells : SRule (fun _ => Sierra.structDeconstruct [1, 1]) :=
  counted _ [2] [[1, 1]] fun _ _ h => by
    obtain ⟨a, rfl, ha⟩ := lengths_one h
    obtain ⟨x, y, rfl⟩ := two ha
    exact ⟨⟨_, rfl, rfl⟩, by rintro _ _ ⟨rfl, _, e, rfl⟩; cases e; rfl⟩

/-- `u128_byte_reverse`. The result is a word only under the contract of the builtin. -/
def reversed : SRule Sierra.byteReverse.atRun where
  inputs := [pointer .bitwise, uint 128]
  outputs := [[.cells 1, .cells 1]]
  valid _ _ _ _ h := by
    cases h with | cons hp t =>
    obtain ⟨_, rfl, hv⟩ := Safe.one t
    obtain ⟨p, rfl, _⟩ := cell_of hp
    obtain ⟨x, rfl, hx⟩ := word_of hv
    refine ⟨⟨p, x, rfl, hx⟩, ?_⟩
    rintro _ _ ⟨rfl, _, _, _, _, _, _, _, rfl, _⟩
    exact ⟨_, rfl, .cons rfl (.cons rfl .nil)⟩

theorem limbs_of {n id : Nat} {v : Refine.Value} (h : (Shape.ty (wideWords id 2)).Valid n v) :
    ∃ x y : Felt, v = [x, y] ∧ x.val < 2 ^ 128 ∧ y.val < 2 ^ 128 := by
  cases h with | cons hx t =>
  cases t with | cons hy t =>
  cases t
  exact ⟨_, _, rfl, hx, hy⟩

theorem divisor_of {n id : Nat} {v : Refine.Value} (h : (Shape.ty (.divisor256 id)).Valid n v) :
    ∃ x y : Felt, v = [x, y] ∧ x.val < 2 ^ 128 ∧ y.val < 2 ^ 128 ∧ 0 < wideValue x y := by
  obtain ⟨good, pos⟩ := h
  cases good with | cons hx t =>
  cases t with | cons hy t =>
  cases t
  exact ⟨_, _, rfl, hx, hy, pos⟩

/-- `u256_safe_divmod` before its product is verified. -/
def dividedPair (id : Nat) : SRule (fun _ => doubleDivWitness) where
  inputs := [rc, .ty (wideWords id 2), .ty (.divisor256 id)]
  outputs := [[.cells 1, .cells 2, .cells 2, .cells 4]]
  valid _ _ _ _ h := by
    cases h with | cons hp t =>
    cases t with | cons ha t =>
    obtain ⟨_, rfl, hb⟩ := Safe.one t
    obtain ⟨p, rfl, _⟩ := cell_of hp
    obtain ⟨x, y, rfl, hx, hy⟩ := limbs_of ha
    obtain ⟨d, e, rfl, hd, he, pos⟩ := divisor_of hb
    refine ⟨⟨p, x, y, d, e, rfl, hx, hy, hd, he, pos⟩, ?_⟩
    rintro _ _ ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩
    exact ⟨_, rfl, .cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))⟩

/-- `u512_safe_divmod_by_u256` before its products are verified. -/
def dividedQuad (quad id : Nat) : SRule (fun _ => quadDivWitness) where
  inputs := [rc, .ty (wideWords quad 4), .ty (.divisor256 id)]
  outputs := [[.cells 1, .cells 4, .cells 2, .cells 4, .cells 4, .cells 4, .cells 4, .cells 4]]
  valid _ _ _ _ h := by
    cases h with | cons hp t =>
    cases t with | cons ha t =>
    obtain ⟨_, rfl, hb⟩ := Safe.one t
    obtain ⟨p, rfl, _⟩ := cell_of hp
    obtain ⟨d, e, rfl, hd, he, pos⟩ := divisor_of hb
    cases ha with | cons hx t =>
    cases t with | cons hy t =>
    cases t with | cons hz t =>
    cases t with | cons hw t =>
    cases t
    refine ⟨⟨p, _, _, _, _, d, e, rfl, hx, hy, hz, hw, hd, he, pos⟩, ?_⟩
    rintro _ _ ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩
    exact ⟨_, rfl, .cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl
      (.cons rfl .nil)))))))⟩

theorem peeled (n : Int) (two : 2 ≤ n) : Signature.Holds
    ⟨[.cells (2 * n.toNat)], [[.cells (2 * (n - 1).toNat)], [.cells 1]]⟩
      (Impl.u96Peel n.toNat).sem :=
  Signature.Holds.eq (peel96 n.toNat) (by simp only [peel96, counted, List.map]; congr 2; omega)
    (by simp only [peel96, counted, List.map]; congr 3; omega)

/-- The nonzero branch of a zero test on a word. -/
def wordZero (bits : Nat) (pos : 0 < bits) : Rule (fun _ => felt252IsZero) :=
  zero (.word bits) (.divisor bits pos) fun _ hx nz => ⟨Nat.pos_of_ne_zero nz, hx⟩

theorem zeroOnly : (bounded 0 0).Only 0 := Shape.is_only (k := 0) rfl

theorem oneOnly : (bounded 1 1).Only 1 := Shape.is_only (k := 1) rfl

/-! ## Constants -/

theorem wordLiteral {bits : Nat} {c k : Int} (lo : 0 ≤ c) (hi : c < k)
    (fit : k = (2 ^ bits : Nat) ∧ 2 ^ bits ≤ PRIME) : (scalar (.word bits)).Valid [Felt.ofInt c] := by
  refine .cons ?_ .nil
  change (Felt.ofInt c).val < 2 ^ bits
  rw [Felt.val_ofInt_of_nonneg lo (by omega)]
  omega

theorem addressLiteral {kind : AddressKind} {c k : Int} (lo : 0 ≤ c) (hi : c < k)
    (fit : k = (2 ^ 251 : Nat) ∧ 2 ^ 251 ≤ PRIME) :
    (scalar (.address kind)).Valid [Felt.ofInt c] := by
  have := wordLiteral lo hi fit
  cases this with | cons h _ => exact .cons h .nil

theorem signedLiteral {bits : Nat} {c l k : Int} (lo : l ≤ c) (hi : c < k)
    (fit : l = -signedBound bits ∧ k = signedBound bits ∧ bits ≤ 128) :
    (scalar (.signed bits)).Valid [Felt.ofInt c] :=
  .cons ((signed_iff fit.2.2 _).mpr ⟨c, fit.1 ▸ lo, fit.2.1 ▸ hi, rfl⟩) .nil

end HairyCairoChecker.V1.Described
