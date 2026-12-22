import HairyCairoSpec.Refine.ContentsOps
import HairyCairoSpec.Sierra.Libfuncs.Static

/-! # Operations on structures, memory and gas, built from the declared types

The second half of `Refine/ContentsOps.lean`: snapshots, structs, enums, boxes,
nullable pointers, arrays, constants, gas and locals. Each definition checks the
declarations that its rule in `Refine/ContentsRules.lean` names, and returns `none`
if one does not hold.

`nullable_from_box` has no rule, and `Refine/ContentsControls.lean` proves that none
exists: a prover may place a box at address zero, where it reads as null.
-/

namespace HairyCairoSpec.Refine.Contents

open HairyCairoSpec.Sierra HairyCairoSpec.Refine.WriteOnce

deriving instance DecidableEq for Shape
deriving instance DecidableEq for Node

variable {D : Decls} {cap : Nat} {W : View} {v : AVal} {t u w : Nat} {c : Value} {ts us : List Nat} {nz : Bool}
  {S : Frame} {vs : List AVal}

/-! ## Types that read alike, decided -/

/-- Equal types, and the pairs of a list. -/
def Rel (L : List (Nat × Nat)) (t u : Nat) : Prop := t = u ∨ (t, u) ∈ L

instance {L : List (Nat × Nat)} : DecidableRel (Rel L) := fun t u => inferInstanceAs (Decidable (t = u ∨ (t, u) ∈ L))

instance decidableEach {R : Nat → Nat → Prop} [DecidableRel R] : ∀ ts us, Decidable (Each R ts us)
  | [], [] => .isTrue trivial
  | t :: ts, u :: us => @instDecidableAnd (R t u) (Each R ts us) _ (decidableEach ts us)
  | [], _ :: _ => .isFalse id
  | _ :: _, [] => .isFalse id

instance {R : Nat → Nat → Prop} [DecidableRel R] {t u : Nat} : ∀ a b, Decidable (Shape.Like R t u a b) := by
  intro a b
  cases a <;> cases b <;> simp only [Shape.Like] <;> infer_instance

/-- One pair is a match, given the others. -/
def pairOk (D : Decls) (L : List (Nat × Nat)) (t u : Nat) : Bool :=
  D.size t == D.size u && match D.node t, D.node u with
    | none, _ => true
    | some _, none => false
    | some n, some m => (!m.nonzero || n.nonzero) && decide (n.shape.Like (Rel L) t u m.shape)

/-- Every pair of the list is a match, given the others. -/
def alike (D : Decls) (L : List (Nat × Nat)) : Bool := L.all fun (t, u) => pairOk D L t u

theorem alike_sound {L : List (Nat × Nat)} (h : alike D L = true) : Similar D (Rel L) := by
  rintro t u (rfl | m)
  · refine ⟨rfl, fun n e => ⟨n, e, id, ?_⟩⟩
    cases n.shape <;> simp [Shape.Like, Rel, Each.refl (R := Rel L) fun _ => .inl rfl]
  · have h := List.all_eq_true.mp h _ m
    simp only [pairOk, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨h.1, fun n e => ?_⟩
    have h := h.2
    rw [e] at h
    split at h
    · contradiction
    · cases h
    · next n' m' a b =>
      cases a
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      exact ⟨m', b, fun z => h.1.resolve_left (by simp [z]), h.2⟩

/-- The types inside a shape. -/
def Shape.parts : Shape → List Nat
  | .struct ts | .enum ts _ => ts
  | .box t | .arr t | .nullable t => [t]
  | _ => []

/-- The pairs that a list of pairs leads to. Nothing depends on this list being right, because
`alike` checks it. -/
def pairs (D : Decls) : Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, (t, u) :: todo, seen =>
    if t = u ∨ (t, u) ∈ seen then pairs D fuel todo seen
    else
      let parts := fun t => ((D.node t).map (·.shape.parts)).getD []
      pairs D fuel ((parts t).zip (parts u) ++ todo) ((t, u) :: seen)

/-- A checked list for these pairs. -/
def similar (D : Decls) (ts us : List Nat) : Option {L : List (Nat × Nat) // Similar D (Rel L) ∧ Each (Rel L) ts us} :=
  let L := pairs D 10000 (ts.zip us) []
  if h : alike D L = true ∧ Each (Rel L) ts us then some ⟨L, alike_sound h.1, h.2⟩ else none

/-! ## Values that keep their cells -/

/-- `store_temp`, `rename`. -/
def Op.move (D : Decls) (cap t : Nat) : Op D cap fun _ => identity where
  ins := [t]
  outs := [[t]]
  f := moveF t t
  lim := fun _ => false
  rule _ := rule_move (similar_eq D) rfl
  shape := by
    intro W as vals b bs _ _ _ tys e
    obtain ⟨v, rfl⟩ := one_type tys
    simp only [moveF, ite_true, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rfl
  total := by
    intro W as vals _ _ _ tys _
    obtain ⟨v, rfl⟩ := one_type tys
    simp [moveF]

/-- `dup`, `snapshot_take`, `get_available_gas`: the second copy may have a type that reads alike. -/
def Op.dup (D : Decls) (cap t u u' : Nat) : Option (Op D cap fun _ => duplicate) := do
  let ⟨_, sim, r⟩ ← similar D [t, t] [u, u']
  return {
    ins := [t]
    outs := [[u, u']]
    f := dupF t u u'
    lim := fun _ => false
    rule := fun _ => rule_dup sim r.1 r.2.1
    shape := by
      intro W as vals b bs _ _ _ tys e
      obtain ⟨v, rfl⟩ := one_type tys
      simp only [dupF, ite_true, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rfl
    total := by
      intro W as vals _ _ _ tys _
      obtain ⟨v, rfl⟩ := one_type tys
      simp [dupF] }

/-- `drop`. -/
def Op.drop (D : Decls) (cap t : Nat) : Op D cap fun _ => dropValue where
  ins := [t]
  outs := [[]]
  f := dropF t
  lim := fun _ => false
  rule _ := rule_drop t
  shape := by
    intro W as vals b bs _ _ _ tys e
    obtain ⟨v, rfl⟩ := one_type tys
    simp only [dropF, ite_true, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rfl
  total := by
    intro W as vals _ _ _ tys _
    obtain ⟨v, rfl⟩ := one_type tys
    simp [dropF]

private theorem passF_shape {as bs : List TVal} {b : Nat} {R : Nat → Nat → Prop} (r : Each R ts us)
    (tys : as.map Prod.fst = ts) (e : passF ts us as = some (b, bs)) : [us][b]? = some (bs.map Prod.fst) := by
  simp only [passF, tys, ite_true, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [typed, List.map_fst_zip (by rw [← r.length, ← tys]; simp)]
  rfl

/-- Casts that keep the cells. -/
def Op.pass (D : Decls) (cap : Nat) (ts us : List Nat) : Option (Op D cap fun _ => passthrough) := do
  let ⟨_, sim, r⟩ ← similar D ts us
  return {
    ins := ts
    outs := [us]
    f := passF ts us
    lim := fun _ => false
    rule := fun _ => rule_pass sim r
    shape := fun _ _ _ tys e => passF_shape r tys e
    total := by
      intro W as vals _ _ _ tys _
      simp [passF, tys] }

/-- `jump`, `branch_align`, `finalize_locals`. -/
def Op.nothing (D : Decls) (cap : Nat) : Op D cap fun _ => Sierra.nothing where
  ins := []
  outs := [[]]
  f := passF [] []
  lim := fun _ => false
  rule _ := rule_nothing
  shape := fun _ _ _ tys e => passF_shape (R := Eq) (ts := []) (us := []) trivial tys e
  total := by
    intro W as vals _ _ _ tys _
    simp [passF, tys]

/-- `unsafe_panic`. No run gets past it, so there is no result to state, and every input that
reaches it counts as one that runs into a limit. -/
def Op.halt (D : Decls) (cap : Nat) : Op D cap fun _ => unsafePanic where
  ins := []
  outs := []
  f := fun _ => none
  lim := fun _ => true
  rule _ := fun _ _ _ _ _ _ _ _ e => by cases e
  shape := fun _ _ _ _ e => by cases e
  total := fun _ _ _ _ e => by cases e

/-! ## Constants -/

mutual
/-- A value that refers to no builtin segment reads the same wherever those start. -/
theorem Reads.anywhere {H : Heap} {start : Nat → Option Felt} : ∀ {v : AVal} {t : Nat} {c : Value},
    Reads ⟨D, cap, fun _ => none, H⟩ v t c → Reads ⟨D, cap, start, H⟩ v t c
  | .num _, _, _, h => by simpa only [Reads] using h
  | .used _, _, _, h => by
    simp only [Reads] at h
    obtain ⟨_, _, _, _, _, h, _⟩ := h
    cases h
  | .struct _, _, _, h => by
    simp only [Reads] at h ⊢
    obtain ⟨nz, ts, gs, n, len, z, e, all⟩ := h
    exact ⟨nz, ts, gs, n, len, z, e, Shown.anywhere all⟩
  | .variant _ _, _, _, h => by
    simp only [Reads] at h ⊢
    obtain ⟨nz, ts, few, u, g, n, len, z, at_, e, one⟩ := h
    exact ⟨nz, ts, few, u, g, n, len, z, at_, e, Reads.anywhere one⟩
  | .box _, _, _, h => by
    simp only [Reads] at h ⊢
    obtain ⟨nz, u, a, g, n, len, z, e, cells, one⟩ := h
    exact ⟨nz, u, a, g, n, len, z, e, cells, Reads.anywhere one⟩
  | .arr _, _, _, h => by
    simp only [Reads] at h ⊢
    obtain ⟨nz, u, a, b, gs, n, len, z, e, pos, cells, small, all⟩ := h
    exact ⟨nz, u, a, b, gs, n, len, z, e, pos, cells, small, Shown.anywhere all⟩
  | .words _, _, _, h => by simpa only [Reads] using h
  | .null, _, _, h => by simpa only [Reads] using h
  | .junk, _, _, h => by simpa only [Reads] using h
  | .full _, _, _, h => by
    simp only [Reads] at h ⊢
    obtain ⟨nz, u, a, g, n, len, z, e, ne, cells, one⟩ := h
    exact ⟨nz, u, a, g, n, len, z, e, ne, cells, Reads.anywhere one⟩
/-- The same for several values. -/
theorem Shown.anywhere {H : Heap} {start : Nat → Option Felt} : ∀ {vs : List AVal} {ts : List Nat} {gs : List Value},
    Shown ⟨D, cap, fun _ => none, H⟩ vs ts gs → Shown ⟨D, cap, start, H⟩ vs ts gs
  | [], _, _, h => by simpa only [Shown] using h
  | _ :: _, _, _, h => by
    simp only [Shown] at h ⊢
    obtain ⟨t, ts, g, gs, e, e', one, rest⟩ := h
    exact ⟨t, ts, g, gs, e, e', Reads.anywhere one, Shown.anywhere rest⟩
end

/-- What these cells are without any memory. -/
def still (D : Decls) (cap t : Nat) (cells : List Int) : Option AVal :=
  read ⟨D, cap, fun _ => none, fun _ => none⟩ 100 t (cells.map Felt.ofInt)

theorem still_reads {cells : List Int} (h : still D cap t cells = some v) (H : Heap) (start : Nat → Option Felt) :
    Reads ⟨D, cap, start, H⟩ v t (cells.map Felt.ofInt) :=
  (Reads.within (fun _ _ e => by cases e) (read_sound h)).anywhere

/-- A step without operands. -/
def giveF (t : Nat) (v : AVal) : Step
  | [] => some (0, [(t, v)])
  | _ => none

/-- An operation without operands that returns one value. -/
def Op.give (D : Decls) (cap t : Nat) (v : AVal) {sem : ExecSem} (rule : ∀ hold, Rule ⟨D, cap, hold⟩ sem (giveF t v)) :
    Op D cap sem where
  ins := []
  outs := [[t]]
  f := giveF t v
  lim := fun _ => false
  rule := rule
  shape := by
    intro W as vals b bs _ _ _ tys e
    cases List.map_eq_nil_iff.mp tys
    cases e
    rfl
  total := by
    intro W as vals _ _ _ tys _
    cases List.map_eq_nil_iff.mp tys
    rfl

private theorem rule_give {sem : ExecSem} (ok : ∀ hold H start, Frame.Admits ⟨D, cap, hold⟩ H → (sem H).pre [] ∧
    ∀ b outs, (sem H).rel b [] outs → b = 0 ∧ ∃ g, outs = [g] ∧ Reads ⟨D, cap, start, H.heap⟩ v t g) :
    ∀ hold, Rule ⟨D, cap, hold⟩ sem (giveF t v) := by
  intro hold H start admits vals as shown b bs e
  unfold giveF at e
  split at e <;> cases e
  cases shown.nil_left
  obtain ⟨pre, rel⟩ := ok hold H start admits
  refine ⟨pre, fun b' outs h => ?_⟩
  obtain ⟨rfl, g, rfl, one⟩ := rel _ _ h
  exact ⟨rfl, Carries.cons_iff.mpr ⟨one, .nil⟩⟩

/-- One-cell constants, and `null`. -/
def Op.const (D : Decls) (cap t : Nat) (x : Int) : Option (Op D cap fun _ => felt252Const x) :=
  match h : still D cap t [x] with
  | none => none
  | some v => some (.give D cap t v (rule_give fun _ _ _ _ => ⟨rfl, fun _ _ ⟨a, _, e⟩ => ⟨a, _, e, still_reads h _ _⟩⟩))

/-- Constants of several cells. -/
def Op.cells (D : Decls) (cap t : Nat) (cs : List Int) : Option (Op D cap fun _ => constCells cs) :=
  match h : still D cap t cs with
  | none => none
  | some v => some (.give D cap t v (rule_give fun _ _ _ _ => ⟨rfl, fun _ _ ⟨a, _, e⟩ => ⟨a, _, e, still_reads h _ _⟩⟩))

/-- `const_as_box`, with the box at type `u`. -/
def Op.constBox (D : Decls) (cap t u : Nat) (cs : List Int) : Option (Op D cap (Sierra.constBox cs).atRun) :=
  match h : still D cap t cs with
  | none => none
  | some v =>
    if n : D.node u = some ⟨false, .box t⟩ ∧ D.size u = 1 ∧ cs.length = D.size t then
      some (.give D cap u (.box v) (rule_give fun _ _ _ _ => ⟨rfl, fun _ _ ⟨a, _, p, e, cells⟩ =>
        ⟨a, _, e, (Reads.box_iff n.1).mpr ⟨n.2.1.symm, by simp, p, _, rfl, n.2.2 ▸ cells, still_reads h _ _⟩⟩⟩))
    else none

/-- `alloc_local`. The cells have no value yet. -/
def Op.alloc (D : Decls) (cap u n : Nat) : Option (Op D cap fun _ => allocLocal n) :=
  if h : D.node u = some ⟨false, .junk⟩ ∧ D.size u = n then
    some (.give D cap u .junk (rule_give fun _ _ _ _ => ⟨rfl, fun _ _ ⟨a, _, g, e, len⟩ => ⟨a, g, e, by
      simp only [Reads]
      exact ⟨false, h.1, len.trans h.2.symm, by simp⟩⟩⟩))
  else none

/-- `array_new`. -/
def Op.new (D : Decls) (cap t : Nat) : Option (Op D cap fun _ => arrayNew) :=
  match n : D.node t with
  | some ⟨false, .arr u⟩ =>
    if h : D.size t = 2 ∧ 0 < D.size u then some (.give D cap t (.arr []) fun hold => by
      have := rule_new (S := ⟨D, cap, hold⟩) n h.1 h.2
      exact this) else none
  | _ => none

/-! ## Gas and locals -/

instance {t : Nat} : Decidable (Cursor D t) := inferInstanceAs (Decidable (_ ∧ _))

/-- How far the builtin pointer in front is. -/
def usedOf : List TVal → Nat
  | (_, .used n) :: _ => n
  | _ => 0

/-- One more range check would leave the segment. -/
def stepLim (cap : Nat) (as : List TVal) : Bool := cap < usedOf as + 1

private theorem stepLim_false {r n : Nat} {as : List TVal} (h : stepLim cap ((r, .used n) :: as) = false) :
    n + 1 ≤ cap := Nat.le_of_not_lt (of_decide_eq_false h)

/-- `withdraw_gas`. -/
def Op.withdraw (D : Decls) (cap r g k : Nat) : Option (Op D cap fun _ => withdrawGas k) :=
  if h : Cursor D r ∧ D.node g = some ⟨false, .num 0 (2 ^ 128) (by decide)⟩ then some {
    ins := [r, g]
    outs := [[r, g], [r, g]]
    f := withdrawF cap k r g
    lim := stepLim cap
    rule := fun hold => rule_withdraw (S := ⟨D, cap, hold⟩) h.1.1 h.2
    shape := by
      intro W as vals b bs _ _ _ tys e
      obtain ⟨v, x, rfl⟩ := two_types tys
      unfold withdrawF at e
      split at e
      case h_2 => cases e
      split at e
      case isFalse => cases e
      split at e <;> cases e <;> rfl
    total := by
      intro W as vals hD _ shown tys lim
      subst hD
      obtain ⟨v, x, rfl⟩ := two_types tys
      obtain ⟨_, one, _, rest⟩ := shown.head
      obtain ⟨_, two, _⟩ := rest.head
      obtain ⟨n, rfl⟩ := one.is_used h.1.1
      obtain ⟨y, rfl⟩ := two.is_num h.2
      have lim := stepLim_false lim
      simp [withdrawF, lim] }
  else none

/-- Add a constant to a gas balance. `keep` returns the old balance too, and `i` is the type of the sum. -/
def refundF (k g i : Nat) (keep : Bool) : Step
  | [(s, .num x)] => if s = g ∧ x + k < 2 ^ 128 then
      some (0, (if keep then [(g, .num x)] else []) ++ [(i, .num (x + k))]) else none
  | _ => none

/-- The sum would reach `2^128`. -/
def refundLim (k : Nat) : List TVal → Bool
  | [(_, .num x)] => 2 ^ 128 ≤ x + k
  | _ => false

private theorem refund_rule {k g i : Nat} {keep : Bool} {sem : LibfuncSem}
    (node : S.decls.node g = some ⟨false, .num 0 (2 ^ 128) (by decide)⟩)
    (node' : S.decls.node i = some ⟨false, .num 0 (2 ^ 128) (by decide)⟩) (size : S.decls.size i = 1)
    (ok : ∀ x : Felt, sem.pre [[x]] ∧ ∀ b outs, sem.rel b [[x]] outs →
      b = 0 ∧ outs = (if keep then [[x]] else []) ++ [[x + Felt.ofNat' k]]) :
    Rule S (fun _ => sem) (refundF k g i keep) := by
  intro H start admits vals as shown b bs e
  unfold refundF at e
  split at e
  case h_2 => cases e
  next s x =>
  split at e <;> cases e
  next small =>
  obtain ⟨rfl, small⟩ := small
  obtain ⟨c, _, rfl, one, rest⟩ := shown.cons_left
  cases rest.nil_left
  obtain ⟨_, _, rfl, low, high⟩ := (Reads.num_iff node).mp one
  obtain ⟨pre, rel⟩ := ok (Felt.ofInt x)
  refine ⟨pre, fun b' outs h => ?_⟩
  obtain ⟨rfl, rfl⟩ := rel _ _ h
  have sum : Reads (S.view start H) (.num (x + k)) i [Felt.ofInt x + Felt.ofNat' k] :=
    (Reads.num_iff node').mpr ⟨size.symm, by simp, by rw [TypedFlow.ofInt_add, Felt.ofInt_natCast], by omega, small⟩
  refine ⟨rfl, ?_⟩
  cases keep
  · exact Carries.cons_iff.mpr ⟨sum, .nil⟩
  · exact Carries.cons_iff.mpr ⟨one, Carries.cons_iff.mpr ⟨sum, .nil⟩⟩

private theorem refund_shape {k g i : Nat} {keep : Bool} {as bs : List TVal} {b : Nat} (tys : as.map Prod.fst = [g])
    (e : refundF k g i keep as = some (b, bs)) :
    [(if keep then [g] else []) ++ [i]][b]? = some (bs.map Prod.fst) := by
  obtain ⟨v, rfl⟩ := one_type tys
  unfold refundF at e
  split at e
  case h_2 => cases e
  split at e <;> cases e
  cases keep <;> rfl

private theorem refund_total {k g i : Nat} {keep : Bool} {as : List TVal} {vals : List Value}
    (node : W.decls.node g = some ⟨false, .num 0 (2 ^ 128) (by decide)⟩) (shown : Carries W as vals)
    (tys : as.map Prod.fst = [g]) (lim : refundLim k as = false) : (refundF k g i keep as).isSome = true := by
  obtain ⟨v, rfl⟩ := one_type tys
  obtain ⟨_, one, _⟩ := shown.head
  obtain ⟨x, rfl⟩ := one.is_num node
  simp only [refundLim, decide_eq_false_iff_not, Int.not_le] at lim
  simp only [refundF, true_and, lim, ite_true, Option.isSome_some]

/-- `redeposit_gas`. -/
def Op.redeposit (D : Decls) (cap g k : Nat) : Option (Op D cap fun _ => redepositGas k) :=
  if h : D.node g = some ⟨false, .num 0 (2 ^ 128) (by decide)⟩ ∧ D.size g = 1 then some {
    ins := [g]
    outs := [[g]]
    f := refundF k g g false
    lim := refundLim k
    rule := fun hold => refund_rule (S := ⟨D, cap, hold⟩) h.1 h.1 h.2 fun x => ⟨⟨_, rfl⟩, by
      rintro b outs ⟨rfl, _, ⟨⟩, rfl⟩
      exact ⟨rfl, rfl⟩⟩
    shape := fun _ _ _ tys e => refund_shape tys e
    total := fun hD _ shown tys lim => refund_total (hD ▸ h.1) shown tys lim }
  else none

/-- `get_unspent_gas`. -/
def Op.unspent (D : Decls) (cap g i k : Nat) : Option (Op D cap fun _ => unspentGas k) :=
  if h : D.node g = some ⟨false, .num 0 (2 ^ 128) (by decide)⟩ ∧ D.node i = some ⟨false, .num 0 (2 ^ 128) (by decide)⟩ ∧
      D.size i = 1 then some {
    ins := [g]
    outs := [[g, i]]
    f := refundF k g i true
    lim := refundLim k
    rule := fun hold => refund_rule (S := ⟨D, cap, hold⟩) h.1 h.2.1 h.2.2 fun x => ⟨⟨_, rfl⟩, by
      rintro b outs ⟨rfl, _, ⟨⟩, rfl⟩
      exact ⟨rfl, rfl⟩⟩
    shape := fun _ _ _ tys e => refund_shape tys e
    total := fun hD _ shown tys lim => refund_total (hD ▸ h.1) shown tys lim }
  else none

/-- `store_local`: the second operand. -/
def storeF (u t : Nat) : Step
  | [(s, _), (s', v)] => if s = u ∧ s' = t then some (0, [(t, v)]) else none
  | _ => none

/-- `store_local`. -/
def Op.store (D : Decls) (cap u t : Nat) : Option (Op D cap fun _ => storeLocal) :=
  if h : D.size u = D.size t then some {
    ins := [u, t]
    outs := [[t]]
    f := storeF u t
    lim := fun _ => false
    rule := by
      intro hold H start ok vals as shown b bs e
      unfold storeF at e
      split at e
      case h_2 => cases e
      split at e <;> cases e
      next same =>
      obtain ⟨rfl, rfl⟩ := same
      obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
      obtain ⟨g', _, rfl, two, rest⟩ := rest.cons_left
      cases rest.nil_left
      refine ⟨⟨g, g', rfl, one.length.trans (h.trans two.length.symm)⟩, ?_⟩
      rintro b' outs ⟨rfl, _, _, ⟨⟩, rfl⟩
      exact ⟨rfl, Carries.cons_iff.mpr ⟨two, .nil⟩⟩
    shape := by
      intro W as vals b bs _ _ _ tys e
      obtain ⟨v, x, rfl⟩ := two_types tys
      simp only [storeF, and_self, ite_true, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rfl
    total := by
      intro W as vals _ _ _ tys _
      obtain ⟨v, x, rfl⟩ := two_types tys
      simp [storeF] }
  else none

/-! ## Structs -/

/-- `struct_construct` of type `t`. -/
def Op.construct (D : Decls) (cap t : Nat) : Option (Op D cap fun _ => structConstruct) :=
  match n : D.node t with
  | some ⟨false, .struct ts⟩ =>
    if h : D.size t = (ts.map D.size).sum then some {
      ins := ts
      outs := [[t]]
      f := constructF t ts
      lim := fun _ => false
      rule := fun hold => rule_construct (S := ⟨D, cap, hold⟩) n h
      shape := by
        intro W as vals b bs _ _ _ tys e
        simp only [constructF, tys, ite_true, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rfl
      total := by
        intro W as vals _ _ _ tys _
        simp [constructF, tys] }
    else none
  | _ => none

/-- `struct_deconstruct` and `struct_snapshot_deconstruct`, with the member types `us`. -/
def Op.deconstruct (D : Decls) (cap t : Nat) (us sizes : List Nat) : Option (Op D cap fun _ => structDeconstruct sizes) :=
  match n : D.node t with
  | some ⟨_, .struct ts⟩ => do
    let ⟨_, sim, r⟩ ← similar D ts us
    if h : sizes = ts.map D.size then some {
      ins := [t]
      outs := [us]
      f := deconstructF t us
      lim := fun _ => false
      rule := fun hold => rule_deconstruct (S := ⟨D, cap, hold⟩) n sim r h
      shape := by
        intro W as vals b bs _ _ _ tys e
        obtain ⟨v, rfl⟩ := one_type tys
        unfold deconstructF at e
        split at e
        case h_2 => cases e
        split at e <;> cases e
        next same =>
        rw [typed, List.map_fst_zip (Nat.le_of_eq same.2.symm)]
        rfl
      total := by
        intro W as vals hD _ shown tys _
        subst hD
        obtain ⟨v, rfl⟩ := one_type tys
        obtain ⟨_, one, _⟩ := shown.head
        obtain ⟨vs, rfl, len⟩ := one.is_struct n
        simp [deconstructF, len, r.length] }
    else none
  | _ => none

/-! ## Enums -/

/-- `enum_init` of variant `k` at type `t`. -/
def Op.init (D : Decls) (cap t k : Nat) (sel : Int) (pad : Nat) : Option (Op D cap fun _ => enumInit sel pad) :=
  match n : D.node t with
  | some ⟨false, .enum ts _⟩ =>
    match at_ : ts[k]? with
    | some u =>
      if h : D.size t = 1 + pad + D.size u ∧ sel = selector ts.length k then some {
        ins := [u]
        outs := [[t]]
        f := initF t k u
        lim := fun _ => false
        rule := fun hold => rule_init (S := ⟨D, cap, hold⟩) n at_ h.1 h.2
        shape := by
          intro W as vals b bs _ _ _ tys e
          obtain ⟨v, rfl⟩ := one_type tys
          simp only [initF, ite_true, Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          rfl
        total := by
          intro W as vals _ _ _ tys _
          obtain ⟨v, rfl⟩ := one_type tys
          simp [initF] }
      else none
    | none => none
  | _ => none

/-- A match, from its rule. -/
private def matching {sem : ExecSem} {few : ts.length ≤ 2 ^ 30} (n : D.node t = some ⟨nz, .enum ts few⟩)
    {R : Nat → Nat → Prop} (r : Each R ts us) (rule : ∀ hold, Rule ⟨D, cap, hold⟩ sem (matchF t us)) : Op D cap sem where
  ins := [t]
  outs := us.map ([·])
  f := matchF t us
  lim := fun _ => false
  rule := rule
  shape := by
    intro W as vals b bs _ _ _ tys e
    obtain ⟨v, rfl⟩ := one_type tys
    unfold matchF at e
    split at e
    case h_2 => cases e
    split at e
    case isFalse => cases e
    obtain ⟨u, at_, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    simp [at_]
  total := by
    intro W as vals hD _ shown tys _
    subst hD
    obtain ⟨v, rfl⟩ := one_type tys
    obtain ⟨_, one, _⟩ := shown.head
    obtain ⟨k, x, rfl, lt⟩ := one.is_variant n
    simp [matchF, ← r.length, lt]

/-- `enum_match` of one variant. -/
def Op.match1 (D : Decls) (cap t : Nat) (us : List Nat) (n : Nat) : Option (Op D cap fun _ => enumMatchOne n) :=
  match node : D.node t with
  | some ⟨_, .enum [a] _⟩ => do
    let ⟨_, sim, r⟩ ← similar D [a] us
    if h : D.size t = 1 + D.size a ∧ n = D.size a then
      some (matching node r fun hold => rule_match1 (S := ⟨D, cap, hold⟩) sim r node h.1 h.2)
    else none
  | _ => none

/-- `enum_match` of two variants. -/
def Op.match2 (D : Decls) (cap t : Nat) (us : List Nat) (n s s' : Nat) : Option (Op D cap fun _ => enumMatch2 n s s') :=
  match node : D.node t with
  | some ⟨_, .enum [a, a'] _⟩ => do
    let ⟨_, sim, r⟩ ← similar D [a, a'] us
    if h : D.size t = 1 + n ∧ s = D.size a ∧ s' = D.size a' then
      some (matching node r fun hold => by
        rw [h.2.1, h.2.2]
        exact rule_match2 (S := ⟨D, cap, hold⟩) sim r node h.1)
    else none
  | _ => none

/-- `enum_match` of more variants. -/
def Op.matchN (D : Decls) (cap t : Nat) (us : List Nat) (n : Nat) (sizes : List Nat) :
    Option (Op D cap fun _ => enumMatchN n sizes) :=
  match node : D.node t with
  | some ⟨_, .enum ts _⟩ => do
    let ⟨_, sim, r⟩ ← similar D ts us
    if h : 2 < ts.length ∧ D.size t = 1 + n ∧ sizes = ts.map D.size then
      some (matching node r fun hold => rule_matchN (S := ⟨D, cap, hold⟩) sim r node h.1 h.2.1 h.2.2)
    else none
  | _ => none

/-- A match on an enum without variants is never reached. -/
def Op.match0 (D : Decls) (cap t : Nat) : Option (Op D cap fun _ => emptyEnum) :=
  match node : D.node t with
  | some ⟨_, .enum [] _⟩ => some (matching (us := []) (R := Eq) node trivial fun _ _ _ _ _ _ _ b bs e => by
      unfold matchF at e
      split at e
      case h_2 => cases e
      split at e <;> simp at e)
  | _ => none

/-- `enum_match_v2`, whose relation is one of the above. -/
def Op.matchV2 (D : Decls) (cap t : Nat) (us : List Nat) : (sizes : List Nat) →
    Option (Op D cap (enumMatchV2 false sizes).atRun)
  | [] => Op.match0 D cap t
  | [a] => Op.match1 D cap t us a
  | [a, b] => Op.match2 D cap t us (max a b) a b
  | a :: b :: c :: rest => Op.matchN D cap t us ((a :: b :: c :: rest).foldl max 0) (a :: b :: c :: rest)

/-! ## Enums without data -/

/-- An enum of variants without cells, in one cell. -/
def Tags (D : Decls) (t n : Nat) : Prop := ∃ ts few, D.node t = some ⟨false, .enum ts few⟩ ∧ ts.length = n ∧
  D.size t = 1 ∧ ∀ u ∈ ts, D.node u = some ⟨false, .struct []⟩ ∧ D.size u = 0

/-- Decided on the declaration. -/
def isTags (D : Decls) (t n : Nat) : Bool :=
  match D.node t with
  | some ⟨false, .enum ts _⟩ => ts.length == n && D.size t == 1 &&
      ts.all fun u => decide (D.node u = some ⟨false, .struct []⟩) && D.size u == 0
  | _ => false

theorem isTags_sound {n : Nat} (h : isTags D t n = true) : Tags D t n := by
  unfold isTags at h
  split at h
  · next node =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨_, _, node, h.1.1, h.1.2, h.2⟩
  · cases h

/-- Variant `k`. -/
abbrev tag (k : Nat) : AVal := .variant k (.struct [])

theorem Tags.reads {n k : Nat} (h : Tags W.decls t n) : Reads W (tag k) t c ↔ k < n ∧ c = [Felt.ofInt (selector n k)] := by
  obtain ⟨ts, few, node, rfl, size, all⟩ := h
  rw [Reads.variant_iff node]
  constructor
  · rintro ⟨_, _, u, g, at_, rfl, r⟩
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp at_
    have := all _ (List.getElem_mem lt)
    have len := r.length
    rw [this.2] at len
    rw [List.length_eq_zero_iff.mp len, size]
    exact ⟨lt, by simp⟩
  · rintro ⟨lt, rfl⟩
    have := all _ (List.getElem_mem lt)
    exact ⟨size.symm, by simp, ts[k], [], by simp [lt], by simp [size],
      (Reads.struct_iff this.1).mpr ⟨this.2.symm, by simp, [], rfl, .nil⟩⟩

theorem Tags.form {n : Nat} (h : Tags W.decls t n) (r : Reads W v t c) : ∃ k, v = tag k := by
  obtain ⟨ts, few, node, rfl, size, all⟩ := h
  obtain ⟨k, x, rfl, lt⟩ := r.is_variant node
  obtain ⟨_, _, u, g, at_, _, r⟩ := (Reads.variant_iff node).mp r
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  obtain ⟨vs, rfl, len⟩ := r.is_struct (all _ (List.getElem_mem _)).1
  cases List.length_eq_zero_iff.mp len
  exact ⟨k, rfl⟩

/-- The truth value of a variant. -/
def truth (k : Nat) : Bool := k == 1

/-- The variant of a truth value. -/
def ofTruth (b : Bool) : Nat := if b then 1 else 0

private theorem bool_reads {k : Nat} (h : Tags W.decls t 2) (r : Reads W (tag k) t c) : c = [bit (truth k)] := by
  obtain ⟨lt, rfl⟩ := h.reads.mp r
  match k, lt with
  | 0, _ => rfl
  | 1, _ => rfl

private theorem bool_shows (h : Tags W.decls t 2) (b : Bool) : Reads W (tag (ofTruth b)) t [bit b] :=
  h.reads.mpr (by cases b <;> decide)

private theorem bit_inj : ∀ {a b : Bool}, bit a = bit b → a = b := by decide

/-- `bool_not_impl`. -/
def notF (t : Nat) : Step
  | [(_, .variant k _)] => some (0, [(t, tag (ofTruth (!truth k)))])
  | _ => none

/-- `bool_and_impl`, `bool_or_impl`, `bool_xor_impl`. -/
def boolF (op : BoolOp) (t : Nat) : Step
  | [(_, .variant k _), (_, .variant j _)] => some (0, [(t, tag (ofTruth (op.fn (truth k) (truth j))))])
  | _ => none

private theorem not_total {as : List TVal} {vals : List Value} (h : Tags W.decls t 2) (shown : Carries W as vals)
    (tys : as.map Prod.fst = [t]) : ∃ k, as = [(t, tag k)] ∧ vals = [[bit (truth k)]] := by
  obtain ⟨v, rfl⟩ := one_type tys
  obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
  cases rest.nil_left
  obtain ⟨k, rfl⟩ := h.form one
  exact ⟨k, rfl, by rw [bool_reads h one]⟩

private theorem bool_total {as : List TVal} {vals : List Value} (h : Tags W.decls t 2) (shown : Carries W as vals)
    (tys : as.map Prod.fst = [t, t]) :
    ∃ k j, as = [(t, tag k), (t, tag j)] ∧ vals = [[bit (truth k)], [bit (truth j)]] := by
  obtain ⟨v, x, rfl⟩ := two_types tys
  obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
  obtain ⟨g', _, rfl, two, rest⟩ := rest.cons_left
  cases rest.nil_left
  obtain ⟨k, rfl⟩ := h.form one
  obtain ⟨j, rfl⟩ := h.form two
  exact ⟨k, j, rfl, by rw [bool_reads h one, bool_reads h two]⟩

/-- Check the types before the step. -/
def guardF (ts : List Nat) (f : Step) : Step := fun as => if as.map Prod.fst = ts then f as else none

/-- `bool_not_impl`. -/
def Op.not (D : Decls) (cap t : Nat) : Option (Op D cap fun _ => boolNot) :=
  if h : isTags D t 2 = true then some {
    ins := [t]
    outs := [[t]]
    f := guardF [t] (notF t)
    lim := fun _ => false
    rule := by
      intro hold H start ok vals as shown b bs e
      unfold guardF at e
      split at e
      case isFalse => cases e
      next tys =>
      have h : Tags (Frame.view ⟨D, cap, hold⟩ start H).decls t 2 := isTags_sound h
      obtain ⟨k, rfl, rfl⟩ := not_total h shown tys
      cases e
      refine ⟨⟨_, rfl⟩, ?_⟩
      rintro b' outs ⟨rfl, x, eq, rfl⟩
      simp only [List.cons.injEq, and_true] at eq
      cases bit_inj eq
      exact ⟨rfl, Carries.cons_iff.mpr ⟨bool_shows h _, .nil⟩⟩
    shape := by
      intro W as vals b bs hD _ shown tys e
      subst hD
      obtain ⟨k, rfl, rfl⟩ := not_total (isTags_sound h) shown tys
      simp only [guardF, List.map_cons, List.map_nil, ite_true, notF, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rfl
    total := by
      intro W as vals hD _ shown tys _
      subst hD
      obtain ⟨k, rfl, rfl⟩ := not_total (isTags_sound h) shown tys
      simp [guardF, notF] }
  else none

/-- `bool_and_impl`, `bool_or_impl`, `bool_xor_impl`. -/
def Op.bool (D : Decls) (cap t : Nat) (op : BoolOp) : Option (Op D cap fun _ => boolBinary op) :=
  if h : isTags D t 2 = true then some {
    ins := [t, t]
    outs := [[t]]
    f := guardF [t, t] (boolF op t)
    lim := fun _ => false
    rule := by
      intro hold H start ok vals as shown b bs e
      unfold guardF at e
      split at e
      case isFalse => cases e
      next tys =>
      have h : Tags (Frame.view ⟨D, cap, hold⟩ start H).decls t 2 := isTags_sound h
      obtain ⟨k, j, rfl, rfl⟩ := bool_total h shown tys
      cases e
      refine ⟨⟨_, _, rfl⟩, ?_⟩
      rintro b' outs ⟨rfl, x, y, eq, rfl⟩
      simp only [List.cons.injEq, and_true] at eq
      cases bit_inj eq.1
      cases bit_inj eq.2
      exact ⟨rfl, Carries.cons_iff.mpr ⟨bool_shows h _, .nil⟩⟩
    shape := by
      intro W as vals b bs hD _ shown tys e
      subst hD
      obtain ⟨k, j, rfl, rfl⟩ := bool_total (isTags_sound h) shown tys
      simp only [guardF, List.map_cons, List.map_nil, ite_true, boolF, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rfl
    total := by
      intro W as vals hD _ shown tys _
      subst hD
      obtain ⟨k, j, rfl, rfl⟩ := bool_total (isTags_sound h) shown tys
      simp [guardF, boolF] }
  else none

/-- `bool_to_felt252`: zero or one. -/
def bitF (u : Nat) : Step
  | [(_, .variant k _)] => some (0, [(u, .num (if truth k then 1 else 0))])
  | _ => none

/-- `bool_to_felt252`. -/
def Op.bit (D : Decls) (cap t u : Nat) : Option (Op D cap fun _ => passthrough) :=
  if h : isTags D t 2 = true ∧ cellOf D u = some (0, (PRIME : Int)) then some {
    ins := [t]
    outs := [[u]]
    f := guardF [t] (bitF u)
    lim := fun _ => false
    rule := by
      intro hold H start ok vals as shown b bs e
      unfold guardF at e
      split at e
      case isFalse => cases e
      next tys =>
      have tags : Tags (Frame.view ⟨D, cap, hold⟩ start H).decls t 2 := isTags_sound h.1
      obtain ⟨k, rfl, rfl⟩ := not_total tags shown tys
      cases e
      refine ⟨trivial, ?_⟩
      rintro b' outs ⟨rfl, rfl⟩
      have cell := h.2
      unfold cellOf at cell
      split at cell
      case h_2 => cases cell
      next node =>
      split at cell <;> cases cell
      next size _ =>
      refine ⟨rfl, Carries.cons_iff.mpr ⟨(Reads.num_iff (W := Frame.view ⟨D, cap, hold⟩ start H) node).mpr
        ⟨size.symm, by simp, ?_⟩, .nil⟩⟩
      cases truth k <;> decide
    shape := by
      intro W as vals b bs hD _ shown tys e
      subst hD
      obtain ⟨k, rfl, rfl⟩ := not_total (isTags_sound h.1) shown tys
      simp only [guardF, List.map_cons, List.map_nil, ite_true, bitF, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rfl
    total := by
      intro W as vals hD _ shown tys _
      subst hD
      obtain ⟨k, rfl, rfl⟩ := not_total (isTags_sound h.1) shown tys
      simp [guardF, bitF] }
  else none

/-- `enum_from_bounded_int`: the variant with this index. -/
def indexF (u : Nat) : Step
  | [(_, .num x)] => some (0, [(u, tag x.toNat)])
  | _ => none

/-- `enum_from_bounded_int`, for the `n` values from zero on. -/
def Op.index (D : Decls) (cap t u n : Nat) : Option (Op D cap fun _ => indexEnum n) :=
  if h : isTags D u n = true ∧ cellOf D t = some (0, (n : Int)) ∧ n ≤ 2 ^ 30 then some {
    ins := [t]
    outs := [[u]]
    f := guardF [t] (indexF u)
    lim := fun _ => false
    rule := by
      intro hold H start ok vals as shown b bs e
      unfold guardF at e
      split at e
      case isFalse => cases e
      next tys =>
      have tags : Tags (Frame.view ⟨D, cap, hold⟩ start H).decls u n := isTags_sound h.1
      obtain ⟨v, rfl⟩ := one_type tys
      obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
      cases rest.nil_left
      have cell := h.2.1
      unfold cellOf at cell
      split at cell
      case h_2 => cases cell
      next node =>
      split at cell <;> cases cell
      obtain ⟨x, rfl⟩ := one.is_num (W := Frame.view ⟨D, cap, hold⟩ start H) node
      obtain ⟨_, _, rfl, low, high⟩ := (Reads.num_iff (W := Frame.view ⟨D, cap, hold⟩ start H) node).mp one
      cases e
      have value : (Felt.ofInt x).val = x.toNat := by
        have := val_int low (by have := prime_big; omega)
        omega
      refine ⟨⟨_, rfl, by omega⟩, ?_⟩
      rintro b' outs ⟨rfl, _, ⟨⟩, rfl⟩
      refine ⟨rfl, Carries.cons_iff.mpr ⟨tags.reads.mpr ⟨by omega, ?_⟩, .nil⟩⟩
      unfold selector
      split
      · rw [show ((x.toNat : Nat) : Int) = x by omega]
      · rw [value]
    shape := by
      intro W as vals b bs hD _ shown tys e
      obtain ⟨v, rfl⟩ := one_type tys
      simp only [guardF, List.map_cons, List.map_nil, ite_true, indexF] at e
      split at e <;> cases e
      rfl
    total := by
      intro W as vals hD _ shown tys _
      subst hD
      obtain ⟨v, rfl⟩ := one_type tys
      obtain ⟨_, one, _⟩ := shown.head
      have cell := h.2.1
      unfold cellOf at cell
      split at cell
      case h_2 => cases cell
      next node =>
      obtain ⟨x, rfl⟩ := one.is_num node
      simp [guardF, indexF] }
  else none

/-! ## Boxes and nullable pointers -/

/-- `into_box`, `local_into_box`, with the box at type `u`. -/
def Op.box (D : Decls) (cap t u n : Nat) : Option (Op D cap (intoBox n).atRun) :=
  if h : D.node u = some ⟨false, .box t⟩ ∧ D.size u = 1 ∧ n = D.size t then some {
    ins := [t]
    outs := [[u]]
    f := boxF t u
    lim := fun _ => false
    rule := fun hold => rule_box (S := ⟨D, cap, hold⟩) h.1 h.2.1 h.2.2
    shape := by
      intro W as vals b bs _ _ _ tys e
      obtain ⟨v, rfl⟩ := one_type tys
      simp only [boxF, ite_true, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rfl
    total := by
      intro W as vals _ _ _ tys _
      obtain ⟨v, rfl⟩ := one_type tys
      simp [boxF] }
  else none

/-- `unbox`. -/
def Op.unbox (D : Decls) (cap u t n : Nat) : Option (Op D cap (Sierra.unbox n).atRun) :=
  match node : D.node u with
  | some ⟨_, .box w⟩ => do
    let ⟨_, sim, r⟩ ← similar D [w] [t]
    if h : n = D.size w then some {
      ins := [u]
      outs := [[t]]
      f := unboxF u t
      lim := fun _ => false
      rule := fun hold => rule_unbox (S := ⟨D, cap, hold⟩) sim r.1 node h
      shape := by
        intro W as vals b bs _ _ _ tys e
        obtain ⟨v, rfl⟩ := one_type tys
        unfold unboxF at e
        split at e
        case h_2 => cases e
        split at e <;> cases e
        rfl
      total := by
        intro W as vals hD _ shown tys _
        subst hD
        obtain ⟨v, rfl⟩ := one_type tys
        obtain ⟨_, one, _⟩ := shown.head
        obtain ⟨x, rfl⟩ := one.is_box node
        simp [unboxF] }
    else none
  | _ => none

/-- `match_nullable`: null, or the box, at type `b`. -/
def nullF (t b : Nat) : Step
  | [(s, .null)] => if s = t then some (0, []) else none
  | [(s, .full v)] => if s = t then some (1, [(b, .box v)]) else none
  | _ => none

/-- `match_nullable`. -/
def Op.nullable (D : Decls) (cap t b : Nat) : Option (Op D cap fun _ => felt252IsZero) :=
  match node : D.node t with
  | some ⟨_, .nullable u⟩ =>
    if h : D.node b = some ⟨false, .box u⟩ ∧ D.size b = 1 then some {
      ins := [t]
      outs := [[], [b]]
      f := nullF t b
      lim := fun _ => false
      rule := by
        intro hold H start ok vals as shown br bs e
        unfold nullF at e
        split at e
        · split at e <;> cases e
          next same =>
          subst same
          obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
          cases rest.nil_left
          simp only [Reads] at one
          obtain ⟨_, _, _, _, _, rfl⟩ := one
          refine ⟨⟨_, rfl⟩, ?_⟩
          rintro b' outs ⟨_, ⟨⟩, ⟨rfl, _, rfl⟩ | ⟨_, no, _⟩⟩
          · exact ⟨rfl, .nil⟩
          · exact absurd rfl no
        · split at e <;> cases e
          next same =>
          subst same
          obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
          cases rest.nil_left
          simp only [Reads] at one
          obtain ⟨_, _, a, g, n, _, _, rfl, ne, cells, one⟩ := one
          cases node.symm.trans n
          refine ⟨⟨_, rfl⟩, ?_⟩
          rintro b' outs ⟨_, ⟨⟩, ⟨_, zero, _⟩ | ⟨rfl, _, rfl⟩⟩
          · exact absurd zero ne
          · exact ⟨rfl, Carries.cons_iff.mpr ⟨(Reads.box_iff (W := Frame.view ⟨D, cap, hold⟩ start H) h.1).mpr
              ⟨h.2.symm, by simp, a, g, rfl, cells, one⟩, .nil⟩⟩
        · cases e
      shape := by
        intro W as vals br bs _ _ _ tys e
        obtain ⟨v, rfl⟩ := one_type tys
        unfold nullF at e
        split at e
        · split at e <;> cases e; rfl
        · split at e <;> cases e; rfl
        · cases e
      total := by
        intro W as vals hD _ shown tys _
        subst hD
        obtain ⟨v, rfl⟩ := one_type tys
        obtain ⟨_, one, _⟩ := shown.head
        rcases one.is_nullable node with rfl | ⟨x, rfl⟩ <;> simp [nullF] }
    else none
  | _ => none

/-! ## Arrays -/

/-- `array_append`. -/
def appendLim (cap n : Nat) : List TVal → Bool
  | [(_, .arr vs), _] => cap < (vs.length + 1) * n
  | _ => false

/-- `array_append`, in the recorded meaning. -/
def Op.append (D : Decls) (cap t : Nat) : Option (Op D cap (recordSem fun _ => arrayAppend)) :=
  match node : D.node t with
  | some ⟨false, .arr u⟩ => some {
      ins := [t, u]
      outs := [[t]]
      f := appendF cap (D.size u) t u
      lim := appendLim cap (D.size u)
      rule := fun hold => rule_append (S := ⟨D, cap, hold⟩) node rfl
      shape := by
        intro W as vals b bs _ _ _ tys e
        unfold appendF at e
        split at e
        case h_2 => cases e
        split at e <;> cases e
        rfl
      total := by
        intro W as vals hD _ shown tys lim
        subst hD
        obtain ⟨v, x, rfl⟩ := two_types tys
        obtain ⟨_, one, _⟩ := shown.head
        obtain ⟨vs, rfl⟩ := one.is_arr node
        simp only [appendLim, decide_eq_false_iff_not, Nat.not_lt] at lim
        simp [appendF, lim] }
  | _ => none

/-- `array_pop_front` and its variants, with the box at type `b`. -/
def Op.pop (D : Decls) (cap t b n : Nat) (consume : Bool) (field : cap < PRIME) :
    Option (Op D cap fun _ => arrayPopFront n consume) :=
  match node : D.node t with
  | some ⟨false, .arr u⟩ =>
    match box : D.node b with
    | some ⟨false, .box w⟩ => do
      let ⟨_, sim, r⟩ ← similar D [u] [w]
      if h : D.size t = 2 ∧ D.size b = 1 ∧ n = D.size u then some {
        ins := [t]
        outs := [[t, b], if consume then [] else [t]]
        f := popF consume t b
        lim := fun _ => false
        rule := fun hold => rule_pop (S := ⟨D, cap, hold⟩) field sim r.1 node h.1 box h.2.1 h.2.2
        shape := by
          intro W as vals br bs _ _ _ tys e
          obtain ⟨v, rfl⟩ := one_type tys
          unfold popF at e
          split at e
          case h_2 => cases e
          split at e
          case isFalse => cases e
          split at e <;> cases e
          · cases consume <;> rfl
          · rfl
        total := by
          intro W as vals hD _ shown tys _
          subst hD
          obtain ⟨v, rfl⟩ := one_type tys
          obtain ⟨_, one, _⟩ := shown.head
          obtain ⟨vs, rfl⟩ := one.is_arr node
          cases vs <;> simp [popF] }
      else none
    | _ => none
  | _ => none

/-- `array_snapshot_pop_back`. -/
def backF (t b : Nat) : Step
  | [(s, .arr vs)] => if s = t then
      match vs.getLast? with
      | none => some (1, [(t, .arr [])])
      | some v => some (0, [(t, .arr vs.dropLast), (b, .box v)])
    else none
  | _ => none

/-- `array_snapshot_pop_back`. The box points into the array. -/
theorem rule_back {n b : Nat} {R : Nat → Nat → Prop} (field : S.cap < PRIME) (sim : Similar S.decls R) (r : R u w)
    (node : S.decls.node t = some ⟨false, .arr u⟩) (size : S.decls.size t = 2)
    (box : S.decls.node b = some ⟨false, .box w⟩) (one_cell : S.decls.size b = 1) (width : n = S.decls.size u) :
    Rule S (fun _ => arrayPopBack n) (backF t b) := by
  intro H start ok vals as shown br bs e
  unfold backF at e
  split at e
  case h_2 => cases e
  next s vs =>
  split at e
  case isFalse => cases e
  next same =>
  subst same
  obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
  cases rest.nil_left
  obtain ⟨_, _, p, q, gs, rfl, pos, cells, le, all⟩ := (Reads.arr_iff node).mp one
  change 0 < S.decls.size u at pos
  change Holds H.heap (S.decls.size u) p q gs at cells
  change gs.length * S.decls.size u ≤ S.cap at le
  subst width
  refine ⟨⟨p, q, rfl⟩, fun b' outs rel => ?_⟩
  rcases cells.popBack pos (Nat.lt_of_le_of_lt le field) rel with
    ⟨rfl, x, front, q', p', rfl, rfl, held, read⟩ | ⟨rfl, rfl, rfl⟩
  · have count : vs.length = front.length + 1 := by simpa using all.lengths.1
    obtain ⟨init, v, rfl⟩ : ∃ init v, vs = init ++ [v] := by
      have ne : vs ≠ [] := by rintro rfl; simp at count
      exact ⟨_, _, (List.dropLast_concat_getLast ne).symm⟩
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq, Prod.mk.injEq,
      List.dropLast_concat] at e
    obtain ⟨rfl, rfl⟩ := e
    have count : init.length = front.length := by simpa using count
    have each := (shown_uniform.mp all).2
    have last := each init.length (by simp) (by simp [count])
    simp only [List.getElem_concat_length, count] at last
    refine ⟨rfl, Carries.cons_iff.mpr ⟨(Reads.arr_iff node).mpr ⟨size.symm, by simp, p, q', front, rfl, pos, held,
      Nat.le_trans (Nat.mul_le_mul_right _ (by simp)) le, shown_uniform.mpr ⟨count, fun i h h' => ?_⟩⟩,
      Carries.cons_iff.mpr ⟨(Reads.box_iff box).mpr ⟨one_cell.symm, by simp, p', x, rfl, ?_, ?_⟩, .nil⟩⟩⟩
    · have := each i (by simp; omega) (by simp; omega)
      simpa only [List.getElem_append_left h, List.getElem_append_left h'] using this
    · exact (show S.decls.size u = S.decls.size w from (sim _ _ r).1) ▸ read
    · exact Reads.similar sim r (by simpa using last)
  · have : vs = [] := by simpa using all.lengths.1
    subst this
    cases e
    exact ⟨rfl, Carries.cons_iff.mpr ⟨one, .nil⟩⟩

/-- `array_snapshot_pop_back`. -/
def Op.back (D : Decls) (cap t b n : Nat) (field : cap < PRIME) : Option (Op D cap fun _ => arrayPopBack n) :=
  match node : D.node t with
  | some ⟨false, .arr u⟩ =>
    match box : D.node b with
    | some ⟨false, .box w⟩ => do
      let ⟨_, sim, r⟩ ← similar D [u] [w]
      if h : D.size t = 2 ∧ D.size b = 1 ∧ n = D.size u then some {
        ins := [t]
        outs := [[t, b], [t]]
        f := backF t b
        lim := fun _ => false
        rule := fun hold => rule_back (S := ⟨D, cap, hold⟩) field sim r.1 node h.1 box h.2.1 h.2.2
        shape := by
          intro W as vals br bs _ _ _ tys e
          obtain ⟨v, rfl⟩ := one_type tys
          unfold backF at e
          split at e
          case h_2 => cases e
          split at e
          case isFalse => cases e
          split at e <;> cases e <;> rfl
        total := by
          intro W as vals hD _ shown tys _
          subst hD
          obtain ⟨v, rfl⟩ := one_type tys
          obtain ⟨_, one, _⟩ := shown.head
          obtain ⟨vs, rfl⟩ := one.is_arr node
          simp only [backF, ite_true]
          split <;> rfl }
      else none
    | _ => none
  | _ => none

/-- `array_len` counts in 32 bits. -/
def lenLim : List TVal → Bool
  | [(_, .arr vs)] => 2 ^ 32 ≤ vs.length
  | _ => false

/-- `array_len`, with the result at type `i`. -/
def Op.len (D : Decls) (cap t i n : Nat) (field : cap < PRIME) : Option (Op D cap fun _ => arrayLength n) :=
  match node : D.node t with
  | some ⟨false, .arr u⟩ =>
    if h : n = D.size u ∧ n < PRIME ∧ D.node i = some ⟨false, .num 0 (2 ^ 32) (by decide)⟩ ∧ D.size i = 1 then some {
      ins := [t]
      outs := [[i]]
      f := lenF t i
      lim := lenLim
      rule := fun hold => rule_len (S := ⟨D, cap, hold⟩) field node h.1 h.2.1 h.2.2.1 h.2.2.2
      shape := by
        intro W as vals b bs _ _ _ tys e
        unfold lenF at e
        split at e
        case h_2 => cases e
        split at e <;> cases e
        rfl
      total := by
        intro W as vals hD _ shown tys lim
        subst hD
        obtain ⟨v, rfl⟩ := one_type tys
        obtain ⟨_, one, _⟩ := shown.head
        obtain ⟨vs, rfl⟩ := one.is_arr node
        simp only [lenLim, decide_eq_false_iff_not, Nat.not_le] at lim
        simp only [lenF, true_and, lim, ite_true, Option.isSome_some] }
    else none
  | _ => none

/-- `array_get`, with the box at type `b`. -/
def Op.get (D : Decls) (cap r t i b n : Nat) (field : cap < 2 ^ 128) : Option (Op D cap fun _ => arrayGet n) :=
  match node : D.node t with
  | some ⟨false, .arr u⟩ =>
    match box : D.node b with
    | some ⟨false, .box w⟩ => do
      let ⟨_, sim, s⟩ ← similar D [u] [w]
      if h : Cursor D r ∧ D.node i = some ⟨false, .num 0 (2 ^ 32) (by decide)⟩ ∧ D.size b = 1 ∧ n = D.size u ∧ n ≤ 2 ^ 95
      then some {
        ins := [r, t, i]
        outs := [[r, b], [r]]
        f := getF cap r t i b
        lim := stepLim cap
        rule := fun hold => rule_get (S := ⟨D, cap, hold⟩) field sim s.1 h.1.1 node h.2.1 box h.2.2.1 h.2.2.2.1 h.2.2.2.2
        shape := by
          intro W as vals br bs _ _ _ tys e
          unfold getF at e
          split at e
          case h_2 => cases e
          split at e
          case isFalse => cases e
          split at e <;> cases e <;> rfl
        total := by
          intro W as vals hD _ shown tys lim
          subst hD
          match as, tys with
          | [(_, v), (_, v'), (_, v'')], tys =>
            cases tys
            obtain ⟨_, one, _, rest⟩ := shown.head
            obtain ⟨_, two, _, rest⟩ := rest.head
            obtain ⟨_, three, _⟩ := rest.head
            obtain ⟨k, rfl⟩ := one.is_used h.1.1
            obtain ⟨vs, rfl⟩ := two.is_arr node
            obtain ⟨x, rfl⟩ := three.is_num h.2.1
            have lim := stepLim_false lim
            simp only [getF, lim, and_self, ite_true]
            split <;> rfl }
      else none
    | _ => none
  | _ => none

/-- `array_slice`: the elements from an index on, if there are enough. -/
def sliceF (cap r t i : Nat) : Step
  | [(s, .used k), (s', .arr vs), (s'', .num x), (s₃, .num y)] =>
    if s = r ∧ s' = t ∧ s'' = i ∧ s₃ = i ∧ k + 1 ≤ cap then
      if x.toNat + y.toNat ≤ vs.length then
        some (0, [(r, .used (k + 1)), (t, .arr ((vs.drop x.toNat).take y.toNat))])
      else some (1, [(r, .used (k + 1))])
    else none
  | _ => none

/-- `array_slice`. -/
theorem rule_slice {n r i : Nat} {fits : (2 : Int) ^ 32 - 0 ≤ PRIME} (field : S.cap < 2 ^ 128)
    (cursor : S.decls.node r = some ⟨false, .cursor⟩) (node : S.decls.node t = some ⟨false, .arr u⟩)
    (size : S.decls.size t = 2) (index : S.decls.node i = some ⟨false, .num 0 (2 ^ 32) fits⟩)
    (width : n = S.decls.size u) (narrow : n ≤ 2 ^ 94) : Rule S (fun _ => arraySlice n) (sliceF S.cap r t i) := by
  intro H start ok vals as shown br bs e
  unfold sliceF at e
  split at e
  case h_2 => cases e
  next s k s' vs s'' x s₃ y =>
  split at e
  case isFalse => cases e
  next same =>
  obtain ⟨rfl, rfl, rfl, rfl, small⟩ := same
  obtain ⟨g, _, rfl, one, rest⟩ := shown.cons_left
  obtain ⟨g', _, rfl, two, rest⟩ := rest.cons_left
  obtain ⟨g'', _, rfl, three, rest⟩ := rest.cons_left
  obtain ⟨g₃, _, rfl, four, rest⟩ := rest.cons_left
  cases rest.nil_left
  obtain ⟨c, rfl, next⟩ := advance_by (W := S.view start H) cursor one small
  obtain ⟨_, _, p, q, gs, rfl, pos, cells, le, all⟩ := (Reads.arr_iff node).mp two
  obtain ⟨_, _, rfl, low, high⟩ := (Reads.num_iff index).mp three
  obtain ⟨_, _, rfl, low', high'⟩ := (Reads.num_iff index).mp four
  change 0 < S.decls.size u at pos
  change Holds H.heap (S.decls.size u) p q gs at cells
  change gs.length * S.decls.size u ≤ S.cap at le
  subst width
  have big := prime_big
  have vx : (Felt.ofInt x).val = x.toNat := by have := val_int low (by omega); omega
  have vy : (Felt.ofInt y).val = y.toNat := by have := val_int low' (by omega); omega
  have count : vs.length = gs.length := by simpa using all.lengths.1
  have offset : ((Felt.ofInt x).val + (Felt.ofInt y).val) * S.decls.size u < 2 ^ 128 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ narrow)
      (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show _ < 2 ^ 33 by omega) (by decide)) (by decide))
  refine ⟨⟨c, p, q, _, _, rfl, by omega, by omega⟩, fun b' outs rel => ?_⟩
  have advance : ∀ rc' : Felt, (∃ rest, outs = [rc'] :: rest) → rc' = c + Felt.ofNat' 1 := by
    rintro rc' ⟨rest, rfl⟩
    obtain ⟨_, _, _, _, _, same, h⟩ := rel
    simp only [List.cons.injEq, and_true] at same
    obtain ⟨rfl, _⟩ := same
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> (simp only [List.cons.injEq, and_true] at h; first | exact h.1 | exact h)
  rcases cells.slice (Nat.lt_of_le_of_lt le field) offset pos rel with
    ⟨rfl, inside, rc', a', b, rfl, held⟩ | ⟨rfl, outside, rc', rfl⟩
  · rw [ite_eq_left (by omega)] at e
    cases e
    rw [advance rc' ⟨_, rfl⟩]
    rw [vx, vy] at held
    refine ⟨rfl, Carries.cons_iff.mpr ⟨next, Carries.cons_iff.mpr ⟨(Reads.arr_iff node).mpr ⟨size.symm, by simp, a', b, _,
      rfl, pos, held, ?_, ?_⟩, .nil⟩⟩⟩
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (by simp; omega)) le
    · have each := (shown_uniform.mp all).2
      refine shown_uniform.mpr ⟨by simp [count], fun j h h' => ?_⟩
      simp only [List.getElem_take, List.getElem_drop]
      exact each _ _ _
  · rw [ite_eq_right (by omega)] at e
    cases e
    rw [advance rc' ⟨_, rfl⟩]
    exact ⟨rfl, Carries.cons_iff.mpr ⟨next, .nil⟩⟩

/-- `array_slice`. -/
def Op.slice (D : Decls) (cap r t i n : Nat) (field : cap < 2 ^ 128) : Option (Op D cap fun _ => arraySlice n) :=
  match node : D.node t with
  | some ⟨false, .arr u⟩ =>
    if h : Cursor D r ∧ D.size t = 2 ∧ D.node i = some ⟨false, .num 0 (2 ^ 32) (by decide)⟩ ∧ n = D.size u ∧ n ≤ 2 ^ 94
    then some {
      ins := [r, t, i, i]
      outs := [[r, t], [r]]
      f := sliceF cap r t i
      lim := stepLim cap
      rule := fun hold => rule_slice (S := ⟨D, cap, hold⟩) field h.1.1 node h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      shape := by
        intro W as vals br bs _ _ _ tys e
        unfold sliceF at e
        split at e
        case h_2 => cases e
        split at e
        case isFalse => cases e
        split at e <;> cases e <;> rfl
      total := by
        intro W as vals hD _ shown tys lim
        subst hD
        match as, tys with
        | [(_, v), (_, v'), (_, v''), (_, v₃)], tys =>
          cases tys
          obtain ⟨_, one, _, rest⟩ := shown.head
          obtain ⟨_, two, _, rest⟩ := rest.head
          obtain ⟨_, three, _, rest⟩ := rest.head
          obtain ⟨_, four, _⟩ := rest.head
          obtain ⟨k, rfl⟩ := one.is_used h.1.1
          obtain ⟨vs, rfl⟩ := two.is_arr node
          obtain ⟨x, rfl⟩ := three.is_num h.2.2.1
          obtain ⟨y, rfl⟩ := four.is_num h.2.2.1
          have lim := stepLim_false lim
          simp only [sliceF, lim, and_self, ite_true]
          split <;> rfl }
    else none
  | _ => none

end HairyCairoSpec.Refine.Contents
