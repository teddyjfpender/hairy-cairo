import HairyCairoSpec.Gas.Arena
import HairyCairoSpec.Sierra.Libfuncs.EnumV2
import HairyCairoSpec.Sierra.Libfuncs.Array
import HairyCairoSpec.Sierra.Libfuncs.Locals

/-! # Where dictionary credit lives

`Gas.Ledger` takes the credit held at a state as an abstract function. This module gives the one
the checker uses: a list of *atoms*, each naming a variable and the cell of its value that holds a
dictionary pointer (`Item`), possibly guarded by other cells of the same value (a dictionary
inside one variant of an enum exists only when the selector says so). The credit of a state is the
sum of `φ` over the pointers named (`envVal`); `φ` is `Arena.credit` in the composition, but
nothing here depends on that.

* `credits_of`, `callCredit_of`, `retCredit_of`: the ledger's credit conditions follow from list
  conditions on the atoms before and after a statement, given that the atoms among the results are
  worth at most the atoms among the arguments (`slotVal`).
* `Item.back*`: for each relation that moves values (`identity`, `storeLocal`, `structConstruct`,
  `structDeconstruct`, `enumInit`, `enumMatch2`), the argument atom a result atom came from, with
  the proof that it is worth at least as much. An atom guarded by a selector the relation did not
  write is worth nothing.
* `Widths`: known cell counts of values, needed to locate a dictionary behind other members in
  `structConstruct` (its relation concatenates its arguments without stating their sizes).
-/

namespace HairyCairoSpec.Gas

open HairyCairoSpec.Refine
open HairyCairoSpec.Sierra hiding Value

/-! ## Atoms and their value -/

/-- A cell of a value, present when the guard cells hold the guard constants. -/
structure Item where
  /-- Cells (by index) and what they must hold. -/
  guards : List (Nat × Felt)
  /-- The cell holding the pointer. -/
  cell : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A variable (or an argument or result slot) and a cell of its value. -/
abbrev Atom := Nat × Item

/-- The value's cells satisfy the guards. -/
def Item.present (it : Item) (v : Value) : Bool := it.guards.all fun g => v[g.1]? == some g.2

/-- `φ` of the pointer, or `0` when the value, the guards or the cell are missing. -/
def Item.val (φ : Felt → Nat) (it : Item) : Option Value → Int
  | some v => if it.present v then ((v[it.cell]?).map fun d => (φ d : Int)).getD 0 else 0
  | none => 0

theorem Item.val_nonneg {φ : Felt → Nat} (it : Item) (v : Option Value) : 0 ≤ it.val φ v := by
  unfold Item.val
  split
  · split
    · rename_i w _
      cases w[it.cell]? <;> simp
    · exact Int.le_refl _
  · exact Int.le_refl _

/-- Sum over a list. -/
def sumBy {α : Type} (f : α → Int) (l : List α) : Int := (l.map f).sum

section Sums

variable {α : Type} {f g : α → Int}

@[simp] theorem sumBy_nil : sumBy f [] = 0 := rfl

@[simp] theorem sumBy_cons {a : α} {l : List α} : sumBy f (a :: l) = f a + sumBy f l := by
  simp [sumBy]

theorem sumBy_nonneg (pos : ∀ a, 0 ≤ f a) (l : List α) : 0 ≤ sumBy f l := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih => have := pos a; simp only [sumBy_cons]; omega

theorem sumBy_congr {l : List α} (h : ∀ a ∈ l, f a = g a) : sumBy f l = sumBy g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumBy_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem sumBy_map {β : Type} {h : β → α} {l : List β} : sumBy f (l.map h) = sumBy (f ∘ h) l := by
  simp [sumBy]

theorem sumBy_filter (p : α → Bool) (l : List α) :
    sumBy f l = sumBy f (l.filter p) + sumBy f (l.filter fun a => !p a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp only [List.filter_cons, h, sumBy_cons, ih, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] <;> omega

variable [DecidableEq α]

theorem sumBy_erase {a : α} {l : List α} (mem : a ∈ l) : sumBy f l = f a + sumBy f (l.erase a) := by
  induction l with
  | nil => cases mem
  | cons b l ih =>
    by_cases e : b = a
    · subst e; simp
    · have := ih ((List.mem_cons.mp mem).resolve_left fun (h : a = b) => e h.symm)
      rw [List.erase_cons_tail (by simpa using e)]
      simp only [sumBy_cons, this]
      omega

/-- Distinct members of a list sum to at most the list. -/
theorem sumBy_subset (pos : ∀ a, 0 ≤ f a) {l m : List α} (nd : l.Nodup) (sub : ∀ a ∈ l, a ∈ m) :
    sumBy f l ≤ sumBy f m := by
  induction l generalizing m with
  | nil => exact sumBy_nonneg pos m
  | cons a l ih =>
    obtain ⟨na, nd⟩ := List.nodup_cons.mp nd
    have := ih (m := m.erase a) nd fun b hb =>
      (List.mem_erase_of_ne (fun (e : b = a) => na (e ▸ hb))).mpr (sub b (List.mem_cons_of_mem _ hb))
    rw [sumBy_erase (sub a List.mem_cons_self), sumBy_cons]
    omega

end Sums

/-- The credit of atoms naming slots of a value list. -/
def slotVal (φ : Felt → Nat) (l : List Atom) (vs : List Value) : Int :=
  sumBy (fun a => a.2.val φ vs[a.1]?) l

/-- The credit of atoms naming variables. -/
def envVal (φ : Felt → Nat) (l : List Atom) (V : Env Value) : Int :=
  sumBy (fun a => a.2.val φ (V.find? a.1)) l

theorem slotVal_nonneg {φ : Felt → Nat} {l : List Atom} {vs : List Value} : 0 ≤ slotVal φ l vs :=
  sumBy_nonneg (fun a => a.2.val_nonneg _) l

theorem envVal_nonneg {φ : Felt → Nat} {l : List Atom} {V : Env Value} : 0 ≤ envVal φ l V :=
  sumBy_nonneg (fun a => a.2.val_nonneg _) l

/-! ## Atoms across a statement -/

/-- Atoms of variables that are not among `args`. -/
def rest (args : List Nat) (C : List Atom) : List Atom := C.filter fun a => !args.contains a.1

/-- Atoms of variables among `xs`, named by slot. -/
def named (xs : List Nat) (C : List Atom) : List Atom :=
  (C.filter fun a => xs.contains a.1).map fun a => (xs.idxOf a.1, a.2)

theorem idxOf_get {xs : List Nat} {x : Nat} (h : x ∈ xs) : xs[xs.idxOf x]? = some x := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr h)]
  simp

theorem nodup_only {xs : List Nat} (nd : xs.Nodup) {o y : Nat} (h : xs[o]? = some y) :
    ∀ j, xs[j]? = some y → j = o := by
  intro j hj
  obtain ⟨lo, ho⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨lj, hj⟩ := List.getElem?_eq_some_iff.mp hj
  exact nd.getElem_inj.mp (hj.trans ho.symm)

/-- The credit held splits into that of the arguments and the rest. -/
theorem envVal_split {φ : Felt → Nat} {V : Env Value} {args : List Nat} {vals : List Value}
    (hv : V.get args = some vals) (C : List Atom) :
    envVal φ C V = slotVal φ (named args C) vals + envVal φ (rest args C) V := by
  unfold envVal rest
  rw [sumBy_filter (fun a : Atom => args.contains a.1) C]
  congr 1
  unfold slotVal named
  rw [sumBy_map]
  apply sumBy_congr
  intro a ha
  have mem : a.1 ∈ args := by simpa using (List.mem_filter.mp ha).2
  obtain ⟨v, hx, hv'⟩ := get_at hv (idxOf_get mem)
  simp only [Function.comp, hx, hv']

/-- The credit after a statement: results and untouched variables. -/
theorem envVal_after {φ : Felt → Nat} {V : Env Value} {args xs : List Nat} {outs : List Value}
    {C D : List Atom} (len : outs.length = xs.length) (ndx : D = [] ∨ xs.Nodup) (nd : D.Nodup)
    (sub : ∀ a ∈ D, a.1 ∈ xs ∨ a ∈ rest args C) :
    envVal φ D ((V.drop args).setAll xs outs) ≤
      slotVal φ (named xs D) outs + envVal φ (rest args C) V := by
  rcases ndx with rfl | ndx
  · have := slotVal_nonneg (φ := φ) (l := named xs []) (vs := outs)
    have := envVal_nonneg (φ := φ) (l := rest args C) (V := V)
    show (0 : Int) ≤ _
    omega
  unfold envVal
  rw [sumBy_filter (fun a : Atom => xs.contains a.1) D]
  have results : sumBy (fun a : Atom => a.2.val φ (((V.drop args).setAll xs outs).find? a.1))
      (D.filter fun a => xs.contains a.1) = slotVal φ (named xs D) outs := by
    unfold slotVal named
    rw [sumBy_map]
    apply sumBy_congr
    intro a ha
    have mem : a.1 ∈ xs := by simpa using (List.mem_filter.mp ha).2
    have at_ := idxOf_get mem
    simp only [Function.comp, find?_moved at_ (nodup_only ndx at_) len]
  have untouched : sumBy (fun a : Atom => a.2.val φ (((V.drop args).setAll xs outs).find? a.1))
      (D.filter fun a => !xs.contains a.1) =
      sumBy (fun a : Atom => a.2.val φ (V.find? a.1)) (D.filter fun a => !xs.contains a.1) := by
    apply sumBy_congr
    intro a ha
    obtain ⟨mem, nx⟩ := List.mem_filter.mp ha
    have nx : a.1 ∉ xs := by simpa using nx
    have na : a.1 ∉ args := by
      have := (sub a mem).resolve_left nx
      simpa using (List.mem_filter.mp this).2
    rw [find?_setAll_not_mem _ _ nx, find?_drop_not_mem _ na]
  rw [results, untouched]
  have := sumBy_subset (f := fun a : Atom => a.2.val φ (V.find? a.1))
    (fun a => a.2.val_nonneg _) (nd.filter fun a => !xs.contains a.1) (m := rest args C)
    (fun a ha => by
      obtain ⟨mem, nx⟩ := List.mem_filter.mp ha
      exact (sub a mem).resolve_left (by simpa using nx))
  omega

/-- The credit at a callee's entry. -/
theorem envVal_enter {φ : Felt → Nat} {ps : List Nat} {vals : List Value} {D I : List Atom}
    (len : vals.length = ps.length) (ndp : D = [] ∨ ps.Nodup) (nd : (named ps D).Nodup)
    (all : ∀ a ∈ D, a.1 ∈ ps) (sub : ∀ a ∈ named ps D, a ∈ I) :
    envVal φ D (Env.ofList ps vals) ≤ slotVal φ I vals := by
  rcases ndp with rfl | ndp
  · exact slotVal_nonneg
  have e : envVal φ D (Env.ofList ps vals) = slotVal φ (named ps D) vals := by
    unfold envVal slotVal named
    rw [sumBy_map, List.filter_eq_self.mpr fun a ha => by simpa using all a ha]
    apply sumBy_congr
    intro a ha
    have at_ := idxOf_get (all a ha)
    have lt : ps.idxOf a.1 < vals.length := len ▸ (List.getElem?_eq_some_iff.mp at_).choose
    simp only [Function.comp, Env.ofList,
      find?_setAll_unique ([] : Env Value) at_ (nodup_only ndp at_) lt]
  rw [e]
  exact sumBy_subset (fun a => a.2.val_nonneg _) nd sub

/-- `O` (result atoms) is backed by `I` (argument atoms): each has a distinct source in `I`, or
none because it is worth nothing. -/
def Backed (back : Atom → Option (Option Atom)) (O I : List Atom) : Prop :=
  (∀ a ∈ O, (back a).isSome = true) ∧ (O.filterMap fun a => (back a).join).Nodup ∧
    ∀ a ∈ O.filterMap fun a => (back a).join, a ∈ I

instance (back : Atom → Option (Option Atom)) (O I : List Atom) : Decidable (Backed back O I) := by
  unfold Backed; infer_instance

/-- The value of an optional source. -/
def srcVal (φ : Felt → Nat) (vals : List Value) : Option Atom → Int
  | some a => a.2.val φ vals[a.1]?
  | none => 0

theorem backed_le {φ : Felt → Nat} {back : Atom → Option (Option Atom)} {O I : List Atom}
    {vals outs : List Value} (h : Backed back O I)
    (le : ∀ a r, back a = some r → a.2.val φ outs[a.1]? ≤ srcVal φ vals r) :
    slotVal φ O outs ≤ slotVal φ I vals := by
  obtain ⟨all, nd, sub⟩ := h
  have := sumBy_subset (f := fun a : Atom => a.2.val φ vals[a.1]?) (fun a => a.2.val_nonneg _) nd sub
  refine Int.le_trans ?_ this
  clear nd sub this
  induction O with
  | nil => exact Int.le_refl _
  | cons a O ih =>
    have ih := ih fun b hb => all b (List.mem_cons_of_mem _ hb)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (all a List.mem_cons_self)
    have := le a r hr
    unfold slotVal at ih ⊢
    cases r with
    | none =>
      rw [List.filterMap_cons_none (by simp [hr])]
      simp only [sumBy_cons, srcVal] at this ⊢
      omega
    | some s =>
      rw [List.filterMap_cons_some (b := s) (by simp [hr])]
      simp only [sumBy_cons, srcVal] at this ⊢
      omega

/-! ## Moving atoms through the relations -/

namespace Item

variable {φ : Felt → Nat}

/-- The same cell, `n` cells further into the value. -/
def shift (n : Nat) (it : Item) : Item := ⟨it.guards.map fun g => (g.1 + n, g.2), it.cell + n⟩

/-- The same cell with the first `n` cells removed, if it does not mention them. -/
def unshift (n : Nat) (it : Item) : Option Item :=
  if n ≤ it.cell ∧ ∀ g ∈ it.guards, n ≤ g.1 then
    some ⟨it.guards.map fun g => (g.1 - n, g.2), it.cell - n⟩
  else none

theorem shift_of_unshift {n : Nat} {it it' : Item} (h : it.unshift n = some it') :
    it'.shift n = it := by
  unfold unshift at h
  split at h
  · rename_i ok
    cases h
    obtain ⟨gs, c⟩ := it
    simp only [shift, Item.mk.injEq]
    refine ⟨?_, by have := ok.1; dsimp only at this ⊢; omega⟩
    rw [List.map_map]
    conv => rhs; rw [← List.map_id gs]
    apply List.map_congr_left
    intro g hg
    have := ok.2 g hg
    obtain ⟨k, v⟩ := g
    simp only [Function.comp, id, Prod.mk.injEq, and_true]
    dsimp only at this
    omega
  · cases h

theorem val_drop (it : Item) (n : Nat) (v : Value) :
    it.val φ (some (v.drop n)) = (it.shift n).val φ (some v) := by
  have p : it.present (v.drop n) = (it.shift n).present v := by
    unfold present shift
    rw [List.all_map]
    congr 1
    funext g
    simp only [Function.comp, List.getElem?_drop, Nat.add_comm]
  simp only [val, p]
  simp only [shift, List.getElem?_drop, Nat.add_comm]

theorem val_append {it it' : Item} {n : Nat} (h : it.unshift n = some it') {p v : Value}
    (len : p.length = n) : it.val φ (some (p ++ v)) = it'.val φ (some v) := by
  rw [← shift_of_unshift h, ← val_drop, List.drop_left' len]

/-- Restricting a value to a prefix loses at most credit. -/
theorem val_take (it : Item) (n : Nat) (v : Value) :
    it.val φ (some (v.take n)) ≤ it.val φ (some v) := by
  have nn := it.val_nonneg (φ := φ) (some v)
  simp only [val]
  split
  · rename_i pr
    have pr' : it.present v = true := by
      unfold present at pr ⊢
      rw [List.all_eq_true] at pr ⊢
      intro g hg
      have := pr g hg
      simp only [beq_iff_eq, List.getElem?_take] at this ⊢
      split at this
      · exact this
      · cases this
    simp only [val, pr', ↓reduceIte] at nn ⊢
    rw [List.getElem?_take]
    split
    · exact Int.le_refl _
    · simpa using nn
  · exact nn

/-- Cells and guards all below `n`. -/
def within (n : Nat) (it : Item) : Bool := decide (it.cell < n) && it.guards.all fun g => decide (g.1 < n)

theorem val_left {it : Item} {v w : Value} (h : it.within v.length = true) :
    it.val φ (some (v ++ w)) = it.val φ (some v) := by
  unfold within at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have p : it.present (v ++ w) = it.present v := by
    unfold present
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun g => ⟨fun k hg => ?_, fun k hg => ?_⟩
    · have := k hg; rwa [List.getElem?_append_left (h.2 g hg)] at this
    · rw [List.getElem?_append_left (h.2 g hg)]; exact k hg
  simp only [val, p, List.getElem?_append_left h.1]

/-- A single-value copy, from slot `a`. -/
def backCopy (a : Nat) : Atom → Option (Option Atom)
  | (0, it) => some (some (a, it))
  | _ => none

/-- `struct_deconstruct`: the member's cells within the value. -/
def backSplit (sizes : List Nat) : Atom → Option (Option Atom)
  | (o, it) => some (some (0, it.shift (sizes.take o).sum))

/-- `enum_init`: the payload's cells behind the selector and the padding; an atom guarded by
another selector is worth nothing. -/
def backInit (sel : Int) (pad : Nat) : Atom → Option (Option Atom)
  | (0, ⟨(0, s) :: gs, c⟩) =>
    if s = Felt.ofInt sel then ((⟨gs, c⟩ : Item).unshift (pad + 1)).map fun it => some (0, it)
    else some none
  | _ => none

/-- A match on a two-variant enum: the payload is the tail of the value, whose selector is the
branch. -/
def backMatch (inner s₀ s₁ b : Nat) : Atom → Option (Option Atom)
  | (0, it) =>
    let k := inner - (if b = 0 then s₀ else s₁) + 1
    some (some (0, ⟨(0, Felt.ofInt b) :: (it.shift k).guards, (it.shift k).cell⟩))
  | _ => none

/-- `struct_construct`, with the known widths of the arguments: the argument holding the cell. -/
def locate : List (Option Nat) → Nat → Item → Option Atom
  | [], _, _ => none
  | none :: _, _, _ => none
  | some n :: ws, a, it =>
    if it.within n then some (a, it) else (it.unshift n).bind (locate ws (a + 1))

/-- The source of a `struct_construct` result. -/
def backStruct (ws : List (Option Nat)) : Atom → Option (Option Atom)
  | (0, it) => (locate ws 0 it).map some
  | _ => none

end Item

/-- Values have the known widths. -/
def HasWidths (ws : List (Option Nat)) (vals : List Value) : Prop :=
  ∀ (a n : Nat), ws[a]? = some (some n) → ∃ v : Value, vals[a]? = some v ∧ v.length = n

section Back

variable {φ : Felt → Nat} {H : RunContext} {vals outs : List Value} {b : Nat} {a : Atom}
  {r : Option Atom}

theorem back_identity (rel : identity.rel b vals outs) (h : Item.backCopy 0 a = some r) :
    a.2.val φ outs[a.1]? ≤ srcVal φ vals r := by
  obtain ⟨-, v, rfl, rfl⟩ := rel
  unfold Item.backCopy at h
  split at h <;> cases h
  exact Int.le_refl _

theorem back_storeLocal (rel : storeLocal.rel b vals outs) (h : Item.backCopy 1 a = some r) :
    a.2.val φ outs[a.1]? ≤ srcVal φ vals r := by
  obtain ⟨-, u, v, rfl, rfl⟩ := rel
  unfold Item.backCopy at h
  split at h <;> cases h
  exact Int.le_refl _

theorem splitBy_get {α : Type} : ∀ (sizes : List Nat) (v : List α) (o : Nat),
    (splitBy sizes v)[o]? = (sizes[o]?).map fun n => (v.drop (sizes.take o).sum).take n
  | [], _, _ => by simp [splitBy]
  | n :: ns, v, 0 => by simp [splitBy]
  | n :: ns, v, o + 1 => by
    simp only [splitBy, List.getElem?_cons_succ, splitBy_get ns, List.take_succ_cons,
      List.sum_cons, List.drop_drop]

theorem back_structDeconstruct {sizes : List Nat} (rel : (structDeconstruct sizes).rel b vals outs)
    (h : Item.backSplit sizes a = some r) : a.2.val φ outs[a.1]? ≤ srcVal φ vals r := by
  obtain ⟨-, v, rfl, rfl⟩ := rel
  obtain ⟨o, it⟩ := a
  cases h
  simp only [srcVal, List.getElem?_cons_zero, splitBy_get]
  cases hs : sizes[o]? with
  | none => exact Item.val_nonneg _ _
  | some n =>
    simp only [Option.map_some, ← Item.val_drop]
    exact Item.val_take _ _ _

theorem back_enumInit {sel : Int} {pad : Nat} (rel : (enumInit sel pad).rel b vals outs)
    (h : Item.backInit sel pad a = some r) : a.2.val φ outs[a.1]? ≤ srcVal φ vals r := by
  obtain ⟨-, v, rfl, rfl⟩ := rel
  unfold Item.backInit at h
  split at h
  case h_2 => cases h
  rename_i s gs c
  have all : ∀ (t : Felt) (w : Value), (⟨(0, s) :: gs, c⟩ : Item).present (t :: w) =
      ((some t == some s) && (⟨gs, c⟩ : Item).present (t :: w)) := fun t w => rfl
  simp only [List.getElem?_cons_zero]
  split at h
  · rename_i e
    obtain ⟨it, hit, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [srcVal, List.getElem?_cons_zero]
    rw [← Item.val_append (p := Felt.ofInt sel :: List.replicate pad 0) hit (by simp)]
    subst e
    simp only [Item.val, List.cons_append, all, BEq.rfl, Bool.true_and]
    exact Int.le_refl _
  · rename_i ne
    cases h
    have : (some (Felt.ofInt sel) == some s) = false := by
      simpa using fun e => ne e.symm
    simp only [Item.val, all, this, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, srcVal, Int.le_refl]

theorem back_enumMatch2 {n s₀ s₁ : Nat} (rel : (enumMatch2 n s₀ s₁).rel b vals outs)
    (h : Item.backMatch n s₀ s₁ b a = some r) : a.2.val φ outs[a.1]? ≤ srcVal φ vals r := by
  obtain ⟨sel, inner, rfl, rel⟩ := rel
  unfold Item.backMatch at h
  split at h
  case h_2 => cases h
  rename_i it
  cases h
  have key : ∀ (k : Nat) (c : Felt), sel = c → it.val φ (some (inner.drop k)) ≤
      (⟨(0, c) :: (it.shift (k + 1)).guards, (it.shift (k + 1)).cell⟩ : Item).val φ
        (some (sel :: inner)) := by
    rintro k _ rfl
    have := Item.val_drop (φ := φ) it (k + 1) (sel :: inner)
    rw [List.drop_succ_cons] at this
    rw [this]
    have all : (⟨(0, sel) :: (it.shift (k + 1)).guards, (it.shift (k + 1)).cell⟩ : Item).present
        (sel :: inner) = (it.shift (k + 1)).present (sel :: inner) := by
      simp [Item.present]
    simp only [Item.val, all, Int.le_refl]
  simp only [srcVal, List.getElem?_cons_zero]
  rcases rel with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact key _ _ (by decide)
  · exact key _ _ (by decide)

theorem locate_le : ∀ {ws : List (Option Nat)} {k : Nat} {it : Item} {s : Atom} {vals : List Value},
    HasWidths ws vals → Item.locate ws k it = some s →
      k ≤ s.1 ∧ it.val φ (some vals.flatten) ≤ s.2.val φ vals[s.1 - k]?
  | [], _, _, _, _, _, h => by cases h
  | none :: _, _, _, _, _, _, h => by cases h
  | some n :: ws, k, it, s, vals, hw, h => by
    obtain ⟨v, hv, len⟩ := hw 0 n rfl
    cases vals with
    | nil => cases hv
    | cons v' vals =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv
      unfold Item.locate at h
      split at h
      · rename_i inside
        cases h
        subst len
        refine ⟨Nat.le_refl _, ?_⟩
        rw [List.flatten_cons, Item.val_left inside, Nat.sub_self]
        exact Int.le_refl _
      · obtain ⟨it', hit, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨le, val⟩ := locate_le (vals := vals)
          (fun a m ha => by simpa using hw (a + 1) m (by simpa using ha)) h
        refine ⟨by omega, ?_⟩
        rw [List.flatten_cons, Item.val_append hit len, show s.1 - k = (s.1 - (k + 1)) + 1 by omega,
          List.getElem?_cons_succ]
        exact val

theorem back_structConstruct {ws : List (Option Nat)} (hw : HasWidths ws vals)
    (rel : structConstruct.rel b vals outs) (h : Item.backStruct ws a = some r) :
    a.2.val φ outs[a.1]? ≤ srcVal φ vals r := by
  obtain ⟨-, rfl⟩ := rel
  unfold Item.backStruct at h
  split at h
  case h_2 => cases h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  have := (locate_le (φ := φ) hw hs).2
  simpa [srcVal] using this

end Back

/-! ## The dictionary relations -/

/-- The pointer cell of a dictionary or an open entry. -/
def pointer : Item := ⟨[], 0⟩

theorem pointer_val {φ : Felt → Nat} (d : Felt) : pointer.val φ (some [d]) = φ d := rfl

section Dict

variable {A : Arena} {H : RunContext} {vals outs : List Value} {b : Nat}

/-- An allocation returns no credit in slot 1 (`new_credit`). -/
def newBack : Atom → Option (Option Atom)
  | (1, it) => if it = pointer then some none else none
  | _ => none

theorem back_dictNew (ok : NewBound A H.heap vals) (rel : (dictNew.atRun H).rel b vals outs)
    {a : Atom} {r : Option Atom} (h : newBack a = some r) :
    a.2.val (A.credit H.heap) outs[a.1]? ≤ srcVal (A.credit H.heap) vals r := by
  obtain ⟨p, s, rfl, z⟩ := new_credit ok rel
  unfold newBack at h
  split at h
  case h_2 => cases h
  split at h <;> cases h
  rename_i e
  subst e
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, pointer_val, z, srcVal]
  exact Int.le_refl _

/-- `felt252_dict_entry_finalize` and (up to a record) `entry_get` keep the pointer in slot 0. -/
def keepBack : Atom → Option (Option Atom)
  | (0, it) => if it = pointer then some (some (0, it)) else none
  | _ => none

theorem back_dictFinalize {φ : Felt → Nat} (rel : (dictFinalize.atRun H).rel b vals outs)
    {a : Atom} {r : Option Atom} (h : keepBack a = some r) :
    a.2.val φ outs[a.1]? ≤ srcVal φ vals r := by
  obtain ⟨-, p, v, _, rfl, -, -, rfl⟩ := rel
  unfold keepBack at h
  split at h
  case h_2 => cases h
  split at h <;> cases h
  exact Int.le_refl _

/-- **An access deposits at most one record's credit.** -/
theorem slots_dictGet {O I : List Atom} (rel : (dictGet.atRun H).rel b vals outs)
    (nd : O.Nodup) (bk : Backed keepBack O I) :
    slotVal (A.credit H.heap) O outs ≤ slotVal (A.credit H.heap) I vals + recordCredit := by
  obtain ⟨-, p, k, _, q, rfl, -, -, rfl⟩ := rel
  have all : ∀ a ∈ O, a = (0, pointer) := by
    intro a ha
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (bk.1 a ha)
    unfold keepBack at hr
    split at hr
    · split at hr
      · rename_i e; rw [e]
      · cases hr
    · cases hr
  match O with
  | [] =>
    have := slotVal_nonneg (φ := A.credit H.heap) (l := I) (vs := [[p], [k]])
    show (0 : Int) ≤ _
    omega
  | a :: O =>
    obtain rfl := all a List.mem_cons_self
    match O with
    | a' :: _ =>
      obtain rfl := all a' (List.mem_cons_of_mem _ List.mem_cons_self)
      simp at nd
    | [] =>
      have mem : ((0, pointer) : Atom) ∈ I := bk.2.2 _ (by simp [keepBack])
      have le := sumBy_subset (f := fun a : Atom => a.2.val (A.credit H.heap) [[p], [k]][a.1]?)
        (fun a => a.2.val_nonneg _) (l := [(0, pointer)]) (by simp) (m := I) (by simpa using mem)
      have next := A.credit_next (H := H.heap) p
      unfold slotVal
      simp only [sumBy_cons, sumBy_nil, List.getElem?_cons_zero, pointer_val] at le ⊢
      omega

/-- The credit a squash draws: that of the dictionary in argument slot 3. -/
def squashDraw (φ : Felt → Nat) : List Value → Int
  | [_, _, _, [d]] => φ d
  | _ => 0

/-- What a squash costs beyond its fixed fee: its dictionary's credit less the refund, as the
counter in slot 1 shows it. -/
def squashDyn (A : Arena) (H : Heap) (vals outs : List Value) : Int :=
  match vals, outs with
  | [_, [g], _, [d]], [_, [g'], _, _] => squashLeft A H g g' d
  | _, _ => 0

/-- The steps of a squash, at most. -/
def squashStepsAt (A : Arena) (H : Heap) (vals outs : List Value) : Nat :=
  match vals, outs with
  | [_, [g], _, [d]], [_, [g'], _, _] => stepsOf A H g g' d
  | _, _ => 0

/-- The range checks of a squash: the advance of its pointer in slot 0. -/
def squashChecks (vals outs : List Value) : Nat :=
  match vals, outs with
  | [r] :: _, [r'] :: _ => (r' - r).val
  | _, _ => 0

/-- **The squash spends the credit.** Its value-dependent cost is not negative; the machine cost
(at most `squashStepsAt` steps, `squashChecks` range checks) fits the fixed fee plus that cost. -/
theorem squash_spends (valid : A.Valid H.heap) (ok : SquashBound A H.heap vals)
    (rel : (dictSquash.atRun H).rel b vals outs) :
    0 ≤ squashDyn A H.heap vals outs ∧
      100 * (squashStepsAt A H.heap vals outs : Int) + 70 * (squashChecks vals outs : Int) ≤
        squashFixed + squashDyn A H.heap vals outs := by
  obtain ⟨-, r, g, a, d, r', g', a', p, q, u, rfl, rfl, tr⟩ := rel
  obtain ⟨h1, -, h2⟩ := squash_cost valid ok tr
  exact ⟨h1, h2⟩

/-- The counter after a squash: the credit pays for the refund and the value-dependent cost. -/
theorem delta_squash {ok : List Value → Prop} {wi wt c : Int} (fit : wt + c ≤ wi) :
    DeltaC dictSquash.atRun H ok b 1 1 none none wi wt c
      (fun vals outs => squashDyn A H.heap vals outs - squashDraw (A.credit H.heap) vals) := by
  rintro vals outs g ⟨-, r, g₀, a, d, r', g', a', p, q, u, rfl, rfl, -⟩ - at_a -
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    List.cons.injEq, and_true] at at_a
  subst at_a
  refine ⟨g', rfl, ?_⟩
  simp only [cellAt, squashDyn, squashDraw, squashLeft]
  omega

theorem squashDraw_le {φ : Felt → Nat} {I : List Atom} (mem : ((3, pointer) : Atom) ∈ I)
    (rel : (dictSquash.atRun H).rel b vals outs) : squashDraw φ vals ≤ slotVal φ I vals := by
  obtain ⟨-, r, g, a, d, r', g', a', p, q, u, rfl, rfl, -⟩ := rel
  have := sumBy_subset (f := fun a' : Atom => a'.2.val φ [[r], [g], [a], [d]][a'.1]?)
    (fun a => a.2.val_nonneg _) (l := [(3, pointer)]) (by simp) (m := I) (by simpa using mem)
  simp only [sumBy_cons, sumBy_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
    pointer_val] at this
  unfold slotVal
  simp only [squashDraw]
  omega

/-- Any run of the squash's own account takes at most `squashStepsAt` steps. -/
theorem squash_steps (valid : A.Valid H.heap) (ok : SquashBound A H.heap vals)
    {r g a d r' g' a' p q : Felt} {u : Dictionary.Usage} (hv : vals = [[r], [g], [a], [d]])
    (ho : outs = [[r'], [g'], [a'], [p, q]])
    (tr : Dictionary.Trace H.heap r g a d r' g' a' p q u) :
    u.steps ≤ squashStepsAt A H.heap vals outs := by
  subst hv ho
  exact (squash_cost valid ok tr).2.1

end Dict

/-! ## Known widths -/

/-- Every listed variable holds a value of the listed length. -/
def WidthsHold (W : List (Nat × Nat)) (V : Env Value) : Prop :=
  ∀ x n, (x, n) ∈ W → ∃ v, V.find? x = some v ∧ v.length = n

/-- The known width of a variable. -/
def widthOf (W : List (Nat × Nat)) (x : Nat) : Option Nat := W.findSome? fun q => if q.1 = x then some q.2 else none

/-- The known widths of the arguments. -/
def argWidths (W : List (Nat × Nat)) (args : List Nat) : List (Option Nat) := args.map (widthOf W)

theorem widthOf_mem {W : List (Nat × Nat)} {x n : Nat} (h : widthOf W x = some n) : (x, n) ∈ W := by
  obtain ⟨⟨y, m⟩, hq, e⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at e
  split at e <;> cases e
  rename_i hy; subst hy; exact hq

theorem hasWidths_of {W : List (Nat × Nat)} {V : Env Value} {args : List Nat} {vals : List Value}
    (hW : WidthsHold W V) (hv : V.get args = some vals) : HasWidths (argWidths W args) vals := by
  intro a n ha
  unfold argWidths at ha
  rw [List.getElem?_map] at ha
  obtain ⟨x, hx, hn⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨v, hf, len⟩ := hW x n (widthOf_mem hn)
  obtain ⟨v', hf', hv'⟩ := get_at hv hx
  rw [hf] at hf'; cases hf'
  exact ⟨v, hv', len⟩

/-- Widths after a statement: untouched variables, and results of known width. -/
theorem widths_after {W W' : List (Nat × Nat)} {V : Env Value} {args xs : List Nat}
    {outs : List Value} (hW : WidthsHold W V) (len : outs.length = xs.length)
    (ok : ∀ q ∈ W', (q ∈ W ∧ q.1 ∉ args ∧ q.1 ∉ xs) ∨
      (xs.Nodup ∧ q.1 ∈ xs ∧ ∃ v, outs[xs.idxOf q.1]? = some v ∧ v.length = q.2)) :
    WidthsHold W' ((V.drop args).setAll xs outs) := by
  intro x n h
  rcases ok _ h with ⟨mem, na, nx⟩ | ⟨nd, mem, v, hv, hn⟩
  · rw [find?_setAll_not_mem _ _ nx, find?_drop_not_mem _ na]; exact hW x n mem
  · have at_ := idxOf_get mem
    rw [find?_moved at_ (nodup_only nd at_) len]
    exact ⟨v, hv, hn⟩

/-- Widths at a callee's entry, from those of the arguments. -/
theorem widths_enter {W W' : List (Nat × Nat)} {V : Env Value} {ps args : List Nat}
    {vals : List Value} (hW : WidthsHold W V) (hv : V.get args = some vals)
    (ok : ∀ q ∈ W', ps.Nodup ∧ q.1 ∈ ps ∧
      ((args[ps.idxOf q.1]?).bind (widthOf W)) = some q.2) :
    WidthsHold W' (Env.ofList ps vals) := by
  intro x n h
  obtain ⟨nd, mem, hw⟩ := ok _ h
  obtain ⟨y, hy, hn⟩ := Option.bind_eq_some_iff.mp hw
  obtain ⟨v, hf, len⟩ := hW y n (widthOf_mem hn)
  obtain ⟨v', hf', hv'⟩ := get_at hv hy
  rw [hf] at hf'; cases hf'
  have at_ := idxOf_get mem
  refine ⟨v, ?_, len⟩
  rw [Env.ofList, find?_setAll_unique ([] : Env Value) at_ (nodup_only nd at_)
    (List.getElem?_eq_some_iff.mp hv').choose, hv']

end HairyCairoSpec.Gas
