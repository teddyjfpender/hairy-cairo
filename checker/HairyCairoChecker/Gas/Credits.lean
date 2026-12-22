import HairyCairoChecker.SierraCasm.Kernel
import HairyCairoSpec.Gas.Credit
import HairyCairoSpec.Gas.Trace

/-! # Dictionary credit through a program

The checked side of `HairyCairoSpec.Gas.Credit`. `felt252_dict_entry_get` prepays the squash of one
record; `felt252_dict_squash` spends what was prepaid. This module follows, at every statement of
a program, the variables that hold a dictionary pointer (an *atom*: the variable, the cell, and the
enum selectors that must hold for the cell to be a dictionary), through every statement that moves
them: `store_temp`, `store_local`, `rename`, tuples and structs, two-variant enums, the
dictionary libfuncs, calls and returns. `propose` computes the atoms; it carries no authority.
`CreditOk` decides, at one statement, that every atom held after it comes from a distinct atom held
before it, or is worth nothing (a new dictionary; a payload whose selector was not written).
A statement outside the table (`backOf`) cannot pass an atom on: its credit is dropped, and the
squash that needed it is refused.

`Proposal.credit`, `call_credit` and `ret_credit` turn the decided conditions into the ledger's
(`HairyCairoSpec.Gas.Credits`, `CallCredit`). Two dictionaries at once, dictionaries
inside a loop's state tuple and inside a `PanicResult`, and recursion need no special case.

The atoms also decide what a caller must bring: a function whose parameter is a dictionary starts
with that dictionary's credit (`dictParams`).
-/

namespace HairyCairoChecker.Gas.Credits

open HairyCairoSpec HairyCairoSpec.Refine
open HairyCairoSpec.Gas (Atom Item Arena named rest slotVal envVal Backed pointer HasWidths
  WidthsHold widthOf argWidths NewBound SquashBound squashDyn squashDraw recordCredit Edges Took)
open HairyCairoChecker.V1

/-- The proposed atoms and widths: at each statement the credit atoms held, the atoms among the
enclosing function's returned values, and the variables of known width. -/
structure Proposal where
  /-- Atoms held, by variable. -/
  cred : Array (List Atom) := #[]
  /-- Atoms returned, by result slot. -/
  ret : Array (List Atom) := #[]
  /-- Known widths, by variable. -/
  wid : Array (List (Nat × Nat)) := #[]
  deriving Inhabited

namespace Proposal

/-- Atoms held at statement `i`. -/
def credAt (c : Proposal) (i : Nat) : List Atom := (c.cred[i]?).getD []
/-- Atoms the function enclosing statement `i` returns. -/
def retAt (c : Proposal) (i : Nat) : List Atom := (c.ret[i]?).getD []
/-- Widths known at statement `i`. -/
def widAt (c : Proposal) (i : Nat) : List (Nat × Nat) := (c.wid[i]?).getD []

end Proposal

/-! ## The table of moves -/

/-- Implementations whose moves the table covers; all have their own relation as strict meaning. -/
def tracked : Impl → Bool
  | .rename | .storeTemp | .dup | .storeLocal | .structConstruct | .structDeconstruct _
  | .enumInit _ _ | .enumMatch _ _ _ | .enumV2 _ _ _ | .arrayNew | .arrayAppend | .arrayPopFront _ _
  | .dictNew | .dictGet | .dictFinalize | .dictSquash => true
  | _ => false

/-- The argument atom behind a result atom of branch `b` (`some none`: worth nothing). -/
def backOf (impl : Impl) (b : Nat) (ws : List (Option Nat)) : Atom → Option (Option Atom) :=
  match impl with
  | .rename | .storeTemp => Item.backCopy 0
  | .storeLocal => Item.backCopy 1
  | .structConstruct => Item.backStruct ws
  | .structDeconstruct sizes => Item.backSplit sizes
  | .enumInit sel pad => Item.backInit sel pad
  | .enumMatch n s₀ s₁ => Item.backMatch n s₀ s₁ b
  | .enumV2 false [s₀, s₁] _ => Item.backMatch (max s₀ s₁) s₀ s₁ b
  | .dictNew => HairyCairoSpec.Gas.newBack
  | .dictFinalize => HairyCairoSpec.Gas.keepBack
  | _ => fun _ => none

theorem backOf_sound {impl : Impl} {b : Nat} {ws : List (Option Nat)} {A : Arena}
    {H : Sierra.RunContext} {vals outs : List Value} (hw : HasWidths ws vals)
    (new : impl = .dictNew → NewBound A H.heap vals) (rel : (impl.sem H).rel b vals outs)
    {a : Atom} {r : Option Atom} (h : backOf impl b ws a = some r) :
    a.2.val (A.credit H.heap) outs[a.1]? ≤ HairyCairoSpec.Gas.srcVal (A.credit H.heap) vals r := by
  unfold backOf at h
  split at h
  · exact HairyCairoSpec.Gas.back_identity rel h
  · exact HairyCairoSpec.Gas.back_identity rel h
  · exact HairyCairoSpec.Gas.back_storeLocal rel h
  · exact HairyCairoSpec.Gas.back_structConstruct hw rel h
  · exact HairyCairoSpec.Gas.back_structDeconstruct rel h
  · exact HairyCairoSpec.Gas.back_enumInit rel h
  · exact HairyCairoSpec.Gas.back_enumMatch2 rel h
  · exact HairyCairoSpec.Gas.back_enumMatch2 rel h
  · exact HairyCairoSpec.Gas.back_dictNew (new rfl) rel h
  · exact HairyCairoSpec.Gas.back_dictFinalize rel h
  · cases h

/-- The sum of known widths. -/
def sumWidths : List (Option Nat) → Option Nat
  | [] => some 0
  | none :: _ => none
  | some n :: ws => (sumWidths ws).map (n + ·)

/-- The width of result `o` of branch `b`, from the argument widths. -/
def outWidth (impl : Impl) (b : Nat) (ws : List (Option Nat)) (o : Nat) : Option Nat :=
  match impl with
  | .rename | .storeTemp => if o = 0 then (ws[0]?).join else none
  | .dup => if o < 2 then (ws[0]?).join else none
  | .storeLocal => if o = 0 then (ws[1]?).join else none
  | .structConstruct => if o = 0 then sumWidths ws else none
  | .structDeconstruct sizes => sizes[o]?
  | .arrayNew | .arrayAppend => if o = 0 then some 2 else none
  | .arrayPopFront _ consume =>
    if b = 0 then (if o = 0 then some 2 else if o = 1 then some 1 else none)
    else if consume = false ∧ o = 0 then some 2 else none
  | .dictNew => if o < 2 then some 1 else none
  | .dictGet | .dictFinalize => if o = 0 then some 1 else none
  | _ => none

theorem sumWidths_sound : ∀ {ws : List (Option Nat)} {vals : List Value} {n : Nat},
    HasWidths ws vals → ws.length = vals.length → sumWidths ws = some n → vals.flatten.length = n
  | [], [], _, _, _, h => by cases h; rfl
  | none :: _, _, _, _, _, h => by cases h
  | some m :: ws, v :: vals, n, hw, len, h => by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v', hv, hm⟩ := hw 0 m rfl
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
    subst hv
    have := sumWidths_sound (ws := ws) (vals := vals)
      (fun a j ha => by simpa using hw (a + 1) j (by simpa using ha)) (by simpa using len) hk
    simp only [List.flatten_cons, List.length_append]
    omega

theorem outWidth_sound {impl : Impl} {b o n : Nat} {ws : List (Option Nat)}
    {H : Sierra.RunContext} {vals outs : List Value} (hw : HasWidths ws vals)
    (len : ws.length = vals.length) (pre : (impl.sem H).pre vals)
    (rel : (impl.sem H).rel b vals outs) (h : outWidth impl b ws o = some n) :
    ∃ v, outs[o]? = some v ∧ v.length = n := by
  have arg : ∀ a, (ws[a]?).join = some n → ∃ v : Value, vals[a]? = some v ∧ v.length = n :=
    fun a ha => hw a n (by cases e : ws[a]? <;> simp_all)
  unfold outWidth at h
  split at h
  · obtain ⟨-, v, rfl, rfl⟩ := rel
    split at h
    · rename_i e; subst e; exact arg 0 h
    · cases h
  · obtain ⟨-, v, rfl, rfl⟩ := rel
    split at h
    · rename_i e; subst e; exact arg 0 h
    · cases h
  · obtain ⟨-, v, rfl, rfl⟩ := rel
    split at h
    · obtain ⟨w, hv, hn⟩ := arg 0 h
      cases hv
      match o with
      | 0 => exact ⟨_, rfl, hn⟩
      | 1 => exact ⟨_, rfl, hn⟩
    · cases h
  · obtain ⟨-, u, v, rfl, rfl⟩ := rel
    split at h
    · rename_i e; subst e; exact arg 1 h
    · cases h
  · obtain ⟨-, rfl⟩ := rel
    split at h
    · rename_i e; subst e; exact ⟨_, rfl, sumWidths_sound hw len h⟩
    · cases h
  · rename_i sizes
    obtain ⟨-, v, rfl, rfl⟩ := rel
    obtain ⟨v', hv, total⟩ := pre
    cases hv
    refine ⟨_, by rw [HairyCairoSpec.Gas.splitBy_get, h]; rfl, ?_⟩
    have split : sizes.sum = (sizes.take o).sum + (sizes.drop o).sum := by
      rw [← List.sum_append, List.take_append_drop]
    have head : sizes.drop o = n :: sizes.drop (o + 1) := by
      obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp h
      rw [List.drop_eq_getElem_cons lt, e]
    rw [head, List.sum_cons] at split
    simp only [List.length_take, List.length_drop]
    omega
  · obtain ⟨-, -, p, rfl⟩ := rel
    split at h <;> cases h
    rename_i e; subst e; exact ⟨_, rfl, rfl⟩
  · obtain ⟨-, a, e, v, rfl, rfl⟩ := rel
    split at h <;> cases h
    rename_i e; subst e; exact ⟨_, rfl, rfl⟩
  · obtain ⟨a, e, rfl, rel⟩ := rel
    split at h
    · rename_i hb
      rcases rel with ⟨-, -, rfl⟩ | ⟨hb', -⟩
      · split at h
        · rename_i e; subst e; cases h; exact ⟨_, rfl, rfl⟩
        · split at h <;> cases h
          rename_i e; subst e; exact ⟨_, rfl, rfl⟩
      · omega
    · rename_i hb
      split at h <;> cases h
      rename_i e
      obtain ⟨rfl, rfl⟩ := e
      rcases rel with ⟨hb', -⟩ | ⟨-, -, rfl⟩
      · exact absurd hb' hb
      · exact ⟨_, rfl, rfl⟩
  · obtain ⟨-, p, a, i, c, f, s, rfl, -, -, rfl⟩ := rel
    split at h <;> cases h
    match o with
    | 0 => exact ⟨_, rfl, rfl⟩
    | 1 => exact ⟨_, rfl, rfl⟩
  · obtain ⟨-, p, k, a, q, rfl, -, -, rfl⟩ := rel
    split at h <;> cases h
    rename_i e; subst e; exact ⟨_, rfl, rfl⟩
  · obtain ⟨-, p, k, a, rfl, -, -, rfl⟩ := rel
    split at h <;> cases h
    rename_i e; subst e; exact ⟨_, rfl, rfl⟩
  · cases h

/-! ## Credit and value-dependent cost of a statement -/

section Amounts

variable (p : V1.Sierra) (md : Meta)

/-- Statement `i` is a dictionary squash. -/
def squashAt (i : Nat) : Bool :=
  match sourceAt p md i with
  | some (.dictSquash, _, _) => true
  | _ => false

/-- Statement `i` allocates a dictionary. -/
def newAt (i : Nat) : Bool :=
  match sourceAt p md i with
  | some (.dictNew, _, _) => true
  | _ => false

/-- Statement `i` opens or closes a dictionary entry. -/
def accessAt (i : Nat) : Bool :=
  match sourceAt p md i with
  | some (.dictGet, _, _) | some (.dictFinalize, _, _) => true
  | _ => false

/-- The credit statement `i` deposits: that of one record at an access. -/
def depositAt (i : Nat) : Int :=
  match sourceAt p md i with
  | some (.dictGet, _, _) => recordCredit
  | _ => 0

/-- The credit statement `i` draws on related values. -/
def drawAt (A : Arena) (H : Sierra.RunContext) (i : Nat) (vals : List Value) : Int :=
  if squashAt p md i then squashDraw (A.credit H.heap) vals else -depositAt p md i

/-- The value-dependent cost of statement `i`. -/
def dynAt (A : Arena) (H : Sierra.RunContext) (i : Nat) (vals outs : List Value) : Int :=
  if squashAt p md i then squashDyn A H.heap vals outs else 0

theorem dynAt_call (A : Arena) (H : Sierra.RunContext) (i : Nat) : dynAt p md A H i [] [] = 0 := by
  unfold dynAt; split <;> rfl

theorem depositAt_nonneg (i : Nat) : 0 ≤ depositAt p md i := by
  unfold depositAt; split <;> decide

end Amounts

/-! ## Decided conditions -/

section Checks

variable (p : V1.Sierra) (md : Meta) (c : Proposal)

/-- The atoms `D` held after a statement are results or untouched atoms of `C`. -/
def Carry (args xs : List Nat) (C D : List Atom) : Prop :=
  (D = [] ∨ xs.Nodup) ∧ D.Nodup ∧ ∀ a ∈ D, a.1 ∈ xs ∨ a ∈ rest args C

instance (args xs : List Nat) (C D : List Atom) : Decidable (Carry args xs C D) := by
  unfold Carry; infer_instance

/-- The atoms `O` among the results of branch `b` come from the atoms `I` among the arguments. -/
def MoveAtoms (i b : Nat) (args : List Nat) (O I : List Atom) : Prop :=
  match sourceAt p md i with
  | some (.dictSquash, _, _) => O = [] ∧ ((3, pointer) : Atom) ∈ I
  | some (.dictGet, _, _) => O.Nodup ∧ Backed HairyCairoSpec.Gas.keepBack O I
  | some (impl, _, _) => O = [] ∨
      (tracked impl = true ∧ Backed (backOf impl b (argWidths (c.widAt i) args)) O I)
  | none => O = []

instance (i b : Nat) (args : List Nat) (O I : List Atom) : Decidable (MoveAtoms p md c i b args O I) := by
  unfold MoveAtoms; split <;> infer_instance

/-- A width known after branch `b`. -/
def WidthOk (i b : Nat) (args xs : List Nat) (q : Nat × Nat) : Prop :=
  (q ∈ c.widAt i ∧ q.1 ∉ args ∧ q.1 ∉ xs) ∨
    (xs.Nodup ∧ q.1 ∈ xs ∧
      match sourceAt p md i with
      | some (impl, _, _) => tracked impl = true ∧
          outWidth impl b (argWidths (c.widAt i) args) (xs.idxOf q.1) = some q.2
      | none => False)

instance (i b : Nat) (args xs : List Nat) (q : Nat × Nat) : Decidable (WidthOk p md c i b args xs q) := by
  unfold WidthOk
  cases sourceAt p md i <;> dsimp only <;> infer_instance

/-- Branch `b` of an invocation. -/
def BranchCredit (i : Nat) (args : List Nat) (b : Nat) (q : Nat × List Nat) : Prop :=
  c.retAt q.1 = c.retAt i ∧ Carry args q.2 (c.credAt i) (c.credAt q.1) ∧
    MoveAtoms p md c i b args (named q.2 (c.credAt q.1)) (named args (c.credAt i)) ∧
    ∀ w ∈ c.widAt q.1, WidthOk p md c i b args q.2 w

instance (i : Nat) (args : List Nat) (b : Nat) (q : Nat × List Nat) :
    Decidable (BranchCredit p md c i args b q) := by
  unfold BranchCredit; infer_instance

/-- Widths across a call: a callee's are those of its arguments, the caller's are untouched. -/
def CallWidths (i e : Nat) (ps args xs : List Nat) : Prop :=
  (∀ w ∈ c.widAt e, ps.Nodup ∧ w.1 ∈ ps ∧
    ((args[ps.idxOf w.1]?).bind (widthOf (c.widAt i))) = some w.2) ∧
  ∀ w ∈ c.widAt (i + 1), w ∈ c.widAt i ∧ w.1 ∉ args ∧ w.1 ∉ xs

instance (i e : Nat) (ps args xs : List Nat) : Decidable (CallWidths c i e ps args xs) := by
  unfold CallWidths; infer_instance

/-- A call: the callee's atoms are arguments' atoms, the results' atoms are the callee's returned
ones. -/
def CallAtoms (i e : Nat) (ps args xs : List Nat) : Prop :=
  c.retAt (i + 1) = c.retAt i ∧ ps.length = args.length ∧
    ((c.credAt e = [] ∨ ps.Nodup) ∧ (named ps (c.credAt e)).Nodup ∧
      (∀ a ∈ c.credAt e, a.1 ∈ ps) ∧
      ∀ a ∈ named ps (c.credAt e), a ∈ named args (c.credAt i)) ∧
    (Carry args xs (c.credAt i) (c.credAt (i + 1)) ∧ (named xs (c.credAt (i + 1))).Nodup ∧
      ∀ a ∈ named xs (c.credAt (i + 1)), a ∈ c.retAt e) ∧
    CallWidths c i e ps args xs

instance (i e : Nat) (ps args xs : List Nat) : Decidable (CallAtoms c i e ps args xs) := by
  unfold CallAtoms; infer_instance

/-- A return: the returned atoms are held. -/
def RetAtoms (i : Nat) (args : List Nat) : Prop :=
  (c.retAt i).Nodup ∧ ∀ a ∈ c.retAt i, a ∈ named args (c.credAt i)

instance (i : Nat) (args : List Nat) : Decidable (RetAtoms c i args) := by
  unfold RetAtoms; infer_instance

/-- **The decided credit condition at statement `i`.** -/
def CreditOk (i : Nat) : Prop :=
  match strictMeaning p md i with
  | some (.ret args) => RetAtoms c i args
  | some (.invoke _ args brs) =>
    ∀ b, b < brs.length → ∀ q, brs[b]? = some q → BranchCredit p md c i args b q
  | some (.call e ps args xs) => CallAtoms c i e ps args xs
  | none => False

instance (i : Nat) : Decidable (CreditOk p md c i) := by
  unfold CreditOk; split <;> infer_instance

/-- The dictionary parameters of a function. -/
def dictParams (f : SFunc) : List Nat :=
  (f.params.filter fun (_, ty) => (p.types.lookup ty).any (·.generic == "Felt252Dict")).map (·.1)

/-- At a function entry, the credit is that of its dictionary parameters, each one cell. -/
def EntryCredit (f : SFunc) : Prop :=
  c.credAt f.entry = (dictParams p f).map (fun x => (x, pointer)) ∧
    c.widAt f.entry = (dictParams p f).map (fun x => (x, 1))

instance (f : SFunc) : Decidable (EntryCredit p c f) := by unfold EntryCredit; infer_instance

end Checks

/-! ## Soundness -/

section Proofs

variable {p : V1.Sierra} {md : Meta} {c : Proposal} {A : Arena} {H : Sierra.RunContext}

/-- The credit held at a state. -/
def Proposal.held (c : Proposal) (A : Arena) (H : Sierra.RunContext) (i : Nat) (V : Env Value) :
    Int := envVal (A.credit H.heap) (c.credAt i) V

/-- The credit returned. -/
def Proposal.returned (c : Proposal) (A : Arena) (H : Sierra.RunContext) (i : Nat)
    (vs : List Value) : Int := slotVal (A.credit H.heap) (c.retAt i) vs

/-- **A branch keeps the credit account.** What is held after it plus what it drew is at most what
was held before. `bounds` is the arena contract at this statement. -/
theorem branch_credit {i b t : Nat} {args xs : List Nat} {V : Env Value} {vals outs : List Value}
    {sem : Sierra.ExecSem} (ok : BranchCredit p md c i args b (t, xs))
    (same : ∀ impl as bs, sourceAt p md i = some (impl, as, bs) → tracked impl = true →
      sem = impl.sem)
    (new : newAt p md i = true → NewBound A H.heap vals)
    (hW : WidthsHold (c.widAt i) V) (hv : V.get args = some vals)
    (rel : (sem H).rel b vals outs) (len : outs.length = xs.length) :
    c.held A H t ((V.drop args).setAll xs outs) + drawAt p md A H i vals ≤ c.held A H i V := by
  obtain ⟨-, ⟨ndx, nd, sub⟩, mv, -⟩ := ok
  dsimp only at ndx nd sub mv
  have after := HairyCairoSpec.Gas.envVal_after (φ := A.credit H.heap) (V := V) (args := args) len
    ndx nd sub
  have split := HairyCairoSpec.Gas.envVal_split (φ := A.credit H.heap) hv (c.credAt i)
  suffices h : slotVal (A.credit H.heap) (named xs (c.credAt t)) outs + drawAt p md A H i vals ≤
      slotVal (A.credit H.heap) (named args (c.credAt i)) vals by
    unfold Proposal.held; omega
  have nn : ∀ (l : List Atom) (vs : List Value), 0 ≤ slotVal (A.credit H.heap) l vs :=
    fun _ _ => HairyCairoSpec.Gas.slotVal_nonneg
  have nil : ∀ vs : List Value, slotVal (A.credit H.heap) [] vs = 0 := fun _ => rfl
  unfold MoveAtoms at mv
  split at mv
  · rename_i as bs src
    obtain rfl := same _ _ _ src rfl
    have d : drawAt p md A H i vals = squashDraw (A.credit H.heap) vals := by
      simp [drawAt, squashAt, src]
    rw [mv.1, nil, d]
    have := HairyCairoSpec.Gas.squashDraw_le (φ := A.credit H.heap) mv.2 rel
    omega
  · rename_i as bs src
    obtain rfl := same _ _ _ src rfl
    have d : drawAt p md A H i vals = -(recordCredit : Int) := by
      simp [drawAt, squashAt, depositAt, src]
    have := HairyCairoSpec.Gas.slots_dictGet (A := A) rel mv.1 mv.2
    rw [d]
    omega
  · rename_i impl as bs ns ng src
    have d : drawAt p md A H i vals = 0 := by
      unfold drawAt squashAt depositAt
      rw [src]
      cases impl <;> simp_all
    rw [d]
    rcases mv with e | ⟨tr, bk⟩
    · rw [e, nil]; have := nn (named args (c.credAt i)) vals; omega
    · obtain rfl := same _ _ _ src tr
      have := HairyCairoSpec.Gas.backed_le bk (φ := A.credit H.heap) (vals := vals) (outs := outs)
        fun a r h => backOf_sound (HairyCairoSpec.Gas.hasWidths_of hW hv)
          (fun e => new (by subst e; simp [newAt, src])) rel h
      omega
  · rename_i src
    have d : drawAt p md A H i vals = 0 := by simp [drawAt, squashAt, depositAt, src]
    rw [mv, nil, d]
    have := nn (named args (c.credAt i)) vals
    omega

/-- **The credit across a call.** -/
theorem call_credit {i e : Nat} {ps args xs : List Nat} {V : Env Value} {vals : List Value}
    (ok : CallAtoms c i e ps args xs) (hv : V.get args = some vals) :
    ∃ k : Int, 0 ≤ k ∧ c.held A H e (Env.ofList ps vals) + k ≤ c.held A H i V ∧
      ∀ rets : List Value, rets.length = xs.length →
        c.held A H (i + 1) ((V.drop args).setAll xs rets) ≤ k + c.returned A H e rets := by
  obtain ⟨-, lens, ⟨ndp, nde, all, sub⟩, ⟨⟨ndx, nd, carry⟩, ndr, from_⟩, -⟩ := ok
  have split := HairyCairoSpec.Gas.envVal_split (φ := A.credit H.heap) hv (c.credAt i)
  have enter := HairyCairoSpec.Gas.envVal_enter (φ := A.credit H.heap) (vals := vals)
    ((HairyCairoSpec.Gas.get_length hv).trans lens.symm) ndp nde all sub
  refine ⟨envVal (A.credit H.heap) (rest args (c.credAt i)) V, HairyCairoSpec.Gas.envVal_nonneg,
    by unfold Proposal.held; omega, fun rets len => ?_⟩
  have after := HairyCairoSpec.Gas.envVal_after (φ := A.credit H.heap) (V := V) (args := args) len
    ndx nd carry
  have back := HairyCairoSpec.Gas.sumBy_subset
    (f := fun a : Atom => a.2.val (A.credit H.heap) rets[a.1]?) (fun a => a.2.val_nonneg _) ndr from_
  unfold Proposal.held Proposal.returned
  unfold slotVal at after ⊢
  omega

/-- **The credit at a return.** -/
theorem ret_credit {i : Nat} {args : List Nat} {V : Env Value} {vs : List Value}
    (ok : RetAtoms c i args) (hv : V.get args = some vs) :
    c.returned A H i vs ≤ c.held A H i V := by
  have split := HairyCairoSpec.Gas.envVal_split (φ := A.credit H.heap) hv (c.credAt i)
  have nn := HairyCairoSpec.Gas.envVal_nonneg (φ := A.credit H.heap) (l := rest args (c.credAt i)) (V := V)
  have back := HairyCairoSpec.Gas.sumBy_subset
    (f := fun a : Atom => a.2.val (A.credit H.heap) vs[a.1]?) (fun a => a.2.val_nonneg _) ok.1 ok.2
  unfold Proposal.held Proposal.returned
  unfold slotVal at split ⊢
  omega

/-- Widths after a branch. -/
theorem branch_widths {i b t : Nat} {args xs : List Nat} {V : Env Value} {vals outs : List Value}
    {sem : Sierra.ExecSem} (ok : BranchCredit p md c i args b (t, xs))
    (same : ∀ impl as bs, sourceAt p md i = some (impl, as, bs) → tracked impl = true →
      sem = impl.sem)
    (hW : WidthsHold (c.widAt i) V) (hv : V.get args = some vals) (pre : (sem H).pre vals)
    (rel : (sem H).rel b vals outs) (len : outs.length = xs.length) :
    WidthsHold (c.widAt t) ((V.drop args).setAll xs outs) := by
  refine HairyCairoSpec.Gas.widths_after hW len fun q hq => ?_
  rcases ok.2.2.2 q hq with h | ⟨nd, mem, h⟩
  · exact .inl h
  · right
    refine ⟨nd, mem, ?_⟩
    split at h
    · rename_i impl as bs src
      obtain rfl := same _ _ _ src h.1
      exact outWidth_sound (HairyCairoSpec.Gas.hasWidths_of hW hv)
        (by rw [argWidths, List.length_map, HairyCairoSpec.Gas.get_length hv]) pre rel h.2
    · exact h.elim

/-- **Widths are an invariant** of every execution from a state where they hold. -/
theorem widths_reach {dom : Nat → Prop} (E : Edges (strictMeaning p md) dom)
    (ok : ∀ i, dom i → CreditOk p md c i)
    (same : ∀ i sem args brs, strictMeaning p md i = some (.invoke sem args brs) →
      ∀ impl as bs, sourceAt p md i = some (impl, as, bs) → tracked impl = true → sem = impl.sem)
    {i j : Nat} {V W : Env Value} (pf : Prefix (strictMeaning p md) H i V j W) (d : dom i)
    (hW : WidthsHold (c.widAt i) V) : WidthsHold (c.widAt j) W := by
  induction pf with
  | here => exact hW
  | @invoke i V sem args brs b vals outs t xs j W hp hv pre rel br len _ ih =>
    have o := ok i d
    unfold CreditOk at o
    simp only [hp] at o
    exact ih (E.invoke d hp br) (branch_widths (o b (List.getElem?_eq_some_iff.mp br).choose _ br)
      (same i _ _ _ hp) hW hv pre rel len)
  | @callIn i V e ps args xs vals j W hp hv _ ih =>
    have o := ok i d
    unfold CreditOk at o
    simp only [hp] at o
    exact ih (E.call d hp).1 (HairyCairoSpec.Gas.widths_enter hW hv o.2.2.2.2.1)
  | @callRet i V e ps args xs vals rets j W hp hv _ len _ ih =>
    have o := ok i d
    unfold CreditOk at o
    simp only [hp] at o
    exact ih (E.call d hp).2 (HairyCairoSpec.Gas.widths_after hW len
      fun q hq => .inl (o.2.2.2.2.2 q hq))

end Proofs

/-! ## Proposing the atoms (untrusted) -/

/-- The dictionary cells of a type: a dictionary or open entry is one cell; a struct's are its
members'; a two-variant enum's payload is the tail of the value, guarded by the selector. -/
def itemsOf (p : V1.Sierra) : Nat → Nat → List Item
  | 0, _ => []
  | fuel + 1, ty =>
    match p.types.lookup ty with
    | none => []
    | some d =>
      let fields := d.args.filterMap typeArg
      let sizes := fields.map fun t => (p.typeSize t).getD 0
      if d.generic == "Felt252Dict" || d.generic == "Felt252DictEntry" then [pointer]
      else if d.generic == "Struct" then
        (fields.zipIdx).flatMap fun (t, k) => (itemsOf p fuel t).map (·.shift (sizes.take k).sum)
      else if d.generic == "Enum" && fields.length == 2 then
        let inner := sizes.foldl max 0
        (fields.zipIdx).flatMap fun (t, k) => (itemsOf p fuel t).map fun it =>
          let it := it.shift (1 + inner - sizes.getD k 0)
          ⟨(0, Felt.ofInt k) :: it.guards, it.cell⟩
      else []

/-- The depth types are searched to. -/
private def depth : Nat := 12

/-- The dictionary cells the results of branch `b` could hold, by their types. -/
def candidates (p : V1.Sierra) (i b : Nat) (impl : Impl) : List (List Item) :=
  let tys : List Nat := match p.stmts[i]? with
    | some (.invoke lf _ _) => ((p.libfuncs.lookup lf).map fun d => d.args.filterMap typeArg).getD []
    | _ => []
  let ty := tys.headD 0
  let fields := ((p.types.lookup ty).map fun d => d.args.filterMap typeArg).getD []
  match impl with
  | .rename | .storeTemp | .storeLocal | .structConstruct | .enumInit _ _ => [itemsOf p depth ty]
  | .structDeconstruct _ => fields.map (itemsOf p depth)
  | .enumMatch _ _ _ | .enumV2 false _ _ => [((fields[b]?).map (itemsOf p depth)).getD []]
  | .dictNew => [[], [pointer]]
  | .dictGet | .dictFinalize => [[pointer]]
  | _ => []

private def atSlots (l : List (List Item)) : List Atom :=
  (l.zipIdx).flatMap fun (its, o) => its.map (o, ·)

private def toVars (xs : List Nat) (l : List Atom) : List Atom :=
  l.filterMap fun (o, it) => (xs[o]?).map (·, it)

/-- Follow the dictionaries from the function entries; at a join, keep what every predecessor
offers. Only `CreditOk` and `EntryCredit` carry authority. A program without dictionaries has no
atoms. -/
def propose (p : V1.Sierra) (md : Meta) (n : Nat) : Proposal := Id.run do
  unless p.types.any (fun (_, d) => d.generic == "Felt252Dict") do return {}
  let mut seen : Array Bool := Array.replicate n false
  let mut cred : Array (List Atom) := Array.replicate n []
  let mut ret : Array (List Atom) := Array.replicate n []
  let mut wid : Array (List (Nat × Nat)) := Array.replicate n []
  let mut work : List Nat := []
  for f in p.funcs do
    seen := seen.setIfInBounds f.entry true
    cred := cred.setIfInBounds f.entry ((dictParams p f).map (·, pointer))
    ret := ret.setIfInBounds f.entry (atSlots (f.rets.map (itemsOf p depth)))
    wid := wid.setIfInBounds f.entry ((dictParams p f).map (·, 1))
    work := f.entry :: work
  -- every statement is revisited only when its atoms or widths shrink
  for _ in [0:64 * n + 64] do
    match work with
    | [] => break
    | i :: more =>
      work := more
      let C := cred[i]?.getD []
      let W := wid[i]?.getD []
      let next : List (Nat × List Atom × List (Nat × Nat)) := match strictMeaning p md i with
        | some (.invoke _ args brs) => brs.zipIdx.map fun ((t, xs), b) =>
          let kept := (rest args C).filter fun a => !xs.contains a.1
          let W0 := W.filter fun q => !args.contains q.1 && !xs.contains q.1
          match sourceAt p md i with
          | some (impl, _, _) =>
            let ws := argWidths W args
            let I := named args C
            let back := match impl with
              | .dictGet => HairyCairoSpec.Gas.keepBack
              | _ => backOf impl b ws
            let O := (atSlots (candidates p i b impl)).filter fun a => match back a with
              | some none => true
              | some (some s) => I.contains s
              | none => false
            let W1 := if tracked impl then (xs.zipIdx).filterMap fun (x, o) =>
              (outWidth impl b ws o).map (x, ·) else []
            (t, kept ++ toVars xs O, W0 ++ W1)
          | none => (t, kept, W0)
        | some (.call e _ args xs) =>
          let kept := (rest args C).filter fun a => !xs.contains a.1
          [(i + 1, kept ++ toVars xs (ret[e]?.getD []),
            W.filter fun q => !args.contains q.1 && !xs.contains q.1)]
        | _ => []
      for (t, C', W') in next do
        if t < n then
          if seen[t]?.getD true then
            let c0 := cred[t]?.getD []
            let w0 := wid[t]?.getD []
            let c1 := c0.filter C'.contains
            let w1 := w0.filter W'.contains
            if c1.length < c0.length || w1.length < w0.length then
              cred := cred.set! t c1
              wid := wid.set! t w1
              work := t :: work
          else
            seen := seen.set! t true
            cred := cred.set! t C'
            wid := wid.set! t W'
            ret := ret.set! t (ret[i]?.getD [])
            work := t :: work
  return ⟨cred, ret, wid⟩

end HairyCairoChecker.Gas.Credits
