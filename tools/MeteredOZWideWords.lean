import MeteredOZWideSelection

/-! Eight independent input limbs. Use the branch equalities to eliminate
known coordinates before checking affine identities. This matters for
zero high differences, the all-ones sentinel and exact carry overflow. -/
open CairoVM CairoVM.Contracts.Metered
open MeteredPayment (B)
open MeteredPayment.Progress (diff diff_nat add_nat)

namespace MeteredOZ.Wide
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

abbrev Expr := Form 8

def Data.env (x : Data) (i : Fin 8) : Felt :=
  Felt.ofNat (match i.val with
    | 0 => x.amount.lo | 1 => x.amount.hi
    | 2 => x.payer.lo | 3 => x.payer.hi
    | 4 => x.recipient.lo | 5 => x.recipient.hi
    | 6 => x.grant.lo | _ => x.grant.hi)

def lit (a : Nat) : Expr := .const (Felt.ofNat a)
def av : Expr := .atom 0
def ah : Expr := .atom 1

structure Twins where
  lo : Expr
  hi : Expr

def Twins.evaluates (f : Twins) (x : Data) (z : Pair) : Prop :=
  f.lo.eval x.env = Felt.ofNat z.lo ∧ f.hi.eval x.env = Felt.ofNat z.hi

def spend : Twins := ⟨av,ah⟩

def debit (u : Branch) : Twins :=
  ⟨.atom 2,if u.debit.tie then ah else .atom 3⟩

def credit (u : Branch) : Twins :=
  ⟨.atom 4,if u.credit = .cliff then (lit (B-1)).minus ah else .atom 5⟩

def grantWords (u : Branch) : Twins :=
  match u.gate with
  | .unlimited => ⟨lit (B-1),lit (B-1)⟩
  | .finite cap c => ⟨if cap then lit (B-1) else .atom 6,if c.tie then ah else .atom 7⟩
  | .direct => ⟨.atom 6,.atom 7⟩

variable {x : Data} {u : Branch}

theorem spend_eval (x : Data) : spend.evaluates x x.amount := by
  simp only [Twins.evaluates,spend,av,ah,Form.run_atom]
  exact ⟨rfl,rfl⟩

private theorem tie_hi {a b : Pair} (eq : (cut a b).tie) : a.hi = b.hi := by
  unfold cut at eq
  split_ifs at eq <;> first | assumption | contradiction

theorem debit_eval (h : Fits u x) (used : ¬u.gate.denied) :
    (debit u).evaluates x x.payer := by
  simp only [Twins.evaluates,debit,Form.run_atom]
  refine ⟨rfl,?_⟩
  split
  · rename_i tie
    rw [tie_hi (a := x.payer) (b := x.amount) (by rw [h.debit used]; exact tie)]
    exact (spend_eval x).2
  · rw [Form.run_atom]; rfl

theorem credit_eval (h : Fits u x) (used : ¬u.debit.denied) :
    (credit u).evaluates x x.recipient := by
  simp only [Twins.evaluates,credit,Form.run_atom]
  refine ⟨rfl,?_⟩
  split
  · rename_i cliff
    have stop : x.recipient.hi + x.amount.hi = B-1 := by
      have eq := (h.credit used).trans cliff
      unfold rise at eq
      split_ifs at eq ; assumption
    rw [Form.run_minus,lit,Form.run_const,show ah.eval x.env = _ from (spend_eval x).2,
      ← stop]
    exact (diff_nat (Nat.le_add_left _ _)).trans (congrArg Felt.ofNat (Nat.add_sub_cancel ..))
  · rw [Form.run_atom]; rfl

theorem grant_eval (h : Fits u x) (used : ¬u.gate.directCall) :
    (grantWords u).evaluates x x.grant := by
  unfold grantWords
  split
  · rename_i eq
    obtain ⟨lo,hi⟩ := unlimited_spec h eq
    simp [Twins.evaluates,lit,lo,hi]
  · rename_i cap c eq
    obtain ⟨last,_,sub⟩ := finite_spec h eq
    constructor
    · change (if cap then lit (B-1) else Form.atom 6).eval x.env = _
      split
      · rename_i hc
        rw [lit,Form.run_const,last.mpr hc]
      · rw [Form.run_atom]; rfl
    · change (if c.tie then ah else Form.atom 7).eval x.env = _
      split
      · rename_i ht
        rw [tie_hi (a := x.grant) (b := x.amount) (by rw [sub]; exact ht)]
        exact (spend_eval x).2
      · rw [Form.run_atom]; rfl
  · rename_i eq
    rw [eq] at used
    exact False.elim (used rfl)

#print axioms spend_eval
#print axioms debit_eval
#print axioms credit_eval
#print axioms grant_eval
end MeteredOZ.Wide
