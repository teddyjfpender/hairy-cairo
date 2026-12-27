import MeteredOZWideWords

/-! Facts available to the symbolic checker on a selected path. Raw
differences remain field words until the exact borrow has been restored. -/
open CairoVM
open MeteredPayment (B)
open MeteredPayment.Progress (diff diff_nat add_nat bump)

namespace MeteredOZ.Wide
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

inductive Tag where
  | small (e : Expr)
  | nz (e : Expr)
  deriving DecidableEq

def Tag.holds (x : Data) : Tag → Prop
  | .small e => (e.eval x.env).val < B
  | .nz e => e.eval x.env ≠ 0

def Facts (x : Data) (ds : List Tag) := ∀ d ∈ ds, d.holds x

def cutTags (c : Cut) (v : Twins) : List Tag :=
  let low := v.lo.minus av
  let high := v.hi.minus ah
  [.small v.lo,.small v.hi] ++
    match c with
    | .under => [.small (high.plus (lit B))]
    | .equal => [.small low]
    | .short => [.small (low.plus (lit B))]
    | .spare => [.small high,.nz high,.small low]
    | .borrow => [.small high,.nz high,.small (low.plus (lit B))]

def riseTags (r : Rise) (v : Twins) : List Tag :=
  let low := v.lo.plus av
  let high := v.hi.plus ah
  let wrap := high.minus (lit B)
  let gap (e : Expr) := e.minus (lit (B-1))
  [.small v.lo,.small v.hi] ++
    match r with
    | .ok => [.small low,.small high]
    | .carry => [.small (low.minus (lit B)),.small high,.nz (gap high)]
    | .cliff => [.small (low.minus (lit B)),.small high]
    | .overflow => [.small low,.small wrap]
    | .both => [.small (low.minus (lit B)),.small wrap,.nz (gap wrap)]

private theorem fits {a : Nat} (small : a < B) : (Felt.ofNat a).val < B :=
  (Nat.mod_le _ feltModulus).trans_lt small

theorem nonzero {a b : Nat} (ha : a < B) (hb : b < B) (ne : a ≠ b) :
    Felt.sub (Felt.ofNat a) (Felt.ofNat b) ≠ 0 := by
  intro zero
  have e : Felt.toZMod (Felt.ofNat a) - Felt.toZMod (Felt.ofNat b) = 0 := zero
  have same : Felt.ofNat a = Felt.ofNat b := sub_eq_zero.mp e
  simp only [Fin.ext_iff,Felt.ofNat,Nat.mod_eq_of_lt (ha.trans (by decide : B < feltModulus)),
    Nat.mod_eq_of_lt (hb.trans (by decide : B < feltModulus))] at same
  contradiction

private theorem delta (a b : Nat) : Felt.sub (Felt.ofNat a) (Felt.ofNat b) = diff a b := rfl

private theorem add (a b : Nat) : Felt.add (Felt.ofNat a) (Felt.ofNat b) = Felt.ofNat (a+b) :=
  add_nat rfl

variable {x : Data} {p : Pair} {v : Twins}

theorem cut_ok (n : x.amount.small) (m : p.small) (read : v.evaluates x p) :
    Facts x (cutTags (cut p x.amount) v) := by
  obtain ⟨a,b⟩ := n
  obtain ⟨l,h⟩ := m
  have al : av.eval x.env = Felt.ofNat x.amount.lo := (spend_eval x).1
  have ah' : ah.eval x.env = Felt.ofNat x.amount.hi := (spend_eval x).2
  unfold cut
  split_ifs <;>
    simp [Facts,cutTags,Tag.holds,lit,read.1,read.2,al,ah',fits l,fits h,
      delta,bump a,bump b]
  all_goals
    repeat' apply And.intro
  all_goals
    first | apply nonzero h b; omega
          | rw [diff_nat (by omega)]; apply fits; omega
          | apply fits; omega

theorem rise_ok (n : x.amount.small) (m : p.small) (read : v.evaluates x p) :
    Facts x (riseTags (rise p x.amount) v) := by
  obtain ⟨a,b⟩ := n
  obtain ⟨l,h⟩ := m
  have al : av.eval x.env = Felt.ofNat x.amount.lo := (spend_eval x).1
  have ah' : ah.eval x.env = Felt.ofNat x.amount.hi := (spend_eval x).2
  unfold rise
  split_ifs <;>
    simp [Facts,riseTags,Tag.holds,lit,read.1,read.2,al,ah',fits l,fits h,
      add,delta]
  all_goals
    repeat' apply And.intro
  all_goals
    first | apply fits; omega
          | rw [diff_nat (by omega)]; apply fits; omega
          | apply nonzero <;> omega
          | rw [diff_nat (a := p.hi+x.amount.hi) (b := B) (by omega)]
            apply nonzero <;> omega

#print axioms cut_ok
#print axioms rise_ok
#print axioms nonzero
end MeteredOZ.Wide
