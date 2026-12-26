import MeteredPaymentFacts

/-! Recover natural-number conservation and the actual calldata amount
from assigned accumulator and range-check cells. In particular both sides
of the repeated allowance comparison are handled, even if hints disagree. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredPayment

abbrev B := 2^128
abbrev Small := Fin B

private theorem room : B+B < feltModulus := by decide

private theorem bounded {n : Nat} (small : n < B) : n < feltModulus := by
  have := room
  omega

private theorem move {x k z : Nat} {s : Int} {v : Value}
    (h : ValueSum (ptr s x) (word k) v)
    (e : (Fin.ofNat feltModulus x + Felt.ofNat k).val = z) :
    v = ptr s z := by
  obtain ⟨b,off,rfl⟩ := h
  rw [← off.2.2,e]
  rfl

/-- Invariants carried from the entry stack and calldata into the body. -/
structure Ports (m : Store) (a : Felt) : Prop where
  system : slot m 17 = ptr 3 0
  range : slot m 15 = ptr 2 2
  argument : slot m 18 = word a.val
  typed : a.val < B

variable {q : Request} {m : Store} {r : Receipt} {w : Witness} {a : Felt}

theorem ports (c : Certified q transfer r w m) (args : q.args = #[a])
    (top : w.fixture.final.ap = 120) (facts : All m wrapper) :
    Ports m a ∧ r.stop = 62 ∧ r.outcome.words = [] := by
  obtain ⟨rc,sys,calldata,first⟩ := initialCells c args
  simp only [wrapper,head,Fact.Holds] at facts
  obtain ⟨param,size,range,system,arg,stop,returned,lo,hi,_⟩ := facts
  rw [rc] at range size
  rw [calldata] at param
  rw [sys] at system
  rw [system] at stop
  have entry : slot m 10 = .felt a := (fixed first param).symm
  obtain ⟨n,h⟩ := narrow c 1 _ size
  have valid : a.val = n.val := by
    have eq := congrArg Fin.val (Value.felt.inj (entry.symm.trans h))
    simpa only [word,Felt.ofNat,Nat.mod_eq_of_lt (bounded n.isLt)] using eq
  have ptrEq : slot m 109 = ptr 3 62 := move stop (by decide)
  have systemOut := slot_eq c.system
  have start := slot_eq c.start
  have finish := slot_eq c.finish
  rw [top] at systemOut start finish
  have amount : slot m 18 = word a.val := by
    rw [arg,entry]
    simp [word,Felt.ofNat,Nat.mod_eq_of_lt a.isLt]
  have ends : w.lo = w.hi := Value.relocatable.inj
    (start.symm.trans (lo.trans (hi.symm.trans finish)))
  have count := c.span.2
  rw [ends] at count
  refine ⟨⟨system,move range (by decide),amount,valid ▸ n.isLt⟩,?_,?_⟩
  · exact congrArg Address.offset (Value.relocatable.inj (systemOut.symm.trans (returned.trans ptrEq)))
  · exact List.length_eq_zero_iff.mp (by omega)

private theorem natural {x y z : Nat} (hx : x < B) (hy : y < B) (hz : z < B)
    (rel : ValueSum (word x) (word y) (word z)) : z = x+y := by
  have h := room
  have sum : x+y < feltModulus := by omega
  exact val (bounded hz) sum (appendWord sum rel)

private theorem cancel {x : Value} {y z t : Nat}
    (first : ValueSum (word t) (word y) (word z))
    (second : ValueSum x (word y) (word z)) : x = word t := by
  cases x with
  | relocatable =>
    obtain ⟨_,_,impossible⟩ := second
    contradiction
  | felt u =>
    have eq : u + Felt.ofNat y = Felt.ofNat t + Felt.ofNat y :=
      Value.felt.inj (Eq.trans (Eq.symm second) first)
    exact congrArg Value.felt (add_right_cancel eq)

/-- If the second comparison selected the smaller grant after the first
one had already established coverage, its extra range cell would have to
contain a nonnegative difference plus 2^128. -/
private theorem sameDebit {t : Small}
    (bound : Narrow m) (p : Ports m a) (old : slot m 85 = word t.val)
    (valid : ValueSum (slot m 85) (slot m 18) (slot m 42))
    (other : ValueSum (slot m 87) (slot m 18) (slot m 42))
    (grant : Small) (g : slot m 42 = word grant.val)
    (alt : All m goal.left ∨ All m goal.right) : slot m 92 = word a.val := by
  rcases alt with base | branch
  · have copy : slot m 92 = slot m 18 := base _ List.mem_cons_self
    exact copy.trans p.argument
  simp only [goal,head,Fact.Holds] at branch
  obtain ⟨added,cell,_⟩ := branch
  rw [p.argument,g,old] at valid
  rw [p.argument,g] at other
  rw [cancel valid other] at added
  rw [p.range] at cell
  obtain ⟨v,hv⟩ := bound (2+9) _ cell
  have h := room
  have sum : t.val+B < feltModulus := by omega
  have eq := val (bounded v.isLt) sum (hv.symm.trans (appendWord sum added))
  have small : v.val < B := v.isLt
  rw [eq] at small
  exact False.elim ((Nat.not_lt_of_ge (Nat.le_add_left B t.val)) small)

/-- The three read values and the three proposed writes, with the contents
of the individual slots kept for matching against the syscall records. -/
structure Amounts where
  grant : Small
  payer : Small
  recipient : Small
  debit : Small
  credit : Small
  remaining : Small

structure Arithmetic (m : Store) (n : Nat) (u : Amounts) : Prop where
  grant : slot m 42 = word u.grant.val
  payer : slot m 49 = word u.payer.val
  recipient : slot m 63 = word u.recipient.val
  debit : slot m 52 = word u.debit.val
  credit : slot m 66 = word u.credit.val
  remaining : slot m 94 = word u.remaining.val
  enough : u.payer.val = u.debit.val + n
  added : u.credit.val = u.recipient.val + n
  charged : u.grant.val = u.remaining.val + n

theorem arithmetic (bound : Narrow m) (p : Ports m a) (facts : All m balances)
    (alt : All m goal.left ∨ All m goal.right) :
    ∃ u, Arithmetic m a.val u := by
  simp only [balances,head,Fact.Holds] at facts
  obtain ⟨g,b,pay,d,r,add,c,first,check,other,shift,last,k,_⟩ := facts
  rw [p.range] at g b d r c check shift
  rw [show slot m 90 = ptr 2 12 from move shift (by decide)] at k
  obtain ⟨grant,hg⟩ := bound (2+3) _ g
  obtain ⟨payer,hp⟩ := bound (2+4) _ b
  obtain ⟨debit,hd⟩ := bound (2+5) _ d
  obtain ⟨recipient,hr⟩ := bound (2+6) _ r
  obtain ⟨credit,hc⟩ := bound (2+7) _ c
  obtain ⟨test,ht⟩ := bound (2+8) _ check
  obtain ⟨remaining,hk⟩ := bound (12+0) _ k
  have debitArg := sameDebit bound p ht first other grant hg alt
  rw [hp,hd,p.argument] at pay
  rw [hc,hr,p.argument] at add
  rw [hg,hk,debitArg] at last
  exact ⟨⟨grant,payer,recipient,debit,credit,remaining⟩,
    hg,hp,hr,hd,hc,hk,natural debit.isLt p.typed payer.isLt pay,
    natural recipient.isLt p.typed credit.isLt add,
    natural remaining.isLt p.typed grant.isLt last⟩

end MeteredPayment
