import MeteredPaymentPackets

/-! Recover the complete ordered effects from the checked transcript. The
number of calls is forced by the returned system pointer and by each packet's
validated width. No assumption about the number of visited hints is needed. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open HairyCairoSpec.Host.Payment

namespace MeteredPayment

/-- Actual gas at each request, retained in execution order. -/
structure Counters where
  info : Nat
  spender : Nat
  grant : Nat
  payer : Nat
  debit : Nat
  recipient : Nat
  credit : Nat
  event : Nat
  charge : Nat

def requests (ctx : Context) (n : Nat) (u : Amounts) (g : Counters) : List Op :=
  [.info g.info ctx.caller ctx.address ctx.selector,
   .read g.spender layout.spender ctx.caller, .read g.grant layout.grant u.grant.val,
   .read g.payer layout.payer u.payer.val, .write g.debit layout.payer u.debit.val,
   .read g.recipient layout.recipient u.recipient.val,
   .write g.credit layout.recipient u.credit.val, .emit g.event [layout.topic] [n],
   .write g.charge layout.grant u.remaining.val]

variable {m : Store} {ctx : Context} {ops : List Op} {i stop : Nat}
  {sites : List (Option (Address × Nat))}

private theorem positive (x : Op) : 0 < x.size := by
  cases x <;> simp [Op.size]
  split <;> decide

private theorem fits (ok : Transcript m ctx stop i sites ops) : i ≤ stop := by
  induction ok with
  | nil => exact le_rfl
  | cons _ _ _ _ ih => exact Nat.le_trans (Nat.le_add_right _ _) ih

theorem done (ok : Transcript m ctx i i sites ops) : ops = [] := by
  cases ok with
  | nil => rfl
  | @cons _ _ _ _ x _ _ _ _ _ tail =>
    have := fits tail
    have := positive x
    omega

theorem pop (ok : Transcript m ctx stop i sites ops) (more : i < stop) :
    ∃ x xs vs, ops = x :: xs ∧ record m ctx i = some x ∧
      Transcript m ctx stop (i+x.size) vs xs := by
  cases ok with
  | nil => exact False.elim (Nat.lt_irrefl _ more)
  | cons _ _ h tail => exact ⟨_,_,_,rfl,h,tail⟩

private theorem small (n : Small) : n.val < feltModulus :=
  Nat.lt_trans n.isLt (by decide)

variable {u : Amounts} {a : Felt}

/-- Repeated writes, reordered keys, and an extra publication are all
excluded. The result includes the tentative traffic, prior to any parent
settlement. -/
theorem transcript (p : Ports m a) (math : Arithmetic m a.val u)
    (common : All m goal.common) (bound : ctx.caller < feltModulus)
    (ok : Transcript m ctx 62 0 sites ops) :
    ∃ g, ops = requests ctx a.val u g := by
  simp only [goal,append] at common
  obtain ⟨_,context,_,pub,s,g,b,d,r,c,k⟩ := common
  obtain ⟨x,xs,_,first,reply,tail⟩ := pop ok (by decide)
  obtain ⟨gi,rfl,who⟩ := infoPacket p context reply
  obtain ⟨x,xs,_,second,reply,tail⟩ := pop (i := 5) tail (by decide)
  obtain ⟨gs,rfl⟩ := readPacket p s (by decide) bound who reply
  obtain ⟨x,xs,_,third,reply,tail⟩ := pop (i := 12) tail (by decide)
  obtain ⟨gg,rfl⟩ := readPacket p g (by decide) (small u.grant) math.grant reply
  obtain ⟨x,xs,_,fourth,reply,tail⟩ := pop (i := 19) tail (by decide)
  obtain ⟨gp,rfl⟩ := readPacket p b (by decide) (small u.payer) math.payer reply
  obtain ⟨x,xs,_,fifth,reply,tail⟩ := pop (i := 26) tail (by decide)
  obtain ⟨gd,rfl⟩ := writePacket p d (by decide) (small u.debit) math.debit reply
  obtain ⟨x,xs,_,sixth,reply,tail⟩ := pop (i := 33) tail (by decide)
  obtain ⟨gr,rfl⟩ := readPacket p r (by decide) (small u.recipient) math.recipient reply
  obtain ⟨x,xs,_,seventh,reply,tail⟩ := pop (i := 40) tail (by decide)
  obtain ⟨gc,rfl⟩ := writePacket p c (by decide) (small u.credit) math.credit reply
  obtain ⟨x,xs,_,eighth,reply,tail⟩ := pop (i := 47) tail (by decide)
  obtain ⟨ge,rfl⟩ := eventPacket p pub k reply
  obtain ⟨x,xs,_,ninth,reply,tail⟩ := pop (i := 55) tail (by decide)
  obtain ⟨gk,rfl⟩ := writePacket p k (by decide) (small u.remaining) math.remaining reply
  refine ⟨⟨gi,gs,gg,gp,gd,gr,gc,ge,gk⟩,?_⟩
  rw [first,second,third,fourth,fifth,sixth,seventh,eighth,ninth,done (i := 62) tail]
  rfl

variable {q : Request} {r : Receipt} {w : Witness}

theorem issued (c : Certified q transfer r w m) (args : q.args = #[a])
    (ok : recognized q.cls) (success : r.outcome.panic = false) :
    a.val < B ∧ r.outcome.words = [] ∧ r.stop = 62 ∧
    ∃ u g, Arithmetic m a.val u ∧ r.ops = requests q.ctx a.val u g := by
  obtain ⟨top,common,alt⟩ := path c ok success
  have facts := common
  simp only [goal,append] at facts
  obtain ⟨p,stop,empty⟩ := ports c args top facts.1
  obtain ⟨u,math⟩ := arithmetic (narrow c) p facts.2.2.1 alt
  have valid := c.valid
  simp only [Request.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have caller : q.ctx.caller < feltModulus :=
    Nat.lt_trans valid.1.1.1.1.1.1.1.1 (by decide)
  have journal := c.journal
  rw [stop] at journal
  obtain ⟨g,ops⟩ := transcript p math common caller journal
  exact ⟨p.typed,empty,stop,u,g,math,ops⟩

end MeteredPayment
