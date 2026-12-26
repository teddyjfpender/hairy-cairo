import MeteredPaymentReply
import MeteredPaymentRange

/-! Each covered syscall returns the proposed tag, counter and value. Bounds
refer to the input case and the payment schedule, never the output trace. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Trace CairoVM.Execution.Base MeteredTrace MeteredPrice
open HairyCairoSpec.Host.Payment

namespace MeteredPayment.Progress
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


variable {p : Path} {x : Data} {cls : Class} {m : Store}

structure Creates (m : Store) (x : Data) (ctx : Context) : Prop where
  spender : record m ctx 0 = some (.write (x.budget-37620) layout.spender x.spender)
  payer : record m ctx 7 = some (.write (x.budget-42620) layout.payer x.payer)
  grant : record m ctx 14 = some (.write (x.budget-47620) layout.grant x.grant)

structure Readings (m : Store) (x : Data) (ctx : Context) : Prop where
  payer : record m ctx 0 = some (.read (x.budget-38920) layout.payer x.payer)
  recipient : record m ctx 7 = some (.read (x.budget-43920) layout.recipient x.recipient)
  grant : record m ctx 14 = some (.read (x.budget-48920) layout.grant x.grant)

structure Replies (p : Path) (m : Store) (x : Data) (ctx : Context) : Prop where
  context : record m ctx 0 = some (.info (x.budget-108500) x.caller x.address transfer.selector)
  spender : record m ctx 5 = some (.read (x.budget-109500) layout.spender x.spender)
  grant : 3 ≤ p.count → record m ctx 12 = some (.read (x.budget-114500) layout.grant x.grant)
  payer : 4 ≤ p.count → record m ctx 19 = some (.read (x.budget-119500) layout.payer x.payer)
  debit : 5 ≤ p.count →
    record m ctx 26 = some (.write (x.budget-124500) layout.payer (x.payer-x.amount))
  recipient : 6 ≤ p.count →
    record m ctx 33 = some (.read (x.budget-129500) layout.recipient x.recipient)
  credit : 7 ≤ p.count →
    record m ctx 40 = some (.write (x.budget-134500) layout.recipient (x.recipient+x.amount))
  emit : 8 ≤ p.count → record m ctx 47 = some (.emit (x.budget-139500) [layout.topic] [x.amount])
  charge : 9 ≤ p.count →
    record m ctx 55 = some (.write (x.budget-140500) layout.grant (x.grant-x.amount))

theorem creates {ctx : Context} (ok : Ready .init x) (view : m.read = read (tape .init cls) x) :
    Creates m x ctx := by
  have paid : 52620 ≤ x.budget := ok.paid
  have gas := ok.budget
  constructor
  · apply storage (i := 0) (write := true) (key := layout.spender) (gas := x.budget-37620)
      (value := x.spender) (by omega) (by omega) (by decide) (ok.spender.trans (by decide))
    unfold storagePacket
    rw [view,Nat.sub_sub]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · apply storage (i := 7) (write := true) (key := layout.payer) (gas := x.budget-42620)
      (value := x.payer) (by omega) (by omega) (by decide) (ok.payer.trans (by decide))
    unfold storagePacket
    rw [view,Nat.sub_sub]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · apply storage (i := 14) (write := true) (key := layout.grant) (gas := x.budget-47620)
      (value := x.grant) (by omega) (by omega) (by decide) (ok.grant.trans (by decide))
    unfold storagePacket
    rw [view,Nat.sub_sub]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem readings {ctx : Context} (ok : Ready .balances x)
    (view : m.read = read (tape .balances cls) x) : Readings m x ctx := by
  have paid : 53920 ≤ x.budget := ok.paid
  have gas := ok.budget
  constructor
  · apply storage (i := 0) (write := false) (key := layout.payer) (gas := x.budget-38920)
      (value := x.payer) (by omega) (by omega) (by decide) (ok.payer.trans (by decide))
    unfold storagePacket
    rw [view,Nat.sub_sub]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · apply storage (i := 7) (write := false) (key := layout.recipient) (gas := x.budget-43920)
      (value := x.recipient) (by omega) (by omega) (by decide) (ok.recipient.trans (by decide))
    unfold storagePacket
    rw [view,Nat.sub_sub]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · apply storage (i := 14) (write := false) (key := layout.grant) (gas := x.budget-48920)
      (value := x.grant) (by omega) (by omega) (by decide) (ok.grant.trans (by decide))
    unfold storagePacket
    rw [view,Nat.sub_sub]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem replies (ok : Ready p x) (entered : p ≠ .init) (sent : p ≠ .balances)
    (view : m.read = read (tape p cls) x) :
    Replies p m x (p.ctx x) := by
  have paid : 145500 ≤ x.budget := by
    have h := ok.paid
    cases p <;> first | contradiction | exact h
  have gas := ok.budget
  have sel : (p.ctx x).selector = transfer.selector := by cases p <;> first | contradiction | rfl
  have small := ok.amount
  have r := ok.recipient
  have max : B+B < feltModulus := by decide
  constructor
  · rw [← sel]
    apply info (gas := x.budget-108500) (by omega) (by omega)
      (ok.caller.trans (by decide)) (ok.owner.trans (by decide)) (by rw [sel]; decide)
    unfold infoPacket
    rw [view,Nat.sub_sub]
    cases p <;> first | contradiction | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · apply storage (i := 5) (write := false) (key := layout.spender) (gas := x.budget-109500)
      (value := x.spender) (by omega) (by omega) (by decide) (ok.spender.trans (by decide))
    unfold storagePacket
    rw [view,Nat.sub_sub]
    cases p <;> first | contradiction | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro h
    apply storage (i := 12) (write := false) (key := layout.grant) (gas := x.budget-114500)
      (value := x.grant) (by omega) (by omega) (by decide)
      (ok.grant.trans (by decide))
    unfold storagePacket
    rw [view,Nat.sub_sub]
    cases p <;> simp [Path.count] at h <;> first | contradiction | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro h
    apply storage (i := 19) (write := false) (key := layout.payer) (gas := x.budget-119500)
      (value := x.payer) (by omega) (by omega) (by decide)
      (ok.payer.trans (by decide))
    unfold storagePacket
    rw [view,Nat.sub_sub]
    cases p <;> simp [Path.count] at h <;> first | contradiction | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro h
    have enough : x.amount ≤ x.payer := by
      have law := ok.law
      cases p <;> simp [Path.count,Path.Law] at h law <;> omega
    apply storage (i := 26) (write := true) (key := layout.payer) (gas := x.budget-124500)
      (value := x.payer-x.amount) (by omega) (by omega) (by decide)
      ((Nat.sub_le _ _).trans_lt (ok.payer.trans (by decide)))
    unfold storagePacket
    rw [view,Nat.sub_sub]
    simp only [word,← diff_nat enough]
    cases p <;> simp [Path.count] at h <;> first | contradiction | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro h
    apply storage (i := 33) (write := false) (key := layout.recipient) (gas := x.budget-129500)
      (value := x.recipient) (by omega) (by omega) (by decide)
      (ok.recipient.trans (by decide))
    unfold storagePacket
    rw [view,Nat.sub_sub]
    cases p <;> simp [Path.count] at h <;> first | contradiction | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro h
    apply storage (i := 40) (write := true) (key := layout.recipient) (gas := x.budget-134500)
      (value := x.recipient+x.amount) (by omega) (by omega) (by decide)
      (by omega)
    unfold storagePacket
    rw [view,Nat.sub_sub]
    cases p <;> simp [Path.count] at h <;> first | contradiction | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro h
    apply event (gas := x.budget-139500) (by omega) (by omega) (ok.amount.trans (by decide))
    unfold eventPacket
    rw [view,Nat.sub_sub]
    cases p <;> simp [Path.count] at h <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro h
    have enough : x.amount ≤ x.grant := by
      have law := ok.law
      cases p <;> simp [Path.count,Path.Law] at h law
      omega
    apply storage (i := 55) (write := true) (key := layout.grant) (gas := x.budget-140500)
      (value := x.grant-x.amount) (by omega) (by omega) (by decide)
      ((Nat.sub_le _ _).trans_lt (ok.grant.trans (by decide)))
    unfold storagePacket
    rw [view,Nat.sub_sub]
    simp only [word,← diff_nat enough]
    cases p <;> simp [Path.count] at h
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms creates
#print axioms readings
#print axioms replies
end MeteredPayment.Progress
