import MeteredCounterPolicyStage

/-! The complete system transcript of a paired call. The operation for
the callback must still match the independent child receipt. The event
data, reply, event key and panic message occupy distinct private cells. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback
set_option maxRecDepth 8192

variable {m : Store} {q : Request} {st : Stage} {g amount left : Nat}
local notation "old" => q.before.get key
local notation "target" => q.before.get ownerKey
local notation "pathway" => st.plan q.before amount g left
local notation "out" => st.receipt q.before amount g left

private theorem issuedOf {ctx : Context} {stop i : Nat} {sites : List (Option (Address × Nat))}
    {ops : List Op} (h : Transcript m ctx stop i sites ops) :
    issued m ctx stop i sites ops := by
  induction h with
  | nil => simp [issued]
  | @cons i a d sites op tail b p eq recd _ ih =>
    subst i
    simp [issued,p,recd,ih]

private def visitsAt : Stage → List (Option (Address × Nat))
  | .denied => [some (⟨1,17⟩,0),some (⟨1,17⟩,7)]
  | .underflow => [some (⟨1,17⟩,0),some (⟨1,17⟩,7),some (⟨1,17⟩,17)]
  | .write => [some (⟨1,17⟩,0),some (⟨1,17⟩,7),some (⟨1,17⟩,17),some (⟨1,17⟩,24)]
  | _ => [some (⟨1,17⟩,0),some (⟨1,17⟩,7),some (⟨1,17⟩,17),some (⟨1,17⟩,24),some (⟨1,17⟩,31)]

private theorem sites :
    visits contract.sites ((pathway).fixture q external228 out).fixture = visitsAt st := by
  cases st <;> rfl

private theorem callback (read : m.read = (pathway).view q out)
    (address : (target) < 2^251) (bound : g < 2^64)
    (funds : 66000 ≤ g) (cost : left ≤ g-5000-51000)
    (live : q.ctx.emptyDeployments = false) (distinct : (target) ≠ q.ctx.address) :
    record m q.ctx 7 = some (route q.before g left st.bit) := by
  have request : CallAt m (g-5000) target := by
    refine ⟨?_,?_,?_,?_,?_,(Nat.sub_le ..).trans_lt bound,address⟩
    all_goals rw [read]; rfl
  have args : span m 3 11 = some [] := by unfold span pointer words; rw [read]; rfl
  have bit : st.bit.toNat < feltModulus := by cases st <;> decide
  have reply : span m 3 15 = some [st.bit.toNat] := by
    have cell : m.read ⟨33,1⟩ = some (word st.bit.toNat) := by rw [read]; rfl
    exact Buffer.via (i := 15) (by rw [read]; rfl) (by rw [read]; cases st <;> rfl)
      (Buffer.singleton cell bit) (show 1 ≤ 4096 by decide)
  have gas : m.read ⟨3,13⟩ = some (word left) := by rw [read]; rfl
  have tag : m.read ⟨3,14⟩ = some (word 0) := by rw [read]; rfl
  have small : left < feltModulus := by
    have : 2^64 < feltModulus := by decide
    omega
  rw [decodeCall request,args,scalarWord gas small,scalarWord tag (by decide),reply]
  have edge : callOp q.ctx (g-5000) (target) delegatedSelector [] left 0
      [st.bit.toNat] = some (route q.before g left st.bit) :=
    callOp_invoke.mpr ⟨live,distinct,by omega,cost,by decide⟩
  simpa using edge

private theorem balance (read : m.read = (pathway).view q out)
    (valid : (old) < 2^128) (bound : left+100 < 2^64)
    (paid : 4900 ≤ left) (permitted : st ≠ .denied) :
    record m q.ctx 17 = some (.read (left+100) key old) := by
  have req : BalanceRead m (left+100) key := by
    refine ⟨?_,?_,?_,?_,bound,by decide⟩
    all_goals rw [read]; cases st <;> first | contradiction | rfl
  have fuel : m.read ⟨3,21⟩ = some (word (left+100-5000)) := by
    rw [read]; cases st <;> first | contradiction | rfl
  have tag : m.read ⟨3,22⟩ = some (word 0) := by
    rw [read]; cases st <;> first | contradiction | rfl
  have value : m.read ⟨3,23⟩ = some (word old) := by
    rw [read]; cases st <;> first | contradiction | rfl
  rw [req.response,if_neg (by omega),scalarWord fuel ((Nat.sub_le ..).trans_lt
    (bound.trans (by decide))),scalarWord tag (by decide),scalarWord value (valid.trans (by decide))]
  simp

private theorem request (read : m.read = (pathway).view q out)
    (valid : (old) < 2^128) (bound : left+100 < 2^64)
    (permitted : st ≠ .denied) (enough : st ≠ .underflow) :
    WriteAt m 24 (left+100-5000) key ((old)-amount) := by
  refine ⟨?_,?_,?_,?_,?_,(Nat.sub_le ..).trans_lt bound,by decide,
    (Nat.sub_le ..).trans_lt (valid.trans (by decide))⟩
  all_goals rw [read]; cases st <;> first | contradiction | rfl

private theorem event (read : m.read = (pathway).view q out)
    (fits : amount < 2^128) (bound : left+100 < 2^64)
    (attempt : st = .event ∨ st = .success) :
    EmitAt m (left+100-5000-5000) amount := by
  refine ⟨?_,?_,?_,?_,(Nat.sub_le ..).trans_lt ((Nat.sub_le ..).trans_lt bound)⟩
  · rw [read]; rcases attempt with rfl|rfl <;> rfl
  · rw [read]; rcases attempt with rfl|rfl <;> rfl
  · unfold span pointer words scalar
    rw [read]; rcases attempt with rfl|rfl <;> rfl
  · have cell : m.read ⟨34,0⟩ = some (word amount) := by
      rw [read]; rcases attempt with rfl|rfl <;> rfl
    exact Buffer.via (i := 35) (by rw [read]; rcases attempt with rfl|rfl <;> rfl)
      (by rw [read]; rcases attempt with rfl|rfl <;> rfl)
      (Buffer.singleton cell (fits.trans (by decide))) (show 1 ≤ 4096 by decide)

theorem transcript (valid : (old) < 2^128) (fits : amount < 2^128)
    (address : (target) < 2^251) (live : q.ctx.emptyDeployments = false)
    (distinct : (target) ≠ q.ctx.address) (bound : g < 2^64) (funds : 66000 ≤ g)
    (low : 4900 ≤ left) (cost : left ≤ g-5000-51000)
    (how : st.covers amount old left) : (pathway).Issued q external228 out := by
  intro m read
  have start := read
  unfold Stage.plan Plan.prefixPlan at start
  obtain ⟨seen,base⟩ := Update.paidRead start bound (by omega) (address.trans (by decide))
  change record m q.ctx 0 = some (.read g ownerKey target) at seen
  have call := callback read address bound funds cost live distinct
  rw [sites]
  apply issuedOf
  by_cases deny : st = .denied
  · subst st
    exact .cons base rfl seen (.cons base rfl call .nil)
  have small : left+100 < 2^64 := by omega
  have checked := balance read valid small low deny
  by_cases short : st = .underflow
  · subst st
    exact .cons base rfl seen (.cons base rfl call (.cons base rfl checked .nil))
  have req := request read valid small deny short
  by_cases unpaid : st = .write
  · subst st
    have poor : left < 9900 := how.2
    have failed : record m q.ctx 24 =
        some (.storageFailure (left+100-5000) key (some ((old)-amount))) := by
      apply req.reject (by omega)
      · rw [read]; rfl
      · rw [read]; rfl
      · unfold span pointer words scalar; rw [read]; rfl
    exact .cons base rfl seen (.cons base rfl call (.cons base rfl checked (.cons base rfl failed .nil)))
  have attempt : st = .event ∨ st = .success := by cases st <;> simp_all
  have full : 5000 ≤ left+100-5000 := by
    rcases attempt with rfl|rfl <;> simp only [Stage.covers] at how <;> omega
  have saved : record m q.ctx 24 = some (.write (left+100-5000) key ((old)-amount)) := by
    apply req.issue full
    all_goals rw [read]; rcases attempt with rfl|rfl <;> rfl
  have sent := event read fits small attempt
  rcases attempt with rfl|rfl
  · have short : left < 10900 := how.2.2
    have failed : record m q.ctx 31 =
        some (.eventFailure (left+100-5000-5000) [decreasedKey] [amount]) := by
      apply sent.reject (by omega)
      · rw [read]; rfl
      · rw [read]; rfl
      · unfold span pointer words scalar; rw [read]; rfl
    exact .cons base rfl seen (.cons base rfl call (.cons base rfl checked
      (.cons base rfl saved (.cons base rfl failed .nil))))
  · have enough : 10900 ≤ left := how.2
    have done : record m q.ctx 31 =
        some (.emit (left+100-5000-5000) [decreasedKey] [amount]) := by
      apply sent.issue (by omega)
      all_goals rw [read]; rfl
    exact .cons base rfl seen (.cons base rfl call (.cons base rfl checked
      (.cons base rfl saved (.cons base rfl done .nil))))

#print axioms transcript
end MeteredCounter.Callback
