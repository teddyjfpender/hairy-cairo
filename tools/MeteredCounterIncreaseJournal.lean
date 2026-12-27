import MeteredCounterIncreasePlan
import MeteredCounterUpdateLow
import MeteredCounterWrite

/-! The complete checked transcript under each funded-read plan. The
private event arrays and both failed-syscall buffers are read through
the same segmented memory used by the machine. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Increase
set_option maxRecDepth 8192
variable {q : Request} {m : Store} {g amount : Nat} {stage : Stage}
local notation "old" => q.before.get key
local notation "pathway" => stage.plan q.before amount g
local notation "out" => stage.receipt q.before amount g

private def visitsAt : Stage → List (Option (Address × Nat))
  | .overflow => [some (⟨1,17⟩,0)]
  | .write => [some (⟨1,17⟩,0),some (⟨1,17⟩,7)]
  | _ => [some (⟨1,17⟩,0),some (⟨1,17⟩,7),some (⟨1,17⟩,14)]

private theorem sites :
    visits contract.sites ((pathway).fixture q external112 out).fixture = visitsAt stage := by
  cases stage <;> rfl

private theorem request (read : m.read = (pathway).view q out)
    (bound : g < 2^64) (room : (old)+amount < feltModulus) (attempt : stage ≠ .overflow) :
    WriteAt m 7 (g-5000) key ((old)+amount) := by
  refine ⟨?_,?_,?_,?_,?_,(Nat.sub_le ..).trans_lt bound,by decide,room⟩
  all_goals rw [read]; cases stage <;> first | contradiction | rfl

private theorem writes (read : m.read = (pathway).view q out)
    (req : WriteAt m 7 (g-5000) key ((old)+amount)) (paid : 5000 ≤ g-5000)
    (attempt : stage = .event ∨ stage = .success) :
    record m q.ctx 7 = some (.write (g-5000) key ((old)+amount)) := by
  apply req.issue paid
  all_goals rw [read]; rcases attempt with rfl|rfl <;> rfl

private theorem event (read : m.read = (pathway).view q out)
    (bound : g < 2^64) (fits : amount < 2^128)
    (attempt : stage = .event ∨ stage = .success) :
    EmitAt m (g-5000-5000) amount := by
  refine ⟨?_,?_,?_,?_,(Nat.sub_le ..).trans_lt ((Nat.sub_le ..).trans_lt bound)⟩
  · rw [read]; rcases attempt with rfl|rfl <;> rfl
  · rw [read]; rcases attempt with rfl|rfl <;> rfl
  · unfold span pointer words scalar
    rw [read]; rcases attempt with rfl|rfl <;> rfl
  · have cell : m.read ⟨34,0⟩ = some (word amount) := by
      rw [read]; rcases attempt with rfl|rfl <;> rfl
    exact Buffer.via (i := 18) (by rw [read]; rcases attempt with rfl|rfl <;> rfl)
      (by rw [read]; rcases attempt with rfl|rfl <;> rfl)
      (Buffer.singleton cell (fits.trans (by decide))) (show 1 ≤ 4096 by decide)

/-- Every memory record accounts for exactly one site. The event-failure
plan still includes the earlier successful write. -/
theorem transcript (valid : (old) < 2^128) (fits : amount < 2^128)
    (bound : g < 2^64) (route : stage.covers amount old g) :
    (pathway).Issued q external112 out := by
  intro m read
  have paid : 5000 ≤ g := by cases stage <;> simp [Stage.covers] at route <;> omega
  have start := read
  unfold Stage.plan begin at start
  obtain ⟨seen,base⟩ := Update.paidRead start bound paid (valid.trans (by decide))
  change record m q.ctx 0 = some (.read g key old) at seen
  rw [sites]
  by_cases high : stage = .overflow
  · subst stage
    change issued m q.ctx 7 0 _ [.read g key old]
    simp [issued,visitsAt,base,seen,Op.size]
  have room : (old)+amount < feltModulus := by
    have : 2^128+2^128 < feltModulus := by decide
    omega
  have req := request read bound room high
  by_cases low : stage = .write
  · subst stage
    have short : g < 10000 := route.2.1
    have failed : record m q.ctx 7 = some (.storageFailure (g-5000) key (some ((old)+amount))) := by
      apply req.reject (by omega)
      · rw [read]; rfl
      · rw [read]; rfl
      · unfold span pointer words scalar; rw [read]; rfl
    change issued m q.ctx 16 0 _ [.read g key old,.storageFailure (g-5000) key (some ((old)+amount))]
    simp [issued,visitsAt,base,seen,failed,Op.size]
  have attempt : stage = .event ∨ stage = .success := by cases stage <;> simp_all
  have funds : 5000 ≤ g-5000 := by
    rcases attempt with rfl|rfl <;> simp [Stage.covers] at route <;> omega
  have saved := writes read req funds attempt
  have sent := event read bound fits attempt
  rcases attempt with rfl|rfl
  · have short : g < 11000 := route.2.1
    have denied : record m q.ctx 14 = some (.eventFailure (g-5000-5000) [increasedKey] [amount]) := by
      apply sent.reject (by omega)
      · rw [read]; rfl
      · rw [read]; rfl
      · unfold span pointer words scalar; rw [read]; rfl
    change issued m q.ctx 24 0 _ [.read g key old,.write (g-5000) key ((old)+amount),
      .eventFailure (g-5000-5000) [increasedKey] [amount]]
    simp [issued,visitsAt,base,seen,saved,denied,Op.size]
  · have full : 11000 ≤ g := route.1
    have done : record m q.ctx 14 = some (.emit (g-5000-5000) [increasedKey] [amount]) := by
      apply sent.issue (by omega)
      all_goals rw [read]; rfl
    change issued m q.ctx 22 0 _ [.read g key old,.write (g-5000) key ((old)+amount),
      .emit (g-5000-5000) [increasedKey] [amount]]
    simp [issued,visitsAt,base,seen,saved,done,Op.size]

#print axioms transcript
end MeteredCounter.Increase
