import MeteredCounterCorrespondence

/-! Small consumer controls. All examples use the public composition theorem and
the exact original class. The bounds here are examples, never proof domains. -/

namespace MeteredCounter.Source.Examples

open CairoVM.Contracts.Metered
open MeteredCounter.Policy
open MeteredSchedule

private def initial : World := ⟨[], []⟩
private theorem valid : Valid initial := empty []
private def readCommand (gas : Fin (2^64)) (steps : Nat) : Command :=
  ⟨⟨9,gas,steps⟩,.get⟩

-- The entry charge and the VM bound are admission checks. Neither produces a panic.
example : ¬ ∃ r, accepted 77 (readCommand 9999 4096) initial r := by
  rw [progress valid]
  exact fun fit => (show ¬ 10000 ≤ 9999 by decide) fit.1

example : ¬ ∃ r, accepted 77 (readCommand 19480 27) initial r := by
  rw [progress valid]
  exact fun fit => (show ¬ 28 ≤ 27 by decide) fit.2

private def deploy (gas : Fin (2^64)) : Command :=
  ⟨⟨9,gas,4096⟩,.create 17 10⟩

private def add (gas : Fin (2^64)) : Command :=
  ⟨⟨9,gas,4096⟩,.increase 4⟩

private def subtract (gas : Fin (2^64)) : Command :=
  ⟨⟨9,gas,4096⟩,.decrease 3⟩

-- One unit below the second write. The history retains the attempt. The next
-- getter sees the rolled-back world. Repeat with the exact funding for success.
private def jobs : List Command :=
  [deploy 35749, readCommand 19480 28, deploy 35750, add 49989, readCommand 19480 28,
   add 49990, subtract 129399, subtract 129400, readCommand 19480 28]

private def results : List Receipt :=
  let s := Constructor.after initial 17 10
  let u := Increase.after s 4
  [Constructor.deniedSecond initial 17 10 9999, success initial 19480,
   Constructor.accepted initial 17 10 10000, Increase.noEvent s 4 10999, success s 19480,
   Increase.accepted s 4 11000, Decrease.missed u 65999, Decrease.missed u 66000, success u 19480]

private def finalWorld := Increase.after (Constructor.after initial 17 10) 4

example (src : ByteArray) (ok : accepts src) (env : Environment) :
    observed CheckedClass.compiled CheckedClass.table 77 initial (schedule jobs) results finalWorld ∧
    Sequence env 77 initial jobs results finalWorld ∧ finalWorld.get key = 21 := by
  have law := compose ok
  have runs := (law.image.many 77 initial jobs results finalWorld valid).1.mpr
    (show model initial (schedule jobs) = some (results,finalWorld) from rfl)
  exact ⟨runs, (law.histories env 77 initial jobs results finalWorld valid).mp runs, rfl⟩

end MeteredCounter.Source.Examples
