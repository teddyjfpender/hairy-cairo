import HairyCairoSpec.Trust.OsLoaderSchedule

/-! # Accounting for both the validator and the direct OS task

Each ordinary OS task occupies at least one range cell, because the
closing code rules out identical input and output addresses. Count it
separately from the eleven cells used by the loader. This stronger
bound applies only when every task has the ordinary OS evidence.
-/

namespace HairyCairoSpec.Trust.OsLoaderCapacity

open HairyCairoSpec.Casm OsLoaderSchedule

/-- Actual number of range cells assigned to the indexed OS body. -/
def usage (m : Memory) (g x : Nat) (tasks : Nat → Task) (i : Nat) : Nat :=
  (point m g x tasks (i+1)).val - (point m g x tasks i).val

private theorem validator (gap : Nat → Nat) (k : Nat) :
    total (OsTaskRange.cost gap) k = total gap k + 11*k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,total,OsTaskRange.cost,ih,Nat.mul_succ]
    omega

private theorem difference {a b : Felt} (le : a.val ≤ b.val) :
    (b - a).val = b.val - a.val := by
  have := a.isLt
  have := b.isLt
  rw [Felt.val_sub, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

variable {m : Memory} {b g x n i j pre post : Nat} {received base stop : Felt} {tasks : Nat → Task}
    (h : OsLoaderSchedule.Trace m b g x n received tasks)
    (pub : Public m g x n base stop received tasks pre post)

include h pub

/-- Each step through the task list strictly advances the range pointer.
No lower bound on the number of contract calls in a body is needed. -/
theorem advance (hi : i < n) :
    (point m g x tasks i).val < (point m g x tasks (i+1)).val := by
  obtain ⟨segment,ne,_⟩ := task_range h pub hi
  exact Nat.lt_of_le_of_ne segment.le (fun eq => ne (Fin.ext eq))

/-- The task widths telescope, and their sum includes at least one
cell per invocation in the prefix. -/
theorem prefix_sum (hi : i ≤ n) :
    (point m g x tasks 0).val + total (usage m g x tasks) i = (point m g x tasks i).val ∧
    i ≤ total (usage m g x tasks) i := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    obtain ⟨eq,lower⟩ := ih (by omega)
    have := advance h pub (show i < n by omega)
    rw [total,usage]
    omega

/-- The full interval is exactly pre-processing, program loads,
eleven validator cells per task, the OS intervals and post-processing. -/
theorem balance (pos : 0 < n) :
    stop.val = base.val + pre + total (gaps tasks) n + 11*n +
      total (usage m g x tasks) n + post := by
  have eq := (OsTaskRange.schedule (frames h pos pub)).balance
  change stop.val = base.val + pre + total (OsTaskRange.cost (gaps tasks)) n +
    (point m g x tasks n - point m g x tasks 0).val + post at eq
  have sum := (prefix_sum h pub (Nat.le_refl n)).1
  rw [validator,difference (by omega)] at eq
  omega

/-- Charge at least twelve cells per full-width OS task, in addition
to all load gaps and the charges outside the simple loader. -/
theorem capacity (pos : 0 < n) :
    base.val + pre + total (gaps tasks) n + 12*n + post ≤ stop.val ∧
    n ≤ (stop.val - base.val - pre - total (gaps tasks) n - post)/12 := by
  have := balance h pub pos
  have := (prefix_sum h pub (Nat.le_refl n)).2
  omega

end HairyCairoSpec.Trust.OsLoaderCapacity
