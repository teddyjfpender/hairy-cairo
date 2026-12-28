import HairyCairoSpec.Cairo.Gas
import HairyCairoSpec.Cairo.SourceExamples

/-!
# Loops, recursion and gas

Two corpus files, `loop_sum` and `recursion_fib`, and a countdown over all of `u8`. The general
theorems give `Source.Defined` for their bytes. They have loops or call cycles, so the theorem
that covers programs without them does not apply, and a finite tariff is what makes their
metered runs end. For the two loops an amount of gas is proved to be enough under a linear
tariff. The controls show that a tariff which refuses or starves every run has no such amount.
-/

namespace HairyCairoSpec.Cairo.LoopExamples

open Examples SourceExamples Expr

/-! ## Texts and programs -/

/-- `conformance/corpus/loop_sum/program.cairo`. -/
def loopSumText : String := "// A while loop accumulating into a u64.
fn main() -> u64 {
    let mut i: u64 = 0;
    let mut acc: u64 = 0;
    while i != 200 {
        acc += i * i;
        i += 1;
    }
    acc
}
"

/-- `conformance/corpus/recursion_fib/program.cairo`. -/
def recursionFibText : String := "// Doubly recursive Fibonacci over felt252.
fn fib(n: felt252) -> felt252 {
    if n == 0 {
        0
    } else if n == 1 {
        1
    } else {
        fib(n - 1) + fib(n - 2)
    }
}

fn main() -> felt252 {
    fib(15)
}
"

/-- A loop over every `u8`. -/
def countdownText : String := "fn count(mut n: u8) -> u8 {
    while n != 0 {
        n -= 1;
    }
    n
}
"

/-- The corpus texts, for the comparison tool. -/
def texts : List (String × String) :=
  [("loop_sum", loopSumText), ("recursion_fib", recursionFibText)]

/-- `while x != k { body }`, where `x` is in `slot` and `body` ends with `()`. An arm has one more
slot. -/
abbrev whileNot (t : IntTy) (slot : Nat) (k : Int) (body : Expr) : Expr :=
  loop .unit (ite (prim .not [op (.eq (.int t)) (v slot) (n t k)])
    body (brk (lit .unit)))
/-- `x op= e`, which runs `e` first and keeps it in `tmp`. -/
abbrev update (o : Ar) (t : IntTy) (slot tmp : Nat) (e : Expr) : Expr :=
  letE (.int t) e (assign ⟨slot, []⟩ (op (.ar o t) (v slot) (v tmp)))

/-- `loop_sum`. -/
def loopSum : Program := [⟨[], [], .int u64,
  letE (.int u64) (n u64 0) <| letE (.int u64) (n u64 0) <|
    seq .unit (whileNot u64 0 200 (seq .unit (update .add u64 1 3 (mul u64 (v 0) (v 0)))
      (seq .unit (update .add u64 0 3 (n u64 1)) (lit .unit)))) (v 1), true, false⟩]

/-- `recursion_fib`: `fib` and `main`. -/
def recursionFib : Program := [
  ⟨[.felt], [], .felt, ite (op (.eq .felt) (v 0) (f 0)) (f 0)
    (ite (op (.eq .felt) (v 0) (f 1)) (f 1)
      (fadd (call 0 [op (.feltAr .sub) (v 0) (f 1)] [])
        (call 0 [op (.feltAr .sub) (v 0) (f 2)] []))), true, true⟩,
  ⟨[], [], .felt, call 0 [f 15] [], true, false⟩]

/-- One round of the countdown. -/
abbrev countRound : Expr := ite (prim .not [op (.eq (.int u8)) (v 0) (n u8 0)])
  (seq .unit (update .sub u8 0 2 (n u8 1)) (lit .unit)) (brk (lit .unit))
/-- The countdown. -/
def countdown : Program :=
  [⟨[.int u8], [], .int u8, seq .unit (loop .unit countRound) (v 0), true, false⟩]

/-- `loop_sum` as read. -/
theorem read_loop_sum : read (bytes loopSumText) = .ok loopSum :=
  read_of_readsAs (by decide +kernel)
/-- `recursion_fib` as read. -/
theorem read_recursion_fib : read (bytes recursionFibText) = .ok recursionFib :=
  read_of_readsAs (by decide +kernel)
/-- The countdown as read. -/
theorem read_countdown : read (bytes countdownText) = .ok countdown :=
  read_of_readsAs (by decide +kernel)

/-! ## The files are defined -/

/-- `loop_sum` is defined. -/
theorem loop_sum_source (m : Mode) (τ : Tariff) :
    Source.Defined (meaning (bytes loopSumText) m τ) (bytes loopSumText) :=
  source_defined read_loop_sum (i := ⟨0, [], [], 0⟩) (by cases m <;> decide +kernel) τ
/-- `recursion_fib` is defined. -/
theorem recursion_fib_source (m : Mode) (τ : Tariff) :
    Source.Defined (meaning (bytes recursionFibText) m τ) (bytes recursionFibText) :=
  source_defined read_recursion_fib (i := mainCall) (by cases m <;> decide +kernel) τ
/-- The countdown is defined. -/
theorem countdown_source (m : Mode) (τ : Tariff) :
    Source.Defined (meaning (bytes countdownText) m τ) (bytes countdownText) :=
  source_defined read_countdown (i := ⟨0, [.int u8 0], [], 0⟩)
    (by cases m <;> decide +kernel) τ

/-- The theorem for programs without loops and call cycles does not apply to them. It must not:
`fib` with a gas site removed, or `loop {}`, may run for ever. -/
example : loopSum.halts .unmetered = false ∧ recursionFib.halts .unmetered = false ∧
    countdown.halts .unmetered = false ∧ (single .unit spin).halts .unmetered = false := by
  decide +kernel

/-- **With a finite tariff every metered run of `recursion_fib` ends**, also those that would
otherwise make about `PRIME` calls. -/
theorem recursion_fib_ends {τ : Tariff} (finite : τ.Finite)
    (i : SourceInput (bytes recursionFibText) .metered) : ∃ o, o.ending ≠ .diverged ∧
      ∀ x, (meaning (bytes recursionFibText) .metered τ).possible (bytes recursionFibText) i x ↔
        x = o := source_ends read_recursion_fib (.inr ⟨rfl, finite⟩) i

/-- The checker accepts `loop {}`. Without gas it diverges, and with a finite tariff it cannot. -/
example : (single .unit spin).check = true ∧
    Behaves (single .unit spin) .free ⟨0, [], [], 0⟩ (some .diverged) ∧
    Behaves (single .unit spin) (.linear 100 10) ⟨0, [], [], 150⟩ (some .outOfGas) :=
  ⟨by decide +kernel, spin_diverges, .done 9 _ (by decide +kernel) (by decide +kernel)⟩

/-! ## Enough gas for `loop_sum` -/

/-- The run passes 201 gas sites: 200 rounds, and one more test. -/
theorem loop_sum_visits (g : Nat) : (exec loopSum none 230 ⟨0, [], [], g⟩).visits = some 201 := by
  show (exec loopSum none 230 ⟨0, [], [], 0⟩).visits = some 201
  decide +kernel

/-- The one admitted shape of a request. -/
theorem loop_sum_domain {i : Invocation} (h : loopSum.admits .metered i = true) :
    i = ⟨0, [], [], i.gas⟩ := by
  obtain ⟨entry, args, refs, gas⟩ := i
  cases entry with
  | succ k => simp [Program.admits, loopSum] at h
  | zero =>
    simp only [Program.admits, loopSum, List.getElem?_cons_zero, Bool.true_and,
      Bool.and_eq_true] at h
    have a := Ty.hasAll_length h.1.1
    have r := Ty.hasAll_length h.1.2
    simp only [List.length_nil, List.length_eq_zero_iff] at a r
    rw [a, r]

/-- **201 gas sites are enough for `loop_sum`**, whatever the two prices are, if a budget below
`2^64` can pay for them. -/
theorem loop_sum_enough {entry site : Nat} (price : 0 < site)
    (payable : entry + 201 * site < gasLimit) :
    Enough loopSum (.linear entry site) 0 (entry + 201 * site) :=
  .linear price ⟨⟨0, [], [], entry + 201 * site⟩, rfl, by
      simpa [Program.admits, loopSum, Ty.hasAll] using payable, Nat.le_refl _⟩
    fun i _ a => ⟨230, 201, by rw [loop_sum_domain a]; exact loop_sum_visits _, Nat.le_refl _⟩

/-- One unit less is not enough: the last withdrawal fails. -/
example : Behaves loopSum (.linear 100 10) ⟨0, [], [], 2110⟩
      (some (.returned (.int u64 2646700) [])) ∧
    Behaves loopSum (.linear 100 10) ⟨0, [], [], 2109⟩ (some .outOfGas) ∧
    Behaves loopSum (.linear 100 10) ⟨0, [], [], 99⟩ (some .refused) :=
  ⟨.done 230 _ (by decide +kernel) (by decide +kernel),
    .done 230 _ (by decide +kernel) (by decide +kernel), .refused (by decide +kernel)⟩

/-! ## Enough gas for a loop over a whole type -/

theorem u8_has {k : Nat} (h : k < 256) : u8.has k = true := by
  rw [IntTy.has_iff]; simp only [IntTy.lo, IntTy.hi, Width.bits]; simp; omega

/-- One round: it leaves the loop at 0, and otherwise takes one away. -/
theorem countdown_round (P : Program) {k : Nat} (h : k < 256) (m : Nat) :
    den P none countRound ⟨[.int u8 k], m⟩ =
      if k = 0 then .jump (.brk .unit) ⟨[.int u8 k], m⟩
      else .ok (.val .unit) ⟨[.int u8 ((k - 1 : Nat) : Int)], m⟩ := by
  have zero : u8.has 0 = true := by decide
  have one : u8.has 1 = true := by decide
  have equal : (Prim.eq (.int u8)).eval [.int u8 k, .int u8 0] =
      .value (.bool (decide (k = 0))) := by
    rw [Prim.eval_row rfl (by simp [Ty.hasAll, Ty.has, u8_has h, zero])]
    unfold Prim.row
    simp
  have negate : ∀ b, Prim.not.eval [.bool b] = .value (.bool !b) := by decide +kernel
  by_cases z : k = 0
  · subst z
    exact den_of_eval (n := 10) rfl nofun
  · have less : (Prim.ar .sub u8).eval [.int u8 k, .int u8 1] =
        .value (.int u8 ((k - 1 : Nat) : Int)) := by
      have same : (k : Int) - 1 = ((k - 1 : Nat) : Int) := by omega
      rw [Prim.eval_row rfl (by simp [Ty.hasAll, Ty.has, u8_has h, one])]
      unfold Prim.row
      simp [checked, Ar.eval, same, u8_has (show k - 1 < 256 by omega)]
    simp only [z, decide_false] at equal
    refine den_of_eval (n := 10) ?_ (by split <;> nofun)
    simp [eval, step, values, value, force, Opd.force, Opd.close, Place.read, Val.get, Val.set,
      bind, M.seq, pure, getEnv, setEnv, lift, reply, inScope, leaveScope, writePlace, z, equal,
      negate, less]

/-- The loop from `n = k` passes `k + 1` gas sites. -/
theorem countdown_loop (P : Program) : ∀ (k : Nat) (_ : k < 256) (m : Nat),
    den P none (loop .unit countRound) ⟨[.int u8 k], m⟩ =
      .ok (.val .unit) ⟨[.int u8 0], m + k + 1⟩
  | 0, h, m => by
    rw [den_unfold]
    have b := countdown_round P h (m + 1)
    simp only [ite_true] at b
    simp only [step, visit, bind, M.seq, reduceCtorEq, ite_false, b]
    rfl
  | k + 1, h, m => by
    have b := countdown_round P h (m + 1)
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at b
    have rest := countdown_loop P k (by omega) (m + 1)
    rw [den_unfold]
    simp only [step, visit, bind, M.seq, reduceCtorEq, ite_false, b, rest]
    congr 2; omega

/-- A run from `n = k` returns 0 and passes `k + 1` gas sites. -/
theorem countdown_run {k : Nat} (h : k < 256) (g : Nat) : ∃ N,
    exec countdown none N ⟨0, [.int u8 k], [], g⟩ = .ok (.val (.int u8 0)) ⟨[], k + 1⟩ := by
  have body : den countdown none (seq .unit (loop .unit countRound) (v 0)) ⟨[.int u8 k], 0⟩ =
      .ok (.place ⟨0, []⟩) ⟨[.int u8 0], k + 1⟩ := by
    rw [den_unfold]
    simp only [step, bind, M.seq, countdown_loop countdown k h 0, Nat.zero_add]
    rw [den_unfold]; rfl
  have lits : den countdown none (lit (.int u8 k)) = fun s => .ok (.val (.int u8 k)) s := by
    rw [den_unfold]; rfl
  have arg : (Ty.int u8).has (.int u8 k) = true := by simp [Ty.has, u8_has h]
  have out : (Ty.int u8).has (.int u8 0) = true := by decide
  obtain ⟨N, limit⟩ := den_limit countdown none
    (.call 0 [lit (.int u8 k)] []) ⟨[], 0⟩
  refine ⟨N, (limit N (Nat.le_refl N)).trans ?_⟩
  rw [den_unfold]
  have found : countdown[0]? = some ⟨[.int u8], [], .int u8,
    seq .unit (loop .unit countRound) (v 0), true, false⟩ := rfl
  simp [step, found, lits, body, values, value, force, Opd.force, Place.read, Val.get, bind, M.seq,
    pure, getEnv, setEnv, lift, require, enter, returned, leaveCall, Place.readAll, writeAll,
    Ty.hasAll, arg, out]

/-- **256 gas sites are enough for the countdown at every `u8`.** -/
theorem countdown_enough {entry site : Nat} (price : 0 < site)
    (payable : entry + 256 * site < gasLimit) :
    Enough countdown (.linear entry site) 0 (entry + 256 * site) := by
  refine .linear price ⟨⟨0, [.int u8 0], [], entry + 256 * site⟩, rfl, ?_, Nat.le_refl _⟩
    fun ⟨entry, args, refs, g⟩ x a => ?_
  · have zero : (Ty.int u8).has (.int u8 0) = true := by decide
    simpa [Program.admits, countdown, Ty.hasAll, zero] using payable
  · obtain rfl : entry = 0 := x
    simp only [Program.admits, countdown, List.getElem?_cons_zero, Bool.true_and,
      Bool.and_eq_true] at a
    obtain ⟨w, rfl, hw⟩ := Ty.hasAll_one a.1.1
    obtain ⟨z, rfl, hz⟩ := Ty.has_int hw
    have r := Ty.hasAll_length a.1.2
    simp only [List.length_nil, List.length_eq_zero_iff] at r
    subst r
    obtain ⟨k, rfl⟩ : ∃ k : Nat, z = k := ⟨z.toNat, by
      rw [IntTy.has_iff] at hz; simp only [IntTy.lo] at hz; simp at hz; omega⟩
    have low : k < 256 := by
      rw [IntTy.has_iff] at hz; simp only [IntTy.hi, Width.bits] at hz; simp at hz; omega
    obtain ⟨N, run⟩ := countdown_run low g
    exact ⟨N, k + 1, by rw [run]; rfl, by omega⟩

/-- Controls: a tariff that refuses or starves every run has no amount that is enough, although
the file is defined under both. -/
example (need : Nat) :
    ¬ Enough countdown ⟨fun _ => true, fun _ => none, fun _ => 0⟩ 0 need ∧
    ¬ Enough loopSum ⟨fun _ => false, fun _ => some 0, fun _ => 0⟩ 0 need :=
  ⟨not_enough_of_refuses fun _ => rfl, not_enough_of_starves (fun _ => rfl) (fun _ => rfl)
    fun i _ a => ⟨230, 200, by rw [loop_sum_domain a]; exact loop_sum_visits _⟩⟩

end HairyCairoSpec.Cairo.LoopExamples
