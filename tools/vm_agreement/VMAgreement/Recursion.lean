import VMAgreement.Example

/-!
# A recursive program runs on cairo-vm-lean

`fibWords` are the words of the corpus program `recursion_fib`. The main build proves that **every** accepted run of
this program is `Realizable` (`EndToEnd.Cells.fib_realizable`). `fib_run` turns any such run into a run of the
interpreter. `fib_executes` does this for one run, so that the statement is not about nothing: `fib(3)` calls
`fib(2)` and `fib(1)`, and `fib(2)` calls `fib(1)` and `fib(0)`.
-/

namespace VMAgreement.Recursion

open HairyCairoSpec
open HairyCairoSpec.Casm.Segmented (State Realizable fibWords)
open CairoVM (Address Value Store)
open CairoVM.Execution
open VMAgreement.Conditions (flatAt covers_cells)
open VMAgreement.Differences (code stack felt ptr)
open VMAgreement.Example (δ fits run_of_trail)

/-- The program, the frame of a caller at offset 1, the argument 3, and the cells that the run writes. -/
def store : List (Address × Value) :=
  (fibWords.zipIdx.map fun (w, k) => (⟨0, k⟩, felt (Felt.ofInt w))) ++
    [stack 2 (felt 3), stack 3 (ptr 1 1), stack 4 (ptr 3 0), stack 5 (felt 1), stack 6 (felt 2),
      stack 7 (felt 2), stack 8 (ptr 1 5), stack 9 (ptr 0 18), stack 10 (felt 1), stack 11 (felt 1),
      stack 12 (felt 1), stack 13 (ptr 1 10), stack 14 (ptr 0 18), stack 16 (felt 0), stack 17 (felt 1),
      stack 18 (felt 0), stack 19 (ptr 1 10), stack 20 (ptr 0 23), stack 22 (felt 0), stack 23 (felt 1),
      stack 24 (felt 1), stack 25 (ptr 1 5), stack 26 (ptr 0 23), stack 28 (felt 0), stack 29 (felt 1),
      stack 30 (felt 2)]

/-- The named states after each step. -/
def states : List State :=
  [⟨⟨0, 2⟩, 6, 5⟩, ⟨⟨0, 7⟩, 6, 5⟩, ⟨⟨0, 9⟩, 7, 5⟩, ⟨⟨0, 14⟩, 7, 5⟩, ⟨⟨0, 16⟩, 8, 5⟩, ⟨⟨0, 0⟩, 10, 10⟩,
    ⟨⟨0, 2⟩, 11, 10⟩, ⟨⟨0, 7⟩, 11, 10⟩, ⟨⟨0, 9⟩, 12, 10⟩, ⟨⟨0, 14⟩, 12, 10⟩, ⟨⟨0, 16⟩, 13, 10⟩,
    ⟨⟨0, 0⟩, 15, 15⟩, ⟨⟨0, 2⟩, 16, 15⟩, ⟨⟨0, 7⟩, 16, 15⟩, ⟨⟨0, 9⟩, 17, 15⟩, ⟨⟨0, 11⟩, 17, 15⟩,
    ⟨⟨0, 13⟩, 18, 15⟩, ⟨⟨0, 18⟩, 18, 10⟩, ⟨⟨0, 20⟩, 19, 10⟩, ⟨⟨0, 21⟩, 19, 10⟩, ⟨⟨0, 0⟩, 21, 21⟩,
    ⟨⟨0, 2⟩, 22, 21⟩, ⟨⟨0, 4⟩, 22, 21⟩, ⟨⟨0, 6⟩, 23, 21⟩, ⟨⟨0, 23⟩, 23, 10⟩, ⟨⟨0, 24⟩, 24, 10⟩,
    ⟨⟨0, 18⟩, 24, 5⟩, ⟨⟨0, 20⟩, 25, 5⟩, ⟨⟨0, 21⟩, 25, 5⟩, ⟨⟨0, 0⟩, 27, 27⟩, ⟨⟨0, 2⟩, 28, 27⟩, ⟨⟨0, 7⟩, 28, 27⟩,
    ⟨⟨0, 9⟩, 29, 27⟩, ⟨⟨0, 11⟩, 29, 27⟩, ⟨⟨0, 13⟩, 30, 27⟩, ⟨⟨0, 23⟩, 30, 5⟩, ⟨⟨0, 24⟩, 31, 5⟩, ⟨⟨3, 0⟩, 31, 1⟩]

/-- The flat run from the entry point of `fib` to the return address has names for its addresses. -/
theorem fib_realizable : Realizable (· == .stone) (flatAt δ store) 38 ⟨1, 106, 106⟩ ⟨301, 132, 102⟩ 301 := by
  obtain ⟨m, eq⟩ := store_of store (by decide +kernel)
  have cover : Covers δ m.read (flatAt δ store) := by rw [eq]; exact covers_cells (by decide +kernel)
  have valid : Base.RegistersValid ⟨⟨0, 0⟩, 5, 5⟩ := by decide
  have back : m.read ⟨1, 5 - 1⟩ = some (.relocatable ⟨3, 0⟩) := by rw [eq]; decide +kernel
  rw [← enabled_base]
  refine realizable_iff.mpr ⟨δ, m, ⟨3, 0⟩, ⟨⟨0, 0⟩, 5, 5⟩, ⟨⟨3, 0⟩, 31, 1⟩, fits, cover, rfl, rfl, rfl, valid, back,
    ⟨1, by rw [eq]; decide +kernel⟩, ?_⟩
  refine (run_exact fits cover valid back).mpr ?_
  rw [eq]
  exact run_of_trail (ts := states) (by decide +kernel)

/-- **Any run with names is a run of the interpreter.** The premise is what the main build proves for every accepted
run of code that passes its check. The result cell is the same in both machines. -/
theorem fib_run {mem : Casm.Memory} {n : Nat} {a b : Casm.Registers} {halt : Nat}
    (h : Realizable (· == .stone) mem n a b halt) :
    ∃ β, ∃ m m' : Store, ∃ target s u, Fits β ∧ Covers β m'.read mem ∧ regs β s = a ∧ regs β u = b ∧
      loc β target = halt ∧ m'.read = m.read ∧
        CairoVM.Runner.runUntil Dispatch.step .base target n ⟨s, m⟩ = .ok ⟨u, m'⟩ :=
  executes (p := .base) (enabled_base ▸ h) (Nat.le_refl n)

/-- **The interpreter of cairo-vm-lean computes `fib(3)`** in 38 steps, and the last cell of the stack holds 2. -/
theorem fib_executes : ∃ β, ∃ m m' : Store, ∃ target s u, Fits β ∧ Covers β m'.read (flatAt δ store) ∧
    regs β s = ⟨1, 106, 106⟩ ∧ regs β u = ⟨301, 132, 102⟩ ∧ loc β target = 301 ∧ m'.read = m.read ∧
      CairoVM.Runner.runUntil Dispatch.step .base target 38 ⟨s, m⟩ = .ok ⟨u, m'⟩ ∧
        flatAt δ store (132 - 1) = some 2 :=
  have ⟨β, m, m', target, s, u, place, cover, start, stop, halt, same, ok⟩ := fib_run fib_realizable
  ⟨β, m, m', target, s, u, place, cover, start, stop, halt, same, ok, by decide +kernel⟩

end VMAgreement.Recursion
