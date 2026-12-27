import HairyCairoSpec.EndToEnd.CellsSound
import HairyCairoChecker.EndToEnd.CellsPrograms

/-!
# Compiled programs on typed cells

`Accepts.realizable` on real compiler output. `recursion_fib` has calls and recursion, `range_iterator` a loop with a
range-check pointer, and `array_ops` arrays that grow in a loop. The kernel runs the check on the compiled words. The last
section changes the words or the certificate, one feature at a time, and the check refuses.
-/

namespace HairyCairoChecker.EndToEnd.Cells

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.EndToEnd HairyCairoSpec.EndToEnd.Cells

/-- The words that chapter 23 runs on cairo-vm-lean are the compiled ones. -/
theorem fib_words : recursionFibWords = Segmented.fibWords := by decide +kernel

/-- The functions of a program: the kinds of the arguments, the position in the certificate, and the offset. -/
abbrev Functions := List (List Cells.Kind × Nat × Nat)

/-- What the kernel computes about a program: the check accepts its code and these entry points, it needs no cells of the
system behind the code, one step moves an address by at most `stride`, and `made` lists the addresses that the prover
chooses. -/
structure Checked (c : Cert) (ws : List Int) (fs : Functions) (stride : Nat) (made : List (Nat × Key)) : Prop where
  /-- The code. -/
  ok : c.ok ws = true
  /-- The entry points. -/
  starts : ∀ x ∈ fs, c.starts x.1 x.2.1 x.2.2 = true
  /-- The parameters. -/
  rest : c.tail = none ∧ c.low = 0 ∧ c.step = stride ∧ c.given = made

variable {I : Type} {e : Entry I} {b : Artifact} {i : I} {l : Placement} {mem : Memory} {n : Nat} {t : Registers}

theorem Checked.realizable {c : Cert} {ws : List Int} {fs : Functions} {stride : Nat} {xs : List (Nat × Key)}
    (h : Checked c ws fs stride xs) (acc : Accepts (direct e) b i l mem n t) (words : b.words = ws) {f top : Nat}
    (called : ((e.args i).map (argKind 0), f, b.offset (e.index i)) ∈ fs)
    (legal : l.Legal b.words.length (e.args i).length (e.room i)) (above : Above l) (high : l.cursor ≤ top)
    (room : top + n * stride < 2 ^ 63)
    (given : ∀ j s, j ≤ n → Run mem j (e.start b i l) s → ∀ o, s.pc = l.base + o → ∀ key, (o, key) ∈ xs →
      ∀ x, mem (key.addr s.ap s.fp).toNat = some x → 0 < x.val ∧ x.val ≤ top) :
    Segmented.Realizable (· == .stone) mem n (e.start b i l) t l.halt := by
  obtain ⟨plain, low, stride, made⟩ := h.rest
  have start : c.starts ((e.args i).map (argKind 0)) f (b.offset (e.index i)) = true := h.starts _ called
  have ok : c.ok b.words = true := by rw [words]; exact h.ok
  have apart : c.low < l.cursor := by
    have := legal.above
    have := legal.stack
    omega
  have room' : top + n * c.step < 2 ^ 63 := by rw [stride]; exact room
  have given' : ∀ j s, j ≤ n → Run mem j (e.start b i l) s → ∀ o, s.pc = l.base + o → Given c mem o s.ap s.fp top := by
    intro j s le run o pc key mem x at_
    rw [low]
    rw [made] at mem
    exact given j s le run o pc key mem x at_
  exact acc.realizable legal above ok plain start apart high room' given'

/-- `fib`, and the two functions around it. -/
def fibFunctions : Functions := [([.number], 0, 0), ([], 1, 25), ([], 2, 28)]

/-- `squares` and `main`, whose first argument is the range-check pointer, and the loop. -/
def iteratorFunctions : Functions :=
  [([.region 0, .number, .number], 0, 0), ([.region 0], 1, 29), ([.number, .number, .number], 2, 59)]

/-- `main`, and a function that puts a panic message into a new array. -/
def arrayFunctions : Functions := [([.region 0], 0, 0), ([], 8, 250)]

/-- The addresses in `array_ops` that the check cannot bound: `values.at(7)` at 29, and two new arrays. -/
def listedPlaces : List (Nat × Key) := [(29, .ap 0), (85, .fp 0), (245, .fp 0)]

theorem fib_checked : Checked recursionFibCells recursionFibWords fibFunctions 2 [] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem iterator_checked : Checked rangeIteratorCells rangeIteratorWords iteratorFunctions 2 [] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem array_checked : Checked arrayOpsCells arrayOpsWords arrayFunctions 32 listedPlaces :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Calls and recursion.** Every accepted run of `recursion_fib` is a run of typed cells, whatever the argument, the
depth of the recursion and the memory. The only bound says that `n` steps cannot leave the 64-bit addresses. -/
theorem fib_realizable (acc : Accepts (direct e) b i l mem n t) (words : b.words = recursionFibWords) {f : Nat}
    (called : ((e.args i).map (argKind 0), f, b.offset (e.index i)) ∈ fibFunctions)
    (legal : l.Legal b.words.length (e.args i).length (e.room i)) (above : Above l) (room : l.cursor + n * 2 < 2 ^ 63) :
    Segmented.Realizable (· == .stone) mem n (e.start b i l) t l.halt :=
  fib_checked.realizable acc words called legal above (Nat.le_refl _) room
    fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

/-- **A recursive loop with a range-check pointer.** Every accepted run of `range_iterator` is a run of typed cells. -/
theorem iterator_realizable (acc : Accepts (direct e) b i l mem n t) (words : b.words = rangeIteratorWords) {f : Nat}
    (called : ((e.args i).map (argKind 0), f, b.offset (e.index i)) ∈ iteratorFunctions)
    (legal : l.Legal b.words.length (e.args i).length (e.room i)) (above : Above l) (room : l.cursor + n * 2 < 2 ^ 63) :
    Segmented.Realizable (· == .stone) mem n (e.start b i l) t l.halt :=
  iterator_checked.realizable acc words called legal above (Nat.le_refl _) room
    fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil

/-- **Array pointers.** Every accepted run of `array_ops` is a run of typed cells, if the three listed
addresses are neither 0 nor above `top`: two that the prover chooses for new arrays, and that of `values.at(7)`. The arrays may overlap each other, the stack and the code. -/
theorem array_realizable (acc : Accepts (direct e) b i l mem n t) (words : b.words = arrayOpsWords) {f top : Nat}
    (called : ((e.args i).map (argKind 0), f, b.offset (e.index i)) ∈ arrayFunctions)
    (legal : l.Legal b.words.length (e.args i).length (e.room i)) (above : Above l) (high : l.cursor ≤ top)
    (room : top + n * 32 < 2 ^ 63)
    (given : ∀ j s, j ≤ n → Run mem j (e.start b i l) s → ∀ o, s.pc = l.base + o → ∀ key, (o, key) ∈ listedPlaces →
      ∀ x, mem (key.addr s.ap s.fp).toNat = some x → 0 < x.val ∧ x.val ≤ top) :
    Segmented.Realizable (· == .stone) mem n (e.start b i l) t l.halt :=
  array_checked.realizable acc words called legal above high room given

/-! ## What the check refuses -/

/-- One changed word, with the certificate of the original. -/
theorem words_refused :
    -- The first call of `fib` goes to an instruction inside the function.
    recursionFibCells.ok (recursionFibWords.set 17 (-14)) = false ∧
    -- `[fp] = [ap - 2]` becomes `[fp - 2] = [ap - 2]`, which writes a number over the frame pointer of the caller.
    recursionFibCells.ok (recursionFibWords.set 20 4617174774030761982) = false ∧
    -- `[ap - 1] = [[fp - 5]]` becomes `[fp - 5] = [[fp - 5]]`, which puts a pointer into a range-check cell.
    rangeIteratorCells.ok (rangeIteratorWords.set 7 4612671182993063931) = false ∧
    -- `[ap - 1] = [[fp - 4]]` becomes `[fp - 5] = [[fp - 4]]`, which appends a pointer to an array of numbers.
    arrayOpsCells.ok (arrayOpsWords.set 169 4612671182993129467) = false ∧
    -- A panic returns the tag of a result, whose cells have other kinds.
    arrayOpsCells.ok (arrayOpsWords.set 161 0) = false := by decide +kernel

/-- The original words, with one false claim in the certificate or about the arguments. -/
theorem claims_refused :
    -- The recursive function moves `ap` by a fixed amount.
    { recursionFibCells with fns := recursionFibCells.fns.modify 0 fun f => { f with growth := some 2 } }.ok
      recursionFibWords = false ∧
    -- There is no address that the check cannot bound.
    { arrayOpsCells with given := [] }.ok arrayOpsWords = false ∧
    -- A step moves addresses by less than the code does.
    { arrayOpsCells with step := 1 }.ok arrayOpsWords = false ∧
    -- The range-check pointer is a number.
    rangeIteratorCells.starts [.number, .number, .number] 0 0 = false ∧
    -- The argument of `fib` is a pointer.
    recursionFibCells.starts [.region 0] 0 0 = false := by decide +kernel

end HairyCairoChecker.EndToEnd.Cells
