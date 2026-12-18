import HairyCairoSpec.Casm.Blake
import HairyCairoSpec.Sierra.Libfuncs.Segments

/-! # Sierra BLAKE2s operations

All four operations consume a boxed eight-word state, a u32 byte
counter, and a boxed block. The guarantee variants must establish the
message word bounds from the computation itself. Their precondition,
like that of the ordinary variants, asks only for three one-cell arguments.
-/

namespace HairyCairoSpec.Sierra.Blake2s

open HairyCairoSpec.Casm.Blake

/-- Encode a 32-bit word in one Cairo cell. -/
def cell (x : Word) : Felt := ⟨x.toNat, Nat.lt_trans x.isLt (by decide)⟩

/-- Encode the words of a state or message in increasing address order. -/
def cells {n : Nat} (xs : Vector Word n) : Value := List.ofFn (fun i => cell (xs.get i))

theorem cells_inj {n : Nat} {xs ys : Vector Word n} (same : cells xs = cells ys) :
    xs = ys := by
  apply Vector.ext
  intro i hi
  have hi' := congrArg (fun ws => ws[i]?) same
  simp only [cells, List.getElem?_ofFn, dite_eq_left hi, Option.some.injEq] at hi'
  have eq := congrArg Fin.val hi'
  exact BitVec.eq_of_toNat_eq eq

theorem bounded {n : Nat} (xs : Vector Word n) : ∀ x ∈ cells xs, x.val < 2 ^ 32 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  simp only [cells, List.getElem_ofFn]
  exact (xs.get ⟨i, by simpa [cells] using hi⟩).isLt

/-- The input and output boxes hold the exact words of a compression. -/
def update (last : Bool) : HeapSem := fun H =>
  { branches := 1
    pre := fun ins => ∃ state count msg, ins = [[state], [count], [msg]]
    rel := fun b ins outs => b = 0 ∧ ∃ state count msg result, ∃ (h : State) (m : Block) (t : Word),
      ins = [[state], [count], [msg]] ∧ outs = [[result]] ∧
      H.read state 8 = some (cells h) ∧ count = cell t ∧
      H.read msg 16 = some (cells m) ∧ H.read result 8 = some (cells (compress h m t last)) }

/-- Two permitted allocations yield identical outputs when the boxes
are opened. No assumption of pointer equality or freshness is needed. -/
theorem same_contents {last : Bool} {H : Heap} {i j : Nat} {vs : List Value} {p q : Felt}
    (x : (update last H).rel i vs [[p]]) (y : (update last H).rel j vs [[q]]) :
    i = j ∧ H.read p 8 = H.read q 8 := by
  obtain ⟨rfl, state, count, msg, a, h, m, t, rfl, ha, hs, ht, hm, hp⟩ := x
  obtain ⟨rfl, _, _, _, b, h', m', t', eq, hb, hs', ht', hm', hq⟩ := y
  cases eq
  cases ha
  cases hb
  cases cells_inj (Option.some.inj (hs.symm.trans hs'))
  cases cells_inj (Option.some.inj (hm.symm.trans hm'))
  have eqt := congrArg Fin.val (ht.symm.trans ht')
  have : t = t' := BitVec.eq_of_toNat_eq eqt
  subst t'
  exact ⟨rfl, hp.trans hq.symm⟩

/-- Even the guarantee variants require every message cell to be a u32. -/
theorem checked_block {last : Bool} {H : Heap} {i : Nat} {p t m : Felt} {out : List Value}
    (x : (update last H).rel i [[p], [t], [m]] out) :
    ∃ xs, H.read m 16 = some xs ∧ xs.length = 16 ∧ ∀ w ∈ xs, w.val < 2 ^ 32 := by
  obtain ⟨_, _, _, _, _, _, block, _, eq, _, _, _, read, _⟩ := x
  cases eq
  exact ⟨cells block, read, by simp [cells], bounded block⟩

end HairyCairoSpec.Sierra.Blake2s
