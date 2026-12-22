import HairyCairoChecker.Math.HeapRelation

/-! # BLAKE2s compression of one boxed block

`blake2s_compress`, `blake2s_finalize` and their guarantee variants. The
returned box holds the compression of the words read from the state and
message boxes with the byte counter in the third operand. The words are
canonical 32-bit cells. The box address is the allocation hint's choice.
-/

namespace HairyCairoChecker.Math.BlakeRound

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

open HairyCairoSpec.Casm.Blake (Word State Block compress)

/-- Rules version. -/
def version := "hc-math/blake-round/v1"

/-- Generic names without and with the finalization flag. -/
def names : Bool → List String
  | false => ["blake2s_compress", "blake2s_compress_guarantees"]
  | true => ["blake2s_finalize", "blake2s_finalize_guarantees"]

/-- The flag behind a registry selection. -/
def select (_ : String) : Impl → Option Bool
  | .blake last => some last
  | _ => none

/-- Words of a canonical list of cells. -/
def decode (n : Nat) (v : Value) : Option {xs : Vector Word n // Blake2s.cells xs = v} :=
  let xs : Vector Word n := Vector.ofFn fun i => BitVec.ofNat 32 (v.getD i.val 0).val
  if h : Blake2s.cells xs = v then some ⟨xs, h⟩ else none

theorem decode_total {n : Nat} (xs : Vector Word n) : decode n (Blake2s.cells xs) = some ⟨xs, rfl⟩ := by
  have eq : (Vector.ofFn fun i : Fin n => BitVec.ofNat 32 ((Blake2s.cells xs).getD i.val 0).val) = xs := by
    apply Vector.ext
    intro i hi
    simp [Blake2s.cells, Blake2s.cell, List.getD, Vector.get]
  have key : ∀ ys, ys = xs → (if h : Blake2s.cells ys = Blake2s.cells xs then
      some (⟨ys, h⟩ : {ys : Vector Word n // Blake2s.cells ys = Blake2s.cells xs}) else none) =
      some ⟨xs, rfl⟩ := by
    rintro _ rfl
    exact dite_eq_left_of_eq_true (eq_true rfl)
  exact key _ eq

private def compressStep (last : Bool) (H : Heap) (result state count msg : Felt) :
    Option (Executable.Witness (Blake2s.update last H) [[state], [count], [msg]]) :=
  match hs : H.read state 8, hm : H.read msg 16 with
  | some a, some b =>
    (decode 8 a).bind fun h => (decode 16 b).bind fun m => (decode 1 [count]).bind fun t =>
      if out : H.read result 8 = some (Blake2s.cells (compress h.val m.val t.val[0] last)) then
        some ⟨0, [[result]], ⟨state, count, msg, rfl⟩,
          ⟨rfl, state, count, msg, result, h.val, m.val, t.val[0], rfl, rfl, hs.trans (congrArg some h.property.symm),
            by
              have eq := t.property
              simp [Blake2s.cells, Vector.get] at eq
              exact eq.symm,
            hm.trans (congrArg some m.property.symm), out⟩⟩
      else none
  | _, _ => none

/-- Compress the boxed words. The extra value is the box of the result. -/
def answer (last : Bool) (H : Heap) (fresh : Felt) :
    (xs : List Value) → Option (Executable.Witness (Blake2s.update last H) xs)
  | [[state], [count], [msg]] => compressStep last H fresh state count msg
  | _ => none

private theorem total (last : Bool) (H : Heap) (vs : List Value) (b : Nat) (ws : List Value)
    (rel : (Blake2s.update last H).rel b vs ws) : ∃ fresh, (answer last H fresh vs).isSome := by
  obtain ⟨_, state, count, msg, result, h, m, t, rfl, _, hs, rfl, hm, out⟩ := rel
  refine ⟨result, ?_⟩
  change (compressStep last H result state _ msg).isSome
  unfold compressStep
  split
  · next a b ha hb =>
    cases hs.symm.trans ha
    cases hm.symm.trans hb
    have one : decode 1 [Blake2s.cell t] = some ⟨#v[t], rfl⟩ := decode_total #v[t]
    rw [decode_total h, decode_total m, one]
    simp only [Option.bind_some]
    split
    · rfl
    · next no => exact absurd out no
  · next no => exact absurd hm (no _ _ hs)

private theorem sample (last : Bool) (_ : True) : ∃ H xs b ys, (Blake2s.update last H).pre xs ∧
    (Blake2s.update last H).rel b xs ys := by
  let ones : Word := 0
  let h : State := Vector.replicate 8 ones
  let m : Block := Vector.replicate 16 ones
  let out := Blake2s.cells (compress h m ones last)
  let H : Heap := fun a => some (if a < 100 then 0 else out.getD (a - 100) 0)
  refine ⟨H, [[0], [Blake2s.cell ones], [0]], 0, [[100]], ⟨_, _, _, rfl⟩, rfl, 0, _, 0, 100, h, m, ones, rfl, rfl,
    ?_, rfl, ?_, ?_⟩ <;> cases last <;> decide +kernel

/-- The family record. -/
def relation : HeapRelation where
  key := "blakeRound"
  version := version
  L := Bool
  deq := inferInstance
  inventory := ["blake2s_compress", "blake2s_compress_guarantees", "blake2s_finalize",
    "blake2s_finalize_guarantees"]
  names := names
  arity := fun _ => 0
  select := select
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := .blake
  sem := Blake2s.update
  sem_eq := fun _ _ => rfl
  helper := fun _ => rfl
  account := fun _ => rfl
  sample := sample
  answer := answer
  total := fun last _ H xs b ys _ rel => total last H xs b ys rel
  Law := fun last H xs b ys => (Blake2s.update last H).rel b xs ys
  law := fun _ _ _ _ _ _ rel => rel

/-- The layout family. -/
def family : Layout.Family := HeapRelation.family relation

/-! The instruction is an extended one, so its step is assembled by hand. -/

private def start : State := #v[1, 2, 3, 4, 5, 6, 7, 8]
private def message : Block := #v[9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]

private def box (a : Nat) (v : Value) : List (Nat × Felt) := v.zipIdx.map fun (x, i) => (a + i, x)

private def cells (last : Bool) : List (Nat × Felt) :=
  [(50, 300), (51, 64), (52, 400), (60, 500)] ++ box 300 (Blake2s.cells start) ++
    box 400 (Blake2s.cells message) ++ box 500 (Blake2s.cells (compress start message 64 last))

private def instr (last : Bool) : Instr := ⟨.blake ⟨.fp, 0⟩ ⟨.fp, 1⟩ ⟨.fp, 2⟩ last, true⟩

private theorem stored {mem : Memory} {p : Felt} {n : Nat} {ws : Vector Word n}
    (h : ∀ i : Fin n, mem (p.val + i.val) = some (Blake2s.cell (ws.get i))) : Blake.Words mem p ws :=
  fun i => ⟨_, h i, rfl⟩

/-- One block with the byte counter 64. The result box holds the actual compression. -/
theorem witness (last : Bool) : HeapRelation.Realized relation last [[300], [64], [400]] := by
  have holds : Blake.Holds (Direct.image [instr last] (cells last)) last 300 400 64 500 := by
    refine ⟨start, message, 64, stored ?_, stored ?_, by decide, stored ?_⟩ <;>
      cases last <;> decide +kernel
  have run : RunS (Direct.image [instr last] (cells last)) (fun r => InRange 1 1 r.pc) 1
      ⟨1, 60, 50⟩ ⟨2, 61, 50⟩ := by
    refine .step (by decide) ?_ (.done _)
    cases last
    · exact .mk (i := (instr false).repr.1) (o := ⟨64, 300, 400, some 400⟩) (dstA := 51) (op0A := 50)
        (op1A := 52) rfl (by decide +kernel)
        (show blakeStep _ _ _ _ false from ⟨⟨rfl, .inr rfl⟩, rfl, rfl, .inr rfl, 500, by decide +kernel, holds⟩)
        rfl rfl (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl trivial rfl rfl rfl
    · exact .mk (i := (instr true).repr.1) (o := ⟨64, 300, 400, some 400⟩) (dstA := 51) (op0A := 50)
        (op1A := 52) rfl (by decide +kernel)
        (show blakeStep _ _ _ _ true from ⟨⟨rfl, .inr rfl⟩, rfl, rfl, .inr rfl, 500, by decide +kernel, holds⟩)
        rfl rfl (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl trivial rfl rfl rfl
  exact HeapRelation.frame (T := 1000) (rs := [Direct.slot 0, Direct.slot 1, Direct.slot 2])
    (c := ⟨[instr last], [⟨.fallthrough, 1, .fixed 1, [[.deref ⟨.ap, -1⟩]]⟩], 0, none⟩) (cells := cells last)
    rfl (by unfold Loaded; cases last <;> decide +kernel) (by decide) (by cases last <;> decide +kernel)
    (by cases last <;> rfl) ⟨300, 64, 400, rfl⟩ (by cases last <;> decide +kernel) run (by cases last <;> decide)

end HairyCairoChecker.Math.BlakeRound
