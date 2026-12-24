import HairyCairoChecker.Math.HeapRelation

/-! # Byte reversal of a u128 through four bitwise records

`u128_byte_reverse` writes four records at the bitwise pointer, uses only
their AND lanes and removes the accumulated shift. Unconditionally, the result
is a function of those lanes. Under the bitwise contract at the four records
it is the byte reversal. The contract is a premise, reported by the checker as
`external_air` at the same statement.

A small pointer leaves two possible addresses for each record, so the
evaluator keeps every candidate instead of committing to the first one.
-/

namespace HairyCairoChecker.Math.ByteOrder

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

open HairyCairoSpec.Sierra.Reverse (round immediate m8 m16 m32 m64 inverse)

/-- Rules version. -/
def version := "hc-math/byte-order/v1"

/-- The bitwise records of the operands at either address of the pointer. -/
def lanes (H : Heap) (p : Felt) (xs : Value) : List {ys : Value // Builtin.bitwise.Record H p xs ys} :=
  [p.val, PRIME + p.val].flatMap fun a =>
    if h : xs.length = Builtin.bitwise.inputs ∧ Cells.Placed .bitwise p a ∧ H.Cells a xs then
      ((Cells.fetch H (a + Builtin.bitwise.inputs) Builtin.bitwise.outputs).map fun ys =>
        (⟨ys.val, h.1, ys.property.1, by
          obtain ⟨base, k, small, eq, rfl⟩ := h.2.1.split
          exact ⟨base, k, small, eq, h.2.2, ys.property.2⟩⟩ :
          {ys : Value // Builtin.bitwise.Record H p xs ys})).toList
    else []

theorem lanes_total {H : Heap} {p : Felt} {xs ys : Value} (h : Builtin.bitwise.Record H p xs ys) :
    ⟨ys, h⟩ ∈ lanes H p xs := by
  obtain ⟨len, out, base, k, small, eq, before, after⟩ := id h
  obtain ⟨placed, _⟩ := Cells.Placed.of small eq
  have at_a : base.val + k ∈ [p.val, PRIME + p.val] := by
    rcases placed with same | ⟨same, _⟩ <;> simp [same]
  refine List.mem_flatMap.mpr ⟨_, at_a, ?_⟩
  rw [dite_eq_left_of_eq_true (eq_true ⟨len, placed, before⟩)]
  obtain ⟨w, found, same⟩ := Cells.fetch_total out after
  subst same
  rw [found]
  exact List.mem_singleton.mpr rfl

/-- Every outcome of one swap round. -/
def rounds (H : Heap) (p x : Felt) (n m b : Nat) : List {y : Felt // round H p x y n m b} :=
  (lanes H p [x, immediate m b]).filterMap fun ys =>
    match ys with
    | ⟨[a, xor, or], h⟩ => some ⟨x + a * Felt.ofNat' (2 ^ (n + n) - 1), a, xor, or, h, rfl⟩
    | _ => none

theorem rounds_total {H : Heap} {p x y : Felt} {n m b : Nat} (h : round H p x y n m b) :
    ⟨y, h⟩ ∈ rounds H p x n m b := by
  obtain ⟨a, xor, or, stored, rfl⟩ := id h
  exact List.mem_filterMap.mpr ⟨_, lanes_total stored, rfl⟩

private theorem outcome {H : Heap} {p x y z w u : Felt} (one : round H (p + Felt.ofNat' 0) x y 8 m8 0)
    (two : round H (p + Felt.ofNat' 5) y z 16 m16 8) (three : round H (p + Felt.ofNat' 10) z w 32 m32 24)
    (four : round H (p + Felt.ofNat' 15) w u 64 m64 56) :
    (byteReverse H).rel 0 [[p], [x]] [[p + Felt.ofNat' 20], [u * Felt.ofInt inverse]] :=
  ⟨rfl, p, x, y, z, w, u, rfl, rfl, one, two, three, four⟩

private def outcomes (H : Heap) (p x : Felt) (small : x.val < 2 ^ 128) :
    List (Executable.Witness (byteReverse H) [[p], [x]]) :=
  (rounds H (p + Felt.ofNat' 0) x 8 m8 0).flatMap fun y =>
  (rounds H (p + Felt.ofNat' 5) y.val 16 m16 8).flatMap fun z =>
  (rounds H (p + Felt.ofNat' 10) z.val 32 m32 24).flatMap fun w =>
  (rounds H (p + Felt.ofNat' 15) w.val 64 m64 56).map fun u =>
    ⟨0, [[p + Felt.ofNat' 20], [u.val * Felt.ofInt inverse]], ⟨p, x, rfl, small⟩,
      outcome y.property z.property w.property u.property⟩

/-- Follow the four records. -/
def answer (_ : Unit) (H : Heap) (_ : Felt) :
    (xs : List Value) → Option (Executable.Witness (byteReverse H) xs)
  | [[p], [x]] => if small : x.val < 2 ^ 128 then (outcomes H p x small).head? else none
  | _ => none

private theorem total (H : Heap) (vs : List Value) (b : Nat) (ws : List Value)
    (pre : (byteReverse H).pre vs) (rel : (byteReverse H).rel b vs ws) : (answer () H 0 vs).isSome := by
  obtain ⟨_, p, x, y, z, w, u, rfl, _, one, two, three, four⟩ := rel
  obtain ⟨_, _, e, small⟩ := pre
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  change (if small : x.val < 2 ^ 128 then (outcomes H p x small).head? else none).isSome = true
  rw [dite_eq_left_of_eq_true (eq_true small)]
  have found : ∃ o, o ∈ outcomes H p x small :=
    ⟨_, List.mem_flatMap.mpr ⟨_, rounds_total one, List.mem_flatMap.mpr ⟨_, rounds_total two,
      List.mem_flatMap.mpr ⟨_, rounds_total three, List.mem_map.mpr ⟨_, rounds_total four, rfl⟩⟩⟩⟩⟩
  obtain ⟨o, mem⟩ := found
  cases eq : outcomes H p x small with
  | nil => rw [eq] at mem; cases mem
  | cons => rfl

/-- The memory of a reversal of zero: the four masks and zeros. -/
private def blank : Heap := fun a =>
  some (([(1, immediate m8 0), (6, immediate m16 8), (11, immediate m32 24), (16, immediate m64 56)].lookup a).getD 0)

private theorem sample : ∃ H xs b ys, (byteReverse H).pre xs ∧ (byteReverse H).rel b xs ys := by
  have step (k : Nat) (small : k + 5 ≤ 2 ^ 15) (n m b : Nat)
      (at_k : blank.Cells k [0, immediate m b] ∧ blank.Cells (k + 2) [0, 0, 0]) :
      round blank (0 + Felt.ofNat' k) 0 0 n m b := by
    refine ⟨0, 0, 0, ⟨rfl, rfl, 0, k, small, by rw [Felt.ofInt_natCast], ?_, ?_⟩, ?_⟩
    · rw [show (0 : Felt).val + k = k from Nat.zero_add k]; exact at_k.1
    · rw [show (0 : Felt).val + k = k from Nat.zero_add k]; exact at_k.2
    · rw [Fin.zero_mul, Fin.add_zero]
  exact ⟨blank, [[0], [0]], 0, _, ⟨0, 0, rfl, by decide⟩, rfl, 0, 0, 0, 0, 0, 0, rfl, rfl,
    step 0 (by decide) _ _ _ (by decide +kernel), step 5 (by decide) _ _ _ (by decide +kernel),
    step 10 (by decide) _ _ _ (by decide +kernel), step 15 (by decide) _ _ _ (by decide +kernel)⟩

/-- The family record. -/
def relation : HeapRelation where
  key := "byteOrder"
  version := version
  L := Unit
  deq := inferInstance
  inventory := ["u128_byte_reverse"]
  names := fun _ => ["u128_byte_reverse"]
  arity := fun _ => 0
  select := fun _ i => match i with | .byteReverse => some () | _ => none
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := fun _ => .byteReverse
  sem := fun _ => byteReverse
  sem_eq := fun _ _ => rfl
  helper := fun _ => rfl
  account := fun _ => rfl
  sample := fun _ _ => sample
  answer := answer
  total := fun _ _ H xs b ys pre rel => ⟨0, total H xs b ys pre rel⟩
  Law := fun _ H xs b ys => (byteReverse H).rel b xs ys ∧
    ∀ p x, xs = [[p], [x]] → x.val < 2 ^ 128 → ByteReverseContract H p → b = 0 ∧ ∃ v : Felt,
      ys = [[p + Felt.ofNat' 20], [v]] ∧ v.val < 2 ^ 128 ∧
        ∀ i, i < 128 → v.val.testBit i = x.val.testBit ((15 - i / 8) * 8 + i % 8)
  law := fun _ _ _ _ _ _ rel => ⟨rel, fun _ _ e small contract => byteReverse_result small contract (e ▸ rel)⟩

/-- The layout family. -/
def family : Layout.Family := HeapRelation.family relation

/-- The bytes 1 to 16 with the four honest records. -/
theorem witness : HeapRelation.Realized relation () [[300], [1339673755198158349044581307228491536]] := by
  derive_heap_frame .byteReverse on [Direct.slot 0, Direct.slot 1]
    cells [(50, 300), (51, 1339673755198158349044581307228491536),
      (300, 1339673755198158349044581307228491536), (301, 1324055902416102970674609367438786815),
      (302, 10384910636973414808866532866523152), (303, 2642959836340314490101457608934232047),
      (304, 2653344746977287904910324141800755199), (60, 1324055902416102970674609367438786815),
      (61, 10384910636973414808866532866523152), (62, 680575118594052739499068231407594766320),
      (63, 681914792349250897848112812714823257856),
      (305, 681914792349250897848112812714823257856),
      (306, 1329207713684792508760301806651703040), (307, 20830034672654728651080742334369536),
      (308, 683202339993590380899570953036806221824),
      (309, 683223170028263035628222033779140591360),
      (64, 1329207713684792508760301806651703040), (65, 20830034672654728651080742334369536),
      (66, 89464317672768090383491254730439111564325120),
      (67, 89464999587560439634389102843251826387582976),
      (310, 89464999587560439634389102843251826387582976),
      (311, 1329227995475430863154519585576714240), (312, 41680828651904317418482658929803264),
      (313, 89465000833426777806011331160806094104690688),
      (314, 89465000875107606457915648579288753034493952),
      (68, 1329227995475430863154519585576714240), (69, 41680828651904317418482658929803264),
      (70, 768875578921819246787002630516385884741190349603471360),
      (71, 768875579011284246374563070150774987584442175991054336),
      (315, 768875579011284246374563070150774987584442175991054336),
      (316, 1329227995784915872831749466242416640), (317, 83382099112751585473705552704962560),
      (318, 768875579011284247537026867710187689468780536823545856),
      (319, 768875579011284247620408966822939274942486089528508416),
      (72, 1329227995784915872831749466242416640), (73, 83382099112751585473705552704962560),
      (74, 28373458044923392512492012531957932889672186241022498612437841833938124800),
      (75, 28373458044923392513260888110969217136046749311173273600022284009929179136)]
    to ⟨33, 76, 50⟩ steps 24 typed ⟨300, _, rfl, by decide⟩

end HairyCairoChecker.Math.ByteOrder
