import HairyCairoChecker.Math.HeapRelation

/-! # Circuit inputs, outputs and limb comparisons

`try_into_circuit_modulus`, `init_circuit_data`, `add_circuit_input`,
`get_circuit_output` and the three 96-bit comparison verifiers.

* the modulus is returned exactly when its four-limb value exceeds one;
* the buffer, input and output rules are pointer arithmetic on a layout
  derived from the circuit type and equations with the cells at the pointer;
* a comparison step returns the shorter token for equal high limbs, otherwise
  their difference. The v2 verifier finds the highest unequal pair and its
  recorded difference in the RangeCheck96 segment.

`all_reading` turns a v2 row into a strict comparison under `Contract96` and
bounded limbs. Both are premises here. What `eval_circuit` writes to the
buffer stays with the external circuit obligation.
-/

namespace HairyCairoChecker.Math.CircuitData

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/circuit-data/v1"

/-- The operations on circuit data. -/
inductive Shape where
  /-- Difference of the last pair. -/
  | single
  /-- One comparison step on `n` pairs. -/
  | peel (n : Nat)
  /-- The whole comparison of `n` pairs. -/
  | all (n : Nat)
  /-- One RangeCheck96 record. -/
  | verify
  /-- Refuse the moduli zero and one. -/
  | modulus
  /-- Reserve the values buffer. -/
  | init (l : Circuit.Layout)
  /-- Write one four-limb input. -/
  | input
  /-- Read one four-limb output. -/
  | output (offset : Nat)
  deriving DecidableEq, Repr

/-- Generic name of each shape. -/
def names : Shape → List String
  | .single => ["u96_single_limb_less_than_guarantee_verify"]
  | .peel _ => ["u96_limbs_less_than_guarantee_verify"]
  | .all _ => ["u96_limbs_less_than_guarantee_verify_v2"]
  | .verify => ["u96_guarantee_verify"]
  | .modulus => ["try_into_circuit_modulus"]
  | .init _ => ["init_circuit_data"]
  | .input => ["add_circuit_input"]
  | .output _ => ["get_circuit_output"]

/-- Number of generic arguments. -/
def arity : Shape → Nat
  | .single | .verify | .modulus => 0
  | .peel _ | .all _ | .init _ | .input => 1
  | .output _ => 2

/-- Registry implementation. -/
def impl : Shape → Impl
  | .single => .u96Single
  | .peel n => .u96Peel n
  | .all n => .u96All n
  | .verify => .u96Verify
  | .modulus => .circuitModulus
  | .init l => .circuitInit l
  | .input => .circuitInput
  | .output offset => .circuitOutput offset

/-- Sierra relation. -/
def sem : Shape → HeapSem
  | .single => fun _ => Circuit.single
  | .peel n => fun _ => Circuit.peel n
  | .all n => Circuit.compareAll n
  | .verify => Circuit.verify
  | .modulus => fun _ => Circuit.modulus
  | .init l => fun _ => Circuit.init l
  | .input => Circuit.input
  | .output offset => Circuit.output offset

/-- The layout behind a registry selection. -/
def select (_ : String) : Impl → Option Shape
  | .u96Single => some .single
  | .u96Peel n => some (.peel n)
  | .u96All n => some (.all n)
  | .u96Verify => some .verify
  | .circuitModulus => some .modulus
  | .circuitInit l => some (.init l)
  | .circuitInput => some .input
  | .circuitOutput offset => some (.output offset)
  | _ => none

/-- Both arrays without their last limbs, and those two limbs. -/
structure Split (n : Nat) (v : Value) where
  /-- Lower limbs of the left number. -/
  xs : Value
  /-- Lower limbs of the right number. -/
  ys : Value
  /-- High limb of the left number. -/
  x : Felt
  /-- High limb of the right number. -/
  y : Felt
  /-- They make up the token. -/
  eq : v = (xs ++ [x]) ++ (ys ++ [y])
  /-- Left count. -/
  left : xs.length + 1 = n
  /-- Right count. -/
  right : ys.length + 1 = n

private def parts (n : Nat) (v xs ys : Value) : (x y : Value) → Option (Split n v)
  | [x], [y] =>
    if h : v = (xs ++ [x]) ++ (ys ++ [y]) ∧ xs.length + 1 = n ∧ ys.length + 1 = n then
      some ⟨xs, ys, x, y, h.1, h.2.1, h.2.2⟩
    else none
  | _, _ => none

/-- Split a token of `2n` limbs at its two high limbs. -/
def split (n : Nat) (v : Value) : Option (Split n v) :=
  parts n v ((v.take n).take (n - 1)) ((v.drop n).take (n - 1)) ((v.take n).drop (n - 1))
    ((v.drop n).drop (n - 1))

theorem split_total {n : Nat} {v xs ys : Value} {x y : Felt} (eq : v = (xs ++ [x]) ++ (ys ++ [y]))
    (left : xs.length + 1 = n) (right : ys.length + 1 = n) :
    ∃ s, split n v = some s ∧ s.xs = xs ∧ s.ys = ys ∧ s.x = x ∧ s.y = y := by
  subst eq
  have a : (xs ++ [x]).length = n := by simpa using left
  have one : ((xs ++ [x]) ++ (ys ++ [y])).take n = xs ++ [x] := List.take_left' a
  have two : ((xs ++ [x]) ++ (ys ++ [y])).drop n = ys ++ [y] := List.drop_left' a
  unfold split
  rw [one, two, List.take_left' (by omega), List.take_left' (by omega), List.drop_left' (by omega),
    List.drop_left' (by omega)]
  refine ⟨⟨xs, ys, x, y, rfl, left, right⟩, ?_, rfl, rfl, rfl, rfl⟩
  unfold parts
  exact dite_eq_left_of_eq_true (eq_true ⟨rfl, left, right⟩)

private theorem Split.pre {n : Nat} {v : Value} (s : Split n v) : (Circuit.peel n).pre [v] :=
  ⟨s.xs ++ [s.x], s.ys ++ [s.y], congrArg (fun z => [z]) s.eq, by simpa using s.left,
    by simpa using s.right⟩

private def peelStep (n : Nat) (H : Heap) (v : Value) :
    Option (Executable.Witness (sem (.peel n) H) [v]) :=
  (split n v).map fun s =>
    if same : s.x = s.y then
      ⟨0, [s.xs ++ s.ys], s.pre, ⟨s.xs, s.ys, s.x, s.y, congrArg (fun z => [z]) s.eq, s.left, s.right,
        .inl ⟨rfl, same, rfl⟩⟩⟩
    else
      ⟨1, [[s.y - s.x]], s.pre, ⟨s.xs, s.ys, s.x, s.y, congrArg (fun z => [z]) s.eq, s.left, s.right,
        .inr ⟨rfl, same, rfl⟩⟩⟩

/-- The range-check cell of a pointer. -/
def record (H : Heap) (r x : Felt) : Option (PLift (Circuit.Record96 H r x)) :=
  Cells.either r fun a =>
    if h : Cells.Near 1 r a ∧ H a = some x then
      some ⟨by
        obtain ⟨base, k, small, eq, rfl⟩ := h.1.split (by decide)
        exact ⟨base, k, by omega, eq, h.2⟩⟩
    else none

theorem record_total {H : Heap} {r x : Felt} (h : Circuit.Record96 H r x) : (record H r x).isSome := by
  obtain ⟨base, k, small, eq, stored⟩ := h
  obtain ⟨near, address⟩ := Cells.Near.of (n := 1) (by omega) (by decide) eq
  apply Cells.either_total address
  rw [dite_eq_left_of_eq_true (eq_true ⟨near, stored⟩)]
  rfl

/-- Search for the highest unequal pair and its recorded difference. -/
def strict (H : Heap) (r : Felt) : (n : Nat) → (v : Value) → Option (PLift (Circuit.Strict H r n v))
  | 0, _ => none
  | n + 1, v => (split (n + 1) v).bind fun s =>
    if same : s.x = s.y then
      (strict H r n (s.xs ++ s.ys)).map fun rest =>
        ⟨.more ⟨s.xs, s.ys, s.x, s.y, congrArg (fun z => [z]) s.eq, s.left, s.right,
          .inl ⟨rfl, same, rfl⟩⟩ rest.down⟩
    else
      (record H r (s.y - s.x)).map fun stored =>
        ⟨.done ⟨s.xs, s.ys, s.x, s.y, congrArg (fun z => [z]) s.eq, s.left, s.right,
          .inr ⟨rfl, same, rfl⟩⟩ stored.down⟩

theorem strict_total {H : Heap} {r : Felt} {n : Nat} {v : Value} (h : Circuit.Strict H r n v) :
    (strict H r n v).isSome := by
  induction h with
  | @done n v d step stored =>
    obtain ⟨xs, ys, x, y, eq, left, right, z | ⟨_, ne, out⟩⟩ := step
    · cases z.1
    · cases out
      cases n with
      | zero => cases left
      | succ n =>
        obtain ⟨s, found, rfl, rfl, rfl, rfl⟩ := split_total (List.cons.inj eq).1 left right
        unfold strict
        rw [found, Option.bind_some, dite_eq_right_of_eq_false (eq_false ne), Option.isSome_map]
        exact record_total stored
  | @more n v w step _ ih =>
    obtain ⟨xs, ys, x, y, eq, left, right, ⟨_, same, out⟩ | z⟩ := step
    · cases out
      obtain ⟨s, found, rfl, rfl, rfl, rfl⟩ := split_total (List.cons.inj eq).1 left right
      unfold strict
      rw [found, Option.bind_some, dite_eq_left_of_eq_true (eq_true same), Option.isSome_map]
      exact ih
    · cases z.1

private def allStep (n : Nat) (H : Heap) (r : Felt) (v : Value) :
    Option (Executable.Witness (sem (.all n) H) [[r], v]) :=
  if len : v.length = 2 * n then
    (strict H r n v).map fun s => ⟨0, [[r + Felt.ofNat' 1]], ⟨r, v, rfl, len⟩, ⟨rfl, r, v, rfl, rfl, s.down⟩⟩
  else none

private def verifyStep (H : Heap) (r x : Felt) :
    Option (Executable.Witness (sem .verify H) [[r], [x]]) :=
  (record H r x).map fun s => ⟨0, [[r + Felt.ofNat' 1]], ⟨r, x, rfl⟩, ⟨rfl, r, x, rfl, rfl, s.down⟩⟩

private def modulusStep (H : Heap) (v : Value) : Option (Executable.Witness (sem .modulus H) [v]) :=
  if len : v.length = 4 then
    if big : 1 < Circuit.word v then
      some ⟨0, [v], ⟨v, rfl, len⟩, ⟨v, rfl, len, .inl ⟨rfl, big, rfl⟩⟩⟩
    else some ⟨1, [], ⟨v, rfl, len⟩, ⟨v, rfl, len, .inr ⟨rfl, Nat.le_of_not_lt big, rfl⟩⟩⟩
  else none

private def inputStep (H : Heap) (p limit : Felt) (xs : Value) :
    Option (Executable.Witness (sem .input H) [[p, limit], xs]) :=
  Cells.either p fun a =>
    if h : xs.length = 4 ∧ Cells.Near 4 p a ∧ H.Cells a xs then
      have region : Circuit.Region H p xs := by
        obtain ⟨base, k, small, eq, rfl⟩ := h.2.1.split (by decide)
        exact ⟨base, k, by rw [h.1]; exact small, eq, h.2.2⟩
      if last : p + Felt.ofNat' 4 = limit then
        some ⟨0, [[limit]], ⟨p, limit, xs, rfl, h.1⟩, ⟨p, limit, xs, rfl, h.1, region, .inl ⟨rfl, last, rfl⟩⟩⟩
      else some ⟨1, [[p + Felt.ofNat' 4, limit]], ⟨p, limit, xs, rfl, h.1⟩,
        ⟨p, limit, xs, rfl, h.1, region, .inr ⟨rfl, last, rfl⟩⟩⟩
    else none

private def outputStep (offset : Nat) (H : Heap) (p : Felt) (m : Value) :
    Option (Executable.Witness (sem (.output offset) H) [p :: m]) :=
  if len : m.length = 4 then
    (Cells.fetch H (p + Felt.ofNat' offset).val 4).map fun xs =>
      ⟨0, [xs.val, xs.val ++ m], ⟨p, m, rfl, len⟩,
        ⟨rfl, p, m, xs.val, rfl, len, xs.property.1, rfl, xs.property.2⟩⟩
  else none

/-- Evaluate in the given memory. No operation needs an allocation choice. -/
def answer : (l : Shape) → (H : Heap) → Felt → (xs : List Value) →
    Option (Executable.Witness (sem l H) xs)
  | .single, _, _, [[x, y]] => some ⟨0, [[y - x]], ⟨x, y, rfl⟩, ⟨rfl, x, y, rfl, rfl⟩⟩
  | .peel n, H, _, [v] => peelStep n H v
  | .all n, H, _, [[r], v] => allStep n H r v
  | .verify, H, _, [[r], [x]] => verifyStep H r x
  | .modulus, H, _, [v] => modulusStep H v
  | .init l, _, _, [[p]] =>
    some ⟨0, [[p + Felt.ofNat' l.cells], [p + Felt.ofNat' 4, p + Felt.ofNat' l.inputEnd]], ⟨p, rfl⟩,
      ⟨rfl, p, rfl, rfl⟩⟩
  | .input, H, _, [[p, limit], xs] => inputStep H p limit xs
  | .output offset, H, _, [p :: m] => outputStep offset H p m
  | _, _, _, _ => none

private theorem total (l : Shape) (H : Heap) (vs : List Value) (b : Nat) (ws : List Value)
    (pre : (sem l H).pre vs) (rel : (sem l H).rel b vs ws) : (answer l H 0 vs).isSome := by
  cases l with
  | single => obtain ⟨_, x, y, rfl, _⟩ := rel; rfl
  | peel n =>
    obtain ⟨xs, ys, x, y, rfl, left, right, _⟩ := rel
    obtain ⟨s, found, _⟩ := split_total rfl left right
    change (peelStep n H _).isSome
    unfold peelStep
    rw [found]
    rfl
  | all n =>
    obtain ⟨_, r, v, rfl, _, s⟩ := rel
    obtain ⟨_, _, e, len⟩ := pre
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨_, rfl⟩ := e
    change (allStep n H r v).isSome
    unfold allStep
    rw [dite_eq_left_of_eq_true (eq_true len), Option.isSome_map]
    exact strict_total s
  | verify =>
    obtain ⟨_, r, x, rfl, _, stored⟩ := rel
    change (verifyStep H r x).isSome
    unfold verifyStep
    rw [Option.isSome_map]
    exact record_total stored
  | modulus =>
    obtain ⟨v, rfl, len, _⟩ := rel
    change (modulusStep H v).isSome
    unfold modulusStep
    rw [dite_eq_left_of_eq_true (eq_true len)]
    split <;> rfl
  | init l => obtain ⟨_, p, rfl, _⟩ := rel; rfl
  | input =>
    obtain ⟨p, limit, xs, rfl, len, ⟨base, k, small, eq, stored⟩, _⟩ := rel
    rw [len] at small
    obtain ⟨near, address⟩ := Cells.Near.of small (by decide) eq
    change (inputStep H p limit xs).isSome
    apply Cells.either_total address
    rw [dite_eq_left_of_eq_true (eq_true ⟨len, near, stored⟩)]
    dsimp only
    split <;> rfl
  | output offset =>
    obtain ⟨_, p, m, xs, rfl, len, four, _, stored⟩ := rel
    change (outputStep offset H p m).isSome
    unfold outputStep
    obtain ⟨w, found, _⟩ := Cells.fetch_total four stored
    rw [dite_eq_left_of_eq_true (eq_true len), found]
    rfl

/-- A comparison has at least one limb. -/
def Legal : Shape → Prop
  | .peel n | .all n => 0 < n
  | _ => True

instance (l : Shape) : Decidable (Legal l) := by
  cases l <;> (unfold Legal; infer_instance)

private theorem sample (l : Shape) (legal : Legal l) :
    ∃ H xs b ys, (sem l H).pre xs ∧ (sem l H).rel b xs ys := by
  have zeros (n : Nat) (h : 0 < n) : (Circuit.peel n).rel 1
      [(List.replicate (n - 1) 0 ++ [0]) ++ (List.replicate (n - 1) 0 ++ [1])] [[1 - 0]] :=
    ⟨_, _, 0, 1, rfl, by rw [List.length_replicate]; omega, by rw [List.length_replicate]; omega,
      .inr ⟨rfl, by decide, rfl⟩⟩
  have len (n : Nat) (h : 0 < n) (x : Felt) : (List.replicate (n - 1) 0 ++ [x]).length = n := by
    simp; omega
  cases l with
  | single => exact ⟨fun _ => none, [[0, 0]], 0, _, ⟨0, 0, rfl⟩, rfl, 0, 0, rfl, rfl⟩
  | peel n => exact ⟨fun _ => none, _, 1, _, ⟨_, _, rfl, len n legal 0, len n legal 1⟩, zeros n legal⟩
  | all n =>
    exact ⟨fun _ => some (1 - 0), [[0], _], 0, _, ⟨0, _, rfl, by rw [List.length_append, len n legal, len n legal]; omega⟩,
      rfl, 0, _, rfl, rfl, .done (zeros n legal) ⟨0, 0, by decide, by decide, rfl⟩⟩
  | verify =>
    exact ⟨fun _ => some 0, [[0], [0]], 0, _, ⟨0, 0, rfl⟩, rfl, 0, 0, rfl, rfl, 0, 0, by decide, by decide, rfl⟩
  | modulus =>
    exact ⟨fun _ => none, [[2, 0, 0, 0]], 0, _, ⟨_, rfl, rfl⟩, _, rfl, rfl, .inl ⟨rfl, by decide, rfl⟩⟩
  | init l => exact ⟨fun _ => none, [[0]], 0, _, ⟨0, rfl⟩, rfl, 0, rfl, rfl⟩
  | input =>
    exact ⟨fun _ => some 0, [[0, 0], [0, 0, 0, 0]], 1, _, ⟨0, 0, _, rfl, rfl⟩, 0, 0, _, rfl, rfl,
      ⟨0, 0, by decide, by decide, rfl, rfl, rfl, rfl, trivial⟩, .inr ⟨rfl, by decide, rfl⟩⟩
  | output offset =>
    exact ⟨fun _ => some 0, [[0, 0, 0, 0, 0]], 0, _, ⟨0, _, rfl, rfl⟩, rfl, 0, _, [0, 0, 0, 0], rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, trivial⟩

/-- The family record. -/
def relation : HeapRelation where
  key := "circuitData"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["u96_single_limb_less_than_guarantee_verify", "u96_limbs_less_than_guarantee_verify",
    "u96_limbs_less_than_guarantee_verify_v2", "u96_guarantee_verify", "try_into_circuit_modulus",
    "init_circuit_data", "add_circuit_input", "get_circuit_output"]
  names := names
  arity := arity
  select := select
  Legal := Legal
  legal := fun _ => inferInstance
  impl := impl
  sem := sem
  sem_eq := fun l _ => by cases l <;> rfl
  helper := fun l => by cases l <;> rfl
  account := fun l => by cases l <;> rfl
  sample := sample
  answer := answer
  total := fun l _ H xs b ys pre rel => ⟨0, total l H xs b ys pre rel⟩
  Law := fun l H xs b ys => (sem l H).rel b xs ys
  law := fun _ _ _ _ _ _ rel => rel

/-- The layout family. -/
def family : Layout.Family := HeapRelation.family relation

/-- Under the 96-bit contract at the pointer, a covered v2 row proves a strict comparison. -/
theorem all_reading {n : Nat} {H : Heap} {r : Felt} {xs ys : Value} {b : Nat} {ws : List Value}
    (law : relation.Law (Shape.all n) H [[r], xs ++ ys] b ws) (contract : Circuit.Contract96 H r)
    (left : xs.length = n) (right : ys.length = n) (hx : Circuit.Small xs) (hy : Circuit.Small ys) :
    Circuit.word xs < Circuit.word ys := by
  obtain ⟨_, _, _, e, _, s⟩ := law
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl⟩ := e
  exact s.lt contract left right hx hy

open Direct (slot)

/-- The difference of one pair of limbs. -/
theorem witness_single : HeapRelation.Realized relation Shape.single [[3, 8]] := by
  derive_heap_frame .u96Single on [Direct.slots 0] cells [(50, 3), (51, 8)]
    to ⟨1, 60, 50⟩ steps 0 typed ⟨3, 8, rfl⟩

/-- Equal high limbs return the shorter token. -/
theorem witness_peel : HeapRelation.Realized relation (Shape.peel 2) [[3, 7, 4, 7]] := by
  derive_heap_frame (.u96Peel 2) on [Direct.slots 0 ++ Direct.slots 2]
    cells [(50, 3), (51, 7), (52, 4), (53, 7), (60, 0)]
    to ⟨4, 61, 50⟩ steps 2 typed ⟨[3, 7], [4, 7], rfl, rfl, rfl⟩

/-- Unequal high limbs return their difference. -/
theorem witness_peel_done : HeapRelation.Realized relation (Shape.peel 2) [[3, 7, 4, 9]] := by
  derive_heap_frame (.u96Peel 2) on [Direct.slots 0 ++ Direct.slots 2]
    cells [(50, 3), (51, 7), (52, 4), (53, 9), (60, 2)]
    to ⟨1001, 61, 50⟩ steps 2 typed ⟨[3, 7], [4, 9], rfl, rfl, rfl⟩

/-- The v2 check descends over one equal pair and records the difference one. -/
theorem witness_all : HeapRelation.Realized relation (Shape.all 2) [[200], [3, 7, 4, 7]] := by
  derive_heap_frame (.u96All 2) on [slot 0, Direct.slots 1 ++ Direct.slots 3]
    cells [(50, 200), (51, 3), (52, 7), (53, 4), (54, 7), (61, 0), (60, 1), (200, 1)]
    to ⟨13, 62, 50⟩ steps 5 typed ⟨200, [3, 7, 4, 7], rfl, rfl⟩

/-- One 96-bit range-check record. -/
theorem witness_verify : HeapRelation.Realized relation Shape.verify [[200], [7]] := by
  derive_heap_frame .u96Verify on [slot 0, slot 1] cells [(50, 200), (51, 7), (200, 7)]
    to ⟨2, 60, 50⟩ steps 1 typed ⟨200, 7, rfl⟩

/-- A modulus with a nonzero third limb. -/
theorem witness_modulus : HeapRelation.Realized relation Shape.modulus [[1, 0, 5, 0]] := by
  derive_heap_frame .circuitModulus on [Direct.slots 0 ++ Direct.slots 2]
    cells [(50, 1), (51, 0), (52, 5), (53, 0)]
    to ⟨17, 61, 50⟩ steps 2 typed ⟨_, rfl, rfl⟩

/-- One input and one gate that doubles it. -/
def doubling : Circuit.Layout where
  inputs := 1
  positions := [(11, 3), (10, 2)]
  adds := [⟨2, 2, 3⟩]
  muls := [⟨0, 1, 2⟩]

/-- Reserve the buffer of that circuit. -/
theorem witness_init : HeapRelation.Realized relation (Shape.init doubling) [[200]] := by
  derive_heap_frame (.circuitInit doubling) on [slot 0] cells [(50, 200)]
    to ⟨1, 60, 50⟩ steps 0 typed ⟨200, rfl⟩

/-- The last input reaches the declared end. -/
theorem witness_input : HeapRelation.Realized relation Shape.input [[200, 204], [1, 2, 3, 4]] := by
  derive_heap_frame .circuitInput on [Direct.slots 0, Direct.slots 2 ++ Direct.slots 4]
    cells [(50, 200), (51, 204), (52, 1), (53, 2), (54, 3), (55, 4), (200, 1), (201, 2), (202, 3),
      (203, 4), (60, 204), (61, 0)]
    to ⟨10, 62, 50⟩ steps 7 typed ⟨200, 204, _, rfl, rfl⟩

/-- The four cells of the output at offset 12. -/
theorem witness_output :
    HeapRelation.Realized relation (Shape.output 12) [[200, 5, 6, 7, 8]] := by
  derive_heap_frame (.circuitOutput 12) on [slot 0 ++ Direct.slots 1 ++ Direct.slots 3]
    cells [(50, 200), (51, 5), (52, 6), (53, 7), (54, 8), (212, 1), (213, 2), (214, 3), (215, 4),
      (60, 212), (61, 1), (62, 2), (63, 3), (64, 4)]
    to ⟨7, 65, 50⟩ steps 5 typed ⟨200, _, rfl, rfl⟩

end HairyCairoChecker.Math.CircuitData
