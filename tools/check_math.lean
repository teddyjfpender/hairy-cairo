import HairyCairoChecker.Math.Jump
import HairyCairoChecker.Math.Tracking
import HairyCairoChecker.Math.Frame
import HairyCairoChecker.Math.LocalBox
import HairyCairoChecker.Math.Coverage
import HairyCairoChecker.Math.Align
import HairyCairoChecker.Math.Array
import HairyCairoChecker.Math.BoundedArithmetic
import HairyCairoChecker.Math.Movement
import HairyCairoChecker.Math.Bounded
import HairyCairoChecker.Math.Store
import HairyCairoChecker.Math.StoreResult
import HairyCairoChecker.Math.StoreCursor
import HairyCairoChecker.Math.PairConstant
import HairyCairoChecker.Math.Struct
import HairyCairoChecker.Math.Structural
import HairyCairoChecker.Math.Enumeration
import HairyCairoChecker.Source.Guarantees
import HairyCairoChecker.Math.Cast
import HairyCairoChecker.Math.WordWitness
import HairyCairoChecker.Math.Boolean
import HairyCairoChecker.Math.Literal
import HairyCairoChecker.Math.Narrowed
import HairyCairoChecker.SierraCasm.AutomaticRegistry

/-! Standalone controls. Run from checker/ after building the checker.
Only the Sierra input declarations are read from the corpus. No expected output
or compiler arithmetic implementation is used to construct the controls. -/

open HairyCairoSpec HairyCairoSpec.Sierra
open HairyCairoSpec.Refine hiding Value
open HairyCairoSpec.Math.Unsigned
open HairyCairoSpec.Refine.MathUnsigned HairyCairoSpec.Refine.TypedFlow
open HairyCairoChecker HairyCairoChecker.Math.Integer

private def failure (message : String) : IO.Error :=
  IO.userError s!"[OBL-LF-REFINE] tools/check_math.lean: {message}"

private def requireTrue (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (failure s!"math control failed for {label}")

-- Literal IDs pin the approved set independently of Primitive.name,
-- generator loops, registry rows and the total entry count.
private def unsignedIDs : List String :=
  ["u8_eq", "u16_eq", "u32_eq", "u64_eq", "u128_eq",
   "u8_is_zero", "u16_is_zero", "u32_is_zero", "u64_is_zero", "u128_is_zero",
   "u8_wide_mul", "u16_wide_mul", "u32_wide_mul", "u64_wide_mul",
   "u8_to_felt252", "u16_to_felt252", "u32_to_felt252", "u64_to_felt252", "u128_to_felt252",
   "u8_overflowing_add", "u16_overflowing_add", "u32_overflowing_add",
   "u64_overflowing_add", "u128_overflowing_add",
   "u8_overflowing_sub", "u16_overflowing_sub", "u32_overflowing_sub",
   "u64_overflowing_sub", "u128_overflowing_sub",
   "u8_safe_divmod", "u16_safe_divmod", "u32_safe_divmod", "u64_safe_divmod", "u128_safe_divmod",
   "u8_sqrt", "u16_sqrt", "u32_sqrt", "u64_sqrt", "u128_sqrt",
   "u8_try_from_felt252", "u16_try_from_felt252", "u32_try_from_felt252",
   "u64_try_from_felt252", "u128s_from_felt252"]

private def signedIDs : List String :=
  ["i8_eq", "i16_eq", "i32_eq", "i64_eq", "i128_eq",
   "i8_to_felt252", "i16_to_felt252", "i32_to_felt252", "i64_to_felt252", "i128_to_felt252",
   "i8_diff", "i16_diff", "i32_diff", "i64_diff", "i128_diff",
   "i8_wide_mul", "i16_wide_mul", "i32_wide_mul", "i64_wide_mul",
   "i8_try_from_felt252", "i16_try_from_felt252", "i32_try_from_felt252",
   "i64_try_from_felt252", "i128_try_from_felt252",
   "i8_overflowing_add_impl", "i16_overflowing_add_impl", "i32_overflowing_add_impl",
   "i64_overflowing_add_impl", "i128_overflowing_add_impl",
   "i8_overflowing_sub_impl", "i16_overflowing_sub_impl", "i32_overflowing_sub_impl",
   "i64_overflowing_sub_impl", "i128_overflowing_sub_impl"]

private def fieldIDs :=
  ["felt252_add", "felt252_sub", "felt252_mul", "felt252_div", "felt252_is_zero",
   "felt252_add_const", "felt252_sub_const", "felt252_mul_const", "felt252_div_const"]
private def fieldVersion := HairyCairoSpec.Math.Field.version
private def signedVersion := HairyCairoSpec.Math.Signed.version

-- An exported name requires proofs of both nonvacuity and construction.
-- A new table entry cannot upgrade itself via a status flag.
private def ExecutableAtFrame (k : Primitive) : Prop :=
  (∃ xs, Domain k xs ∧ Placed k xs) ∧
  (∀ (p : V1.Sierra) {c}, k.impl.build 1000 (frameInputs k) = some c →
    p.implFor ⟨k.name, []⟩ (frameLayout c) = some k.impl) ∧
  ∀ (program : V1.Sierra) (ctx : V1.ImplCtx) xs, Domain k xs → Placed k xs →
    ∃ a, check k.rules program ⟨k.name, []⟩ ctx xs a = true ∧ Realized k xs a

private def evidence : List {k // ExecutableAtFrame k} :=
  inventory.attach.map fun ⟨k, member⟩ => ⟨k, frame_inhabited member,
    fun p => standalone_selected p member, fun program ctx _ => complete_at_frame program ctx member⟩

private def value (sign : Int) (limbs : List Nat) : Lean.Json :=
  Lean.Json.mkObj [("Value", .arr #[Lean.toJson sign, Lean.toJson limbs])]

-- Successful resolution forces exactly the declared arity even when
-- a shared registry implementation would ignore extra arguments.
example {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {k : Primitive}
    (selected : resolve p d ctx = some k) :
    match k with
    | .immediate _ n => ∃ arg, d.args = [arg] ∧ V1.valueArg arg = some n
    | _ => d.args = [] := by
  have member := (resolve_sound selected).1
  unfold candidates at member
  split at member
  next read =>
    have empty : d.args = [] := by
      cases h : d.args <;> simp [h, Option.bind_eq_some_iff] at read ⊢
    cases k <;> try exact empty
    simp [inventory] at member
  next n read =>
    obtain ⟨op, _, rfl⟩ := List.mem_map.mp member
    rcases h : d.args with _ | ⟨arg, _ | ⟨arg', more⟩⟩ <;>
      simp [h, Option.bind_eq_some_iff] at read ⊢
    exact read
  next => contradiction

-- Every admitted literal and input must have an independently specified answer,
-- including a trace of the very implementation selected by the registry.
-- A concrete nonzero declaration rules out an empty decoding domain.
private def ImmediateAtFrame (op : CellOp) : Prop :=
  (∃ (args : List Lean.Json) (n : Int),
    args.mapM V1.valueArg = some [n] ∧ Math.Field.literal n ≠ 0) ∧
  ∀ (p : V1.Sierra) (ctx : V1.ImplCtx) (args : List Lean.Json) (n : Int) (x : Felt),
    args.mapM V1.valueArg = some [n] →
      let k := Primitive.immediate op n
      let d : V1.Decl := ⟨k.name, args⟩
      let a := MathField.immediate op x (MathField.constant n)
      if op = .div ∧ (Math.Field.modulus : Int) ∣ n then
        resolve p d ctx = none ∧ ∀ b, check fieldVersion p d ctx [[x]] b = false
      else
        p.implFor d ctx = some k.impl ∧ check fieldVersion p d ctx [[x]] a = true ∧
          Realized k [[x]] a

private theorem immediate_proved (op : CellOp) : ImmediateAtFrame op := by
  refine ⟨⟨[value 1 [1]], 1, by decide +kernel, by decide⟩, ?_⟩
  intro p ctx args n x read k d a
  have selection := resolve_immediate p ctx op read
  have zero : MathField.constant n = 0 ↔ Math.Field.literal n = 0 := Fin.ext_iff
  change resolve p d ctx = if op = .div ∧ MathField.constant n = 0 then none else some k at selection
  simp only [zero, Math.Field.literal_zero] at selection
  split
  next bad =>
    rw [ite_eq_left bad] at selection
    exact ⟨selection, by simp [check, expected, selection]⟩
  next valid =>
    rw [ite_eq_right valid] at selection
    have safe : op = .div → MathField.constant n ≠ 0 :=
      fun div eq => valid ⟨div, Math.Field.literal_zero.mp (zero.mp eq)⟩
    have accepted : check fieldVersion p d ctx [[x]] a = true := by
      simp [check, expected, selection, fieldVersion, k, Primitive.rules, predict, evaluate, onDomain, a]
      exact if div : op = .div then .inr (safe div) else .inl div
    exact ⟨(resolve_sound selection).2.2, accepted, check_realized accepted selection (by intro h; cases h)⟩

private def specialized : List {op // ImmediateAtFrame op} :=
  immediateOps.map fun op => ⟨op, immediate_proved op⟩

private def witnessed (rules : String) :=
  (evidence.filterMap fun e => if e.val.rules == rules then some e.val.name else none) ++
  (if rules == fieldVersion then specialized.map (fun e => (Primitive.immediate e.val 1).name) else [])

private def namedRows := inventory ++ immediateOps.map fun op => Primitive.immediate op 1

#guard version == "hc-math/uint/v1"
#guard signedVersion == "hc-math/sint/v1"
#guard (witnessed version).mergeSort == unsignedIDs.mergeSort
#guard (witnessed signedVersion).mergeSort == signedIDs.mergeSort
#guard fieldVersion == "hc-math/felt252/v1"
#guard (witnessed fieldVersion).mergeSort == fieldIDs.mergeSort
#guard evidence.length == 83
#guard specialized.length == 4
#guard namedRows.length == 87
#guard (namedRows.map Primitive.name).Nodup

-- All canonical pairs satisfy the exact checker and full standalone
-- outcome at the independently predicted residue, with no width premise.
example (program : V1.Sierra) (context : V1.ImplCtx)
    (op : HairyCairoSpec.Math.Field.Op) (x y : Felt) :
    let k := Primitive.field op
    let a := HairyCairoSpec.Refine.MathField.answer op x y
    check fieldVersion program ⟨k.name, []⟩ context [[x], [y]] a = true ∧
      Realized k [[x], [y]] a := by
  have member : Primitive.field op ∈ inventory := by cases op <;> decide
  have selected := resolve_of_mem program context member
  have accepted : check fieldVersion program ⟨(Primitive.field op).name, []⟩ context
      [[x], [y]] (HairyCairoSpec.Refine.MathField.answer op x y) = true := by
    simp [check, expected, selected, fieldVersion, Primitive.rules, predict, evaluate]
  exact ⟨accepted, check_realized accepted selected (by intro h; cases h)⟩

-- Every well-typed division has a checked standalone VM run. The
-- illegal 0/0 case would satisfy a raw multiplication constraint.
example (program : V1.Sierra) (context : V1.ImplCtx) (x y : Felt) (nz : y ≠ 0) :
    let a : Answer := ⟨0, [[HairyCairoSpec.Refine.MathField.quotient x y]]⟩
    check fieldVersion program ⟨"felt252_div", []⟩ context [[x], [y]] a = true ∧
      Realized .fieldDiv [[x], [y]] a := by
  have member : Primitive.fieldDiv ∈ inventory := by decide
  have selected := resolve_of_mem program context member
  have accepted : check fieldVersion program ⟨Primitive.fieldDiv.name, []⟩ context
      [[x], [y]] ⟨0, [[HairyCairoSpec.Refine.MathField.quotient x y]]⟩ = true := by
    simp [check, expected, selected, fieldVersion, Primitive.rules, predict, evaluate, onDomain, nz]
  exact ⟨accepted, check_realized accepted selected (by intro h; cases h)⟩

-- Independent arithmetic and the checker agree on every candidate,
-- including every proposal for a zero denominator.
example (program : V1.Sierra) (context : V1.ImplCtx) (x y q : Felt) :
    check fieldVersion program ⟨Primitive.fieldDiv.name, []⟩ context [[x], [y]] ⟨0, [[q]]⟩ = true ↔
      HairyCairoSpec.Math.Field.divide x.val y.val = some q.val := by
  have selected := resolve_of_mem program context (show Primitive.fieldDiv ∈ inventory by decide)
  by_cases nz : y = 0
  · subst y
    simp [check, expected, selected, predict, evaluate, onDomain, Math.Field.divide]
  have positive : 0 < y.val := Nat.pos_of_ne_zero fun h => nz (Fin.ext h)
  have result : Math.Field.divide x.val y.val = some (HairyCairoSpec.Refine.MathField.quotient x y).val :=
    ite_eq_left ⟨x.isLt, positive, y.isLt⟩
  rw [result, Option.some.injEq, Fin.val_inj]
  simp [check, expected, selected, predict, evaluate, onDomain, fieldVersion, Primitive.rules, nz]

private def ctx : V1.ImplCtx := { align := 0, outs := [], code := fun _ => List.replicate 14 0 ++ [1987] }
private def R : RunContext := ⟨fun _ => none, 0⟩
private def cell (x : Nat) : Value := [Felt.ofNat' x]
private def rc : Nat := 77

private def operands (k : Primitive) (x y : Nat) : List Value :=
  match k with
  | .field _ | .fieldDiv => [cell x, cell y]
  | .fieldZero | .immediate .. => [cell x]
  | .mk _ op => match op with
    | .add | .sub | .div | .overflow _ | .diff => [cell rc, cell x, cell y]
    | .eq | .mul | .signedEq | .signedMul => [cell x, cell y]
    | .zero | .toField | .signedTo => [cell x]
    | .sqrt | .fromField | .signedFrom => [cell rc, cell x]

private def binary (op : Operation) : Bool :=
  match op with
  | .add | .sub | .div | .eq | .mul | .overflow _ | .diff | .signedEq | .signedMul => true
  | _ => false

/- Exercise the two laws directly, using no remainder operation in either
reconstruction and testing the complete u8 product domain. -/
private def exhaustive : IO Unit := do
  for x in [:256] do
    for y in [:256] do
      unless equalNat x y == (x == y) do throw (failure s!"u8 equality failed at {x}, {y}")
      let a := unsignedAdd 8 x y
      let b := unsignedSub 8 x y
      unless a.value < 256 && a.overflow == (x + y ≥ 256) &&
          x + y == a.value + (if a.overflow then 256 else 0) do
        throw (failure s!"u8 addition failed at {x} + {y}")
      unless b.value < 256 && b.overflow == (x < y) &&
          x + (if b.overflow then 256 else 0) == y + b.value do
        throw (failure s!"u8 subtraction failed at {x} - {y}")
      let m := mulMod 256 x y
      let high := x * y / 256
      unless m.value < 256 && high < 256 && m.overflow == (high != 0) &&
          x * y == high * 256 + m.value do
        throw (failure s!"u8 product split failed at {x} * {y}")
      match divmod x y with
      | none => unless y == 0 do throw (failure "nonzero division rejected")
      | some (q, r) =>
        unless q * y + r == x && r < y do throw (failure s!"bad division {x} / {y}")

/- Compare real executable steps and the independently computed answer.
Perturb all branch labels and every returned cell, including pointers. -/
private def replay (program : V1.Sierra) (k : Primitive) (d : V1.Decl) (x y : Nat) : IO Unit := do
  let xs := operands k x y
  let label := match k with
    | .immediate _ n => s!"{k.name}<{n}> ({x})"
    | _ => s!"{k.name} ({x}, {y})"
  let some a := expected k.rules program d ctx xs
    | throw (failure s!"missing mathematical answer for {label}")
  let some i := program.implFor d ctx
    | throw (failure s!"missing registry implementation for {label}")
  requireTrue label (Executable.run R 0 i xs == some (a.branch, a.outputs))
  if k.rules == fieldVersion then
    let some rule := V1.Automatic.ruleFor program d i | throw (failure (label ++ " missing typed rule"))
    requireTrue (label ++ " typed inputs") (decide (Typed rule.inputs xs))
    requireTrue (label ++ " typed evaluation") (rule.eval xs == (a.branch, a.outputs))
    let some ts := rule.outputs[a.branch]? | throw (failure (label ++ " undeclared branch"))
    requireTrue (label ++ " typed outputs") (decide (Typed ts a.outputs))
    if k == .fieldDiv then
      let some q := HairyCairoSpec.Math.Field.divide x y | throw (failure (label ++ " missing quotient"))
      requireTrue (label ++ " quotient equation")
        (q < PRIME && q * y % PRIME == x && a.branch == 0 && a.outputs == [cell q])
  let accepts := check k.rules program d ctx xs
  requireTrue label (accepts a)
  requireTrue (label ++ " changed branch")
    (!accepts { a with branch := if a.branch == 0 then 1 else 0 })
  requireTrue (label ++ " extra output") (!accepts { a with outputs := a.outputs ++ [[]] })
  for j in [:a.outputs.length] do
    let some [v] := a.outputs[j]? | throw (failure s!"non-scalar result for {label}")
    let changed := a.outputs.set j [v + 1]
    requireTrue (label ++ s!" changed output {j}") (!accepts { a with outputs := changed })

-- BigInt uses little-endian u32 limbs. These hand-written fixtures exercise
-- both signs, the field boundary and magnitudes above one full field word.
private def literals : List (Int × Lean.Json) :=
  let positive : List (Nat × List Nat) :=
    [(1, [1]), (2, [2]), (7, [7]), (2^32 - 1, [4294967295]), (2^32, [0, 1]),
     (2^128, [0, 0, 0, 0, 1]),
     (PRIME - 1, [0, 0, 0, 0, 0, 0, 17, 134217728]),
     (PRIME, [1, 0, 0, 0, 0, 0, 17, 134217728]),
     (PRIME + 1, [2, 0, 0, 0, 0, 0, 17, 134217728]),
     (2 * PRIME, [2, 0, 0, 0, 0, 0, 34, 268435456]),
     (2 * PRIME + 1, [3, 0, 0, 0, 0, 0, 34, 268435456]),
     (2^256 + 5, [5, 0, 0, 0, 0, 0, 0, 0, 1])]
  (0, value 0 []) :: positive.flatMap fun (n, ds) => [(n, value 1 ds), (-(n : Int), value (-1) ds)]

-- These are integer congruences on the raw signed literal. In particular,
-- division is checked by reconstruction without computing another inverse.
private def immediateLaw (op : CellOp) (x n z : Int) : Bool :=
  match op with
  | .add => (x + n) % PRIME == z
  | .sub => (x - n) % PRIME == z
  | .mul => (x * n) % PRIME == z
  | .div => n % PRIME != 0 && (z * n) % PRIME == x

private def fieldPoints := [0, 1, 2, 2^128, PRIME / 2, PRIME / 2 + 1, PRIME - 2, PRIME - 1]

private def immediateCases (program : V1.Sierra) : IO Nat := do
  let mut count := 0
  let mut rejected := 0
  for op in immediateOps do
    let name := (Primitive.immediate op 1).name
    for args in [[], [Lean.Json.null], [value 1 [1], value 1 [2]], [value 0 [1]], [value 1 []],
        [value (-1) []], [value 2 [3]], [value 1 [1, 0]], [value (-1) [2^32]]] do
      let bad : V1.Decl := ⟨name, args⟩
      requireTrue (name ++ " malformed literal")
        ((resolve program bad ctx).isNone && (program.implFor bad ctx).isNone &&
          (expected fieldVersion program bad ctx [[0]]).isNone)
    for (n, raw) in literals do
      let k := Primitive.immediate op n
      let d : V1.Decl := ⟨name, [raw]⟩
      let label := s!"{name}<{n}>"
      let run := expected fieldVersion program d ctx
      requireTrue (label ++ " raw decoding") (V1.valueArg raw == some n)
      if op == .div && n % PRIME == 0 then
        requireTrue (label ++ " forbidden divisor")
          ((program.implFor d ctx).isNone && (resolve program d ctx).isNone &&
           (V1.Automatic.ruleFor program d k.impl).isNone)
        for x in fieldPoints do
          requireTrue (label ++ " no quotient") ((run [cell x]).isNone &&
            (predict k [cell x]).isNone && (Executable.run R 0 k.impl [cell x]).isNone)
          rejected := rejected + 1
        continue
      requireTrue (label ++ " exact selection")
        (resolve program d ctx == some k && program.implFor d ctx == some k.impl)
      let some built := k.impl.build 1000 (frameInputs k)
        | throw (failure (label ++ " missing standalone CASM"))
      requireTrue (label ++ " frame dispatch") (program.implFor d (frameLayout built) == some k.impl)
      if op == .div then
        requireTrue (label ++ " signed instruction operand")
          (built.code.length == 1 && (Casm.wordsOf built.code).tail == [n])
      else
        requireTrue (label ++ " deferred operation") built.code.isEmpty
      let some rule := V1.Automatic.ruleFor program d k.impl | throw (failure (label ++ " missing rule"))
      requireTrue (label ++ " scalar signature")
        (rule.inputs == [scalar .field] && rule.outputs == [[scalar .field]])
      requireTrue (label ++ " wrong generic operand with same residue")
        (V1.Automatic.ruleFor program d (.feltOpConst op (n + PRIME))).isNone
      for wrong in [version, signedVersion, "hc-math/felt252/v0"] do
        requireTrue (label ++ " wrong rules") (expected wrong program d ctx [[1]]).isNone
      for bad in [[], [[]], [[0, 1]], [[0], [1]]] do
        requireTrue (label ++ " wrong argument shape") (run bad).isNone
      for x in fieldPoints do
        let some ⟨0, [[z]]⟩ := run [cell x] | throw (failure (label ++ " wrong result shape"))
        requireTrue (label ++ s!" raw equation at {x}") (immediateLaw op x n z.val)
        replay program k d x 0
        count := count + 1
  requireTrue "complete immediate controls" (count == 760 && rejected == 40)
  return count

private def immediateCorpus (file : String) : IO Unit := do
  let program ← IO.ofExcept (V1.Sierra.parse (← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))))
  let mut found := []
  for (_, d) in program.libfuncs do
    if let some (.immediate op n) := resolve program d ctx then
      replay program (.immediate op n) d (PRIME - 1) 0
      found := (d.generic, n) :: found
  requireTrue "constant declarations in int_consts"
    (found.reverse == [("felt252_add_const", 7), ("felt252_sub_const", -3),
      ("felt252_mul_const", 1000003), ("felt252_div_const", 5), ("felt252_sub_const", 0),
      ("felt252_mul_const", -1), ("felt252_add_const", 0)])

private def boundaryCases (program : V1.Sierra) : IO Nat := do
  let mut count := 0
  for k in inventory do
    let d : V1.Decl := ⟨k.name, []⟩
    let label := k.name
    requireTrue (label ++ " mapping") (resolve program d ctx == some k)
    requireTrue (label ++ " selected at frame") (program.implFor d ctx == some k.impl)
    let some built := k.impl.build 1000 (frameInputs k)
      | throw (failure (label ++ " missing CASM builder"))
    requireTrue (label ++ " actual code words") (program.implFor d (frameLayout built) == some k.impl)
    requireTrue (label ++ " generic arguments")
      (resolve program {d with args := [Lean.Json.null]} ctx).isNone
    let xs := operands k 1 1
    let run := expected k.rules program d ctx
    requireTrue (label ++ " missing argument") (run xs.tail).isNone
    requireTrue (label ++ " extra argument") (run (xs ++ [cell 1])).isNone
    requireTrue (label ++ " malformed cell") (run (xs.set 0 [0, 1])).isNone
    if k.rules == fieldVersion then
      for wrong in [version, signedVersion, "hc-math/felt252/v0"] do
        requireTrue (label ++ " wrong field rules") (expected wrong program d ctx xs).isNone
      let some rule := V1.Automatic.ruleFor program d k.impl | throw (failure (label ++ " missing rule"))
      if k == .fieldDiv then
        requireTrue "division instruction" (built.code.length == 1 && built.branches.length == 1)
        requireTrue "nonzero denominator type" (rule.inputs == [scalar .field, scalar .nonzero])
      else if k == .fieldZero then
        requireTrue "zero test instruction" (built.code.length == 1 && built.branches.length == 2)
        requireTrue "nonzero branch type" (rule.outputs == [[], [scalar .nonzero]])
      else
        requireTrue (label ++ " deferred output") (built.code.isEmpty && built.branches.length == 1)
      let points := fieldPoints
      for x in points do
        for y in (if k == .fieldZero then [0] else points) do
          if k == .fieldDiv && y == 0 then
            let bad := operands k x y
            requireTrue "zero divisor"
              ((run bad).isNone && (Executable.run R 0 k.impl bad).isNone &&
               !decide (Typed rule.inputs bad) && (HairyCairoSpec.Math.Field.divide x y).isNone)
            continue
          replay program k d x y
          count := count + 1
      continue
    let .mk width op := k | throw (failure (label ++ " missing integer width"))
    let m := width.bound
    if let .overflow sub := op then
      let moved := {ctx with code := fun _ => List.replicate 14 0 ++ [3000]}
      requireTrue (label ++ " relocated high exit")
        (program.implFor d moved == some (.signedOverflow sub width.half 3013) &&
         resolve program d moved == some k)
    let stale := if k.signed then "hc-math/sint/v0" else "hc-math/uint/v0"
    let opposite := if k.signed then version else signedVersion
    requireTrue (label ++ " stale rules") (expected stale program d ctx xs).isNone
    requireTrue (label ++ " wrong signedness") (expected opposite program d ctx xs).isNone
    requireTrue (label ++ " field rules on integer")
      (expected fieldVersion program d ctx xs).isNone
    if k.signed then
      let h := width.half
      let lo := PRIME - h
      if op != .signedFrom then
        for invalid in [lo - 1, h, m] do
          requireTrue (label ++ " first signed width") (run (operands k invalid 1)).isNone
          if binary op then
            requireTrue (label ++ " second signed width") (run (operands k 1 invalid)).isNone
      let points := [lo, lo + 1, PRIME - 2, PRIME - 1, 0, 1, 2, h - 2, h - 1]
      let extras := if op == .signedFrom then [lo - 1, h, h + 1, PRIME / 2, PRIME / 2 + 1] else []
      for x in points ++ extras do
        for y in (if binary op then points else [0]) do
          replay program k d x y
          count := count + 1
      continue
    if op != .fromField then
      requireTrue (label ++ " first width") (run (operands k m 1)).isNone
    if binary op then
      requireTrue (label ++ " second width") (run (operands k 1 m)).isNone
    if op == .div then
      requireTrue (label ++ " zero divisor") (run (operands k 1 0)).isNone
    let points := [0, 1, 2, 3, m / 2 - 1, m / 2, m / 2 + 1, m - 2, m - 1]
    let square := (m.sqrt - 1) * (m.sqrt - 1)
    let extra := match op with
      | .sqrt => [square - 1, square, square + 1]
      | .fromField => [m, m + 1, 2 * m, PRIME - 1]
      | _ => []
    for x in points ++ extra do
      for y in (if binary op then points else [0]) do
        if op == .div && y == 0 then continue
        replay program k d x y
        count := count + 1
  return count

private def fixtures (program : V1.Sierra) : IO Unit := do
  let accepted := fun name xs b ys =>
    check version program ⟨name, []⟩ ctx (xs.map cell) ⟨b, ys.map cell⟩
  requireTrue "equal at boundary" (accepted "u8_eq" [255, 255] 1 [])
  requireTrue "unequal" (accepted "u128_eq" [2^128 - 1, 0] 0 [])
  requireTrue "reversed equality" (!accepted "u8_eq" [255, 255] 0 [])
  requireTrue "narrow alias" (!accepted "u8_eq" [0, 256] 1 [])
  requireTrue "exact carry" (accepted "u8_overflowing_add" [77, 255, 1] 1 [78, 0])
  requireTrue "next width" (accepted "u16_overflowing_add" [77, 255, 1] 0 [78, 256])
  requireTrue "borrow" (accepted "u8_overflowing_sub" [77, 0, 1] 1 [78, 255])
  requireTrue "no borrow" (accepted "u8_overflowing_sub" [77, 1, 1] 0 [78, 0])
  requireTrue "exact product" (accepted "u8_wide_mul" [255, 255] 0 [65025])
  requireTrue "division order" (accepted "u32_safe_divmod" [77, 17, 5] 0 [80, 3, 2])
  requireTrue "division cost" (accepted "u128_safe_divmod" [77, 17, 5] 0 [81, 3, 2])
  requireTrue "floor root" (accepted "u64_sqrt" [77, 80] 0 [81, 8])
  requireTrue "limb order" (accepted "u128s_from_felt252" [77, 2^128 + 9] 1 [80, 1, 9])
  requireTrue "failing cast" (accepted "u16_try_from_felt252" [77, 65536] 1 [80])
  requireTrue "unknown primitive" (!accepted "u24_overflowing_add" [77, 1, 2] 0 [78, 3])
  requireTrue "unsupported width" (!accepted "u128_wide_mul" [1, 1] 0 [1])
  -- Same wrong answer from two hypothetical producers. Compare each
  -- against the rules. A pairwise equality check would pass here.
  let candidates := [(0, [78, 0]), (0, [78, 0])]
  for (branch, ys) in candidates do
    requireTrue "identical missing carry"
      (!accepted "u8_overflowing_add" [77, 255, 1] branch ys)
  requireTrue "truncated product" (!accepted "u8_wide_mul" [255, 255] 0 [1])
  requireTrue "unbounded remainder" (!accepted "u32_safe_divmod" [77, 17, 5] 0 [80, 2, 7])
  requireTrue "rounded root" (!accepted "u64_sqrt" [77, 80] 0 [81, 9])
  requireTrue "truncating cast" (!accepted "u16_try_from_felt252" [77, 65536] 0 [79, 0])
  let field := fun name x y z =>
    check fieldVersion program ⟨name, []⟩ ctx [cell x, cell y] ⟨0, [cell z]⟩
  requireTrue "sum crosses modulus" (field "felt252_add" (PRIME - 1) 1 0)
  requireTrue "difference crosses zero" (field "felt252_sub" 0 1 (PRIME - 1))
  requireTrue "product of negative ones" (field "felt252_mul" (PRIME - 1) (PRIME - 1) 1)
  requireTrue "sum cannot be product" (!field "felt252_add" 3 5 15)
  requireTrue "subtraction order" (!field "felt252_sub" 3 5 2)
  requireTrue "high product cannot be truncated" (!field "felt252_mul" (2^128) (2^128) 0)
  requireTrue "field quotient" (field "felt252_div" 6 2 3)
  requireTrue "modular half" (field "felt252_div" 1 2 ((PRIME + 1) / 2))
  requireTrue "floor quotient" (!field "felt252_div" 1 2 0)
  requireTrue "underdetermined 0/0" (!field "felt252_div" 0 0 0 && !field "felt252_div" 0 0 9)
  requireTrue "immediate division missing constant" (!field "felt252_div_const" 6 2 3)
  requireTrue "noncanonical field division inputs"
    ((HairyCairoSpec.Math.Field.divide PRIME 1).isNone && (HairyCairoSpec.Math.Field.divide 1 (PRIME + 1)).isNone)
  let zero := fun x b ys => check fieldVersion program ⟨"felt252_is_zero", []⟩ ctx [cell x] ⟨b, ys⟩
  requireTrue "zero branch" (zero 0 0 [] && !zero 0 1 [[0]] && !zero 0 0 [[0]])
  requireTrue "nonzero branch" (zero 1 1 [[1]] && !zero 1 0 [] && !zero 1 1 [[0]])
  let signed := fun name xs b ys =>
    check signedVersion program ⟨name, []⟩ ctx (xs.map cell) ⟨b, ys.map cell⟩
  requireTrue "signed upper" (signed "i8_overflowing_add_impl" [77, 127, 1] 2 [78, PRIME-128])
  requireTrue "signed lower" (signed "i8_overflowing_sub_impl" [77, PRIME-128, 1] 1 [78, 127])
  requireTrue "signed reversed exits" (!signed "i8_overflowing_sub_impl" [77, PRIME-128, 1] 2 [78, 127])
  requireTrue "signed diff order" (signed "i8_diff" [77, PRIME-1, 1] 1 [78, 254])
  requireTrue "signed alias" (!signed "i8_eq" [255, PRIME-1] 1 [])
  requireTrue "signed multiplication" (signed "i8_wide_mul" [PRIME-128, 127] 0 [PRIME-16256])
  requireTrue "unsupported signed width" (!signed "i128_wide_mul" [1, 1] 0 [1])
  requireTrue "signed cast failure" (signed "i8_try_from_felt252" [77, 128] 1 [80])
  let mut seen := []
  for (_, d) in program.libfuncs do
    if let some k := resolve program d ctx then
      replay program k d 4294967295 1
      seen := d.generic :: seen
  for id in ["u32_overflowing_add", "u32_overflowing_sub", "u32_wide_mul", "u32_safe_divmod"] do
    requireTrue ("corpus declaration " ++ id) (seen.contains id)

-- Runtime export for the separate catalog comparison. The pinned list only
-- supplies the denominator and call names, never arithmetic results.
open HairyCairoChecker.Math HairyCairoSpec.Casm

private def ScalarProof (k : Literal.Kind) : Prop :=
  (∃ args : List Lean.Json, args.mapM V1.valueArg = some [0] ∧ Literal.valid k 0) ∧
  ∀ (p : V1.Sierra) (ctx : V1.ImplCtx) (args : List Lean.Json) (n : Int),
    args.mapM V1.valueArg = some [n] → Literal.valid k n →
    Literal.predict p ctx ⟨k.name,args⟩ [] = some (Literal.answer n) ∧
    Exact (felt252Const n) [] (Literal.answer n) ∧
    ∃ c mem, (Impl.const n).build 1000 [] = some c ∧
      c.Setting (felt252Const n) [] mem LocalWitness.plain [] ∧
      RunIn mem (InRange 0 c.size) 0 LocalWitness.plain LocalWitness.plain ∧
      ¬ InRange 0 c.size LocalWitness.plain.pc ∧
      c.Outcome (felt252Const n) mem LocalWitness.plain LocalWitness.plain 0 []
        (Literal.answer n).branch (Literal.answer n).outputs

private def scalars : List {k // ScalarProof k} :=
  Literal.inventory.attach.map fun ⟨k, member⟩ =>
    ⟨k, Literal.inhabited member, fun p layout args n read ok =>
      ⟨Literal.total p layout k member args n read ok, Literal.exact_result n, Literal.realized n⟩⟩

#guard scalars.length == 15

private def scalarCases (p : V1.Sierra) : IO Unit := do
  -- Exercise the storage-base endpoints in the scalar registry only.
  -- Field immediate arithmetic has a separate, fixed operand inventory.
  let endpoints : List (Int × Lean.Json) :=
    [(2^251 - 257, value 1 [4294967039,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,134217727]),
     (2^251 - 256, value 1 [4294967040,4294967295,4294967295,4294967295,4294967295,4294967295,4294967295,134217727])]
  for k in Literal.inventory do
    for (n, arg) in literals ++ endpoints do
      let test := Literal.predict p ctx ⟨k.name,[arg]⟩
      let expected := if Literal.valid k n then some (Literal.answer n) else none
      requireTrue k.name (test [] == expected && (test [[0]]).isNone &&
        (Literal.predict p ctx ⟨k.name,[]⟩ []).isNone &&
        (Literal.predict p ctx ⟨k.name,[arg,arg]⟩ []).isNone)

namespace MovementRows

open HairyCairoSpec.Math.Movement (Op)

private def decl (k : Op) : V1.Decl :=
  ⟨Movement.name k, [Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson 7)])]]⟩

private def fixture : V1.Sierra :=
  let types := [(7, V1.Decl.mk "felt252" [])]
  { types, funcs := [], stmts := #[],
    libfuncs := Movement.inventory.zipIdx.map fun (k, i) => (i, decl k)
    sizes := typeSizes (types.map fun (id, d) => ⟨id, d.generic, d.args.map V1.typeArgOf⟩) }

private theorem ready (k : Op) : Movement.declared fixture (decl k) k = true := by
  cases k <;> decide +kernel

private theorem selected (k : Op) (ctx : V1.ImplCtx) :
    fixture.implFor (decl k) ctx = some (Movement.impl k) := by
  cases k <;> rfl

private def Proved (k : Op) : Prop :=
  Movement.declared fixture (decl k) k = true ∧
  (∀ ctx, fixture.implFor (decl k) ctx = some (Movement.impl k)) ∧
  ∀ x, Movement.Realized k x ∧ ∀ R fresh,
    Exact ((Movement.impl k).sem R) [[x]] (Movement.answer k x) ∧
    Executable.run R fresh (Movement.impl k) [[x]] =
      some ((Movement.answer k x).branch, (Movement.answer k x).outputs)

private def evidence : List {k // Proved k} :=
  Movement.inventory.map fun k => ⟨k, ready k, selected k, fun x => ⟨Movement.realized k x,
    fun R fresh => ⟨Movement.exact_result k x R, Movement.evaluator k x R fresh⟩⟩⟩

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson HairyCairoSpec.Math.Movement.version),
  ("inventory", Lean.toJson (Movement.inventory.map Movement.name)),
  ("witnesses", Lean.toJson (evidence.map fun row => Movement.name row.val))]

end MovementRows

namespace EnumerationRows

open HairyCairoSpec.Math.Enumeration (Op input result)

private def enumVersion := HairyCairoSpec.Math.Enumeration.version

private def arg (id : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson id)])]

private def fixture : V1.Sierra :=
  let user := fun (n : Nat) => Lean.Json.mkObj [
    ("UserType", Lean.Json.mkObj [("id", Lean.toJson [n])])]
  let ts : List (Nat × V1.Decl) :=
    [(7, ⟨"Struct", [user 1]⟩), (9, ⟨"Enum", [user 2, arg 7, arg 7]⟩)]
  { types := ts, funcs := [], stmts := #[], libfuncs := [],
    sizes := typeSizes (ts.map fun (i,d) => ⟨i, d.generic, d.args.map V1.typeArgOf⟩) }

private def Populated (k : Op) : Prop :=
  ∃ p d ctx s, s.op = k ∧ Enumeration.Declared p d ctx s

private theorem populated {k : Op} (mem : k ∈ Enumeration.inventory) : Populated k := by
  let spec : Enumeration.Spec := ⟨k,⟨9,7,7,0⟩,.mk (some 7) []⟩
  let args := if k = .first false then [arg 9,value 0 []] else [arg 9]
  refine ⟨fixture, ⟨Enumeration.name k,args⟩, ctx, spec, rfl, ?_⟩
  simp only [Enumeration.inventory,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> decide +kernel

-- The example witnesses a nonempty declaration family. The proof covers every
-- admitted specialization at that id and all legal inputs of the actual type.
private def Proved (row : Op) : Prop :=
  Populated row ∧ ∀ p d ctx (s : Enumeration.Spec), Enumeration.name s.op = Enumeration.name row →
    Enumeration.Declared p d ctx s → (∃ x, s.argument.Valid x) ∧
    (∀ q, s.op = .inspect q → ∀ tag, ∃ v, Enumeration.Ready s tag v) ∧
    ∀ x, s.argument.Valid x → ∃ tag v, Enumeration.Ready s tag v ∧
      input s.op s.layout tag v = (s.inputId,x) ∧
      Enumeration.check enumVersion p d ctx [(s.inputId,x)] (result s.op s.layout tag v) ∧
      Enumeration.Realized ctx s tag v

private def evidence : List {row // Proved row} :=
  Enumeration.inventory.attach.map fun ⟨row,member⟩ =>
    ⟨row,populated member,fun _ _ _ s _ hd =>
      ⟨Enumeration.inhabited s,fun _ => Enumeration.both hd,Enumeration.complete hd⟩⟩

private def names := evidence.map fun row => Enumeration.name row.val

#guard enumVersion == "hc-math/enum/v1"
#guard names == ["enum_init", "enum_match", "enum_match_v2"]

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson enumVersion),
  ("inventory", Lean.toJson (Enumeration.inventory.map Enumeration.name)),
  ("witnesses", Lean.toJson names)]

end EnumerationRows

namespace StructuralRows

open HairyCairoSpec.Math.Structural (Op effect)

private def structuralVersion := HairyCairoSpec.Math.Structural.version

private def fixture : V1.Sierra :=
  { types := [(7, ⟨"u8", []⟩)], funcs := [], stmts := #[], libfuncs := [],
    sizes := typeSizes [⟨7, "u8", []⟩] }

private def InhabitedRule (k : Op) : Prop :=
  ∃ p d s v, s.op = k ∧ Structural.Declared p d s ∧ s.ty.Valid v

private theorem populated (k : Op) : InhabitedRule k := by
  let arg := Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson 7)])]
  refine ⟨fixture, ⟨Structural.name k, [arg]⟩, ⟨k, 7, scalar (.word 8)⟩, [255], rfl, ?_⟩
  cases k <;> decide +kernel

-- The concrete instance above establishes non-vacuity. The proof below
-- quantifies over every matching declaration and every permitted whole value.
private def Proved (k : Op) : Prop :=
  InhabitedRule k ∧ ∀ p d ctx (s : Structural.Spec) v, s.op = k →
    Structural.Declared p d s → s.ty.Valid v →
      p.implFor d ctx = some (Structural.impl k) ∧
      Structural.check structuralVersion p d ctx [(s.id,v)] (effect k s.id v) ∧ Structural.Realized k v

private def evidence : List {k // Proved k} :=
  Structural.inventory.map fun k => ⟨k, populated k, by
    rintro _ _ ctx _ _ rfl hd hv
    exact Structural.complete ctx hd hv⟩

private def names := evidence.map fun row => Structural.name row.val

#guard structuralVersion == "hc-math/structural/v1"
#guard names == ["drop", "dup", "rename"]

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson structuralVersion),
  ("inventory", Lean.toJson (Structural.inventory.map Structural.name)),
  ("witnesses", Lean.toJson names)]

end StructuralRows

namespace StructRows

open HairyCairoSpec.Math.Struct (Op)

private def tag : Lean.Json := Lean.Json.mkObj [
  ("UserType", Lean.Json.mkObj [("id", Lean.toJson [7])])]

private def typeId (id : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson id)])]

private def sampleProgram : V1.Sierra :=
  { types := [(4, ⟨"u8", []⟩), (8, ⟨"Struct", [tag,typeId 4]⟩)]
    libfuncs := [], stmts := #[], funcs := []
    sizes := [(4, ⟨1,true⟩), (8, ⟨1,true⟩)] }

private def sampleDecl (op : Op) : V1.Decl := ⟨Struct.name op, [typeId 8]⟩

private def sample (op : Op) : Struct.Signature :=
  ⟨op, 8, 7, [⟨4, scalar (.word 8), true⟩]⟩

private theorem ready (op : Op) : Struct.Declared sampleProgram (sampleDecl op) (sample op) := by
  cases op <;> decide +kernel

private def structVersion := HairyCairoSpec.Math.Struct.version

private def Proved (op : Op) : Prop :=
  (∃ p d k, d.generic = Struct.name op ∧ Struct.Declared p d k ∧ k.op = op) ∧
    ∀ p d k, Struct.Declared p d k → k.op = op → d.generic = Struct.name op ∧
      (∃ ms, Struct.Domain k ms) ∧ ∀ ctx ms, Struct.Domain k ms →
        p.implFor d ctx = some k.impl ∧
        Struct.check structVersion p d (HairyCairoSpec.Math.Struct.input k.op k.layout ms)
          (HairyCairoSpec.Math.Struct.answer k.op k.layout ms) ∧
        MathStruct.Realized k.op k.layout ms

private def evidence (op : Op) : {k // Proved k} :=
  ⟨op, ⟨sampleProgram, sampleDecl op, sample op, rfl, ready op, rfl⟩,
    fun _ _ k hd same => ⟨hd.2.1.trans (congrArg Struct.name same), Struct.inhabited k,
      fun ctx _ valid => Struct.complete ctx hd valid⟩⟩

#guard structVersion == "hc-math/struct/v1"

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson structVersion),
  ("inventory", Lean.toJson ["struct_construct","struct_deconstruct","struct_snapshot_deconstruct"]),
  ("witnesses", Lean.toJson ([Op.pack,.unpack,.snapshot].map fun op =>
    Struct.name (evidence op).val))]

end StructRows

namespace StoreRows

private def sampleProgram : V1.Sierra :=
  { types := [(4, ⟨"RangeCheck", []⟩)], libfuncs := [], stmts := #[], funcs := []
    sizes := [(4, ⟨1, true⟩)], declared := [(4, [true, false, false, false])] }

private def sampleDecl : V1.Decl :=
  ⟨"store_temp", [Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", .num 4)])]]⟩

private def storeVersion := HairyCairoSpec.Math.Store.version

private def Proved (name : String) : Prop :=
  (∃ p d k, d.generic = name ∧ Store.Declared p d k) ∧
  (∀ p d ctx site (b : LocalStore.Bound p site) (q : StoreCursor.Instance),
    StoreCursor.Declared p d q → StoreCursor.Live p b.site b.checked.val q →
    StoreCursor.Placed p d ctx b.site b.checked.val q → StoreCursor.Provenance b q →
      d.generic = name ∧ StoreCursor.Evidence p d ctx b q) ∧
  (∀ p d k, StoreResult.Declared p d k → d.generic = name ∧
    ∀ ctx v, let x := MathStoreResult.cells v
      p.implFor d ctx = some .storeTemp ∧
      StoreResult.check storeVersion p d [(k.id,x)] (MathStore.answer k.id x) ∧
      MathStore.Realized k.id x) ∧
  ∀ p d k, Store.Declared p d k → d.generic = name ∧ (∃ x, k.ty.Valid x) ∧
    ∀ ctx x, k.ty.Valid x → p.implFor d ctx = some .storeTemp ∧
      Store.check storeVersion p d [(k.id,x)] (MathStore.answer k.id x) ∧ MathStore.Realized k.id x

private def evidence : {name // Proved name} :=
  ⟨"store_temp", ⟨sampleProgram, sampleDecl, ⟨4, scalar .rc⟩, rfl, by decide +kernel⟩,
    fun _ _ _ _ _ _ hd use site prev => ⟨hd.1, StoreCursor.complete ⟨hd, use, site, prev⟩⟩,
    fun _ _ _ hd => ⟨hd.1, fun ctx => StoreResult.complete ctx hd⟩,
    fun _ _ k hd => ⟨hd.1, Store.inhabited k, fun ctx _ valid => Store.complete ctx hd valid⟩⟩

#guard storeVersion == "hc-math/store/v1"

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson storeVersion),
  ("inventory", Lean.toJson ["store_temp"]),
  ("witnesses", Lean.toJson [evidence.val])]

end StoreRows

namespace BooleanRows

open HairyCairoSpec.Math.Boolean (Op)
open HairyCairoSpec.Refine.MathBoolean

private def booleanVersion := HairyCairoSpec.Math.Boolean.version

private def user (id : List Nat) : Lean.Json :=
  Lean.Json.mkObj [("UserType", Lean.Json.mkObj [("id", Lean.toJson id)])]

-- Sparse identifiers and absent debug names. The actual type-size calculator
-- and typed rule resolver must succeed before the row can count as exercised.
private def fixture : V1.Sierra :=
  let unit : V1.Decl := ⟨"Struct", [user
    [1380714691,777545161,640624565,3564344830,2506258596,2515665124,462026948,49159723]]⟩
  let payload := Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson 7)])]
  let tag : V1.Decl := ⟨"Enum", [user
    [813480306,3301943960,3129481326,2959812592,2420049613,1538456759,1268401617,52989273],
    payload, payload]⟩
  let types := [(7, unit), (19, tag), (42, V1.Decl.mk "felt252" [])]
  { types, funcs := [], stmts := #[],
    libfuncs := Boolean.inventory.zipIdx.map fun (k, i) => (i, Boolean.decl k)
    sizes := typeSizes (types.map fun (id, d) => ⟨id, d.generic, d.args.map V1.typeArgOf⟩) }

private theorem ready (k : Op) :
    Boolean.nominal fixture k = some 19 ∧ Boolean.signature fixture k 19 = true := by
  cases k <;> decide +kernel

private def Proved (k : Op) : Prop :=
  (∃ p n, Boolean.nominal p k = some n ∧ Boolean.signature p k n = true) ∧
  (∀ p : V1.Sierra, ∀ ctx, p.implFor (Boolean.decl k) ctx = some (Boolean.impl k)) ∧
  (∀ x y R fresh, let a := answer k x y
    Exact ((Boolean.impl k).sem R) (inputs k x y) a ∧
    Executable.run R fresh (Boolean.impl k) (inputs k x y) = some (a.branch, a.outputs)) ∧
  ∀ (p : V1.Sierra) (ctx : V1.ImplCtx) (n : Nat), Boolean.nominal p k = some n →
    Boolean.signature p k n = true → ∀ x y,
      Boolean.check booleanVersion p (Boolean.decl k) ctx (inputs k x y) (answer k x y) ∧
      Boolean.Realized k (inputs k x y) (answer k x y)

private def evidence : List {k // Proved k} :=
  Boolean.inventory.map fun k => ⟨k, ⟨fixture, 19, ready k⟩, fun p ctx => Boolean.selected p ctx k,
    Boolean.evaluator k, fun _ ctx _ => Boolean.complete ctx⟩

private def names := evidence.map fun row => Boolean.name row.val

#guard booleanVersion == "hc-math/bool/v1"
#guard names == ["bool_and_impl", "bool_or_impl", "bool_xor_impl", "bool_not_impl", "bool_to_felt252"]

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson booleanVersion),
  ("inventory", Lean.toJson (Boolean.inventory.map Boolean.name)),
  ("witnesses", Lean.toJson names)]

end BooleanRows

namespace BoundedRows

open HairyCairoSpec.Math.Bounded (Op Admits)
open HairyCairoSpec.Refine.MathBounded
open HairyCairoChecker.Source HairyCairoChecker.V1

private def boundedVersion := HairyCairoSpec.Math.Bounded.version

private def arg (i : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson i)])]

private def tokenArgs := [value 0 [], value 1 [4294967295]]

private def fixture : V1.Sierra :=
  let ts : List (Nat × V1.Decl) :=
    [(7, ⟨"BoundedInt", [value (-1) [5], value 1 [5]]⟩),
     (8, ⟨"NonZero", [arg 7]⟩),
     (14, ⟨"BoundedInt", [value 1 [1], value 1 [42]]⟩),
     (15, ⟨"NonZero", [arg 14]⟩),
     (21, ⟨"BoundedIntGuarantee", tokenArgs⟩),
     (22, ⟨"RangeCheck", []⟩)]
  { types := ts, funcs := [], stmts := #[], libfuncs := [],
    sizes := typeSizes (ts.map fun (i, d) => ⟨i, d.generic, d.args.map V1.typeArgOf⟩) }

private def InhabitedRule (k : Op) : Prop :=
  ∃ p d z, Bounded.Declared p d k ∧ Bounded.automatic p d k = true ∧ Admits k z

private theorem inhabited {k : Op} (member : k ∈ Bounded.inventory) : InhabitedRule k := by
  simp only [Bounded.inventory, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨fixture, ⟨"bounded_int_is_zero", [arg 7]⟩, -3, by decide +kernel⟩
  · exact ⟨fixture, ⟨"bounded_int_wrap_non_zero", [arg 14]⟩, 17, by decide +kernel⟩
  · exact ⟨fixture, ⟨"bounded_int_guarantee_verify", tokenArgs⟩, 0, by decide +kernel⟩

-- The sample is only a non-vacuity test. The proof covers every admitted
-- specialization at the named ID, every raw integer and every layout.
private def Proved (row : Op) : Prop :=
  InhabitedRule row ∧ ∀ (k : Op), Bounded.name k = Bounded.name row →
    ∀ p d ctx z rc, Bounded.Declared p d k → Admits k z →
      p.implFor d ctx = some (Bounded.impl k) ∧
      Bounded.check boundedVersion p d ctx (inputs k rc z) (answer k rc z) ∧
      Bounded.Realized k z

private def evidence : List {row // Proved row} :=
  Bounded.inventory.attach.map fun ⟨row, member⟩ =>
    ⟨row, inhabited member, fun _ _ _ _ ctx _ rc hd hz => Bounded.complete ctx hd hz rc⟩

private def names := evidence.map fun row => Bounded.name row.val

#guard boundedVersion == "hc-math/bounded/v1"
#guard names == ["bounded_int_is_zero", "bounded_int_wrap_non_zero", "bounded_int_guarantee_verify"]

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson boundedVersion),
  ("inventory", Lean.toJson (Bounded.inventory.map Bounded.name)),
  ("witnesses", Lean.toJson names)]

-- The deferred producer gets a separate ledger. The actual checked split
-- must exist for every input and all returning runs must agree on all cells.
private def Combined : Prop :=
  (∀ (p : V1.Sierra) ctx, p.implFor ⟨"u128_to_u32_guarantees", []⟩ ctx = some .wordWitness) ∧
  ∀ {v raw p c cert md} (b : GuaranteeProof.Bound v raw p c cert md) (x : Fin (2^128)),
    Automatic.Run p c cert md b.report b.layout.split (CompiledSplit.inputs x)
      (Automatic.memoryAt (CompiledSplit.image c x)) 1 (Automatic.start c 7 (CompiledSplit.inputs x))
      CompiledSplit.final ∧
    ∀ {mem base s t rc}, Automatic.Run p c cert md b.report b.layout.split
      [[rc], [Felt.ofNat' x.val]] mem base s t →
      SplitLaw.readCells mem rc = some (HairyCairoSpec.Source.GuaranteeSource.Call.split x).rangeCells ∧
        SplitLaw.readWords mem s = some (SplitLaw.outputs x.val)

private def settled : {id : String // id = "u128_to_u32_guarantees" ∧ Combined} :=
  ⟨"u128_to_u32_guarantees", rfl, fun p _ => by
    change some (if p.compactProducts && Impl.wordWitness == .verifyMul then
      Impl.compactMul else .wordWitness) = some .wordWitness
    cases p.compactProducts <;> rfl, fun b x => by
    refine ⟨(CompiledSplit.execute b.ready x).1, fun run => ⟨b.split x run, ?_⟩⟩
    obtain ⟨e, he, pc⟩ := run.entry
    rw [b.layout.entry (.split x) he] at pc
    have observed := (SplitLaw.runs b.ready run pc).produced
    rwa [GuaranteeProof.split_input] at observed⟩

private def combined := Lean.Json.mkObj [
  ("producer", Lean.toJson settled.val),
  ("consumer", Lean.toJson (Bounded.name .verify)),
  ("uses", Lean.toJson 4),
  ("entry", Lean.toJson "bounded_guarantees::split")]

end BoundedRows

namespace ArithmeticRows

open HairyCairoSpec.Math.BoundedArithmetic (Op Admits output)
open HairyCairoSpec.Refine.MathBoundedArithmetic

private def arithmeticVersion := HairyCairoSpec.Math.BoundedArithmetic.version

private def arg (i : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson i)])]

private def fixture : V1.Sierra :=
  let ts : List (Nat × V1.Decl) :=
    [(3, ⟨"BoundedInt", [value 0 [], value 1 [2]]⟩),
     (8, ⟨"BoundedInt", [value 0 [], value 1 [3]]⟩),
     (9, ⟨"BoundedInt", [value 0 [], value 1 [5]]⟩),
     (14, ⟨"BoundedInt", [value (-1) [3], value 1 [2]]⟩),
     (17, ⟨"BoundedInt", [value 0 [], value 1 [6]]⟩)]
  { types := ts, funcs := [], stmts := #[], libfuncs := [],
    sizes := typeSizes (ts.map fun (i, d) => ⟨i, d.generic, d.args.map V1.typeArgOf⟩) }

private def InhabitedRule (op : Op) : Prop :=
  ∃ p d s x y, BoundedArithmetic.Declared p d s ∧ s.rule.op = op ∧ Admits s.rule x y ∧
    (op = .add → BoundedArithmetic.automatic p d s.rule)

private theorem inhabited (op : Op) : InhabitedRule op := by
  let id := match op with | .add => 9 | .sub => 14 | .mul => 17
  refine ⟨fixture, ⟨BoundedArithmetic.name op, [arg 3, arg 8]⟩,
    ⟨⟨op, ⟨0, 2⟩, ⟨0, 3⟩⟩, 3, 8, id⟩, 1, 3, ?_⟩
  cases op <;> decide +kernel

private def Proved (op : Op) : Prop :=
  InhabitedRule op ∧ ∀ p d (s : BoundedArithmetic.Signature) ctx x y, s.rule.op = op →
    BoundedArithmetic.Declared p d s → Admits s.rule x y →
    p.implFor d ctx = some (BoundedArithmetic.impl op) ∧
    BoundedArithmetic.check arithmeticVersion p d ctx (inputs x y) (answer op x y) ∧
    (∃ z, (answer op x y).outputs = [[z]] ∧
      integer (output s.rule) z = HairyCairoSpec.Math.BoundedArithmetic.value op x y) ∧
    BoundedArithmetic.Realized op x y

private def evidence : List {op // Proved op} :=
  BoundedArithmetic.inventory.map fun op => ⟨op, inhabited op, by
    rintro p d s ctx x y rfl hd inside
    obtain ⟨selected, checked, _, decoded, executed⟩ := BoundedArithmetic.complete ctx hd inside
    exact ⟨selected, checked, decoded, executed⟩⟩

private def names := evidence.map fun row => BoundedArithmetic.name row.val

#guard arithmeticVersion == "hc-math/bounded-arithmetic/v2"
#guard names == ["bounded_int_add", "bounded_int_sub", "bounded_int_mul"]

private def endpoint (n : Int) : Lean.Json :=
  let chunks := (List.range 4).map fun j => (n.natAbs >>> (32*j)) % 2^32
  value n.sign ((chunks.reverse.dropWhile (· == 0)).reverse)

private def machineFixture (w : BoundedArithmetic.Machine) : V1.Sierra :=
  let ts : List (Nat × V1.Decl) :=
    [(2, ⟨w.name, []⟩), (3, ⟨"BoundedInt", [value 0 [], value 0 []]⟩),
     (4, ⟨"BoundedInt", [value 1 [1], value 1 [1]]⟩),
     (5, ⟨"BoundedInt", [endpoint w.interval.lo, endpoint w.interval.hi]⟩)]
  { types := ts, funcs := [], stmts := #[], libfuncs := [],
    sizes := typeSizes (ts.map fun (i, d) => ⟨i, d.generic, d.args.map V1.typeArgOf⟩) }

-- Use an ordinary mixed declaration for every sign, width and operation.
-- The exact output type has the same range as the input but a different ID.
private def InhabitedMachine (w : BoundedArithmetic.Machine) (op : Op) : Prop :=
  ∃ d s y, BoundedArithmetic.Declared (machineFixture w) d s ∧ s.rule.op = op ∧
    s.left = 2 ∧ s.result = 5 ∧ s.rule.left = w.interval ∧ Admits s.rule 1 y

private theorem machine_inhabited (w : BoundedArithmetic.Machine) (op : Op) :
    InhabitedMachine w op := by
  let y : Int := if op = .mul then 1 else 0
  let id : Nat := if op = .mul then 4 else 3
  refine ⟨⟨BoundedArithmetic.name op, [arg 2, arg id]⟩,
    ⟨⟨op, w.interval, ⟨y, y⟩⟩, 2, id, 5⟩, y, ?_⟩
  rcases w with ⟨signed, width⟩
  cases signed <;> cases width <;> cases op <;> decide +kernel

private def machineEvidence : List {w // ∀ op, InhabitedMachine w op} :=
  let widths : List Width := [.u8, .u16, .u32, .u64, .u128]
  [false, true].flatMap fun sign => widths.map fun w =>
    ⟨⟨sign, w⟩, machine_inhabited _⟩

private def machineNames := machineEvidence.map fun row => row.val.name

#guard machineNames == ["u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "i128"]

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson arithmeticVersion),
  ("machine_operands", Lean.toJson machineNames),
  ("inventory", Lean.toJson (BoundedArithmetic.inventory.map BoundedArithmetic.name)),
  ("witnesses", Lean.toJson names)]

end ArithmeticRows

namespace CastRows

open HairyCairoSpec.Math.Cast (Op Input)

private def castVersion := HairyCairoSpec.Math.Cast.version

private def arg (id : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson id)])]

private def fixture : V1.Sierra :=
  let ts : List (Nat × V1.Decl) :=
    [(3, ⟨"BoundedInt", [value (-1) [5], value 1 [5]]⟩), (7, ⟨"NonZero", [arg 3]⟩),
     (9, ⟨"felt252", []⟩)]
  { types := ts, funcs := [], stmts := #[], libfuncs := [],
    sizes := typeSizes (ts.map fun (i,d) => ⟨i, d.generic, d.args.map V1.typeArgOf⟩) }

private def Populated (op : Op) : Prop :=
  ∃ p d s z, (s : Cast.Signature).rule.op = op ∧ Cast.Declared p d s ∧ Input PRIME s.rule z

private theorem populated (op : Op) : Populated op := by
  let k := HairyCairoSpec.Math.Cast.Kind.scalar (.bounded (-5) 5)
  cases op with
  | upcast =>
    exact ⟨fixture, ⟨"upcast", [arg 3, arg 9]⟩, ⟨3,9,⟨.upcast,k,.scalar .field⟩⟩, -5,
      rfl, by decide +kernel, by decide +kernel⟩
  | unwrap =>
    exact ⟨fixture, ⟨"unwrap_non_zero", [arg 3]⟩, ⟨7,3,⟨.unwrap,k,k⟩⟩, 5,
      rfl, by decide +kernel, by decide +kernel⟩

private def Proved (op : Op) : Prop :=
  Populated op ∧ ∀ p d ctx (s : Cast.Signature), s.rule.op = op → Cast.Declared p d s →
    (∃ z, Input PRIME s.rule z) ∧ ∀ z, Input PRIME s.rule z →
      p.implFor d ctx = some .passthrough ∧
      Cast.check castVersion p d ctx (Cast.inputs s z) (Cast.effect s z) ∧
      MathCast.Preserved s.rule z (MathCast.cells s.rule.source z) (MathCast.answer s.rule z) ∧
      MathCast.Realized s.rule z

private def ops : List Op := [.upcast, .unwrap]

private def evidence : List {op // Proved op} :=
  ops.map fun op => ⟨op, populated op, fun _ _ ctx _ _ hd =>
    ⟨HairyCairoSpec.Math.Cast.inhabited hd.2.2.2.2.1, fun _ inside => by
      obtain ⟨chosen, checked, preserved, _, realized⟩ := Cast.complete ctx hd inside
      exact ⟨chosen, checked, preserved, realized⟩⟩⟩

private def names := evidence.map fun row => Cast.name row.val

#guard castVersion == "hc-math/cast/v1"
#guard names == ["upcast", "unwrap_non_zero"]

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson castVersion),
  ("inventory", Lean.toJson (ops.map Cast.name)),
  ("witnesses", Lean.toJson names)]

end CastRows

namespace ScalarConstantRows

open HairyCairoSpec.Math.ScalarConstant (Kind)
open HairyCairoSpec.Refine.MathScalarConstant (answer)

private def scalarVersion := HairyCairoSpec.Math.ScalarConstant.version

private def arg (id : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson id)])]

private def kinds : List Kind :=
  let words := [false, true].flatMap fun sign => [8, 16, 32, 64, 128].map (Kind.word sign)
  [.field, .bounded (-2) 3, .bytes31] ++ words ++ [.contract, .classHash]

private def domains : List (Kind × Bool) :=
  kinds.map (·, false) ++ (kinds.filter HairyCairoSpec.Math.ScalarConstant.wrappable).map (·, true)

private def fixture (k : Kind) (wrapped : Bool) : V1.Sierra :=
  let args := if k = .bounded (-2) 3 then [value (-1) [2], value 1 [3]] else []
  let ts : List (Nat × V1.Decl) :=
    [(4, ⟨ScalarConstant.name k, args⟩), (7, ⟨"Const", [arg 4, value 1 [1]]⟩)] ++
      (if wrapped then [(11, ⟨"NonZero", [arg 4]⟩), (19, ⟨"Const", [arg 11, arg 7]⟩)] else [])
  { types := ts, funcs := [], stmts := #[], libfuncs := [],
    sizes := typeSizes (ts.map fun (i, d) => ⟨i, d.generic, d.args.map V1.typeArgOf⟩) }

private def sample (k : Kind) (wrapped : Bool) : ScalarConstant.Signature :=
  if wrapped then ⟨19, 11, some 7, 4, k, 1⟩ else ⟨7, 4, none, 4, k, 1⟩

private def inhabited (row : Kind × Bool) : Bool :=
  let s := sample row.1 row.2
  decide (ScalarConstant.Declared (fixture row.1 row.2)
    ⟨"const_as_immediate", [arg s.outer]⟩ s)

private def samples : List {row // inhabited row} :=
  have all : domains.all inhabited = true := by decide +kernel
  domains.attach.map fun ⟨row, h⟩ => ⟨row, List.all_eq_true.mp all row h⟩

private def names (wrapped : Bool) :=
  (samples.filter fun row => row.val.2 == wrapped).map fun row => ScalarConstant.name row.val.1

private def Proved : Prop :=
  ∀ p d (s : ScalarConstant.Signature) ctx, ScalarConstant.Declared p d s →
    p.implFor d ctx = some (.const s.raw) ∧
    ScalarConstant.check scalarVersion p d ctx [] (answer s.raw) ∧
    ScalarConstant.Encoded s (answer s.raw) ∧ ScalarConstant.Realized s.raw

private def evidence : {id : String // id = "const_as_immediate" ∧ Proved} :=
  ⟨"const_as_immediate", rfl, fun _ _ _ ctx hd => by
    obtain ⟨selected, checked, encoded, _, executed⟩ := ScalarConstant.complete ctx hd
    exact ⟨selected, checked, encoded, executed⟩⟩

private def pairVersion := HairyCairoSpec.Math.PairConstant.version

private def pairFixture : V1.Sierra :=
  let id := [1436093362, 3199161217, 137809529, 1090733744, 1992983881, 3635953396, 3091818690, 39726244]
  let tag := Lean.Json.mkObj [("UserType", Lean.Json.mkObj [("id", Lean.toJson id)])]
  let ts : List (Nat × V1.Decl) := [(4, ⟨"u128", []⟩), (7, ⟨"Struct", [tag, arg 4, arg 4]⟩),
    (11, ⟨"Const", [arg 4, value 0 []]⟩), (13, ⟨"Const", [arg 4, value 1 [1]]⟩),
    (17, ⟨"Const", [arg 7, arg 11, arg 13]⟩), (19, ⟨"NonZero", [arg 7]⟩),
    (23, ⟨"Const", [arg 19, arg 17]⟩)]
  { types := ts, funcs := [], stmts := #[], libfuncs := [],
    sizes := typeSizes (ts.map fun (i, d) => ⟨i, d.generic, d.args.map V1.typeArgOf⟩) }

private def pairSample (wrapped : Bool) : PairConstant.Signature :=
  if wrapped then ⟨23, 19, some 17, 7, 4, 11, 13, 0, 1⟩ else ⟨17, 7, none, 7, 4, 11, 13, 0, 1⟩

private def PairProof (wrapped : Bool) : Prop :=
  let t := pairSample wrapped
  PairConstant.Declared pairFixture ⟨"const_as_immediate", [arg t.outer]⟩ t ∧
  ∀ p d (s : PairConstant.Signature) ctx, PairConstant.Declared p d s → s.inner.isSome = wrapped →
    let a := MathPairConstant.answer s.lo s.hi
    p.implFor d ctx = some (.constCells [s.lo, s.hi]) ∧
    PairConstant.check pairVersion p d ctx [] a ∧ MathPairConstant.Encoded wrapped s.lo s.hi a ∧
    MathPairConstant.Realized s.lo s.hi

private theorem pairProof (wrapped : Bool) : PairProof wrapped := by
  constructor
  · cases wrapped <;> decide +kernel
  · intro p d s ctx hd w
    obtain ⟨chosen, checked, encoded, _, executed⟩ := PairConstant.complete ctx hd
    exact ⟨chosen, checked, w ▸ encoded, executed⟩

private def pairs : List {wrapped // PairProof wrapped} :=
  [⟨false, pairProof false⟩, ⟨true, pairProof true⟩]

private def pairNames :=
  pairs.map fun p => if p.val then "NonZero<core::integer::u256>" else "core::integer::u256"

#guard PairConstant.familyVersion == "hc-math/const-immediate/v2"
#guard pairVersion == "hc-math/u256-constant/v1"
#guard scalarVersion == "hc-math/scalar-constant/v1"
#guard (names false).length == 15 && (names true).length == 13

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson PairConstant.familyVersion),
  ("scalar_rules", Lean.toJson scalarVersion),
  ("pair_rules", Lean.toJson pairVersion),
  ("pair_types", Lean.toJson pairNames),
  ("inventory", Lean.toJson ["const_as_immediate"]),
  ("witnesses", Lean.toJson [evidence.val]),
  ("scalar_types", Lean.toJson (names false)),
  ("nonzero_types", Lean.toJson (names true))]

end ScalarConstantRows

private def alignRow : {name : String // ∀ (p : V1.Sierra) (ctx : V1.ImplCtx),
    ctx.outs = [[]] → ctx.align < 2^32 →
    (ctx.align = 0 ∨ (ctx.code ()).take 2 = HairyCairoChecker.Math.Align.encoding ctx.align) →
    HairyCairoChecker.Math.Align.Evidence p ⟨name, []⟩ ctx} :=
  ⟨"branch_align", fun p _ outs bound code =>
    HairyCairoChecker.Math.Align.complete p ⟨rfl, rfl, outs, bound, code⟩⟩

namespace WordWitnessRows

open HairyCairoChecker.Math

private def fixture : V1.Sierra :=
  let ts : List (Nat × V1.Decl) :=
    [(8,⟨"u128",[]⟩),(9,⟨"BoundedIntGuarantee",[value 0 [],value 1 [4294967295]]⟩)]
  { types := ts, funcs := [], stmts := #[], libfuncs := [],
    sizes := typeSizes (ts.map fun (i,d) => ⟨i, d.generic, d.args.map V1.typeArgOf⟩) }

-- Produce the raw modular family at every admitted specialization. The
-- separate settlement ledger still requires all four physical verifiers.
private def Proved (id : String) : Prop :=
  id = "u128_to_u32_guarantees" ∧ WordWitness.Declared fixture ⟨id,[]⟩ ⟨8,9⟩ ∧
    ∀ p d ctx s, WordWitness.Declared p d s → WordWitness.Certified p d ctx

private def evidence : {id // Proved id} :=
  ⟨WordWitness.name,rfl,by decide +kernel,fun _ _ ctx _ h => WordWitness.complete ctx h⟩

private def rawVersion := HairyCairoSpec.Math.WordWitness.version

#guard rawVersion == "hc-math/word-witness/v1"
#guard evidence.val == "u128_to_u32_guarantees"

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson rawVersion),
  ("inventory", Lean.toJson [WordWitness.name]),
  ("witnesses", Lean.toJson [evidence.val])]

end WordWitnessRows

namespace ArrayRows

open HairyCairoChecker.Math
open HairyCairoSpec.Math.Array (Op)

private def rule := HairyCairoSpec.Math.Array.version

private def fieldRef := Lean.Json.mkObj [("Type",Lean.Json.mkObj [("id",.num 7)])]

private def sample : V1.Sierra :=
  { types := [(7,⟨"felt252",[]⟩),(9,⟨"Array",[fieldRef]⟩)]
    libfuncs := [], funcs := [], stmts := #[], sizes := [(7,⟨1,true⟩),(9,⟨2,true⟩)]
    declared := [(7,[true,true,true,false]),(9,[true,true,false,false])] }

private def Proved (op : Op) : Prop :=
  Array.Declared sample ⟨Array.name op,[fieldRef]⟩ ⟨op,7,9⟩ ∧
    ∀ p d k ctx, Array.Declared p d k → k.op = op → Array.Certified p d ctx k

private def evidence : List {op : Op // Proved op} :=
  Array.inventory.map fun op => ⟨op, by cases op <;> decide +kernel,
    fun _ _ _ ctx hd _ => Array.certified ctx hd⟩

private def names := evidence.map (Array.name ·.val)

#guard rule == "hc-math/array/v1"
#guard names == ["array_new","array_append"]

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson rule),
  ("inventory", Lean.toJson (Array.inventory.map Array.name)),
  ("witnesses", Lean.toJson names)]

end ArrayRows

namespace JumpRows

open HairyCairoChecker.Math

private def rule := HairyCairoSpec.Math.Jump.version

private def Populated (name : String) : Prop :=
  ∃ ctx pos, Jump.Located ⟨name,[]⟩ ctx pos

private def Proved (name : String) : Prop :=
  Populated name ∧ ∀ (p : V1.Sierra) d ctx pos, (d : V1.Decl).generic = name →
    Jump.Located d ctx pos → Jump.Evidence p d ctx pos

private def evidence : {name // Proved name} :=
  ⟨"jump", ⟨{align := 0, outs := [[]], code := fun _ =>
      Casm.wordsOf (MathJump.fragment (-4)).code},
    ⟨7,9,3⟩, ⟨rfl, rfl, rfl, by decide, rfl⟩⟩, fun p _ _ _ _ h => Jump.complete p h⟩

#guard rule == "hc-math/jump/v1"
#guard evidence.val == "jump"

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson rule),
  ("inventory", Lean.toJson ["jump"]),
  ("witnesses", Lean.toJson [evidence.val])]

end JumpRows

namespace TrackingRows

open HairyCairoChecker.Math
open HairyCairoSpec.Math.Tracking (Op)

private def exampleSite (op : Op) : Site :=
  let st : V1.CStmt := ⟨0, (Tracking.impl op).certName, 0, [⟨op.change, []⟩], []⟩
  ⟨⟨none, #[0], []⟩, ⟨.cairo222, true, 1, [], [], #[st, ⟨0, "return", 0, [], []⟩]⟩,
    0, [], [⟨none, []⟩]⟩

private def exampleProgram (op : Op) : V1.Sierra :=
  { types := [], libfuncs := [(1, ⟨op.name, []⟩)], funcs := [], sizes := [],
    stmts := #[.invoke 1 [] [⟨none, []⟩], .ret []] }

private def Proved (op : Op) : Prop :=
  Tracking.Located (exampleProgram op) (exampleSite op) op ∧
  (∃ ctx, Tracking.Admitted ⟨op.name, []⟩ ctx op) ∧
  ∀ p d ctx, Tracking.Admitted d ctx op → Tracking.Evidence p d ctx op

private def evidence (op : Op) : {k // Proved k} :=
  ⟨op, by cases op <;> decide,
    ⟨{align := 0, outs := [[]], code := fun _ => []}, rfl, rfl, rfl, rfl⟩,
    fun p _ _ => Tracking.complete p⟩

private def names := ["enable_ap_tracking", "disable_ap_tracking", "revoke_ap_tracking"]
private def proved := [Op.enable, .disable, .revoke].map fun k => (evidence k).val.name

#guard HairyCairoSpec.Math.Tracking.version == "hc-math/ap-tracking/v1"
#guard proved == names

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson HairyCairoSpec.Math.Tracking.version),
  ("inventory", Lean.toJson names),
  ("witnesses", Lean.toJson proved)]

end TrackingRows

namespace FrameRows

open HairyCairoChecker.Math
open HairyCairoSpec.Math.Frame (Local)

private def arg (id : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson id)])]

private def names := ["alloc_local", "finalize_locals"]

private def allocation : V1.Decl := ⟨"alloc_local", [arg 2]⟩
private def reservation : V1.Decl := ⟨"finalize_locals", []⟩
private def first : List V1.SBranch := [⟨none, [73]⟩]
private def last : List V1.SBranch := [⟨none, []⟩]

private def fixture : V1.Sierra :=
  { types := [(2, ⟨"felt252", []⟩), (3, ⟨"Uninitialized", [arg 2]⟩)],
    sizes := [(2, ⟨1, true⟩), (3, ⟨1, false⟩)],
    funcs := [⟨1, 0, [], []⟩], libfuncs := [(7, allocation), (8, reservation)],
    stmts := #[.invoke 7 [] first, .invoke 8 [] last, .ret []] }

private def plan : Frame.Plan := ⟨0, [⟨2, 3, 73, 1⟩]⟩

private def cert : V1.Cert :=
  ⟨.cairo222, true, 3, [[]], [some 0], #[
    ⟨0, "alloc_local", 0, [⟨some 0, [localCells 0 1]⟩], []⟩,
    ⟨0, "finalize_locals", 0, [⟨some 1, []⟩], []⟩, ⟨2, "return", 0, [], []⟩]⟩

private def image : V1.Casm :=
  ⟨none, (Casm.wordsOf (MathFrame.reservation 1).code ++ [0]).toArray, []⟩

private def Populated (d : V1.Decl) (i : Nat) (bs : List V1.SBranch) :=
  Frame.Selected fixture d (V1.implCtx {} image cert i) ⟨image, cert, i, [], bs⟩ plan

private def Supported (d : V1.Decl) (i : Nat) (bs : List V1.SBranch) : Prop :=
  Populated d i bs ∧ ∀ p d' ctx s u, (d' : V1.Decl).generic = d.generic →
    Frame.Selected p d' ctx s u → Frame.Evidence p d' ctx s u

private def alloc : {d // Supported d 0 first} :=
  ⟨allocation, by unfold Populated; decide +kernel, fun _ _ _ _ _ _ => Frame.complete⟩

private def finalize : {d // Supported d 1 last} :=
  ⟨reservation, by unfold Populated; decide +kernel, fun _ _ _ _ _ _ => Frame.complete⟩

private def witnessed := [alloc.val.generic, finalize.val.generic]

#guard HairyCairoSpec.Math.Frame.version == "hc-math/frame/v1"
#guard witnessed == names

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson HairyCairoSpec.Math.Frame.version),
  ("inventory", Lean.toJson names),
  ("witnesses", Lean.toJson witnessed)]

end FrameRows

namespace LocalStoreRows

open HairyCairoChecker.Math HairyCairoChecker.Math.LocalStore HairyCairoSpec.Casm MathLocalStore

private def names := ["store_local"]

private def arg (n : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson n)])]

private def unary (name : String) (n : Nat) : V1.Decl := ⟨name, [arg n]⟩

private def out (results : List Nat) : List V1.SBranch := [⟨none, results⟩]

private def fixture : V1.Sierra :=
  { types := [(1, ⟨"felt252", []⟩), (2, unary "Uninitialized" 1)],
    sizes := [(1, ⟨1, true⟩), (2, ⟨1, false⟩)], funcs := [⟨0, 0, [(7,1)], [1]⟩],
    libfuncs := [(0, unary "alloc_local" 1), (1, ⟨"finalize_locals", []⟩),
      (2, unary "store_temp" 1), (3, unary "store_local" 1)],
    stmts := #[.invoke 0 [] (out [8]), .invoke 1 [] (out []), .invoke 2 [7] (out [9]),
      .invoke 3 [8,9] (out [10]), .invoke 2 [10] (out [11]), .ret [11]] }

private def cert : V1.Cert :=
  ⟨.cairo222, true, 6, [[paramCells 1]], [some 0], #[
    ⟨0, "alloc_local", 0, [⟨some 0, [localCells 0 1]⟩], []⟩,
    ⟨0, "finalize_locals", 0, [⟨some 1, []⟩], []⟩,
    ⟨2, "store_temp", 0, [⟨some 1, [stackRef 1]⟩], []⟩,
    ⟨3, "store_local", 0, [⟨some 0, [localCells 0 1]⟩], []⟩,
    ⟨4, "store_temp", 0, [⟨some 1, [stackRef 1]⟩], []⟩,
    ⟨5, "return", 0, [], []⟩]⟩

private def casm : V1.Casm :=
  let push := fun (offset : Int) => (⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.fp, offset⟩), true⟩ : Instr)
  ⟨some .cairo222, (wordsOf ((MathFrame.reservation 1).code ++
    [push (-3), instruction ⟨1,0,1⟩, push 0, retInstr])).toArray, []⟩

private def report : V1.Report :=
  let x := (7, paramCells 1)
  let y := (8, localCells 0 1)
  { certified := 5, glue := 1, uncertified := [], hints := 0, kernel := true,
    envs := #[some [x], some [x,y], some [x,y], some [y,(9,stackRef 1)],
      some [(10,localCells 0 1)], some [(11,stackRef 1)]] }

private def q : Instance :=
  ⟨⟨⟨0, [⟨1,2,8,1⟩]⟩, ⟨0,by decide⟩, 3⟩, ⟨9,2,0⟩, 1, .mk none [.field]⟩

private def site : Site := ⟨casm, cert, 3, [8,9], out [10]⟩

-- Kernel-reduce the call-free annotation, the nominal operands, and the
-- actual layout. Replay the full certificate separately as an executable
-- control. General coverage requires the complete-check evidence.
private def Supported (d : V1.Decl) : Prop :=
  fixture.libfuncs.lookup 3 = some d ∧ V1.kernel fixture casm cert {} report.envs ∧
  Ready fixture d site report q ∧ PlacedAt fixture d (V1.implCtx {} casm cert 3) site report q ∧
  (∀ x : Felt, Realized q.key.plan.slots q.access x) ∧
  (∀ x : HairyCairoSpec.Sierra.Value, x.length = 2 →
    MathLocalBox.Realized [⟨3,4,8,2⟩] ⟨2,0,2,3⟩ x) ∧
  (∀ p d' ctx atSite (b : Bound p atSite) u, (d' : V1.Decl).generic = d.generic →
    Ready p d' b.site b.checked.val u → PlacedAt p d' ctx b.site b.checked.val u →
    Evidence p d' ctx b u) ∧
  ∀ p d' ctx atSite (b : Bound p atSite) u, (d' : V1.Decl).generic = d.generic →
    LocalBox.Ready p d' b.md b.site b.checked.val u → LocalBox.PlacedAt p d' ctx b.site b.checked.val u →
    LocalBox.Evidence p d' ctx b u

private def initialized : {d // Supported d} :=
  ⟨unary "store_local" 1, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    realized (by decide +kernel) rfl (by decide +kernel),
    fun _ width => MathLocalBox.realized (xs := [⟨3,4,8,2⟩]) (a := ⟨2,0,2,3⟩)
      (by decide +kernel) rfl (by decide +kernel) width,
    fun _ _ _ _ _ _ _ => complete, fun _ _ _ _ _ _ _ => LocalBox.complete⟩

#guard (verify fixture casm cert {}).toOption.any fun h => h.val.envs == report.envs &&
    (resolve fixture initialized.val (V1.implCtx {} casm cert 3)
      (site := some site) ⟨site, rfl, {}, h⟩).isSome

private def witnessed := [initialized.val.generic]

#guard HairyCairoSpec.Math.LocalStore.version == "hc-math/local-store/v1"
#guard witnessed == names

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson HairyCairoSpec.Math.LocalStore.version),
  ("inventory", Lean.toJson names),
  ("witnesses", Lean.toJson witnessed)]

end LocalStoreRows

namespace RedepositRows

open HairyCairoChecker.Math HairyCairoChecker.Math.Redeposit HairyCairoSpec.Casm
open HairyCairoSpec.Refine.MathRedeposit
open HairyCairoSpec.Math.Redeposit (Admits)

private def names := ["redeposit_gas"]

private def decl : V1.Decl := ⟨"redeposit_gas",[]⟩

private def out (v : Nat) : List V1.SBranch := [⟨none,[v]⟩]

private def fixture : V1.Sierra :=
  { types := [(1, ⟨"GasBuiltin", []⟩)], sizes := [(1, ⟨1,true⟩)],
    funcs := [⟨0, 0, [(7,1)], [1]⟩],
    libfuncs := [(0, decl), (1, ⟨"store_temp",[
      Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson 1)])]]⟩)],
    stmts := #[.invoke 0 [7] (out 8), .invoke 1 [8] (out 9), .ret [9]] }

private def costs (k : Nat) : HairyCairoChecker.Gas.Costs :=
  ⟨"fixture",[(1,"store_temp",[100])],[],[(0,List.replicate 7 0)],[(0,k+100)]⟩

private def casm (k : Nat) : V1.Casm :=
  let push : Instr := ⟨.assertEq ⟨.ap,0⟩
    (if k = 0 then .deref ⟨.fp,-3⟩ else .binOp .add ⟨.fp,-3⟩ (.imm k)),true⟩
  ⟨some .cairo222, (wordsOf [push,retInstr]).toArray, []⟩

private def cert (k : Nat) : V1.Cert :=
  let size := if k = 0 then 2 else 3
  ⟨.cairo222, true, size, [[paramCells 1]], [some 0], #[
    ⟨0, "redeposit_gas", 0, [⟨some 0, [if k = 0 then paramCells 1 else
      [.binOp .add ⟨.fp,-3⟩ (.imm k)]]⟩], []⟩,
    ⟨0, "store_temp", 0, [⟨some 1, [stackRef 1]⟩], []⟩,
    ⟨size-1, "return", 0, [], []⟩]⟩

private def site (k : Nat) : Site := ⟨casm k,cert k,0,[7],out 8⟩

private def report : V1.Report :=
  { certified := 2, glue := 1, uncertified := [], hints := 0, kernel := true,
    reversedUses := [(0,.gas_metadata)],
    envs := #[some [(7,paramCells 1)], some [(8,[.binOp .add ⟨.fp,-3⟩ (.imm 17)])],
      some [(9,stackRef 1)]] }

private def q : Instance := ⟨1,17,⟨.fp,-3⟩,7,8⟩
private def metered (k : Nat) : Bool :=
  match price fixture (costs k) "fixture" with
  | .error _ => false
  | .ok ⟨md,paid⟩ =>
    match LocalStore.verify fixture (casm k) (cert k) md with
    | .error _ => false
    | .ok checked =>
      let b : Bound fixture (some (site k)) := ⟨⟨site k,rfl,md,checked⟩,paid⟩
      let ctx := V1.implCtx md (casm k) (cert k) 0
      md.gas == [(0,k)] && (resolve fixture decl ctx b).isSome &&
        (Coverage.rows fixture (casm k) (cert k) md (some checked) (some paid))[0]?.any
          Coverage.Row.covered &&
        !(Coverage.rows fixture (casm k) (cert k) md (some checked))[0]?.any Coverage.Row.covered &&
        !(Coverage.rows fixture (casm k) (cert k) md none (some paid))[0]?.any Coverage.Row.covered

-- The kernel checks the annotation, cell and funded edge directly.
-- The executable controls also run the solver and full verifier together.
private def Supported (d : V1.Decl) : Prop :=
  fixture.libfuncs.lookup 0 = some d ∧
  V1.kernel fixture (casm 17) (cert 17) ⟨[(0,17)],[]⟩ report.envs ∧
  PlacedAt fixture d (V1.implCtx ⟨[(0,17)],[]⟩ (casm 17) (cert 17) 0) (site 17) report q ∧
  HairyCairoSpec.Gas.funded #[some [(1,.redeposit 0)],some [(2,.regular 100)],none]
    (fun i => if i = 0 then 117 else if i = 1 then 100 else 0)
    (fun i => if i = 0 then 17 else 0) ∧
  (∀ g : Felt, Admits q.amount g.val → Realized q.cell q.amount g (start 0)) ∧
  ∀ p d' ctx atSite (b : Bound p atSite) u, (d' : V1.Decl).generic = d.generic →
    Ready p d' ctx b u → Evidence p d' ctx b u

private def refund : {d // Supported d} :=
  ⟨decl, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ => realized (start_placed (by decide) (by decide)), fun _ _ _ _ _ _ _ => complete⟩

#guard metered 17
#guard metered 0
#guard (V1.Automatic.ruleFor fixture decl (.redepositGas 0)).isSome
#guard (V1.Automatic.ruleFor fixture decl (.redepositGas 1)).isNone
#guard (V1.Automatic.ruleFor fixture ⟨"redeposit_gas",[.null]⟩ (.redepositGas 0)).isNone
#guard (V1.Automatic.ruleFor {fixture with declared := [(1,[true,false,true,false])]}
    decl (.redepositGas 0)).isNone
#guard (V1.Automatic.ruleFor {fixture with types := fixture.types ++ [(2,⟨"GasBuiltin",[]⟩)]}
    decl (.redepositGas 0)).isNone
#guard (V1.Automatic.ruleFor fixture decl (.pricedRefund false 0 0 [1,0,0,0,0,0,0])).isNone

private def accepts (g z : Nat) (rules := HairyCairoSpec.Math.Redeposit.version)
    (id := 1) (branch := 0) (out := 1) (steps := 0) (v := start 0) (w := start 0) : Bool :=
  Redeposit.check rules q [(id,[Felt.ofNat' g])] (branch,[(out,[Felt.ofNat' z])]) v w steps

#guard accepts 0 17
#guard accepts (2^64-18) (2^64-1)
#guard !accepts (2^64-17) (2^64)
#guard !accepts (2^64-17) 0
#guard !accepts (PRIME-1) 16
#guard !accepts 20 3
#guard !accepts 20 17
#guard !accepts 20 20
#guard !accepts 20 37 (rules := "hc-math/redeposit/v0")
#guard !accepts 20 37 (id := 2)
#guard !accepts 20 37 (out := 2)
#guard !accepts 20 37 (branch := 1)
#guard !accepts 20 37 (steps := 1)
#guard !accepts 20 37 (w := start 1)
#guard !accepts 20 37 (w := {(start 0) with ap := 2^15+1})
#guard !accepts 20 37 (w := {(start 0) with fp := 2^15+1})
#guard !accepts 20 37 (v := ⟨0,0,2⟩) (w := ⟨0,0,2⟩)

-- Projection-only graph. This tests the two withdrawal arms, a join
-- and a back edge. The metered fixture above checks actual CASM replay.
private def loopBody : V1.Sierra :=
  { fixture with
    types := fixture.types ++ [(2,⟨"RangeCheck",[]⟩)], sizes := fixture.sizes ++ [(2,⟨1,true⟩)],
    funcs := [⟨0,0,[(4,2),(7,1)],[2,1]⟩],
    libfuncs := fixture.libfuncs ++ [(2,⟨"withdraw_gas",[]⟩),(3,⟨"jump",[]⟩)],
    stmts := #[.invoke 2 [4,7] [⟨none,[5,8]⟩,⟨some 3,[5,9]⟩],
      .invoke 0 [8] (out 10), .invoke 3 [] [⟨some 4,[]⟩], .invoke 1 [9] (out 10),
      .invoke 2 [5,10] [⟨none,[6,11]⟩,⟨some 0,[4,7]⟩], .ret [6,11]] }

private def loopReport : V1.Report :=
  { report with
    envs := #[(4,7),(5,8),(5,10),(5,9),(5,10),(6,11)].map fun (rc,x) =>
      some [(rc,paramCells 1),(x,stackRef 1)] }

private def tracked (p := loopBody) (r := loopReport) : Bool := GasFlow.checked p r 1 1 8 10

private def replaceAt (i : Nat) (s : V1.SStmt) : V1.Sierra :=
  {loopBody with stmts := loopBody.stmts.set! i s}

private def extra (s : V1.SStmt) : V1.Sierra :=
  {loopBody with stmts := loopBody.stmts.push s, funcs := loopBody.funcs ++ [⟨1,6,[],[]⟩]}

example : tracked loopBody loopReport := by decide +kernel
#guard tracked (extra (.ret []))
#guard !tracked (extra (.invoke 3 [] [⟨some 1,[]⟩]))
#guard !tracked (replaceAt 0 (.invoke 2 [7,4] [⟨none,[5,8]⟩,⟨some 3,[5,9]⟩]))
#guard !tracked (replaceAt 0 (.invoke 2 [4,7] [⟨none,[5,8]⟩,⟨some 3,[5,8]⟩]))
#guard !tracked (replaceAt 0 (.invoke 2 [4,7] [⟨none,[5,8]⟩,⟨some 4,[5,10]⟩]))
#guard !tracked (replaceAt 2 (.invoke 3 [10] [⟨some 4,[]⟩]))
#guard !tracked (replaceAt 3 (.invoke 1 [9,9] (out 10)))
#guard !tracked (replaceAt 4 (.invoke 2 [5,10] [⟨none,[6,11]⟩,⟨some 0,[4,10]⟩]))
#guard !tracked (replaceAt 5 (.ret [11,11]))
#guard !tracked (replaceAt 5 (.ret [11,6]))
#guard !tracked {loopBody with funcs := [⟨0,0,[(4,2),(7,2)],[2,1]⟩]}
#guard !tracked {loopBody with funcs := [⟨0,0,[(4,2),(7,1)],[2,2]⟩]}
#guard !tracked (r := {loopReport with envs := loopReport.envs.set! 1 none})
#guard !tracked (r := {loopReport with envs := loopReport.envs.set! 1 (some [(8,stackRef 2)])})
#guard !tracked (r := {loopReport with
    envs := loopReport.envs.set! 2 (some [(8,stackRef 1),(10,stackRef 1)])})
#guard !tracked (r := {loopReport with
    envs := loopReport.envs.set! 3 (some [(9,stackRef 1),(9,stackRef 1)])})

-- Fully annotated but unreachable returns cannot create coverage.
#guard !tracked {loopBody with stmts := loopBody.stmts.push (.ret [6,11])}
    {loopReport with envs := loopReport.envs.push (some [(6,paramCells 1),(11,stackRef 1)])}

private def callee (gasIn gasOut : Nat) : V1.Sierra :=
  let d : V1.Decl := ⟨"function_call",
    [Lean.Json.mkObj [("UserFunc",Lean.Json.mkObj [("id",Lean.toJson 1)])]]⟩
  let body := extra (.ret [12])
  {body with
    libfuncs := (1,d) :: body.libfuncs.filter (·.1 != 1)
    funcs := loopBody.funcs ++ [⟨1,6,[(12,gasIn)],[gasOut]⟩]}

#guard tracked (callee 1 1)
#guard !tracked (callee 2 1)
#guard !tracked (callee 1 2)
#guard !tracked (callee 2 2)

private def witnessed := [refund.val.generic]

#guard HairyCairoSpec.Math.Redeposit.version == "hc-math/redeposit/v1"
#guard witnessed == names

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson HairyCairoSpec.Math.Redeposit.version),
  ("inventory", Lean.toJson names),
  ("witnesses", Lean.toJson witnessed)]

end RedepositRows

namespace GasReadRows

open HairyCairoChecker.Math HairyCairoChecker.Math.GasRead HairyCairoSpec.Casm
open HairyCairoSpec.Refine.MathGasRead
open HairyCairoSpec.Refine.MathRedeposit (start start_placed)
open HairyCairoSpec.Math.GasRead (Op)

private def names := ["get_available_gas","get_unspent_gas"]

private def available : V1.Decl := ⟨"get_available_gas",[]⟩
private def unspent : V1.Decl := ⟨"get_unspent_gas",[]⟩
private def store (id : Nat) : V1.Decl :=
  ⟨"store_temp",[Lean.Json.mkObj [("Type",Lean.Json.mkObj [("id",Lean.toJson id)])]]⟩

private def out (xs : List Nat) : List V1.SBranch := [⟨none,xs⟩]

private def fixture : V1.Sierra :=
  { types := [(1,⟨"GasBuiltin",[]⟩),(2,⟨"u128",[]⟩)],
    sizes := [(1,⟨1,true⟩),(2,⟨1,true⟩)], funcs := [⟨0,0,[(7,1)],[1,2,2]⟩],
    libfuncs := [(0,available),(1,unspent),(2,store 1),(3,store 2)],
    stmts := #[.invoke 0 [7] (out [8,9]),.invoke 1 [8] (out [10,11]),
      .invoke 2 [10] (out [10]),.invoke 3 [9] (out [9]),.invoke 3 [11] (out [11]),.ret [10,9,11]] }

private def costs : HairyCairoChecker.Gas.Costs :=
  ⟨"fixture",[(0,"get_available_gas",[0]),(2,"store_temp",[100]),(3,"store_temp",[100])],
    [],[(1,List.replicate 7 0)],[]⟩

private def casm : V1.Casm :=
  let push : Instr := ⟨.assertEq ⟨.ap,0⟩ (.deref ⟨.fp,-3⟩),true⟩
  let add : Instr := ⟨.assertEq ⟨.ap,0⟩ (.binOp .add ⟨.fp,-3⟩ (.imm 300)),true⟩
  ⟨some .cairo222,(wordsOf [push,push,add,retInstr]).toArray,[]⟩

private def total : RefExpr := [.binOp .add ⟨.fp,-3⟩ (.imm 300)]

private def cert : V1.Cert :=
  ⟨.cairo222,true,5,[[paramCells 1]],[some 0],#[
    ⟨0,"dup",0,[⟨some 0,[paramCells 1,paramCells 1]⟩],[]⟩,
    ⟨0,"get_unspent_gas",0,[⟨some 0,[paramCells 1,total]⟩],[]⟩,
    ⟨0,"store_temp",0,[⟨some 1,[stackRef 1]⟩],[]⟩,
    ⟨1,"store_temp",0,[⟨some 1,[stackRef 1]⟩],[]⟩,
    ⟨2,"store_temp",0,[⟨some 1,[stackRef 1]⟩],[]⟩,
    ⟨4,"return",0,[],[]⟩]⟩

private def report : V1.Report :=
  { certified := 5, glue := 1, uncertified := [], hints := 0, kernel := true,
    reversedUses := [(1,.gas_metadata)],
    envs := #[some [(7,paramCells 1)],some [(9,paramCells 1),(8,paramCells 1)],
      some [(11,total),(10,paramCells 1),(9,paramCells 1)],
      some [(10,stackRef 1),(11,total),(9,paramCells 1)],
      some [(9,stackRef 1),(10,[.deref ⟨.ap,-2⟩]),(11,total)],
      some [(11,stackRef 1),(9,[.deref ⟨.ap,-2⟩]),(10,[.deref ⟨.ap,-3⟩])]] }

private def md : V1.Meta := ⟨[(1,300)],[]⟩
private def a : Instance := ⟨1,2,.available,⟨.fp,-3⟩,7,8,9⟩
private def u : Instance := ⟨1,2,.unspent 300,⟨.fp,-3⟩,8,10,11⟩
private def site (i : Nat) (q : Instance) : Site :=
  ⟨casm,cert,i,[q.input],out [q.token,q.value]⟩

private def metered (table : HairyCairoChecker.Gas.Costs) : Bool :=
  match Redeposit.price fixture table "fixture" with
  | .error _ => false
  | .ok ⟨m,paid⟩ =>
    match LocalStore.verify fixture casm cert m with
    | .error _ => false
    | .ok checked =>
      let rows := Coverage.rows fixture casm cert m (some checked) (some paid)
      let hit := fun (ls : List Coverage.Row) (i : Nat) =>
        (ls[i]?).any fun r => match r with
          | .invoked _ _ (some ver) => ver == HairyCairoSpec.Math.GasRead.version
          | _ => false
      m.gas == [(1,300)] && paid.settlement.solution.reserve 1 == 300 &&
        [0,1].all fun i => hit rows i &&
          !(hit (Coverage.rows fixture casm cert m (some checked)) i) &&
          !(hit (Coverage.rows fixture casm cert m none (some paid)) i)

private def Supported (i : Nat) (q : Instance) (d : V1.Decl) : Prop :=
  fixture.libfuncs.lookup i = some d ∧
    V1.kernel fixture casm cert md report.envs ∧
    PlacedAt fixture d (V1.implCtx md casm cert i) (site i q) report q ∧
    HairyCairoSpec.Gas.funded #[some [(1,.regular 0)],some [(2,.unspent 0)],
      some [(3,.regular 100)],some [(4,.regular 100)],some [(5,.regular 100)],none]
      (fun j => (#[300,300,300,200,100,0][j]?).getD 0) (fun j => if j = 1 then 300 else 0) ∧
    (∀ g : Felt, Cell.gas.ok g → Realized q.cell q.op g (start 0)) ∧
    ∀ p d' ctx atSite (b : Redeposit.Bound p atSite) x, (d' : V1.Decl).generic = d.generic →
      Ready p d' ctx b x → Evidence p d' ctx b x

private def first : {d // Supported 0 a d} :=
  ⟨available,rfl,by decide +kernel,by decide +kernel,by decide +kernel,
    fun _ => realized (start_placed (by decide) (by decide)) (by decide),fun _ _ _ _ _ _ _ => complete⟩

private def second : {d // Supported 1 u d} :=
  ⟨unspent,rfl,by decide +kernel,by decide +kernel,by decide +kernel,
    fun _ => realized (start_placed (by decide) (by decide)) (by decide),fun _ _ _ _ _ _ _ => complete⟩

#guard metered costs
#guard !metered {costs with usages := [(1,[1,0,0,0,0,0,0])]}
#guard !metered {costs with usages := []}
#guard !metered {costs with usages := [(0,List.replicate 7 0)]}
#guard !metered {costs with libfuncs := [(0,"get_available_gas",[0]),(2,"store_temp",[99]),
  (3,"store_temp",[100])]}

private def admitted (p : V1.Sierra := fixture) (d : V1.Decl := unspent)
    (ctx := V1.implCtx md casm cert 1) (s := site 1 u) (r := report) (q := u) : Bool :=
  decide (PlacedAt p d ctx s r q)

#guard admitted
#guard !admitted (d := ⟨"get_unspent_gas",[.null]⟩)
#guard !admitted (d := available)
#guard !admitted (q := {u with word := 1})
#guard !admitted (q := {u with value := u.token})
#guard !admitted (q := {u with cell := ⟨.fp,-4⟩})
#guard !admitted (q := {u with op := .unspent 299})
#guard !admitted (r := {report with reversedUses := []})
#guard !admitted (r := {report with reversedUses := [(0,.gas_metadata)]})
#guard !admitted (r := {report with envs := report.envs.set! 2 (some [(11,paramCells 1),
  (10,paramCells 1),(9,paramCells 1)])})
#guard !admitted (s := {site 1 u with branches := out [11,10]})
#guard !admitted (s := {site 1 u with args := [9]})
#guard !admitted (ctx := {V1.implCtx md casm cert 1 with tokens := [1,0,0,0,0,0,0]})
#guard !admitted (p := {fixture with declared := [(1,[true,false,true,false])]})
#guard !admitted (p := {fixture with declared := [(2,[true,false,false,false])]})
#guard !admitted (p := {fixture with types := fixture.types ++ [(3,⟨"u128",[]⟩)]})
#guard !admitted (p := {fixture with types := fixture.types ++ [(3,⟨"GasBuiltin",[]⟩)]})
#guard !admitted (p := {fixture with funcs := [⟨0,0,[(7,1)],[1,1,2]⟩]})
#guard !admitted (p := {fixture with stmts := fixture.stmts.set! 5 (.ret [10,9,10])})
#guard signature fixture unspent (.unspent (2^128 - 2^64))
#guard !signature fixture unspent (.unspent (2^128 - 2^64 + 1))

private def accepts (q : Instance) (g token value : Nat)
    (rules := HairyCairoSpec.Math.GasRead.version) (id := 1) (gas := 1) (word := 2)
    (branch := 0) (v := start 0) (w := start 0) (steps := 0) : Bool :=
  GasRead.check rules q [(id,[Felt.ofNat' g])]
    (branch,[(gas,[Felt.ofNat' token]),(word,[Felt.ofNat' value])]) v w steps

#guard accepts a 0 0 0
#guard accepts a (2^64-1) (2^64-1) (2^64-1)
#guard accepts u 0 0 300
#guard accepts u (2^64-1) (2^64-1) (2^64+299)
#guard accepts {u with op := .unspent 0} 17 17 17
#guard accepts {u with op := .unspent (2^128-2^64)} (2^64-1) (2^64-1) (2^128-1)
#guard !accepts {u with op := .unspent (2^128-2^64+1)} 0 0 (2^128-2^64+1)
#guard !accepts u (2^64) (2^64) (2^64+300)
#guard !accepts u (2^64-1) (2^64-1) 299
#guard !accepts u 0 300 300
#guard !accepts u 0 300 0
#guard !accepts u 0 0 299
#guard !accepts a 17 17 317
#guard !accepts a 17 17 17 (gas := 2) (word := 1)
#guard !accepts a 17 17 17 (id := 2)
#guard !accepts a 17 17 17 (branch := 1)
#guard !accepts a 17 17 17 (word := 1)
#guard !accepts a 17 17 17 (steps := 1)
#guard !accepts a 17 17 17 (rules := "hc-math/gas-read/v0")
#guard !accepts a 17 17 17 (w := start 1)
#guard !accepts a 17 17 17 (v := ⟨0,4,2⟩) (w := ⟨0,4,2⟩)

private def witnessed := [first.val.generic,second.val.generic]
#guard HairyCairoSpec.Math.GasRead.version == "hc-math/gas-read/v1"
#guard witnessed == names

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson HairyCairoSpec.Math.GasRead.version),
  ("inventory", Lean.toJson names),
  ("witnesses", Lean.toJson witnessed)]

end GasReadRows

namespace DowncastRows

open HairyCairoChecker.Math HairyCairoChecker.Math.Downcast MathDowncast
open HairyCairoSpec.Math.Narrowing

private def names := ["downcast"]

private def arg (n : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson n)])]

private def decl : V1.Decl := ⟨"downcast",[arg 1,arg 2]⟩

private def fixture : V1.Sierra :=
  { types := [(0, ⟨"RangeCheck",[]⟩), (1, ⟨"u128",[]⟩), (2, ⟨"u8",[]⟩)],
    sizes := [0,1,2].map fun n => (n,⟨1,true⟩)
    declared := [(0,[true,false,false,false]),(1,[true,true,true,false]),(2,[true,true,true,false])],
    libfuncs := [(0,decl)], funcs := [], stmts := #[] }

private def k : Signature := ⟨0,1,2,128,8⟩

private def Supported (d : V1.Decl) : Prop :=
  Declared fixture d k ∧
    (∀ ctx, fixture.implFor d ctx = some k.op) ∧
    (∀ l, k.op.build 17 (refs l) = some (compiled l 256)) ∧
    (∀ l p x, x.val < 2^128 → MathNarrowing.AllExits (compiled l 256) (refs l)
      (downcast (2^128) 256) 256 1 (columns 256) p x) ∧
    (∀ l x, x.val < 2^128 → MathNarrowing.Realized (compiled l 256) (refs l)
      (downcast (2^128) 256) 256 1 (columns 256) x) ∧
    ∀ p d' ctx atSite (b : LocalStore.Bound p atSite) row q l, (d' : V1.Decl).generic = d.generic →
      Placed b d' ctx row q l →
      NarrowSite.Inputs (NarrowSite.context b (producers p)) b.site.index row q.rc q.src →
      Evidence p d' ctx b row q l

private def proved : {d // Supported d} :=
  ⟨decl, by decide +kernel, fun _ => rfl, fun l => build l 256,
    fun l p _ => allExits l (by decide) p,
    fun l _ => realized l (by decide), fun _ _ _ _ _ _ _ _ _ => complete⟩

private def accepts (x b cell : Nat) (result : List Value) (ids : List Nat)
    (rules := "hc-math/downcast/v1") (args := [0,1]) : Bool :=
  Downcast.check rules k 7 x args ⟨b,result⟩ ids [cell]

#guard (signature fixture decl).isSome
#guard (signature fixture ⟨"downcast",[arg 1,arg 1]⟩).isNone
#guard (signature fixture ⟨"downcast",[arg 2,arg 1]⟩).isNone
#guard (signature fixture ⟨"downcast",[arg 1,arg 2,arg 2]⟩).isNone
#guard (signature {fixture with types := (3,⟨"u8",[]⟩)::fixture.types} decl).isNone
#guard (signature {fixture with declared := fixture.declared.tail} decl).isNone
#guard (signature {fixture with types := fixture.types.set 2 (2,⟨"i8",[]⟩)} decl).isNone
#guard accepts 0 0 (2^128-256) [[8],[0]] [0,2]
#guard accepts 255 0 (2^128-1) [[8],[255]] [0,2]
#guard accepts 256 1 0 [[8]] [0]
#guard accepts (2^128-1) 1 (2^128-257) [[8]] [0]
#guard !accepts (2^128) 1 (2^128-256) [[8]] [0]
#guard !accepts (PRIME+255) 0 (2^128-1) [[8],[255]] [0,2]
#guard !accepts 255 1 (2^128-1) [[8]] [0]
#guard !accepts 256 0 0 [[8],[0]] [0,2]
#guard !accepts 256 1 1 [[8]] [0]
#guard !accepts 255 0 (2^128-1) [[7],[255]] [0,2]
#guard !accepts 255 0 (2^128-1) [[8],[255]] [0,1]
#guard !accepts 255 0 (2^128-1) [[8],[255]] [0,2] (args := [0,2])
#guard !accepts 256 1 0 [[8]] [0] (rules := "hc-math/downcast/v0")

private def witnessed := [proved.val.generic]

#guard HairyCairoSpec.Math.Narrowing.version == "hc-math/downcast/v1"
#guard witnessed == names

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson HairyCairoSpec.Math.Narrowing.version),
  ("inventory", Lean.toJson names),
  ("witnesses", Lean.toJson witnessed)]

end DowncastRows

namespace AddressRows

open HairyCairoChecker.Math HairyCairoChecker.Math.Address HairyCairoSpec.Math.Address MathAddress

private def names := ["contract_address_try_from_felt252","class_hash_try_from_felt252",
  "contract_address_to_felt252","class_hash_to_felt252"]

private def fixture : V1.Sierra :=
  { types := [(0,⟨"RangeCheck",[]⟩), (1,⟨"felt252",[]⟩),
      (2,⟨"ContractAddress",[]⟩), (3,⟨"ClassHash",[]⟩)],
    sizes := [0,1,2,3].map fun n => (n,⟨1,true⟩)
    declared := (0,[true,false,false,false]) :: [1,2,3].map fun n => (n,[true,true,true,false])
    libfuncs := [], funcs := [], stmts := #[] }

private def ca : Signature := ⟨.contract,2,1⟩
private def ch : Signature := ⟨.classHash,3,1⟩

private def Cast (k : Signature) (d : V1.Decl) : Prop :=
  Declared fixture k ∧ producers fixture k d = some (NarrowSite.role (.wideInterval limit) 0 1 k.addr) ∧
    (∀ ctx, fixture.implFor d ctx = some (.wideInterval limit)) ∧
    (Impl.wideInterval limit).build 28 refs = some compiled ∧ CheckedCast k 0

private def Project (k : Signature) (d : V1.Decl) : Prop :=
  Declared fixture k ∧ d.generic = k.kind.stem ++ "_to_felt252" ∧ d.args = [] ∧
    (∀ ctx, fixture.implFor d ctx = some .passthrough) ∧
    (∀ l, Impl.passthrough.build 0 [l.ref] = some (projection l)) ∧
    CheckedProjection k .parameter ∧
    ∀ n, n < limit → CheckedProjection k (.literal n)

private def checked (k : Signature) (h : Declared fixture k)
    (parse : producers fixture k ⟨k.kind.stem ++ "_try_from_felt252",[]⟩ =
      some (NarrowSite.role (.wideInterval limit) 0 1 k.addr)) : {d // Cast k d} :=
  ⟨⟨k.kind.stem ++ "_try_from_felt252",[]⟩, h, parse, by
    intro ctx
    cases k with
    | mk kind _ _ => cases kind <;> rfl,
    build, checkedCast k 0⟩

private def projected (k : Signature) (h : Declared fixture k) : {d // Project k d} :=
  ⟨⟨k.kind.stem ++ "_to_felt252",[]⟩, h, rfl, rfl, by
    intro ctx
    cases k with
    | mk kind _ _ => cases kind <;> rfl,
    fun _ => rfl, checkedProjection k ⟨0,by decide⟩,
    fun n h => checkedProjection k ⟨n,h,rfl⟩⟩

private def witnessed :=
  [(checked ca (by decide +kernel) (by decide +kernel)).val.generic,
   (checked ch (by decide +kernel) (by decide +kernel)).val.generic,
   (projected ca (by decide +kernel)).val.generic,
   (projected ch (by decide +kernel)).val.generic]

private def sample (x b : Nat) (cells : List Nat) : Bool :=
  let a : Answer := ⟨b, if b = 0 then [[10],[Felt.ofNat' x]] else [[10]]⟩
  checkCast "hc-math/address/v1" ca 0 7 x [0,1] a (if b = 0 then [0,2] else [0]) cells

private def q : Nat := 17 * 2^64
private def m : Nat := 2^128 - 1

#guard !decide (Declared fixture {ca with addr := 3})
#guard !decide (Declared fixture {ch with addr := 2})
#guard (producers fixture ca ⟨"class_hash_try_from_felt252",[]⟩).isNone
#guard (producers fixture ch ⟨"contract_address_try_from_felt252",[]⟩).isNone
#guard (producers fixture ca ⟨"contract_address_try_from_felt252",[.null]⟩).isNone
#guard sample 0 0 [0,0,2^128 - 2^123]
#guard sample (2^251-1) 0 [m,2^123-1,m]
#guard sample (2^251) 1 [0,0,m-q]
#guard sample (PRIME-1) 1 [m,q,m]
-- Two legal decompositions for the same rejected value.
#guard sample (2^251+q) 1 [0,q,m]
#guard sample (2^251+q) 1 [1,0,m-q]
#guard !sample (2^251+q) 1 [1,0,m]
#guard !sample (2^251+q) 1 [1,q,m]
#guard !sample (2^251+q) 1 [0,q]
#guard !sample (2^251-1) 1 [0,0,m-q]
#guard !sample (2^251) 0 [m,2^123,2^128]
#guard !sample PRIME 1 [m,q+1,2^128]
#guard !sample PRIME 0 [0,0,2^128-2^123]
#guard !checkCast "hc-math/address/v1" ca 0 7 0 [0,1] ⟨0,[[10],[0]]⟩ [0,3] [0,0,2^128-2^123]
#guard !checkCast "hc-math/address/v1" ca 0 7 0 [0,1] ⟨0,[[8],[0]]⟩ [0,2] [0,0,2^128-2^123]
#guard checkProjection "hc-math/address/v1" ca .parameter 0 2 ⟨0,[[0]]⟩ 1
#guard checkProjection "hc-math/address/v1" ch (.literal 9) 9 3 ⟨0,[[9]]⟩ 1
#guard !checkProjection "hc-math/address/v1" ca .parameter 0 3 ⟨0,[[0]]⟩ 1
#guard !checkProjection "hc-math/address/v1" ch (.literal 9) 8 3 ⟨0,[[8]]⟩ 1
#guard !checkProjection "hc-math/address/v1" ca .parameter (2^251) 2 ⟨0,[[Felt.ofNat' (2^251)]]⟩ 1
#guard !checkProjection "hc-math/address/v0" ch (.literal 9) 9 3 ⟨0,[[9]]⟩ 1
#guard HairyCairoSpec.Math.Address.version == "hc-math/address/v1"
#guard witnessed == names

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson HairyCairoSpec.Math.Address.version),
  ("inventory", Lean.toJson names),
  ("witnesses", Lean.toJson witnessed)]

end AddressRows

namespace PacketRows

open HairyCairoChecker.Math HairyCairoChecker.Math.Composite
open HairyCairoSpec.Math.Composite
open HairyCairoSpec.Math.Struct (Packet stamp)

/- A real read-only view is a distinct nominal result even when its two
physical cells are exactly the same as the noncopyable source. -/
private def arg (n : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type",Lean.Json.mkObj [("id",Lean.toJson n)])]

private def decl : V1.Decl := ⟨"snapshot_take",[arg 1]⟩

private def fixture : V1.Sierra :=
  { types := [(0,⟨"felt252",[]⟩),(1,⟨"Array",[arg 0]⟩),(2,⟨"Snapshot",[arg 1]⟩)]
    sizes := [(0,⟨1,true⟩),(1,⟨2,true⟩),(2,⟨2,true⟩)]
    declared := [(0,[true,true,true,false]),(1,[true,true,false,false]),(2,[true,true,true,false])]
    libfuncs := [(17,decl)], funcs := [], stmts := #[] }

private def k := HairyCairoSpec.Math.Composite.Rule.snapshot (1,2) 2

private def Proved (d : V1.Decl) : Prop :=
  Declared fixture d ctx 17 k ∧
    (∃ ms : List (Packet Felt), ms.map stamp = k.fields) ∧
    (∀ x y : Felt, ∀ R fresh,
      Executable.run R fresh (impl k) [[x,y]] = some (0,[[x,y],[x,y]]) ∧
      MathComposite.Agreement ((impl k).sem R) ((impl k).build 0) [[x,y]]
        ⟨0,[(1,[x,y]),(2,[x,y])],[],0,0⟩) ∧
    ∀ p (u : Scope p) d' context q, Supported u d' context q → Evidence u d' context q

private def proved : {d // Proved d} :=
  ⟨decl,by decide +kernel,inhabited k,by
    intro x y R fresh
    have h : [(1,[x,y])].map stamp = k.fields := rfl
    refine ⟨?_,?_⟩
    · simpa [k,MathComposite.effect,Rule.effect,Rule.arguments] using
        (evaluator (r := k) h R fresh)
    · rw [sem_eq,build_eq]
      simpa [k,MathComposite.effect,Rule.effect,Rule.arguments] using
        (MathComposite.agree (r := k) (by decide) h),
    fun _ _ _ _ _ => complete⟩

private def snapshot (ids : List Nat) (out : List (Nat × List Felt))
    (v := "hc-math/snapshot/v1") : Bool :=
  Composite.check v k (ids.map fun id => (id,[9,17])) ⟨0,out,[],0,0⟩

private def yes : List (Nat × List Felt) := [(1,[9,17]),(2,[9,17])]

#guard (specialize fixture decl) == some k
#guard (specialize fixture ⟨"snapshot_take",[arg 1,arg 2]⟩).isNone
#guard (specialize fixture ⟨"dup",[arg 1]⟩).isNone
#guard (specialize fixture ⟨"dup",[arg 2]⟩).isSome
#guard (specialize {fixture with declared := fixture.declared.reverse.tail} decl).isNone
#guard (specialize {fixture with declared := fixture.declared.set 1 (1,[true,true,true,false])} decl).isNone
#guard (specialize {fixture with sizes := fixture.sizes.set 1 (1,⟨1,true⟩)} decl).isNone
#guard (specialize {fixture with types := (4,⟨"Snapshot",[arg 1]⟩)::fixture.types} decl).isNone
#guard snapshot [1] yes
#guard !snapshot [2] yes
#guard !snapshot [1,1] yes
#guard !snapshot [1] yes.reverse
#guard !snapshot [1] [(1,[9,17]),(1,[9,17])]
#guard !snapshot [1] [(1,[9,17]),(2,[17,9])]
#guard !snapshot [1] [(1,[9,17])]
#guard !snapshot [1] yes "hc-math/snapshot/v0"

private def inject (count index : Nat) (cells : List Felt) : Bool :=
  let r := HairyCairoSpec.Math.Composite.Rule.inject ⟨8,count,index,3,(1,2)⟩
  Composite.check "hc-math/packet-enum/v1" r [(1,[9,17])] ⟨0,[(8,cells)],[],0,0⟩

#guard inject 1 0 [0,0,9,17]
#guard inject 2 1 [1,0,9,17]
#guard inject 3 0 [5,0,9,17]
#guard inject 3 1 [3,0,9,17]
#guard inject 3 2 [1,0,9,17]
#guard inject 127 0 [253,0,9,17]
#guard !inject 0 0 [0,0,9,17]
#guard !inject 2 2 [2,0,9,17]
#guard !inject 128 0 [255,0,9,17]
#guard !inject 3 0 [0,0,9,17]
#guard !inject 3 1 [3,1,9,17]
#guard !inject 3 1 [3,9,17,0]
#guard !inject 3 1 [3,0,17,9]

private def names := ["snapshot_take"]
private def witnessed := [proved.val.generic]

#guard snapshotVersion == "hc-math/snapshot/v1"
-- The typed enumeration version is not a packet version.
#guard !Composite.check HairyCairoSpec.Math.Enumeration.version (.inject ⟨8,1,0,3,(1,2)⟩)
  [(1,[9,17])] ⟨0,[(8,[0,0,9,17])],[],0,0⟩
#guard witnessed == names

private def group := Lean.Json.mkObj [
  ("rules", Lean.toJson snapshotVersion),
  ("inventory", Lean.toJson names),
  ("witnesses", Lean.toJson witnessed),
  ("packet_families", Lean.toJson Composite.families)]

end PacketRows

namespace StrengthRows

/-- Versions reported in addition to the canonical one per generic ID. -/
private def additional : List (String × List String) :=
  [(HairyCairoChecker.Math.Dispatch.version, HairyCairoChecker.Math.Dispatch.names),
    (HairyCairoChecker.Math.StoreCursor.version, ["store_temp"]),
    (HairyCairoChecker.Math.Composite.version (.store (0,0)), ["store_temp"]),
    (HairyCairoChecker.Math.Composite.version (.move .drop (0,0)), ["drop", "dup", "rename"]),
    (HairyCairoChecker.Math.Composite.version (.record .pack ⟨0,[],false⟩),
      ["struct_construct", "struct_deconstruct", "struct_snapshot_deconstruct"]),
    (HairyCairoChecker.Math.Composite.version (.inject ⟨0,1,0,0,(0,0)⟩), ["enum_init"])]

#guard HairyCairoChecker.Math.Dispatch.version == "hc-math/enum-dispatch/v1"
#guard HairyCairoChecker.Math.StoreCursor.version == "hc-math/cursor-store/v1"
#guard additional.map Prod.fst == ["hc-math/enum-dispatch/v1", "hc-math/cursor-store/v1",
  "hc-math/packet-store/v1", "hc-math/packet-move/v1", "hc-math/packet-struct/v1", "hc-math/packet-enum/v1"]
-- Every packet name has exactly one receipt-bound packet version.
#guard ((additional.drop 2).flatMap Prod.snd ++ ["snapshot_take"]) == HairyCairoChecker.Math.Composite.families
#guard HairyCairoChecker.Math.Coverage.receiptBound.eraseDups == HairyCairoChecker.Math.Coverage.receiptBound

/-- The exported list is the one the classifier's separation theorem is about. -/
private theorem separated {p : V1.Sierra} {c : V1.Casm} {t : V1.Cert} {m : V1.Meta} {i lf : Nat}
    {name rules : String} (h : (HairyCairoChecker.Math.Coverage.rows p c t m)[i]? =
      some (.invoked lf name (some rules))) :
    HairyCairoChecker.Math.Coverage.receiptBound.contains rules = false := by
  simpa using HairyCairoChecker.Math.Coverage.receiptless h

end StrengthRows

namespace RepresentationRows

open HairyCairoChecker.Math.Reinterpret HairyCairoSpec.Refine.MathReinterpret

-- Read actual input declarations only. Every name exported as witnessed
-- must both specialize in the pinned corpus and carry the local theorem.
private def witness (p : V1.Sierra) (d : V1.Decl) :
    Option {k : Signature // Evidence p d ctx k} := do
  match h : HairyCairoChecker.Math.Reinterpret.resolve p d with
  | none => none
  | some k =>
    if b : p.implFor d ctx = some Impl.passthrough then
      return ⟨k,HairyCairoChecker.Math.Reinterpret.complete h b⟩
    else none

private def group : IO Lean.Json := do
  let mut seen : List String := []
  for entry in ← System.FilePath.readDir "../conformance/corpus" do
    let file := entry.path / "program.sierra.json"
    if !(← file.pathExists) then continue
    let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
    let p ← IO.ofExcept (V1.Sierra.parse json)
    for (_,d) in p.libfuncs do
      let some k := witness p d | continue
      unless name k.val.op == d.generic do throw (failure "conversion name")
      let invalid := {d with args := d.args ++ [Lean.Json.null]}
      let forged := {p with declared := p.declared.map fun (id,b) =>
        (id, if id == k.val.dst then [false,false,false,false] else b)}
      let duplicate := {p with types := p.types ++ p.types}
      unless (witness p invalid).isNone && (witness forged d).isNone &&
          (witness duplicate d).isNone do throw (failure s!"spurious conversion {d.generic}")
      if !seen.contains d.generic then seen := seen ++ [d.generic]
  let names := ops.map name
  unless names.all seen.contains do throw (failure s!"missing conversion proofs {names.filter (!seen.contains ·)}")
  return Lean.Json.mkObj [
    ("rules", Lean.toJson HairyCairoChecker.Math.Reinterpret.version),
    ("inventory", Lean.toJson names),
    ("witnesses", Lean.toJson (names.filter seen.contains))]

end RepresentationRows

namespace PackedRows

open HairyCairoChecker.Math.PackedArithmetic

private def group : IO Lean.Json := do
  let file := "../conformance/corpus/qm31_ops/program.sierra.json"
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let p ← IO.ofExcept (V1.Sierra.parse json)
  let mut seen : List String := []
  for (_,d) in p.libfuncs do
    let some k := certify p d ctx | continue
    let some (lhs,rhs) := signature p k.val | throw (failure "lost nominal operand")
    unless name k.val == d.generic && (lhs != rhs) == (k.val.2 == .div) do
      throw (failure "wrong packed type")
    let bad := {p with declared := p.declared.filter (·.1 != rhs)}
    let duplicate := {p with libfuncs := p.libfuncs ++ p.libfuncs}
    unless (certify bad d ctx).isNone && (certify duplicate d ctx).isNone &&
        (certify p {d with args := [.null]} ctx).isNone do
      throw (failure s!"invalid packed declaration {d.generic}")
    seen := seen ++ [d.generic]
  let names := ops.map name
  unless names.all seen.contains do throw (failure s!"missing packed arithmetic {names.filter (!seen.contains ·)}")
  return Lean.Json.mkObj [
    ("rules", Lean.toJson HairyCairoChecker.Math.PackedArithmetic.version),
    ("inventory", Lean.toJson names),
    ("witnesses", Lean.toJson (names.filter seen.contains))]

end PackedRows

namespace FamilyRows

open HairyCairoChecker.Math

/-! Receipt-free fixed-layout families. The universal meaning is
`Direct.agree`, proved once for every layout. Each witnessed ID needs a
fixture whose declaration the family admits through the real registry and
a constructive standalone execution of the builder output at the layout
admitted for that declaration. An execution of another operation of the
same family has another layout and does not count. -/

private def arg (n : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson n)])]

private def fixture : V1.Sierra :=
  { types := [(1, ⟨"u8",[]⟩), (3, ⟨"u256",[]⟩)], sizes := [(1,⟨1,true⟩), (3,⟨2,true⟩)],
    declared := [(1,[true,true,true,false]), (3,[true,true,true,false])],
    libfuncs := [], funcs := [], stmts := #[] }

private def plain : V1.ImplCtx := {align := 0, outs := [], code := fun _ => []}

/-- Admitted on a fixture, realized standalone at that very layout, and
meaningful at every admitted site. -/
private def Proved (D : Direct.Rule) (name : String) : Prop :=
  (∃ p d ctx l, (Direct.family D).Admits p d ctx l ∧ d.generic = name ∧ ∃ xs, Direct.Realized D l xs) ∧
    ∀ p d ctx l, (Direct.family D).Admits p d ctx l → (Direct.family D).Meaning p d ctx l

/-- Evaluate admission through the family's own decision procedure. -/
private theorem admitted {F : Layout.Family} {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {l : F.L}
    (h : @decide (F.Admits p d ctx l) (Layout.instDecidableAdmits F p d ctx l) = true) :
    F.Admits p d ctx l :=
  @of_decide_eq_true _ (Layout.instDecidableAdmits F p d ctx l) h

private def trimMax : {n // Proved Trim.rule n} :=
  ⟨"bounded_int_trim_max", ⟨fixture, ⟨"bounded_int_trim_max",[arg 1]⟩, plain, ⟨0,256,true⟩,
    admitted (by decide +kernel), rfl, _, Trim.witness_max⟩, fun _ _ _ _ => Layout.complete⟩

private def trimMin : {n // Proved Trim.rule n} :=
  ⟨"bounded_int_trim_min", ⟨fixture, ⟨"bounded_int_trim_min",[arg 1]⟩, plain, ⟨0,256,false⟩,
    admitted (by decide +kernel), rfl, _, Trim.witness_min⟩, fun _ _ _ _ => Layout.complete⟩

private def withdraw : {n // Proved Withdraw.rule n} :=
  ⟨"withdraw_gas", ⟨fixture, ⟨"withdraw_gas",[]⟩, {plain with gas := some 3}, (3 : Nat),
    admitted (by decide +kernel), rfl, _, Withdraw.witness⟩, fun _ _ _ _ => Layout.complete⟩

private def verify : {n // Proved MulVerify.rule n} :=
  ⟨"u128_mul_guarantee_verify", ⟨fixture, ⟨"u128_mul_guarantee_verify",[]⟩, plain, (),
    admitted (by decide +kernel), rfl, _, MulVerify.witness⟩, fun _ _ _ _ => Layout.complete⟩

private def witness : {n // Proved MulWitness.rule n} :=
  ⟨"u128_guarantee_mul", ⟨fixture, ⟨"u128_guarantee_mul",[]⟩, plain, (),
    admitted (by decide +kernel), rfl, _, MulWitness.witness⟩, fun _ _ _ _ => Layout.complete⟩

/-- One descriptor read, with its execution at the admitted layout `l`. -/
private def read (name : String) (ty : Nat) (l : ArrayRead.Shape)
    (h : @decide ((Direct.family ArrayRead.rule).Admits fixture ⟨name,[arg ty]⟩ plain l)
      (Layout.instDecidableAdmits _ _ _ _ _) = true)
    (run : ∃ xs, Direct.Realized ArrayRead.rule l xs) : {n // Proved ArrayRead.rule n} :=
  ⟨name, ⟨fixture, ⟨name,[arg ty]⟩, plain, l, admitted h, rfl, run⟩, fun _ _ _ _ => Layout.complete⟩

-- The two pops that keep the empty descriptor share one builder and layout.
private def popFront :=
  read "array_pop_front" 3 (.pop 2 false) (by decide +kernel) ⟨_, ArrayRead.witness_pop false⟩
private def snapshotPopFront :=
  read "array_snapshot_pop_front" 3 (.pop 2 false) (by decide +kernel) ⟨_, ArrayRead.witness_pop false⟩
private def popConsume :=
  read "array_pop_front_consume" 3 (.pop 2 true) (by decide +kernel) ⟨_, ArrayRead.witness_empty true⟩
private def arrayGet := read "array_get" 3 (.get 2) (by decide +kernel) ⟨_, ArrayRead.witness_get⟩
private def arrayLen := read "array_len" 1 (.len 1) (by decide +kernel) ⟨_, ArrayRead.witness_len⟩
private def arrayLenWide : {n // Proved ArrayRead.rule n} :=
  ⟨"array_len", ⟨{fixture with sizes := [(1,⟨3,true⟩)]}, ⟨"array_len",[arg 1]⟩, plain, (.len 3 : ArrayRead.Shape),
    admitted (by decide +kernel), rfl, _, ArrayRead.witness_wide⟩, fun _ _ _ _ => Layout.complete⟩

/-- Heap-reading families: admitted on a fixture, realized standalone at
that layout in their own memory, and meaningful at every admitted site. -/
private def HeapProved (D : HeapDirect.Rule) (name : String) : Prop :=
  (∃ p d ctx l, (HeapDirect.family D).Admits p d ctx l ∧ d.generic = name ∧
    ∃ xs, HeapDirect.Realized D l xs) ∧
    ∀ p d ctx l, (HeapDirect.family D).Admits p d ctx l → (HeapDirect.family D).Meaning p d ctx l

private def unbox : {n // HeapProved Box.rule n} :=
  ⟨"unbox", ⟨fixture, ⟨"unbox",[arg 3]⟩, plain, Box.Shape.unbox 2, admitted (by decide +kernel), rfl,
    _, Box.witness_unbox⟩, fun _ _ _ _ => Layout.complete⟩

private def intoBox : {n // HeapProved Box.rule n} :=
  ⟨"into_box", ⟨fixture, ⟨"into_box",[arg 3]⟩, plain, Box.Shape.into 2, admitted (by decide +kernel), rfl,
    _, Box.witness_into⟩, fun _ _ _ _ => Layout.complete⟩

/-! Negative controls: the admitted name fixes the operation of the
layout, so an execution of one operation cannot witness another. -/

private theorem read_layout {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {l : ArrayRead.Shape}
    (h : (Direct.family ArrayRead.rule).Admits p d ctx l) : d.generic ∈ ArrayRead.names l := h.2.2.1.1

private theorem box_layout {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {l : Box.Shape}
    (h : (HeapDirect.family Box.rule).Admits p d ctx l) : d.generic = Box.name l := h.2.2.1.1

/-- Only `array_len` is admitted at the layout of the zero-step execution. -/
private theorem length_only {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {n : Nat}
    (h : (Direct.family ArrayRead.rule).Admits p d ctx (ArrayRead.Shape.len n)) : d.generic = "array_len" := by
  simpa [ArrayRead.names] using read_layout h

/-- Only `unbox` is admitted at the layout of its execution. -/
private theorem unbox_only {p : V1.Sierra} {d : V1.Decl} {ctx : V1.ImplCtx} {n : Nat}
    (h : (HeapDirect.family Box.rule).Admits p d ctx (Box.Shape.unbox n)) : d.generic = "unbox" :=
  box_layout h

-- Distinct reads have disjoint names, and so have the two consume modes.
#guard [ArrayRead.Shape.pop 2 false, .pop 2 true, .get 2, .len 1].flatMap ArrayRead.names == ArrayRead.rule.names
#guard ArrayRead.rule.names.eraseDups == ArrayRead.rule.names
-- The execution of one operation does not elaborate as evidence for another.
example : True := by
  fail_if_success
    have := read "array_get" 3 (.get 2) (by decide +kernel) ⟨_, ArrayRead.witness_len⟩
  fail_if_success
    have := read "array_get" 1 (.len 1) (by decide +kernel) ⟨_, ArrayRead.witness_len⟩
  fail_if_success
    have := read "array_pop_front_consume" 3 (.pop 2 true) (by decide +kernel) ⟨_, ArrayRead.witness_pop false⟩
  fail_if_success
    have : ∃ xs, HeapDirect.Realized Box.rule (Box.Shape.into 2) xs := ⟨_, Box.witness_unbox⟩
  -- The same calls with their own executions elaborate.
  have := read "array_get" 3 (.get 2) (by decide +kernel) ⟨_, ArrayRead.witness_get⟩
  have : ∃ xs, HeapDirect.Realized Box.rule (Box.Shape.into 2) xs := ⟨_, Box.witness_into⟩
  trivial

-- Refusals through the same registry path.
#guard (Layout.resolve Trim.family fixture ⟨"bounded_int_trim_max",[arg 2]⟩ plain).isNone
#guard (Layout.resolve Trim.family fixture ⟨"bounded_int_trim_mid",[arg 1]⟩ plain).isNone
#guard (Layout.resolve Withdraw.family fixture ⟨"withdraw_gas",[]⟩ plain).isNone
#guard (Layout.resolve Withdraw.family fixture ⟨"withdraw_gas",[]⟩
  {plain with gas := some 3, tokens := [1,0,0,0,0,0,0]}).isNone
#guard (Layout.resolve MulVerify.family {fixture with compactProducts := true}
  ⟨"u128_mul_guarantee_verify",[]⟩ plain).isNone
#guard (Layout.resolve MulVerify.family fixture ⟨"u128_mul_guarantee_verify",[arg 1]⟩ plain).isNone

#guard Trim.version == "hc-math/bounded-trim/v1"
#guard Withdraw.version == "hc-math/withdraw/v1"
#guard MulVerify.version == "hc-math/mul-guarantee/v1"
#guard MulWitness.version == "hc-math/mul-witness/v1"
#guard MulWitness.rule.exact == false
#guard (Layout.resolve MulWitness.family fixture ⟨"u128_guarantee_mul",[arg 1]⟩ plain).isNone
#guard Trim.rule.names == [trimMax.val, trimMin.val]
#guard ArrayRead.version == "hc-math/array-read/v1"
#guard Box.version == "hc-math/box/v1"
#guard ArrayRead.rule.names == [popFront.val, snapshotPopFront.val, popConsume.val, arrayGet.val, arrayLen.val]
#guard Box.rule.names == [unbox.val, intoBox.val]
-- Allocation and append stay with their own rules; aliases, a missing
-- argument, an unknown element type and a length of empty elements are refused.
#guard (Layout.resolve ArrayRead.family fixture ⟨"array_new",[arg 1]⟩ plain).isNone
#guard (Layout.resolve ArrayRead.family fixture ⟨"array_append",[arg 1]⟩ plain).isNone
#guard (Layout.resolve ArrayRead.family fixture ⟨"array_pop_back",[arg 1]⟩ plain).isNone
#guard (Layout.resolve ArrayRead.family fixture ⟨"array_get",[]⟩ plain).isNone
#guard (Layout.resolve ArrayRead.family fixture ⟨"array_get",[arg 2]⟩ plain).isNone
#guard (Layout.resolve ArrayRead.family {fixture with sizes := [(1,⟨0,true⟩)]} ⟨"array_len",[arg 1]⟩ plain).isNone
#guard (Layout.resolve ArrayRead.family {fixture with sizes := [(1,⟨2,true⟩)]} ⟨"array_len",[arg 1]⟩ plain).any fun x =>
  @decide (x.val = ArrayRead.Shape.len 2) (ArrayRead.family.deq _ _)
#guard (Layout.resolve ArrayRead.family {fixture with sizes := [(1,⟨2,true⟩)]}
  ⟨"array_get",[arg 1]⟩ plain).isSome
#guard (Layout.resolve Box.family fixture ⟨"unbox",[arg 2]⟩ plain).isNone
#guard (Layout.resolve Box.family fixture ⟨"unbox",[arg 1, arg 1]⟩ plain).isNone
#guard (Layout.resolve Box.family fixture ⟨"local_into_box",[arg 1]⟩ plain).isNone
#guard (Layout.resolve Box.family fixture ⟨"const_as_box",[arg 1]⟩ plain).isNone
#guard (Layout.resolve Box.family fixture ⟨"box_forward_snapshot",[arg 1]⟩ plain).isNone
#guard Box.rule.exact == false

private def row (rules : String) (inventory witnesses : List String) := Lean.Json.mkObj [
  ("rules", Lean.toJson rules), ("inventory", Lean.toJson inventory), ("witnesses", Lean.toJson witnesses)]

def trim := row Trim.version Trim.rule.names [trimMax.val, trimMin.val]
def gas := row Withdraw.version Withdraw.rule.names [withdraw.val]
def product := row MulVerify.version MulVerify.rule.names [verify.val]
def producer := row MulWitness.version MulWitness.rule.names [witness.val]
def arrayRead := row ArrayRead.version ArrayRead.rule.names
  [popFront.val, snapshotPopFront.val, popConsume.val, arrayGet.val, arrayLen.val]

#guard arrayLenWide.val == arrayLen.val
def box := row Box.version Box.rule.names [unbox.val, intoBox.val]

/-! ## Operations read as their own relation

The families built from `Direct.Relation` and `HeapRelation`. The same
three facts are required for every ID: admission of its own declaration, a
standalone execution at that layout and the universal meaning. -/

private def user (n : Nat) : Lean.Json :=
  Lean.Json.mkObj [("UserType", Lean.Json.mkObj [("id", Lean.toJson [n])])]

/-- The core tuple type that holds the outputs of a circuit. -/
private def outputs : Lean.Json :=
  Lean.Json.mkObj [("UserType", Lean.Json.mkObj [("id", Lean.toJson [1380714691,777545161,640624565,
    3564344830,2506258596,2515665124,462026948,49159723])])]

/-- Types with members, ranges and one circuit for these operations. -/
private def shapes : V1.Sierra := {fixture with
  types := fixture.types ++ [(4, ⟨"Struct",[user 4, arg 1, arg 3]⟩), (5, ⟨"Struct",[user 5]⟩),
    (6, ⟨"Enum",[user 6, arg 5, arg 5, arg 5]⟩), (7, ⟨"Enum",[user 7, arg 3, arg 1]⟩),
    (8, ⟨"BoundedInt",[value 0 [], value 1 [99]]⟩), (9, ⟨"BoundedInt",[value 0 [], value 1 [10]]⟩),
    (10, ⟨"CircuitInput",[value 0 []]⟩), (11, ⟨"AddModGate",[arg 10, arg 10]⟩),
    (12, ⟨"Struct",[outputs, arg 11]⟩), (13, ⟨"Circuit",[arg 12]⟩)]
  sizes := fixture.sizes ++ [(4,⟨3,true⟩), (5,⟨0,true⟩), (6,⟨1,true⟩), (7,⟨3,true⟩), (8,⟨1,true⟩), (9,⟨1,true⟩)]}

private def relational (R : Direct.Relation) (name : String) (args : List Lean.Json) (l : R.L)
    (h : @decide ((Direct.family R.rule).Admits shapes ⟨name,args⟩ plain l)
      (Layout.instDecidableAdmits _ _ _ _ _) = true)
    (run : ∃ xs, Direct.Realized R.rule l xs) : {n // Proved R.rule n} :=
  ⟨name, ⟨shapes, ⟨name,args⟩, plain, l, admitted h, rfl, run⟩, fun _ _ _ _ => Layout.complete⟩

private def StoredProved (R : HeapRelation) (name : String) : Prop :=
  (∃ p d ctx l, (HeapRelation.family R).Admits p d ctx l ∧ d.generic = name ∧
    ∃ xs, HeapRelation.Realized R l xs) ∧
    ∀ p d ctx l, (HeapRelation.family R).Admits p d ctx l → (HeapRelation.family R).Meaning p d ctx l

private def storedAt (ctx : V1.ImplCtx) (R : HeapRelation) (name : String) (args : List Lean.Json) (l : R.L)
    (h : @decide ((HeapRelation.family R).Admits shapes ⟨name,args⟩ ctx l)
      (Layout.instDecidableAdmits _ _ _ _ _) = true)
    (run : ∃ xs, HeapRelation.Realized R l xs) : {n // StoredProved R n} :=
  ⟨name, ⟨shapes, ⟨name,args⟩, ctx, l, admitted h, rfl, run⟩, fun _ _ _ _ => Layout.complete⟩

private def stored := storedAt plain

/-- A statement with a declared charge and three uses of the first token. -/
private def charged : V1.ImplCtx := {plain with gas := some 100, tokens := [3,0,0,0,0,0,0]}

private def arraySpanRows : List {n // Proved ArraySpan.rule n} := [
  relational ArraySpan.relation "array_slice" [arg 3] (.slice 2 : ArraySpan.Shape) (by decide +kernel)
    ⟨_, ArraySpan.witness_slice⟩,
  relational ArraySpan.relation "array_snapshot_pop_back" [arg 3] (.popBack 2 : ArraySpan.Shape) (by decide +kernel)
    ⟨_, ArraySpan.witness_back⟩,
  relational ArraySpan.relation "array_snapshot_multi_pop_front" [arg 3] (.group false 2 : ArraySpan.Shape) (by decide +kernel)
    ⟨_, ArraySpan.witness_group_front⟩,
  relational ArraySpan.relation "array_snapshot_multi_pop_back" [arg 3] (.group true 2 : ArraySpan.Shape) (by decide +kernel)
    ⟨_, ArraySpan.witness_group_back⟩,
  relational ArraySpan.relation "span_from_tuple" [arg 3] (.span 2 : ArraySpan.Shape) (by decide +kernel)
    ⟨_, ArraySpan.witness_span⟩,
  relational ArraySpan.relation "tuple_from_span" [arg 3] (.tuple 2 : ArraySpan.Shape) (by decide +kernel)
    ⟨_, ArraySpan.witness_tuple⟩,
  relational ArraySpan.relation "struct_boxed_deconstruct" [arg 4] (.fields [1,2] : ArraySpan.Shape) (by decide +kernel)
    ⟨_, ArraySpan.witness_fields⟩]

private def intervalRows : List {n // Proved Interval.rule n} := [
  relational Interval.relation "int_range_try_new" [arg 1] (.make : Interval.Shape) (by decide +kernel)
    ⟨_, Interval.witness_make⟩,
  relational Interval.relation "int_range_pop_front" [arg 1] (.pop : Interval.Shape) (by decide +kernel)
    ⟨_, Interval.witness_pop⟩,
  relational Interval.relation "bounded_int_constrain" [arg 1, value 1 [5]] (.constrain 5 : Interval.Shape) (by decide +kernel)
    ⟨_, Interval.witness_constrain⟩,
  relational Interval.relation "enum_from_bounded_int" [arg 6] (.index 3 : Interval.Shape) (by decide +kernel)
    ⟨_, Interval.witness_index⟩]

private def divisionRows : List {n // Proved Division.rule n} := [
  relational Division.relation "bounded_int_div_rem" [arg 8, arg 9] (.three 100 11 : Division.Shape) (by decide +kernel)
    ⟨_, Division.witness_three⟩]

private def wordPairRows : List {n // Proved WordPair.rule n} := [
  relational WordPair.relation "u256_is_zero" [] (.isZero : WordPair.Shape) (by decide +kernel)
    ⟨_, WordPair.witness_nonzero⟩,
  relational WordPair.relation "u256_sqrt" [] (.root : WordPair.Shape) (by decide +kernel)
    ⟨_, WordPair.witness_root⟩]

private def curvePointRows : List {n // Proved CurvePoint.rule n} := [
  relational CurvePoint.relation "ec_point_zero" [] (.zero : CurvePoint.Shape) (by decide +kernel)
    ⟨_, CurvePoint.witness_zero⟩,
  relational CurvePoint.relation "ec_neg" [] (.neg false : CurvePoint.Shape) (by decide +kernel)
    ⟨_, CurvePoint.witness_neg false⟩,
  relational CurvePoint.relation "ec_neg_nz" [] (.neg true : CurvePoint.Shape) (by decide +kernel)
    ⟨_, CurvePoint.witness_neg true⟩,
  relational CurvePoint.relation "ec_point_is_zero" [] (.isZero : CurvePoint.Shape) (by decide +kernel)
    ⟨_, CurvePoint.witness_finite⟩,
  relational CurvePoint.relation "ec_point_unwrap" [] (.coordinates : CurvePoint.Shape) (by decide +kernel)
    ⟨_, CurvePoint.witness_coordinates⟩,
  relational CurvePoint.relation "ec_point_try_new_nz" [] (.make : CurvePoint.Shape) (by decide +kernel)
    ⟨_, CurvePoint.witness_make⟩,
  relational CurvePoint.relation "ec_state_add" [] (.add : CurvePoint.Shape) (by decide +kernel)
    ⟨_, CurvePoint.witness_add⟩]

private def tokenRows : List {n // Proved Token.rule n} := [
  relational Token.relation "null" [arg 1] (.null : Token.Shape) (by decide +kernel)
    ⟨_, Token.witness_null⟩,
  relational Token.relation "match_nullable" [arg 1] (.isZero true : Token.Shape) (by decide +kernel)
    ⟨_, Token.witness_nonzero true⟩,
  relational Token.relation "qm31_is_zero" [] (.isZero false : Token.Shape) (by decide +kernel)
    ⟨_, Token.witness_nonzero false⟩,
  relational Token.relation "qm31_const" [value 1 [1], value 1 [2], value 0 [], value 0 []] (.packed (1 + 2 ^ 36 * 2) : Token.Shape) (by decide +kernel)
    ⟨_, Token.witness_packed⟩,
  relational Token.relation "coupon_buy" [arg 1] (.buy : Token.Shape) (by decide +kernel)
    ⟨_, Token.witness_buy⟩,
  relational Token.relation "coupon_refund" [arg 1] (.refund : Token.Shape) (by decide +kernel)
    ⟨_, Token.witness_refund⟩]

private def storageKeyRows : List {n // Proved StorageKey.rule n} := [
  relational StorageKey.relation "storage_address_try_from_felt252" [] (.address : StorageKey.Shape) (by decide +kernel)
    ⟨_, StorageKey.witness_address⟩,
  relational StorageKey.relation "bytes31_try_from_felt252" [] (.bytes : StorageKey.Shape) (by decide +kernel)
    ⟨_, StorageKey.witness_bytes⟩,
  relational StorageKey.relation "storage_base_address_from_felt252" [] (.base : StorageKey.Shape) (by decide +kernel)
    ⟨_, StorageKey.witness_base⟩,
  relational StorageKey.relation "storage_address_from_base_and_offset" [] (.offset : StorageKey.Shape) (by decide +kernel)
    ⟨_, StorageKey.witness_offset⟩]

private def reserveRows : List {n // Proved Reserve.rule n} := [
  relational Reserve.relation "gas_reserve_create" [] (.create : Reserve.Shape) (by decide +kernel)
    ⟨_, Reserve.witness_create⟩,
  relational Reserve.relation "gas_reserve_utilize" [] (.utilize : Reserve.Shape) (by decide +kernel)
    ⟨_, Reserve.witness_utilize⟩]

private def snapshotMatchRows : List {n // Proved SnapshotMatch.rule n} := [
  relational SnapshotMatch.relation "enum_snapshot_match" [arg 7] (.two 2 2 1 : SnapshotMatch.Shape) (by decide +kernel)
    ⟨_, SnapshotMatch.witness_two⟩]

private def builtinRecordRows : List {n // StoredProved BuiltinRecord.relation n} := [
  stored BuiltinRecord.relation "bitwise" [] (.bitwise : Builtin) (by decide +kernel)
    ⟨_, BuiltinRecord.witness_bitwise⟩,
  stored BuiltinRecord.relation "u8_bitwise" [] (.bitwise : Builtin) (by decide +kernel)
    ⟨_, BuiltinRecord.witness_bitwise⟩,
  stored BuiltinRecord.relation "u16_bitwise" [] (.bitwise : Builtin) (by decide +kernel)
    ⟨_, BuiltinRecord.witness_bitwise⟩,
  stored BuiltinRecord.relation "u32_bitwise" [] (.bitwise : Builtin) (by decide +kernel)
    ⟨_, BuiltinRecord.witness_bitwise⟩,
  stored BuiltinRecord.relation "u64_bitwise" [] (.bitwise : Builtin) (by decide +kernel)
    ⟨_, BuiltinRecord.witness_bitwise⟩,
  stored BuiltinRecord.relation "pedersen" [] (.pedersen : Builtin) (by decide +kernel)
    ⟨_, BuiltinRecord.witness_pedersen⟩,
  stored BuiltinRecord.relation "hades_permutation" [] (.poseidon : Builtin) (by decide +kernel)
    ⟨_, BuiltinRecord.witness_poseidon⟩]

private def dictAccessRows : List {n // StoredProved DictAccess.relation n} := [
  stored DictAccess.relation "felt252_dict_new" [arg 1] (.new : DictAccess.Shape) (by decide +kernel)
    ⟨_, DictAccess.witness_new⟩,
  stored DictAccess.relation "felt252_dict_entry_get" [arg 1] (.get : DictAccess.Shape) (by decide +kernel)
    ⟨_, DictAccess.witness_get⟩,
  stored DictAccess.relation "felt252_dict_entry_finalize" [arg 1] (.finalize : DictAccess.Shape) (by decide +kernel)
    ⟨_, DictAccess.witness_finalize⟩]

private def boxedMatchRows : List {n // StoredProved BoxedMatch.relation n} := [
  stored BoxedMatch.relation "enum_boxed_match" [arg 7] (⟨[2,1],[0]⟩ : BoxedMatch.Shape) (by decide +kernel)
    ⟨_, BoxedMatch.witness_two⟩]

private def accumulatorRows : List {n // StoredProved Accumulator.relation n} := [
  stored Accumulator.relation "ec_state_init" [] (.init : Accumulator.Shape) (by decide +kernel)
    ⟨_, Accumulator.witness_init⟩,
  stored Accumulator.relation "ec_state_add_mul" [] (.addMul : Accumulator.Shape) (by decide +kernel)
    ⟨_, Accumulator.witness_add_mul⟩,
  stored Accumulator.relation "ec_state_try_finalize_nz" [] (.finalize : Accumulator.Shape) (by decide +kernel)
    ⟨_, Accumulator.witness_finalize_zero⟩]

private def circuitDataRows : List {n // StoredProved CircuitData.relation n} := [
  stored CircuitData.relation "u96_single_limb_less_than_guarantee_verify" [] (.single : CircuitData.Shape) (by decide +kernel)
    ⟨_, CircuitData.witness_single⟩,
  stored CircuitData.relation "u96_limbs_less_than_guarantee_verify" [value 1 [2]] (.peel 2 : CircuitData.Shape) (by decide +kernel)
    ⟨_, CircuitData.witness_peel⟩,
  stored CircuitData.relation "u96_limbs_less_than_guarantee_verify_v2" [value 1 [2]] (.all 2 : CircuitData.Shape) (by decide +kernel)
    ⟨_, CircuitData.witness_all⟩,
  stored CircuitData.relation "u96_guarantee_verify" [] (.verify : CircuitData.Shape) (by decide +kernel)
    ⟨_, CircuitData.witness_verify⟩,
  stored CircuitData.relation "try_into_circuit_modulus" [] (.modulus : CircuitData.Shape) (by decide +kernel)
    ⟨_, CircuitData.witness_modulus⟩,
  stored CircuitData.relation "init_circuit_data" [arg 13] (.init CircuitData.doubling : CircuitData.Shape) (by decide +kernel)
    ⟨_, CircuitData.witness_init⟩,
  stored CircuitData.relation "add_circuit_input" [arg 13] (.input : CircuitData.Shape) (by decide +kernel)
    ⟨_, CircuitData.witness_input⟩,
  stored CircuitData.relation "get_circuit_output" [arg 13, arg 11] (.output 12 : CircuitData.Shape) (by decide +kernel)
    ⟨_, CircuitData.witness_output⟩]

private def coefficientsRows : List {n // StoredProved Coefficients.relation n} := [
  stored Coefficients.relation "qm31_pack" [] (.pack : Coefficients.Shape) (by decide +kernel)
    ⟨_, Coefficients.witness_pack⟩,
  stored Coefficients.relation "qm31_unpack" [] (.unpack : Coefficients.Shape) (by decide +kernel)
    ⟨_, Coefficients.witness_unpack⟩]

private def hostRequestRows : List {n // StoredProved HostRequest.relation n} := [
  stored HostRequest.relation "print" [] (.print : Sierra.Diagnostic.Op) (by decide +kernel)
    ⟨_, HostRequest.witness_print⟩,
  stored HostRequest.relation "trace" [value 1 [5]] (.trace 5 : Sierra.Diagnostic.Op) (by decide +kernel)
    ⟨_, HostRequest.witness_trace⟩]

private def wideDivisionRows : List {n // StoredProved WideDivision.relation n} := [
  stored WideDivision.relation "u256_safe_divmod" [] (.double : WideDivision.Shape) (by decide +kernel)
    ⟨_, WideDivision.witness_double⟩,
  stored WideDivision.relation "u512_safe_divmod_by_u256" [] (.quad : WideDivision.Shape) (by decide +kernel)
    ⟨_, WideDivision.witness_quad⟩]

private def blakeRoundRows : List {n // StoredProved BlakeRound.relation n} := [
  stored BlakeRound.relation "blake2s_compress" [] (false : Bool) (by decide +kernel)
    ⟨_, BlakeRound.witness false⟩,
  stored BlakeRound.relation "blake2s_compress_guarantees" [] (false : Bool) (by decide +kernel)
    ⟨_, BlakeRound.witness false⟩,
  stored BlakeRound.relation "blake2s_finalize" [] (true : Bool) (by decide +kernel)
    ⟨_, BlakeRound.witness true⟩,
  stored BlakeRound.relation "blake2s_finalize_guarantees" [] (true : Bool) (by decide +kernel)
    ⟨_, BlakeRound.witness true⟩]

private def byteOrderRows : List {n // StoredProved ByteOrder.relation n} := [
  stored ByteOrder.relation "u128_byte_reverse" [] (() : Unit) (by decide +kernel)
    ⟨_, ByteOrder.witness⟩]

private def pricedGasRows : List {n // StoredProved PricedGas.relation n} := [
  storedAt charged PricedGas.relation "withdraw_gas_all" [] (⟨100, [3,0,0,0,0,0,0]⟩ : PricedGas.Shape) (by decide +kernel)
    ⟨_, PricedGas.witness⟩]

private theorem syscallAdmitted : ∀ e ∈ SyscallRecord.table,
    @decide ((HeapRelation.family SyscallRecord.relation).Admits shapes ⟨e.1,[]⟩ plain e.2)
      (Layout.instDecidableAdmits _ _ _ _ _) = true := by decide +kernel

/-- Every syscall with a complete execution of its own record. -/
private def syscallRecordRows : List {n // StoredProved SyscallRecord.relation n} :=
  SyscallRecord.table.attach.map fun e =>
    stored SyscallRecord.relation e.val.1 [] e.val.2 (syscallAdmitted e.val e.property)
      ⟨_, SyscallRecord.witness e.val e.property⟩

private def circuitRunRows : List {n // StoredProved CircuitRun.relation n} := [
  stored CircuitRun.relation "eval_circuit" [arg 13] (.eval CircuitData.doubling : CircuitRun.Shape) (by decide +kernel)
    ⟨_, CircuitRun.witness_eval⟩,
  stored CircuitRun.relation "circuit_failure_guarantee_verify" [] (.failure : CircuitRun.Shape) (by decide +kernel)
    ⟨_, CircuitRun.witness_failure⟩]

/-- A program with two constants in one segment and one circuit descriptor. -/
private def loaded : V1.Sierra := {shapes with
  types := shapes.types ++ [(14, ⟨"Const",[arg 1, value 1 [9]]⟩), (15, ⟨"Const",[arg 18, arg 16, arg 17]⟩),
    (16, ⟨"Const",[arg 1, value 1 [7]]⟩), (17, ⟨"Const",[arg 1, value 1 [8]]⟩), (18, ⟨"Struct",[user 18, arg 1, arg 1]⟩)]
  sizes := shapes.sizes ++ [(18,⟨2,true⟩)]
  libfuncs := [(0, ⟨"const_as_box",[arg 14, value 0 []]⟩), (1, ⟨"const_as_box",[arg 15, value 0 []]⟩),
    (2, ⟨"get_circuit_descriptor",[arg 13]⟩)]}

/-- Distances to the runner's `ret` and to the first segment. -/
private def placed (delta body : Nat) : V1.ImplCtx := {plain with delta := delta, bodyEnd := body}

private def PointerProved (name : String) : Prop :=
  (∃ p d ctx l, ProgramPointer.family.Admits p d ctx l ∧ d.generic = name ∧
    ∃ xs, ProgramPointer.Realized l xs) ∧
    ∀ p d ctx l, ProgramPointer.family.Admits p d ctx l → ProgramPointer.family.Meaning p d ctx l

/-- The segment table of a program does not reduce in the kernel, so the
admission is decided by evaluation, as in the checker. A refused row is absent. -/
private def pointer (ctx : V1.ImplCtx) (name : String) (args : List Lean.Json) (l : ProgramPointer.Shape)
    (run : ∃ xs, ProgramPointer.Realized l xs) : Option {n // PointerProved n} :=
  have := Layout.instDecidableAdmits ProgramPointer.family loaded ⟨name,args⟩ ctx l
  if h : ProgramPointer.family.Admits loaded ⟨name,args⟩ ctx l then
    some ⟨name, ⟨loaded, ⟨name,args⟩, ctx, l, h, rfl, run⟩, fun _ _ _ _ => Layout.complete⟩
  else none

private def programPointerRows : List {n // PointerProved n} := List.filterMap id [
  pointer (placed 5 0) "get_builtin_costs" [] (.costs 5) ⟨_, ProgramPointer.witness_costs⟩,
  pointer (placed 3 0) "local_into_box" [arg 3] (.local_ 3 2) ⟨_, ProgramPointer.witness_local⟩,
  pointer (placed 0 5) "const_as_box" [arg 15, value 0 []] (.constant 5 1 [7,8])
    ⟨_, ProgramPointer.witness_constant⟩,
  -- The descriptor follows the `ret` and the three cells of the constant segment.
  pointer (placed 0 7) "get_circuit_descriptor" [arg 13] (.circuit 11 CircuitData.doubling)
    ⟨_, ProgramPointer.witness_circuit⟩]

/-! The four versions reported next to a canonical one, with the same facts. -/

private def nested : V1.Sierra :=
  { types := [(0, ⟨"felt252",[]⟩), (1, ⟨"Array",[arg 0]⟩), (2, ⟨"Array",[arg 1]⟩)],
    sizes := [(0,⟨1,true⟩), (1,⟨2,true⟩), (2,⟨2,true⟩)],
    declared := [(0,[true,true,true,false]), (1,[true,true,false,false]), (2,[true,true,false,false])],
    libfuncs := [], funcs := [], stmts := #[] }

private def built (name : String) (l : ArrayBuild.Shape)
    (h : @decide (ArrayBuild.family.Admits nested ⟨name,[arg 1]⟩ plain l)
      (Layout.instDecidableAdmits _ _ _ _ _) = true)
    (run : ∃ xs, Direct.Realized ArrayBuild.rule l xs) :
    {n // (∃ p d ctx l, ArrayBuild.family.Admits p d ctx l ∧ d.generic = n ∧
        ∃ xs, Direct.Realized ArrayBuild.rule l xs) ∧
      ∀ p d ctx l, ArrayBuild.family.Admits p d ctx l → ArrayBuild.family.Meaning p d ctx l} :=
  ⟨name, ⟨nested, ⟨name,[arg 1]⟩, plain, l, admitted h, rfl, run⟩, fun _ _ _ _ => Layout.complete⟩

private def curveRootRows : List {n // StoredProved CurveRoot.relation n} := [
  stored CurveRoot.relation "ec_point_from_x_nz" [] (() : Unit) (by decide +kernel) ⟨_, CurveRoot.witness⟩]

private def modularInverseRows : List {n // StoredProved ModularInverse.relation n} := [
  stored ModularInverse.relation "u256_guarantee_inv_mod_n" [] (() : Unit) (by decide +kernel)
    ⟨_, ModularInverse.witness_success⟩]

private def hostReplyRows : List {n // StoredProved HostReply.relation n} := [
  stored HostReply.relation "cheatcode" [value 1 [5]] (5 : Int) (by decide +kernel) ⟨_, HostReply.witness⟩]

/-- The dynamic contract of a dictionary squash, with a repeated access. -/
private def dictSquashRow : {n // (∃ p d ctx l, DictSquash.family.Admits p d ctx l ∧ d.generic = n ∧
      ∃ xs, DictSquash.Realized xs) ∧
    ∀ p d ctx l, DictSquash.family.Admits p d ctx l → DictSquash.family.Meaning p d ctx l} :=
  ⟨"felt252_dict_squash", ⟨shapes, ⟨"felt252_dict_squash",[arg 1]⟩, plain, (), admitted (by decide +kernel), rfl,
    _, DictSquash.witness_repeated⟩, fun _ _ _ _ => Layout.complete⟩

/-- A curve point and its wrapper. -/
private def points : V1.Sierra := {shapes with
  types := [(30, ⟨"EcPoint",[]⟩), (31, ⟨"NonZero",[arg 30]⟩)]
  sizes := [(30,⟨2,true⟩), (31,⟨2,true⟩)]}

private def unwrapRows : List {n // Proved Unwrap.rule n} := [
  ⟨"unwrap_non_zero", ⟨points, ⟨"unwrap_non_zero",[arg 30]⟩, plain, (), admitted (by decide +kernel), rfl,
    _, Unwrap.witness⟩, fun _ _ _ _ => Layout.complete⟩]

private def arrayBuildRows := [
  built "array_new" ⟨false,1,2,2⟩ (by decide +kernel) ⟨_, ArrayBuild.witness_new⟩,
  built "array_append" ⟨true,1,2,2⟩ (by decide +kernel) ⟨_, ArrayBuild.witness_append⟩]

private def localCellsRows : List {n // Proved LocalCells.rule n} := [
  relational LocalCells.relation "store_local" [arg 3] (() : Unit) (by decide +kernel) ⟨_, LocalCells.witness⟩]

/-- Two unsigned words and two signed ones for the casts. -/
private def words : V1.Sierra := {shapes with
  types := [(20, ⟨"u64",[]⟩), (21, ⟨"u32",[]⟩), (22, ⟨"i64",[]⟩), (23, ⟨"i8",[]⟩), (24, ⟨"u64",[]⟩)]
  sizes := [20,21,22,23,24].map fun n => (n,⟨1,true⟩)}

private def shortCast (a b : Nat) (l : ShortCast.Shape)
    (h : @decide ((Direct.family ShortCast.rule).Admits words ⟨"downcast",[arg a, arg b]⟩ plain l)
      (Layout.instDecidableAdmits _ _ _ _ _) = true)
    (run : ∃ xs, Direct.Realized ShortCast.rule l xs) : {n // Proved ShortCast.rule n} :=
  ⟨"downcast", ⟨words, ⟨"downcast",[arg a, arg b]⟩, plain, l, admitted h, rfl, run⟩,
    fun _ _ _ _ => Layout.complete⟩

/-- One execution for each of the three shapes. -/
private def shortCastRows : List {n // Proved ShortCast.rule n} := [
  shortCast 20 21 (.upper (2^64) (2^32)) (by decide +kernel) ⟨_, ShortCast.witness_upper⟩,
  shortCast 22 20 (.sign (2^64)) (by decide +kernel) ⟨_, ShortCast.witness_sign⟩,
  shortCast 22 23 (.both (-128) 128) (by decide +kernel) ⟨_, ShortCast.witness_both⟩]

private def addressSiteRows : List {n // Proved AddressSite.rule n} := [
  relational AddressSite.relation "contract_address_to_felt252" [] (.project : AddressSite.Shape)
    (by decide +kernel) ⟨_, AddressSite.witness_project⟩,
  relational AddressSite.relation "class_hash_to_felt252" [] (.project : AddressSite.Shape)
    (by decide +kernel) ⟨_, AddressSite.witness_project⟩,
  relational AddressSite.relation "contract_address_try_from_felt252" [] (.convert : AddressSite.Shape)
    (by decide +kernel) ⟨_, AddressSite.witness_convert⟩,
  relational AddressSite.relation "class_hash_try_from_felt252" [] (.convert : AddressSite.Shape)
    (by decide +kernel) ⟨_, AddressSite.witness_convert⟩]

/-- The names witnessed for each version that is not canonical. -/
def additional : List (String × List String) := [
  (LocalCells.version, localCellsRows.map (·.val)),
  (ShortCast.version, (shortCastRows.map (·.val)).eraseDups),
  (AddressSite.version, addressSiteRows.map (·.val)),
  (ArrayBuild.version, arrayBuildRows.map (·.val)),
  (Unwrap.version, unwrapRows.map (·.val))]

#guard additional.map (·.2) == [LocalCells.rule.names, ShortCast.rule.names, AddressSite.rule.names,
  ArrayBuild.family.names, Unwrap.rule.names]
#guard (additional.take 3).map (·.1) == Sited.versions

-- The execution of one operation does not elaborate as evidence for another.
-- Names with one builder and one relation (`ec_neg` and `ec_neg_nz`, the
-- bitwise widths) share an execution, but admission still fixes each name.
example : True := by
  fail_if_success
    have := relational CurvePoint.relation "ec_neg" [] (.neg false : CurvePoint.Shape)
      (by decide +kernel) ⟨_, CurvePoint.witness_finite⟩
  fail_if_success
    have := relational StorageKey.relation "bytes31_try_from_felt252" [] (.address : StorageKey.Shape)
      (by decide +kernel) ⟨_, StorageKey.witness_address⟩
  fail_if_success
    have := relational Token.relation "null" [arg 1] (.packed 0 : Token.Shape)
      (by decide +kernel) ⟨_, Token.witness_packed⟩
  fail_if_success
    have := relational ArraySpan.relation "array_slice" [arg 1] (.slice 2 : ArraySpan.Shape)
      (by decide +kernel) ⟨_, ArraySpan.witness_slice⟩
  fail_if_success
    have := stored BuiltinRecord.relation "pedersen" [] (.bitwise : Builtin)
      (by decide +kernel) ⟨_, BuiltinRecord.witness_bitwise⟩
  fail_if_success
    have := stored DictAccess.relation "felt252_dict_entry_get" [arg 1] (.get : DictAccess.Shape)
      (by decide +kernel) ⟨_, DictAccess.witness_finalize⟩
  fail_if_success
    have := stored WideDivision.relation "u512_safe_divmod_by_u256" [] (.quad : WideDivision.Shape)
      (by decide +kernel) ⟨_, WideDivision.witness_double⟩
  fail_if_success
    have := stored BlakeRound.relation "blake2s_finalize" [] (false : Bool)
      (by decide +kernel) ⟨_, BlakeRound.witness false⟩
  fail_if_success
    have := stored SyscallRecord.relation "storage_write_syscall" [] ⟨"StorageRead",[1,1],[1]⟩
      (by decide +kernel) ⟨_, SyscallRecord.witness ("storage_read_syscall",⟨"StorageRead",[1,1],[1]⟩) (by decide)⟩
  fail_if_success
    have := stored CircuitRun.relation "eval_circuit" [arg 13] (.eval CircuitData.doubling : CircuitRun.Shape)
      (by decide +kernel) ⟨_, CircuitRun.witness_failure⟩
  fail_if_success
    have := stored CurveRoot.relation "ec_point_from_x_nz" [] (() : Unit)
      (by decide +kernel) ⟨_, ModularInverse.witness_success⟩
  fail_if_success
    have := pointer (placed 5 0) "get_builtin_costs" [] (.costs 5) ⟨_, ProgramPointer.witness_constant⟩
  fail_if_success
    have := relational AddressSite.relation "class_hash_try_from_felt252" [] (.convert : AddressSite.Shape)
      (by decide +kernel) ⟨_, AddressSite.witness_project⟩
  trivial

private def refused (F : Layout.Family) (name : String) (args : List Lean.Json) : Bool :=
  (Layout.resolve F shapes ⟨name,args⟩ plain).isNone

-- Another operation with the same builder, a wrong number of arguments, a
-- wrong constant and an unknown type are refused through the registry path.
#guard refused Token.family "felt252_is_zero" []
#guard refused Token.family "drop" [arg 1]
#guard refused Token.family "u8_const" [value 0 []]
#guard refused Token.family "null" []
#guard refused Token.family "qm31_const" [value 1 [1], value 1 [2], value 0 []]
#guard refused Token.family "qm31_const" [value 1 [2147483647], value 0 [], value 0 [], value 0 []]
#guard refused CurvePoint.family "struct_deconstruct" [arg 4]
#guard refused CurvePoint.family "ec_neg" [arg 1]
#guard refused StorageKey.family "class_hash_try_from_felt252" []
#guard refused StorageKey.family "felt252_add" []
#guard refused Reserve.family "felt252_add" []
#guard refused Reserve.family "storage_address_from_base_and_offset" []
#guard refused ArraySpan.family "array_slice" [arg 2]
#guard refused ArraySpan.family "array_snapshot_multi_pop_front" [arg 5]
#guard refused ArraySpan.family "struct_boxed_deconstruct" [arg 7]
#guard refused ArraySpan.family "struct_deconstruct" [arg 4]
#guard refused Interval.family "bounded_int_constrain" [arg 1, value 1 [256]]
#guard refused Interval.family "enum_from_bounded_int" [arg 7]
#guard refused Division.family "u8_safe_divmod" []
#guard refused Division.family "bounded_int_div_rem" [arg 8]
#guard refused WordPair.family "u256_safe_divmod" []
#guard refused SnapshotMatch.family "enum_match" [arg 7]
#guard refused BuiltinRecord.family "u128_byte_reverse" []
#guard refused BuiltinRecord.family "bitwise" [arg 1]
#guard refused DictAccess.family "felt252_dict_new" [arg 3]
#guard refused DictAccess.family "felt252_dict_squash" [arg 1]
#guard refused BoxedMatch.family "enum_boxed_match" [arg 4]
#guard refused Accumulator.family "ec_state_add" []
#guard refused CircuitData.family "u96_limbs_less_than_guarantee_verify" [value 1 [1]]
#guard refused CircuitData.family "u96_limbs_less_than_guarantee_verify" [value 1 [5]]
#guard refused CircuitData.family "u96_limbs_less_than_guarantee_verify_v2" [value 0 []]
#guard refused CircuitData.family "u96_guarantee_verify" [value 1 [1]]
#guard refused CircuitData.family "init_circuit_data" [arg 12]
#guard refused CircuitData.family "get_circuit_output" [arg 13, arg 12]
#guard refused CircuitData.family "eval_circuit" [arg 13]
#guard refused Coefficients.family "qm31_pack" [arg 1]
#guard refused Coefficients.family "qm31_const" [value 0 [], value 0 [], value 0 [], value 0 []]
#guard refused HostRequest.family "trace" []
#guard refused HostRequest.family "print" [value 1 [5]]
#guard refused HostRequest.family "cheatcode" [value 1 [5]]
#guard refused WideDivision.family "u256_guarantee_inv_mod_n" []
#guard refused WideDivision.family "u256_safe_divmod" [arg 1]
#guard refused BlakeRound.family "blake2s_compress" [arg 1]
#guard refused ByteOrder.family "bitwise" []
#guard refused SyscallRecord.family "storage_read_syscall" [arg 1]
#guard refused SyscallRecord.family "cheatcode" [value 1 [5]]
#guard refused CurveRoot.family "ec_point_from_x_nz" [arg 1]
#guard refused CurveRoot.family "ec_point_try_new_nz" []
#guard refused ModularInverse.family "u256_guarantee_inv_mod_n" [arg 1]
#guard refused ModularInverse.family "u256_safe_divmod" []
#guard refused HostReply.family "cheatcode" []
#guard refused HostReply.family "cheatcode" [arg 1]
#guard refused DictSquash.family "felt252_dict_squash" []
#guard refused DictSquash.family "felt252_dict_squash" [arg 3]
#guard refused DictSquash.family "felt252_dict_new" [arg 1]
-- Another name with the same builder, a type without a wrapper, a wrapper of
-- another width and a two-cell type that is not a curve point.
#guard refused Unwrap.family "upcast" [arg 1]
#guard refused Unwrap.family "unwrap_non_zero" [arg 1]
#guard (Layout.resolve Unwrap.family points ⟨"unwrap_non_zero",[arg 30]⟩ plain).isSome
#guard (Layout.resolve Unwrap.family {points with sizes := [(30,⟨2,true⟩), (31,⟨1,true⟩)]}
  ⟨"unwrap_non_zero",[arg 30]⟩ plain).isNone
#guard (Layout.resolve Unwrap.family {points with types := [(30, ⟨"EcState",[]⟩), (31, ⟨"NonZero",[arg 30]⟩)]}
  ⟨"unwrap_non_zero",[arg 30]⟩ plain).isNone
#guard refused SyscallRecord.family "library_call_v1_syscall" []
#guard refused CircuitRun.family "eval_circuit" [arg 12]
#guard refused CircuitRun.family "eval_circuit" [arg 13, arg 13]
#guard refused CircuitRun.family "init_circuit_data" [arg 13]
#guard refused CircuitRun.family "circuit_failure_guarantee_verify" [arg 13]
-- A constant outside its segment, an undeclared descriptor and an empty local have no address.
#guard refused ProgramPointer.family "const_as_box" [arg 15, value 0 []]
#guard refused ProgramPointer.family "get_circuit_descriptor" [arg 13]
#guard refused ProgramPointer.family "local_into_box" [arg 5]
#guard refused ProgramPointer.family "get_builtin_costs" [arg 1]
#guard refused ProgramPointer.family "into_box" [arg 1]
#guard refused ArrayBuild.family "array_new" [arg 3]
#guard refused (Direct.family ShortCast.rule) "downcast" [arg 3, arg 1]
#guard refused (Direct.family LocalCells.rule) "store_temp" [arg 1]
#guard refused (Direct.family AddressSite.rule) "storage_address_try_from_felt252" []
-- The same declarations at another distance resolve to another layout.
#guard (Layout.resolve ProgramPointer.family loaded ⟨"const_as_box",[arg 15, value 0 []]⟩ (placed 0 6)).any fun x =>
  @decide (x.val = ProgramPointer.Shape.constant 6 1 [7,8]) (ProgramPointer.family.deq _ _)
-- Without declared metadata there is no charge to state.
#guard refused PricedGas.family "withdraw_gas_all" []
#guard refused PricedGas.family "withdraw_gas" []
-- The three division lowerings are chosen by the declared ranges alone.
private def compact : V1.Sierra := {shapes with
  compactDivisions := true
  types := (10, ⟨"BoundedInt",[value 1 [5], value 1 [5]]⟩) :: shapes.types}
private def lowering (p : V1.Sierra) (args : List Lean.Json) (l : Division.Shape) : Bool :=
  (Layout.resolve Division.family p ⟨"bounded_int_div_rem",args⟩ plain).any fun x =>
    @decide (x.val = l) (Division.family.deq _ _)
#guard lowering compact [arg 8, arg 10] (.constant 100 5)
#guard lowering shapes [arg 8, arg 9] (.three 100 11)
#guard !lowering compact [arg 8, arg 10] (.three 100 6)
#guard ArraySpan.rule.names == arraySpanRows.map (·.val)
#guard Interval.rule.names == intervalRows.map (·.val)
#guard Division.rule.names == divisionRows.map (·.val)
#guard WordPair.rule.names == wordPairRows.map (·.val)
#guard CurvePoint.rule.names == curvePointRows.map (·.val)
#guard Token.rule.names == tokenRows.map (·.val)
#guard StorageKey.rule.names == storageKeyRows.map (·.val)
#guard Reserve.rule.names == reserveRows.map (·.val)
#guard SnapshotMatch.rule.names == snapshotMatchRows.map (·.val)
#guard BuiltinRecord.relation.inventory == builtinRecordRows.map (·.val)
#guard DictAccess.relation.inventory == dictAccessRows.map (·.val)
#guard BoxedMatch.relation.inventory == boxedMatchRows.map (·.val)
#guard Accumulator.relation.inventory == accumulatorRows.map (·.val)
#guard CircuitData.relation.inventory == circuitDataRows.map (·.val)
#guard Coefficients.relation.inventory == coefficientsRows.map (·.val)
#guard HostRequest.relation.inventory == hostRequestRows.map (·.val)
#guard WideDivision.relation.inventory == wideDivisionRows.map (·.val)
#guard BlakeRound.relation.inventory == blakeRoundRows.map (·.val)
#guard ByteOrder.relation.inventory == byteOrderRows.map (·.val)
#guard PricedGas.relation.inventory == pricedGasRows.map (·.val)
#guard ProgramPointer.inventory == programPointerRows.map (·.val)
#guard SyscallRecord.relation.inventory == syscallRecordRows.map (·.val)
#guard CircuitRun.relation.inventory == circuitRunRows.map (·.val)

/-- Reported rows of these families. -/
def relations : List Lean.Json := [
  row ArraySpan.version ArraySpan.rule.names (arraySpanRows.map (·.val)),
  row Interval.version Interval.rule.names (intervalRows.map (·.val)),
  row Division.version Division.rule.names (divisionRows.map (·.val)),
  row WordPair.version WordPair.rule.names (wordPairRows.map (·.val)),
  row CurvePoint.version CurvePoint.rule.names (curvePointRows.map (·.val)),
  row Token.version Token.rule.names (tokenRows.map (·.val)),
  row StorageKey.version StorageKey.rule.names (storageKeyRows.map (·.val)),
  row Reserve.version Reserve.rule.names (reserveRows.map (·.val)),
  row SnapshotMatch.version SnapshotMatch.rule.names (snapshotMatchRows.map (·.val)),
  row BuiltinRecord.version BuiltinRecord.relation.inventory (builtinRecordRows.map (·.val)),
  row DictAccess.version DictAccess.relation.inventory (dictAccessRows.map (·.val)),
  row BoxedMatch.version BoxedMatch.relation.inventory (boxedMatchRows.map (·.val)),
  row Accumulator.version Accumulator.relation.inventory (accumulatorRows.map (·.val)),
  row CircuitData.version CircuitData.relation.inventory (circuitDataRows.map (·.val)),
  row Coefficients.version Coefficients.relation.inventory (coefficientsRows.map (·.val)),
  row HostRequest.version HostRequest.relation.inventory (hostRequestRows.map (·.val)),
  row WideDivision.version WideDivision.relation.inventory (wideDivisionRows.map (·.val)),
  row BlakeRound.version BlakeRound.relation.inventory (blakeRoundRows.map (·.val)),
  row ByteOrder.version ByteOrder.relation.inventory (byteOrderRows.map (·.val)),
  row PricedGas.version PricedGas.relation.inventory (pricedGasRows.map (·.val)),
  row ProgramPointer.version ProgramPointer.inventory (programPointerRows.map (·.val)),
  row SyscallRecord.version SyscallRecord.relation.inventory (syscallRecordRows.map (·.val)),
  row CircuitRun.version CircuitRun.relation.inventory (circuitRunRows.map (·.val)),
  row CurveRoot.version CurveRoot.relation.inventory (curveRootRows.map (·.val)),
  row ModularInverse.version ModularInverse.relation.inventory (modularInverseRows.map (·.val)),
  row DictSquash.version DictSquash.family.names [dictSquashRow.val],
  row HostReply.version HostReply.relation.inventory (hostReplyRows.map (·.val))]

end FamilyRows

namespace StrengthRows

private def group := Lean.Json.mkObj [
  ("receipt_bound", Lean.toJson HairyCairoChecker.Math.Coverage.receiptBound),
  ("additional", Lean.Json.arr ((additional ++ FamilyRows.additional).map fun (v,ns) => Lean.Json.mkObj [
    ("rules", Lean.toJson v), ("names", Lean.toJson ns)]).toArray)]

end StrengthRows

private def exportInventory : IO Unit := do
  let data ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "../libfuncs/index.json"))
  let ids ← IO.ofExcept (data.getObjValAs? (List String) "ids")
  let calls := ids.filter (fun id => V1.Decl.calls ⟨id, []⟩)
  let group := fun rules => Lean.Json.mkObj [
    ("rules", Lean.toJson rules),
    ("inventory", Lean.toJson ((namedRows.filter (·.rules == rules)).map Primitive.name)),
    ("witnesses", Lean.toJson (witnessed rules))]
  let constants := Lean.Json.mkObj [
    ("rules", Lean.toJson Literal.version),
    ("inventory", Lean.toJson (Literal.inventory.map Literal.Kind.name)),
    ("witnesses", Lean.toJson (scalars.map fun k => k.val.name))]
  IO.println (Lean.Json.mkObj [
    ("groups", Lean.toJson ([group version, group signedVersion, group fieldVersion, constants, BooleanRows.group,
      BoundedRows.group, ArithmeticRows.group, StructuralRows.group, StoreRows.group, StructRows.group,
      ScalarConstantRows.group, EnumerationRows.group, CastRows.group, ArrayRows.group, Lean.Json.mkObj [
        ("rules", Lean.toJson HairyCairoSpec.Math.Align.version),
        ("inventory", Lean.toJson ["branch_align"]),
        ("witnesses", Lean.toJson [alignRow.val])], JumpRows.group, WordWitnessRows.group, TrackingRows.group, FrameRows.group,
        LocalStoreRows.group, RedepositRows.group, GasReadRows.group, DowncastRows.group, AddressRows.group,
        PacketRows.group, ← RepresentationRows.group, ← PackedRows.group, FamilyRows.trim,
        FamilyRows.gas, FamilyRows.product, FamilyRows.producer, FamilyRows.arrayRead, FamilyRows.box] ++ FamilyRows.relations)),
    ("single_cell", MovementRows.group),
    ("settled", BoundedRows.combined),
    ("strength", StrengthRows.group),
    ("families", Lean.toJson (V1.families.map Prod.fst)),
    ("calls", Lean.toJson calls)]).compress

def main (args : List String) : IO Unit := do
  if args == ["--inventory"] then return ← exportInventory
  unless args.isEmpty do throw (failure "expected no options or --inventory")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "../conformance/corpus/u32_math/program.sierra.json"))
  let program ← IO.ofExcept (V1.Sierra.parse json)
  exhaustive
  fixtures program
  scalarCases program
  immediateCorpus "../conformance/corpus/int_consts/program.sierra.json"
  let latest := "../build/targets/2.22.0/corpus/int_consts/program.sierra.json"
  if ← System.FilePath.pathExists latest then immediateCorpus latest
  let count := (← boundaryCases program) + (← immediateCases program)
  IO.println (s!"{version}, {signedVersion} and {fieldVersion} passed " ++
    s!"{namedRows.length} registry entries plus {scalars.length} scalar literal families, {count} boundary replays, " ++
    "all 65536 u8 pairs and negative controls.")
