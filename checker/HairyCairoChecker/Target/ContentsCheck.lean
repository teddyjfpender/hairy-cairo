import HairyCairoChecker.Gas.Pointers
import HairyCairoChecker.Target.ExactContents
import HairyCairoChecker.Target.Reflect
import HairyCairoSpec.Refine.ContentsTyped

/-! # An executable check for the sound half of exact contents

`soundContents` decides `SoundContents` for a compiled function, and its answer
carries the proof. It is driven by declarations:

* `ruleFor` maps each registry implementation to its rule. There is one line per
  operation and none per program.
* `results` proposes the result types of a libfunc. Nothing trusts it, because the
  rule compares them with the declarations.
* `plan` finds the types of the variables, and `line` checks one statement against
  them. `flow_sound` combines the statements.

The domain is **every declared input that some permitted call can hold, except those
on which the address-free program runs into a stated limit** (`Past`). The limits are
the array and builtin segment bound `cap`, `2^32` elements for `array_len`, a gas
balance from `2^128` on, and `unsafe_panic`, which no run gets past. One input is evaluated to show that the domain is not empty.

**This does not count.** It is the sound half only, so an artifact without any
accepted run passes it. No receipt and no gate reads its answer.
-/

namespace HairyCairoChecker.V1.Target

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra HairyCairoSpec.Target
open HairyCairoSpec.Refine.Contents
open HairyCairoChecker.Gas.Pointers (strictSem strict_of_source)

/-! ## The relation of a statement -/

/-- The recorded strict relation of an implementation. -/
def semAt : Impl → Sierra.ExecSem
  | .arrayAppend => recordSem fun _ => Sierra.arrayAppend
  | .wordWitness => fun _ => Sierra.guaranteedWords
  | impl => strictSem impl

/-- Is this `array_append`? -/
def isAppend : Impl → Bool
  | .arrayAppend => true
  | _ => false

/-- A statement has the relation of its implementation, unless its tokens leave the function. -/
theorem recorded_source {p : V1.Sierra} {md : Meta} {i : Nat} {impl : Impl} {args : List Nat} {brs : List SBranch}
    (src : sourceAt p md i = some (impl, args, brs)) (kept : exportsAt p md i = false)
    (app : appendsAt p i = isAppend impl) :
    recordedStrict p md i = some (.invoke (semAt impl) args (branchTargets i brs)) := by
  have strict : strictMeaning p md i = some (.invoke
      (match impl with | .wordWitness => fun _ => Sierra.guaranteedWords | j => strictSem j) args (branchTargets i brs)) := by
    by_cases w : impl = .wordWitness
    · subst w
      simp only [strictMeaning, kept, Bool.false_eq_true, ite_false, arithmeticMeaning, deferredAt, src]
      rfl
    · rw [strict_of_source src w]
      cases impl <;> first | rfl | exact absurd rfl w
  simp only [recordedStrict, recordedProgram, strict, Option.map_some, PStmt.recorded, app]
  cases impl <;> rfl

theorem recorded_ret {p : V1.Sierra} {md : Meta} {i : Nat} {args : List Nat} (h : p.stmts[i]? = some (.ret args)) :
    recordedStrict p md i = some (.ret args) := by
  simp only [recordedStrict, recordedProgram, strictRet h, Option.map_some, PStmt.recorded]

theorem recorded_call {p : V1.Sierra} {md : Meta} {i : Nat} {f : SFunc} {args xs : List Nat}
    (none : sourceAt p md i = none) (h : directCallAt p md i = some (f, args, xs)) :
    recordedStrict p md i = some (.call f.entry (f.params.map (·.1)) args xs) := by
  have strict : strictMeaning p md i = V1.meaning p md i := by
    simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, none]
  simp only [recordedStrict, recordedProgram, strict, meaning_of_directCallAt h, Option.map_some, PStmt.recorded]

/-! ## One rule per implementation -/

/-- The range of a one-cell number, `NonZero` or not. -/
def spanOf (D : Decls) (t : Nat) : Option (Bool × Int × Int) :=
  match layOf D t with
  | some ⟨[(lo, hi)], nz, _⟩ => some (nz, lo, hi)
  | _ => none

section Rules

variable (D : Decls) (cap : Nat) (ins : List Nat) (outs : List (List Nat))

/-- A scalar operation at the types of the statement. The builtin pointer comes first. -/
def scalar {sem : LibfuncSem} (o : Calc sem) : Option (Op D cap fun _ => sem) :=
  if o.rc then Op.calc D cap o (ins.headD 0) ins.tail (outs.map List.tail) else Op.calc D cap o 0 ins outs

/-- Use a scalar operation if the ranges fit. -/
def fitted {sem : LibfuncSem} (ok : Prop) [Decidable ok] (o : ok → Calc sem) : Option (Op D cap fun _ => sem) :=
  if h : ok then scalar D cap ins outs (o h) else none

/-- Casts: types that read alike, then a truth value as a number, then a change of the range. -/
def castRule : Option (Op D cap fun _ => Sierra.passthrough) :=
  match ins, outs with
  | [a], [[b]] => Op.pass D cap [a] [b] <|> Op.bit D cap a b <|> do
      let (n, la, ha) ← spanOf D a
      let (m, lb, hb) ← spanOf D b
      fitted D cap ins outs _ (.convert n m la ha lb hb)
  | _, [us] => Op.pass D cap ins us
  | _, _ => none

/-- Division with a divisor that is not zero. -/
def ranges4 : Option ((Int × Int) × (Int × Int) × (Int × Int) × (Int × Int)) := do
  let [_, a, b] := ins | none
  let [[_, q, r]] := outs | none
  return ((← spanOf D a).2, (← spanOf D b).2, (← spanOf D q).2, (← spanOf D r).2)

/-- The ranges of `(a, b) -> (c)`. -/
def ranges3 : Option ((Int × Int) × (Int × Int) × (Int × Int)) := do
  let [a, b] := ins | none
  let [[c]] := outs | none
  return ((← spanOf D a).2, (← spanOf D b).2, (← spanOf D c).2)

/-- The ranges of the operand and of the only result of the first branch, behind a builtin pointer. -/
def ranges2 : Option ((Int × Int) × (Int × Int)) := do
  let _ :: a :: _ := ins | none
  let (_ :: b :: _) :: _ := outs | none
  return ((← spanOf D a).2, (← spanOf D b).2)

/-- **The rule of each implementation**, at argument types `ins` and proposed result types `outs`. An
implementation that is not listed has no rule. -/
def ruleFor (small : cap < 2 ^ 128) : (impl : Impl) → Option (Op D cap (semAt impl))
  -- Values that keep their cells.
  | .storeTemp | .rename => match ins with
    | [t] => some (Op.move D cap t)
    | _ => none
  | .dup => match ins, outs with
    | [t], [[u, u']] => Op.dup D cap t u u'
    | _, _ => none
  | .drop => match ins with
    | [t] => some (Op.drop D cap t)
    | _ => none
  | .passthrough | .revokeAp => castRule D cap ins outs
  | .jump | .branchAlign _ | .finalizeLocals _ => some (Op.nothing D cap)
  | .unsafePanic => some (Op.halt D cap)
  | .allocLocal _ n => match outs with
    | [[u]] => Op.alloc D cap u n
    | _ => none
  | .storeLocal => match ins with
    | [u, t] => Op.store D cap u t
    | _ => none
  -- Constants.
  | .const x => match outs with
    | [[t]] => Op.const D cap t x
    | _ => none
  | .constCells cs => match outs with
    | [[t]] => Op.cells D cap t cs
    | _ => none
  | .staticBox _ _ cs => match outs with
    | [[u]] => match D.node u with
      | some ⟨_, .box t⟩ => Op.constBox D cap t u cs
      | _ => none
    | _ => none
  -- Gas.
  | .withdrawGas k => match ins with
    | [r, g] => Op.withdraw D cap r g k
    | _ => none
  | .redepositGas k => match ins with
    | [g] => Op.redeposit D cap g k
    | _ => none
  | .unspentGas k => match outs with
    | [[g, i]] => Op.unspent D cap g i k
    | _ => none
  -- Structs and enums.
  | .structConstruct => match outs with
    | [[t]] => Op.construct D cap t
    | _ => none
  | .structDeconstruct sizes => match ins, outs with
    | [t], [us] => Op.deconstruct D cap t us sizes
    | _, _ => none
  | .enumInit sel pad => match ins, outs with
    | [u], [[t]] => match D.node t with
      | some ⟨_, .enum ts _⟩ => (List.range ts.length).findSome? fun k =>
          if ts[k]? = some u ∧ sel = selector ts.length k then Op.init D cap t k sel pad else none
      | _ => none
    | _, _ => none
  | .enumMatchOne n => match ins with
    | [t] => Op.match1 D cap t outs.flatten n
    | _ => none
  | .enumMatch n a b => match ins with
    | [t] => Op.match2 D cap t outs.flatten n a b
    | _ => none
  | .enumMatchN n sizes _ => match ins with
    | [t] => Op.matchN D cap t outs.flatten n sizes
    | _ => none
  | .enumV2 false sizes _ => match ins with
    | [t] => Op.matchV2 D cap t outs.flatten sizes
    | _ => none
  | .indexEnum n => match ins, outs with
    | [t], [[u]] => Op.index D cap t u n
    | _, _ => none
  | .boolNot => match ins with
    | [t] => Op.not D cap t
    | _ => none
  | .boolBinary op => match ins with
    | [t, _] => Op.bool D cap t op
    | _ => none
  -- Boxes and arrays.
  | .intoBox n | .localBox _ n => match ins, outs with
    | [t], [[u]] => Op.box D cap t u n
    | _, _ => none
  | .unbox n => match ins, outs with
    | [u], [[t]] => Op.unbox D cap u t n
    | _, _ => none
  | .arrayNew => match outs with
    | [[t]] => Op.new D cap t
    | _ => none
  | .arrayAppend => match ins with
    | [t, _] => Op.append D cap t
    | _ => none
  | .arrayPopFront n consume => match outs with
    | [t, b] :: _ => Op.pop D cap t b n consume (Nat.lt_trans small (by decide))
    | _ => none
  | .arrayPopBack n => match outs with
    | [t, b] :: _ => Op.back D cap t b n (Nat.lt_trans small (by decide))
    | _ => none
  | .arrayLen n => match ins, outs with
    | [t], [[i]] => Op.len D cap t i n (Nat.lt_trans small (by decide))
    | _, _ => none
  | .arrayGet n => match ins, outs with
    | [r, t, i], [_, b] :: _ => Op.get D cap r t i b n small
    | _, _ => none
  | .arraySlice n => match ins with
    | [r, t, i, _] => Op.slice D cap r t i n small
    | _ => none
  -- Zero tests, and `match_nullable`.
  | .feltIsZero => match ins, outs with
    | [t], [[], [b]] =>
      let pointer : Option (Op D cap (semAt .feltIsZero)) := Op.nullable D cap t b
      pointer <|> do
        let (_, la, ha) ← spanOf D t
        let (_, lb, hb) ← spanOf D b
        fitted D cap ins outs _ (.isZero la ha lb hb)
    | _, _ => none
  | .doubleIsZero => scalar D cap ins outs .pairIsZero
  -- Field and integer arithmetic.
  | .feltBinOp .add => scalar D cap ins outs (.felt _) <|> do
      let (a, b, c) ← ranges3 D ins outs
      fitted D cap ins outs _ (.add a.1 a.2 b.1 b.2 c.1 c.2)
  | .feltBinOp .sub => scalar D cap ins outs (.felt _) <|> do
      let (a, b, c) ← ranges3 D ins outs
      fitted D cap ins outs _ (.sub a.1 a.2 b.1 b.2 c.1 c.2)
  | .feltBinOp .mul => scalar D cap ins outs (.felt _) <|> do
      let (a, b, c) ← ranges3 D ins outs
      fitted D cap ins outs _ (.mul a.1 a.2 b.1 b.2 c.1 c.2)
  | .feltOpConst op k => fitted D cap ins outs _ (.feltConst op k)
  | .feltDiv => scalar D cap ins outs .feltDiv
  | .u128Add => scalar D cap ins outs (.uadd (2 ^ 128) (Nat.le_refl _))
  | .smallAdd L => fitted D cap ins outs _ (.uadd L)
  | .sub L => fitted D cap ins outs _ (.usub L)
  | .eq => match ins with
    | [t, _] => do
      let (_, lo, hi) ← spanOf D t
      fitted D cap ins outs _ (.eq lo hi)
    | _ => none
  | .wideMul L => do
      let (_, _, c) ← ranges3 D ins outs
      fitted D cap ins outs _ (.wideMul L c.2)
  | .intWideMul => do
      let (a, _, c) ← ranges3 D ins outs
      fitted D cap ins outs _ (.signedMul a.1 a.2 c.1 c.2)
  | .signedOverflow minus half _ => fitted D cap ins outs _ (.signed minus half)
  | .intDiff L => do
      let (a, _) ← ranges2 D ins outs
      fitted D cap ins outs _ (.diff L a.1 a.2)
  | .divmod L => do
      let (a, b, c, d) ← ranges4 D ins outs
      fitted (sem := rangedDivmod L L) D cap ins outs _ (.divmod L L a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2)
  | .boundedDiv N M => do
      let (a, b, c, d) ← ranges4 D ins outs
      fitted D cap ins outs _ (.divmod N M a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2)
  | .constantDiv N k => do
      let (a, _, c, d) ← ranges4 D ins outs
      fitted D cap ins outs _ (.divconst N k a.1 a.2 c.1 c.2 d.1 d.2)
  | .wideDiv N M _ _ => do
      let (a, b, c, d) ← ranges4 D ins outs
      fitted D cap ins outs _ (.wideDivmod N M a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2)
  | .uint128Divmod => do
      let (a, b, c, d) ← ranges4 D ins outs
      fitted (sem := fourCheckDivmod (2 ^ 128) (2 ^ 128)) D cap ins outs _
        (.wideDivmod (2 ^ 128) (2 ^ 128) a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2)
  | .uintSqrt => do
      let (a, b) ← ranges2 D ins outs
      fitted D cap ins outs _ (.sqrt a.1 a.2 b.2.toNat)
  | .doubleRoot => scalar D cap ins outs .pairSqrt
  -- Conversions between ranges.
  | .downcast F T => do
      let (a, b) ← ranges2 D ins outs
      fitted D cap ins outs _ (.downcast F T a.1 a.2 b.1 b.2)
  | .positiveCast lo F T => do
      let (a, b) ← ranges2 D ins outs
      fitted D cap ins outs _ (.downcastPositive lo F T a.1 a.2 b.1 b.2)
  | .downcastBoth lo hi => do
      let (a, b) ← ranges2 D ins outs
      fitted D cap ins outs _ (.downcastSigned lo hi a.1 a.2 b.1 b.2)
  | .downcastNonnegative limit => do
      let (a, b) ← ranges2 D ins outs
      fitted D cap ins outs _ (.downcastSign limit a.1 a.2 b.1 b.2)
  | .fieldDowncast lo hi => fitted D cap ins outs _ (.fromField lo hi)
  | .narrowInterval shift len => scalar D cap ins outs (.interval shift len (narrowUses len) 3)
  | .wideInterval len => scalar D cap ins outs (.interval 0 len 3 3)
  | .uint128sFromFelt => scalar D cap ins outs .words
  | .trim t => match ins, outs with
    | [a], [_, [b]] => do
      let (_, la, ha) ← spanOf D a
      let (_, lb, hb) ← spanOf D b
      fitted D cap ins outs _ (.trim t la ha lb hb)
    | _, _ => none
  | .constrainInt bound => match ins, outs with
    | [_, a], [[_, b], [_, c]] => do
      let (nz, la, ha) ← spanOf D a
      let (_, lb, hb) ← spanOf D b
      let (_, lc, hc) ← spanOf D c
      fitted D cap ins outs _ (.constrain bound la ha lb hb lc hc nz)
    | _, _ => none
  | .storageBase => scalar D cap ins outs .storage
  -- Products and words, with the tokens that check them.
  | .mulWitness => scalar D cap ins outs .mulGuarantee
  | .verifyMul => scalar D cap ins outs .mulVerify
  | .wordWitness => scalar D cap ins outs .wordGuarantees
  | .verifyU32 => match ins with
    | [_, a] => do
      let (_, lo, hi) ← spanOf D a
      scalar D cap ins outs (.wordVerify lo hi)
    | _ => none
  | .doubleDiv => scalar D cap ins outs .pairDivmod
  | .quadDiv => scalar D cap ins outs .quadDivmod
  -- Integer ranges.
  | .intRangeTryNew => match ins with
    | [_, t, _] => do
      let (_, lo, hi) ← spanOf D t
      fitted D cap ins outs _ (.rangeNew lo hi)
    | _ => none
  | .intRangePop => match outs with
    | [_, [_, t]] => do
      let (_, lo, hi) ← spanOf D t
      fitted D cap ins outs _ (.rangePop lo hi)
    | _ => none
  | _ => none

end Rules

/-! ## Result types

The libfunc declarations do not carry their signatures. These are the ones of the
Sierra specification, and a wrong one is refused by the rule or by `line`. -/

/-- The type with this declaration. -/
def typeId (p : V1.Sierra) (g : String) (args : List Nat := []) : Option Nat :=
  (p.types.find? fun (_, d) => d.generic == g && d.args.mapM typeArg == some args).map Prod.fst

/-- `BoundedInt<lo, hi - 1>`, or another number type with this range. -/
def boundedId (p : V1.Sierra) (lo hi : Int) : Option Nat :=
  let fits := fun (d : Decl) => Declared.range d == some (lo, hi)
  ((p.types.find? fun (_, d) => d.generic == "BoundedInt" && fits d) <|> p.types.find? (fits ·.2)).map Prod.fst

/-- The type of a snapshot. A duplicatable type is its own snapshot. -/
def snapId (p : V1.Sierra) (t : Nat) : Nat := (typeId p "Snapshot" [t]).getD t

/-- The arguments of a type, below one snapshot, and whether there was one. User types drop their name. -/
def membersOf (p : V1.Sierra) (t : Nat) : Option (List Nat) := do
  let d ← p.types.lookup t
  if d.generic == "Snapshot" then
    let [inner] ← d.args.mapM typeArg | none
    let d ← p.types.lookup inner
    return (← (d.args.drop 1).mapM typeArg).map (snapId p)
  else (d.args.drop 1).mapM typeArg

/-- The names of integer types in libfunc names. -/
def family (g suffix : String) : Option String :=
  if g.endsWith suffix then some (g.dropEnd suffix.length).toString else none

/-- Twice or half the width: `u8` to `u16`, `u128` to `u64`. -/
def widthTimes (name : String) (f : Nat → Nat) : String :=
  s!"{name.take 1}{f ((name.drop 1).toNat?.getD 0)}"

/-- **Proposed result types** of a libfunc at argument types `ins`. -/
def results (p : V1.Sierra) (d : Decl) (ins : List Nat) : Option (List (List Nat)) := do
  let arg := fun (k : Nat) => (d.args[k]?).bind typeArg
  let named := fun (g : String) => typeId p g
  let a := ins[0]?
  let b := ins[1]?
  let g := d.generic
  match g with
  | "unsafe_panic" => return []
  | "store_temp" | "rename" => return [[← a]]
  | "dup" => return [[← a, ← a]]
  | "snapshot_take" => return [[← a, snapId p (← a)]]
  | "drop" | "jump" | "branch_align" | "finalize_locals" | "disable_ap_tracking" | "enable_ap_tracking"
  | "revoke_ap_tracking" => return [[]]
  | "alloc_local" => return [[← typeId p "Uninitialized" [← arg 0]]]
  | "store_local" => return [[← b]]
  | "felt252_add" | "felt252_sub" | "felt252_mul" | "felt252_div" | "felt252_add_const" | "felt252_sub_const"
  | "felt252_mul_const" | "felt252_div_const" | "felt252_const" | "bool_to_felt252" => return [[← named "felt252"]]
  | "const_as_immediate" => return [[← (← p.types.lookup (← arg 0)).args.head? >>= typeArg]]
  | "const_as_box" => return [[← typeId p "Box" [← (← p.types.lookup (← arg 0)).args.head? >>= typeArg]]]
  | "bytes31_const" => return [[← named "bytes31"]]
  | "class_hash_const" => return [[← named "ClassHash"]]
  | "contract_address_const" => return [[← named "ContractAddress"]]
  | "storage_base_address_const" => return [[← named "StorageBaseAddress"]]
  | "null" => return [[← typeId p "Nullable" [← arg 0]]]
  | "match_nullable" => return [[], [← typeId p "Box" [← arg 0]]]
  | "nullable_forward_snapshot" => return [[← typeId p "Nullable" [snapId p (← arg 0)]]]
  | "box_forward_snapshot" => return [[← typeId p "Box" [snapId p (← arg 0)]]]
  | "into_box" | "local_into_box" => return [[← typeId p "Box" [← arg 0]]]
  | "unbox" => return [[← arg 0]]
  | "withdraw_gas" => return [[← a, ← b], [← a, ← b]]
  | "redeposit_gas" => return [[← a]]
  | "get_unspent_gas" | "get_available_gas" => return [[← a, ← named "u128"]]
  | "struct_construct" | "enum_init" | "enum_from_bounded_int" => return [[← arg 0]]
  | "struct_deconstruct" | "struct_snapshot_deconstruct" => return [← membersOf p (← a)]
  | "enum_match" | "enum_snapshot_match" | "enum_match_v2" => return (← membersOf p (← a)).map ([·])
  | "bool_not_impl" | "bool_and_impl" | "bool_or_impl" | "bool_xor_impl" => return [[← a]]
  | "array_new" => return [[← typeId p "Array" [← arg 0]]]
  | "array_append" => return [[← a]]
  | "array_len" => return [[← named "u32"]]
  | "array_pop_front" => return [[← a, ← typeId p "Box" [← arg 0]], [← a]]
  | "array_pop_front_consume" => return [[← a, ← typeId p "Box" [← arg 0]], []]
  | "array_snapshot_pop_front" | "array_snapshot_pop_back" =>
    return [[← a, ← typeId p "Box" [snapId p (← arg 0)]], [← a]]
  | "array_get" => return [[← a, ← typeId p "Box" [snapId p (← arg 0)]], [← a]]
  | "array_slice" => return [[← a, ← b], [← a]]
  | "felt252_is_zero" | "bounded_int_is_zero" | "u256_is_zero" => return [[], [← typeId p "NonZero" [← a]]]
  | "bounded_int_wrap_non_zero" => return [[← typeId p "NonZero" [← a]]]
  | "unwrap_non_zero" => return [[← arg 0]]
  | "upcast" => return [[← arg 1]]
  | "downcast" => return [[← a, ← arg 1], [← a]]
  | "bounded_int_add" | "bounded_int_sub" | "bounded_int_mul" =>
    let ((l, h), (l', h')) := (← p.rangeOf (← a), ← p.rangeOf (← b))
    let (h, h') := (h - 1, h' - 1)
    let (lo, hi) := if g == "bounded_int_add" then (l + l', h + h') else if g == "bounded_int_sub" then (l - h', h - l')
      else (min (min (l * l') (l * h')) (min (h * l') (h * h')), max (max (l * l') (l * h')) (max (h * l') (h * h')))
    return [[← boundedId p lo (hi + 1)]]
  | "bounded_int_div_rem" =>
    let ((l, h), (l', h')) := (← p.rangeOf (← arg 0), ← p.rangeOf (← arg 1))
    return [[← a, ← boundedId p (l / (h' - 1)) ((h - 1) / max 1 l' + 1), ← boundedId p 0 (h' - 1)]]
  | "bounded_int_trim_min" => let (l, h) ← p.rangeOf (← arg 0); return [[], [← boundedId p (l + 1) h]]
  | "bounded_int_trim_max" => let (l, h) ← p.rangeOf (← arg 0); return [[], [← boundedId p l (h - 1)]]
  | "bounded_int_constrain" =>
    let t ← arg 0
    let decl ← p.types.lookup t
    let nz := decl.generic == "NonZero"
    let (l, h) ← p.rangeOf (← if nz then decl.args.head? >>= typeArg else some t)
    let bound ← d.args[1]? >>= valueArg
    let wrap := fun (t : Nat) => if nz then typeId p "NonZero" [t] else some t
    return [[← a, ← boundedId p l bound >>= wrap], [← a, ← boundedId p bound h >>= wrap]]
  | "bounded_int_guarantee_verify" | "u128_mul_guarantee_verify" => return [[← a]]
  | "u128_guarantee_mul" => return [[← a, ← a, ← named "U128MulGuarantee"]]
  | "u128_to_u32_guarantees" =>
    let w ← (p.types.find? fun (_, d) => d.generic == "BoundedIntGuarantee").map Prod.fst
    return [[w, w, w, w]]
  | "u128s_from_felt252" => return [[← a, ← named "u128"], [← a, ← named "u128", ← named "u128"]]
  | "u256_safe_divmod" => return [[← a, ← b, ← b, ← named "U128MulGuarantee"]]
  | "u512_safe_divmod_by_u256" =>
    let g ← named "U128MulGuarantee"
    return [[← a, ← b, ← (← p.types.lookup (← ins[2]?)).args.head? >>= typeArg, g, g, g, g, g]]
  | "u8_sqrt" => return [[← a, ← named "u8"]]
  | "u256_sqrt" => return [[← a, ← named "u128"]]
  | "int_range_try_new" => let r ← typeId p "IntRange" [← arg 0]; return [[← a, r], [← a, r]]
  | "int_range_pop_front" => return [[], [← a, ← arg 0]]
  | "storage_base_address_from_felt252" => return [[← a, ← named "StorageBaseAddress"]]
  | "storage_address_from_base" | "storage_address_from_base_and_offset" => return [[← named "StorageAddress"]]
  | "bytes31_try_from_felt252" => return [[← a, ← named "bytes31"], [← a]]
  | "class_hash_try_from_felt252" => return [[← a, ← named "ClassHash"], [← a]]
  | "contract_address_try_from_felt252" => return [[← a, ← named "ContractAddress"], [← a]]
  | "storage_address_try_from_felt252" => return [[← a, ← named "StorageAddress"], [← a]]
  | _ =>
    if g.endsWith "_to_felt252" then return [[← named "felt252"]]
    if let some n := family g "_try_from_felt252" then return [[← a, ← named n], [← a]]
    if let some n := family g "_const" then return [[← named n]]
    if (family g "_is_zero").isSome then return [[], [← typeId p "NonZero" [← a]]]
    if (family g "_eq").isSome then return [[], []]
    if (family g "_overflowing_add_impl").isSome || (family g "_overflowing_sub_impl").isSome then
      return [[← a, ← b], [← a, ← b], [← a, ← b]]
    if (family g "_overflowing_add").isSome || (family g "_overflowing_sub").isSome then
      return [[← a, ← b], [← a, ← b]]
    if let some n := family g "_diff" then
      let u ← named s!"u{n.drop 1}"
      return [[← a, u], [← a, u]]
    if let some n := family g "_wide_mul" then return [[← named (widthTimes n (2 * ·))]]
    if let some n := family g "_sqrt" then return [[← a, ← named (widthTimes n (· / 2))]]
    if (family g "_safe_divmod").isSome then return [[← a, ← b, ← b]]
    none

/-! ## One statement -/

section Lines

variable (p : V1.Sierra) (md : Meta) (cap : Nat) (types : Nat → Option TEnv) (rets : Nat → List Nat)

/-- Every branch agrees with the types at its target. -/
def edgesOk (i : Nat) (G : TEnv) (args : List Nat) (outs : List (List Nat)) (brs : List (Nat × List Nat)) : Bool :=
  (outs.zip brs).all fun (ts, t, xs) =>
    (types t).any (covers ((G.drop args).setAll xs ts)) && rets t == rets i

variable {types rets} in
theorem edgesOk_sound {i : Nat} {G : TEnv} {args : List Nat} {outs : List (List Nat)} {brs : List (Nat × List Nat)}
    (h : edgesOk types rets i G args outs brs = true) (b : Nat) (ts : List Nat) (t : Nat) (xs : List Nat)
    (o : outs[b]? = some ts) (r : brs[b]? = some (t, xs)) :
    ∃ G', types t = some G' ∧ Covers ((G.drop args).setAll xs ts) G' ∧ rets t = rets i := by
  have mem : (ts, t, xs) ∈ outs.zip brs := List.mem_of_getElem? (i := b) (by simp [List.getElem?_zip_eq_some, o, r])
  have h := List.all_eq_true.mp h _ mem
  simp only [Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨G', known, cov⟩, same⟩ := h
  exact ⟨G', known, covers_sound cov, same⟩

/-- A checked statement: its number, its meaning on values and its limit. -/
abbrev Line := {x : Nat × AStmt × (List TVal → Bool) // ∀ lim : Limits, lim x.1 = x.2.2 → ∀ G, types x.1 = some G →
  Good (Declared.decls p) cap (recordedStrict p md) lim types rets x.1 G x.2.1}

/-- The name of the libfunc at a statement, for reports. -/
def nameAt (i : Nat) : String :=
  match p.stmts[i]? with
  | some (.invoke lf _ _) => ((p.libfuncs.lookup lf).map (·.generic)).getD "?"
  | some (.ret _) => "return"
  | none => "?"

/-- The operation at a statement, at these argument types. -/
def opAt (small : cap < 2 ^ 128) (i : Nat) (impl : Impl) (ins : List Nat) :
    Except String (Op (Declared.decls p) cap (semAt impl)) := do
  let some (.invoke lf _ _) := p.stmts[i]? | throw "?"
  let some d := p.libfuncs.lookup lf | throw "?"
  let some outs := results p d ins | throw d.generic
  let some op := ruleFor (Declared.decls p) cap ins outs small impl | throw d.generic
  return op

/-- **Check one statement** against the proposed types. -/
def line (small : cap < 2 ^ 128) (i : Nat) : Except String (Line p md cap types rets) :=
  match known : types i with
  | none => throw "no types"
  | some G =>
    match src : sourceAt p md i with
    | some (impl, args, brs) =>
      if kept : exportsAt p md i = false then
        if app : appendsAt p i = isAppend impl then
          match tys : G.get args with
          | none => throw "an argument has no type"
          | some ins => do
            let op ← opAt p cap small i impl ins
            if same : ins = op.ins then
              if edges : edgesOk types rets i G args op.outs (branchTargets i brs) = true then
                return ⟨(i, .invoke op.f args (branchTargets i brs), op.lim), fun lim hl G' h => by
                  cases known.symm.trans h
                  exact .invoke op (recorded_source src kept app) hl (tys.trans (congrArg some same)) (edgesOk_sound edges)⟩
              else throw s!"types after {nameAt p i}"
            else throw s!"types of {nameAt p i}"
        else throw "append"
      else throw s!"{nameAt p i} (tokens returned to the caller)"
    | none =>
      match call : directCallAt p md i with
      | some (f, args, xs) =>
        match tys : G.get args, callee : types f.entry, next : types (i + 1) with
        | some ins, some Ge, some Gn =>
          if ok : covers (Refine.Env.ofList (f.params.map (·.1)) ins) Ge = true ∧
              covers ((G.drop args).setAll xs (rets f.entry)) Gn = true ∧ rets (i + 1) = rets i then
            return ⟨(i, .call f.entry (f.params.map (·.1)) args xs, fun _ => false), fun lim _ G' h => by
              cases known.symm.trans h
              exact .call (recorded_call src call) tys callee (covers_sound ok.1) next (covers_sound ok.2.1) ok.2.2⟩
          else throw "types of a call"
        | _, _, _ => throw "types of a call"
      | none =>
        match stmt : p.stmts[i]? with
        | some (.ret args) =>
          if tys : G.get args = some (rets i) then
            return ⟨(i, .ret args, fun _ => false), fun lim _ G' h => by
              cases known.symm.trans h
              exact .ret (recorded_ret stmt) tys⟩
          else throw "types of a return"
        | _ => throw (nameAt p i)

/-! ## The types of all statements -/

/-- The types before each statement, and the result types of its function. -/
structure Plan where
  /-- By statement. -/
  types : Array (Option TEnv)
  /-- By statement. -/
  rets : Array (List Nat)
  /-- Statements without a rule. -/
  missing : List String := []

/-- Follow the statements from `todo`. Nothing trusts the result, because `line` checks it, also when the
steps run out. -/
def Plan.visit (small : cap < 2 ^ 128) : Nat → Plan → List (Nat × TEnv × List Nat) → Plan
  | 0, P, _ | _, P, [] => P
  | fuel + 1, P, (i, G, r) :: todo =>
    if i < P.types.size && (P.types.getD i none).isNone then
      let P := { P with types := P.types.set! i (some G), rets := P.rets.set! i r }
      let fail := fun (e : String) => Plan.visit small fuel { P with missing := e :: P.missing } todo
      match sourceAt p md i with
      | some (impl, args, brs) =>
        match G.get args with
        | none => fail s!"an argument of {nameAt p i}"
        | some ins =>
          match opAt p cap small i impl ins with
          | .error e => fail e
          | .ok op => Plan.visit small fuel P <| ((op.outs.zip (branchTargets i brs)).map fun (ts, t, xs) =>
              (t, (G.drop args).setAll xs ts, r)) ++ todo
      | none =>
        match directCallAt p md i with
        | some (f, args, xs) => Plan.visit small fuel P <|
            (f.entry, Refine.Env.ofList (f.params.map (·.1)) (f.params.map (·.2)), f.rets) ::
            (i + 1, (G.drop args).setAll xs f.rets, r) :: todo
        | none =>
          match p.stmts[i]? with
          | some (.ret _) => Plan.visit small fuel P todo
          | _ => fail (nameAt p i)
    else Plan.visit small fuel P todo

/-- The plan for a function and all it calls. -/
def plan (small : cap < 2 ^ 128) (F : SFunc) : Plan :=
  -- Each statement is expanded once and adds at most two entries or one for each branch.
  let steps := p.stmts.foldl (fun n s => n + 2 + match s with | .invoke _ _ brs => brs.length | _ => 0) 1
  Plan.visit p md cap small steps ⟨Array.replicate p.stmts.size none, Array.replicate p.stmts.size [], []⟩
    [(F.entry, Refine.Env.ofList (F.params.map Prod.fst) (F.params.map Prod.snd), F.rets)]

end Lines

/-! ## All statements -/

/-- The address-free program and its limits, from the checked statements. -/
def codeOf {p : V1.Sierra} {md : Meta} {cap : Nat} {types : Nat → Option TEnv} {rets : Nat → List Nat}
    (ls : Array (Option (Line p md cap types rets))) (i : Nat) : Option AStmt :=
  match ls[i]? with
  | some (some x) => if x.1.1 = i then some x.1.2.1 else none
  | _ => none

/-- The limit of each statement. -/
def limitsOf {p : V1.Sierra} {md : Meta} {cap : Nat} {types : Nat → Option TEnv} {rets : Nat → List Nat}
    (ls : Array (Option (Line p md cap types rets))) : Limits := fun i =>
  match ls[i]? with
  | some (some x) => if x.1.1 = i then x.1.2.2 else fun _ => false
  | _ => fun _ => false

/-- **Statements that pass one by one are a checked program.** -/
theorem flow_sound {p : V1.Sierra} {md : Meta} {cap : Nat} {types : Nat → Option TEnv} {rets : Nat → List Nat}
    {ls : Array (Option (Line p md cap types rets))} (all : ∀ i G, types i = some G → (codeOf ls i).isSome = true) :
    Contents.Flow (Declared.decls p) cap (recordedStrict p md) (codeOf ls) (limitsOf ls) types rets := by
  intro i G known
  have some_ := all i G known
  unfold codeOf at some_ ⊢
  split at some_
  · next x at_ =>
    split at some_
    · next same =>
      subst same
      refine ⟨x.1.2.1, by simp, x.2 _ ?_ G known⟩
      simp [limitsOf, at_]
    · cases some_
  · cases some_

/-! ## An input -/

/-- Cells of some value of a type, and the memory behind them. The next free address goes along.
Nothing trusts this, because `held` reads the cells back. -/
def sample (p : V1.Sierra) (gas : Int) : Nat → Nat → Nat → List (Nat × Felt) → List Felt × Nat × List (Nat × Felt)
  | 0, _, next, mem => ([], next, mem)
  | fuel + 1, t, next, mem =>
    let D := Declared.decls p
    match D.node t with
    | some ⟨nz, .num lo hi _⟩ =>
      let x := if (p.types.lookup t).any (·.generic == "GasBuiltin") then gas
        else if lo ≤ 0 && 0 < hi && !nz then 0 else if lo == 0 then 1 else lo
      ([Felt.ofInt x], next, mem)
    | some ⟨_, .cursor⟩ => ([Felt.ofNat' (2 ^ 40 + t)], next, mem)
    | some ⟨nz, .struct ts⟩ =>
      let (cells, next, mem) := ts.foldl (fun (cells, next, mem) t =>
        let (c, next, mem) := sample p gas fuel t next mem
        (cells ++ c, next, mem)) ([], next, mem)
      (if nz && cells.all (· == 0) then 1 :: cells.tail else cells, next, mem)
    | some ⟨_, .enum ts _⟩ =>
      let u := ts.headD 0
      let (c, next, mem) := sample p gas fuel u next mem
      (Felt.ofInt (selector ts.length 0) :: (List.replicate (D.size t - 1 - D.size u) 0 ++ c), next, mem)
    | some ⟨_, .box u⟩ =>
      let (c, next, mem) := sample p gas fuel u next mem
      ([Felt.ofNat' next], next + c.length, (c.zipIdx.map fun (x, k) => (next + k, x)) ++ mem)
    | some ⟨_, .words rs _ _⟩ => (rs.map fun r => Felt.ofInt r.1, next, mem)
    | some ⟨_, .nullable _⟩ => ([0], next, mem)
    | some ⟨_, .arr _⟩ => ([Felt.ofNat' next, Felt.ofNat' next], next, mem)
    | _ => ([], next, mem)

/-- Read arguments at their declared types. -/
def held (W : View) : (ts : List Nat) → (gs : List Sierra.Value) → Option {xs : List AVal // Shown W xs ts gs}
  | [], [] => some ⟨[], .nil⟩
  | t :: ts, g :: gs =>
    match h : read W 100 t g, held W ts gs with
    | some v, some ⟨vs, r⟩ => some ⟨v :: vs, Shown.cons_iff.mpr ⟨read_sound h, r⟩⟩
    | _, _ => none
  | _, _ => none

/-! ## The contract -/

/-- What the verifier fixes besides the program, the function and the price table. -/
structure Setting (p : V1.Sierra) where
  /-- The most cells of one array or builtin segment. -/
  cap : Nat
  /-- Arrays are indexed below `2^128`. -/
  small : cap < 2 ^ 128
  /-- The premises on memory. -/
  hold : List Sierra.Value → RunContext → Prop
  /-- The permitted starts. -/
  fits : Start p → Bool

/-- The address-free program of a function, checked. -/
structure Sheet (p : V1.Sierra) (md : Meta) (cap : Nat) (F : SFunc) where
  /-- The statements. -/
  Q : Nat → Option AStmt
  /-- Their limits. -/
  lim : Limits
  /-- The types. -/
  types : Nat → Option TEnv
  /-- The result types. -/
  rets : Nat → List Nat
  /-- All statements are checked. -/
  flow : Contents.Flow (Declared.decls p) cap (recordedStrict p md) Q lim types rets
  /-- The types at the entry are the declared ones. -/
  entry : ∃ G, types F.entry = some G ∧ Covers (Refine.Env.ofList (F.params.map Prod.fst) (F.params.map Prod.snd)) G
  /-- So are the result types. -/
  out : rets F.entry = F.rets

/-- **The contract that the check decides.** The domain holds every declared input that a permitted
start can hold and that stays within the limits. The result is that of the address-free program. -/
noncomputable def Setting.terms {p : V1.Sierra} (S : Setting p) (table : Gas.Costs) (F : SFunc) {md : Meta}
    (sheet : Sheet p md S.cap F) : Terms p where
  cap := S.cap
  hold := S.hold
  table := table
  F := F
  dom xs := (∃ s : Start p, S.fits s = true ∧ s.call.f = F ∧
      Shown (Declared.view p F s.call.args S.cap s.mem) xs (F.params.map Prod.snd) s.call.args) ∧
    ¬Past sheet.Q sheet.lim F.entry (Face.env ⟨F.entry, F.params.map Prod.fst, F.params.map Prod.snd, F.rets⟩ xs)
  spec := outcome sheet.Q ⟨F.entry, F.params.map Prod.fst, F.params.map Prod.snd, F.rets⟩
  fits s := S.fits s = true

/-- Check all statements of a function and of its callees. -/
def sheet (p : V1.Sierra) (md : Meta) (cap : Nat) (small : cap < 2 ^ 128) (F : SFunc) : Except (List String) (Sheet p md cap F) :=
  let P := plan p md cap small F
  if !P.missing.isEmpty then throw P.missing.eraseDups else
  let types := fun i => P.types.getD i none
  let rets := fun i => P.rets.getD i []
  match (List.range P.types.size).mapM fun i =>
      if (types i).isNone then Except.ok none else (line p md cap types rets small i).map some with
  | .error e => throw [e]
  | .ok ls =>
    let ls := ls.toArray
    if all : (List.range P.types.size).all (fun i => (types i).isNone || (codeOf ls i).isSome) = true then
      match e : types F.entry with
      | none => throw ["entry"]
      | some G =>
        if cov : covers (Refine.Env.ofList (F.params.map Prod.fst) (F.params.map Prod.snd)) G = true ∧ rets F.entry = F.rets then
          return { Q := codeOf ls, lim := limitsOf ls, types, rets, entry := ⟨G, e, covers_sound cov.1⟩, out := cov.2
                   flow := flow_sound fun i G known => by
                     have lt : i < P.types.size := by
                       refine Nat.lt_of_not_le fun le => ?_
                       have : types i = none := Array.getD_eq_getD_getElem?.trans (by rw [Array.getElem?_eq_none le]; rfl)
                       cases this.symm.trans known
                     have h := List.all_eq_true.mp all i (List.mem_range.mpr lt)
                     rw [show types i = some G from known] at h
                     simpa using h }
        else throw ["entry types"]
    else throw ["statement numbers"]

/-- **What the check proves about a compiled function.** -/
theorem sound_of_sheet {p : V1.Sierra} {A : Artifact} (S : Setting p) {table : Gas.Costs} {F : SFunc}
    (sheet : Sheet p A.md S.cap F) (h : Contained p A) (priced : Priced p table A)
    (typed : (Declared.signature p F).isSome) (some_ : ∃ xs, (S.terms table F sheet).dom xs) :
    SoundContents (S.terms table F sheet) A := by
  refine sound_of h (Nat.lt_trans S.small (by decide)) priced typed ⟨some_, fun xs d => d.1⟩ ?_
  obtain ⟨G, entry, cov⟩ := sheet.entry
  exact selects_of_flow (F := (S.terms table F sheet).face) sheet.flow entry cov sheet.out fun xs d => d.2

/-- The start that `sample` proposes. -/
def startOf (p : V1.Sierra) (F : SFunc) (gas : Int) : Option {s : Start p // s.call.f = F} :=
  let ts := F.params.map Prod.snd
  let (args, _, mem) := ts.foldl (fun (args, next, mem) t =>
    let (c, next, mem) := sample p gas 50 t next mem
    (args ++ [c], next, mem)) (([] : List (List Felt)), 2 ^ 30, ([] : List (Nat × Felt)))
  let rc := ((ts.find? (isRc p)).map (2 ^ 40 + ·)).getD 0
  if ok : F ∈ p.funcs ∧ rc < 2 ^ 63 ∧ ∀ k ∈ List.range ts.length, ∀ t ∈ ts[k]?, isRc p t = true →
      args[k]? = some [Felt.ofNat' rc] then
    some ⟨⟨⟨F, ok.1, args, rc, ok.2.1, fun k t at_ is =>
      ok.2.2 k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp at_).1) t at_ is⟩, ⟨2 ^ 20, 2 ^ 50, 0, 0⟩, (mem.lookup ·)⟩, rfl⟩
  else none

/-- One input of the domain and its result, computed. -/
def witness {p : V1.Sierra} (S : Setting p) (table : Gas.Costs) (F : SFunc) {md : Meta} (sheet : Sheet p md S.cap F)
    (gas : Int) (fuel : Nat) : Except (List String) {w : List AVal × List TVal //
      (S.terms table F sheet).dom w.1 ∧ (S.terms table F sheet).spec w.1 = w.2.map Prod.snd} :=
  match startOf p F gas with
  | none => throw ["no start"]
  | some ⟨s, hf⟩ =>
    if fits : S.fits s = true then
      match held (Declared.view p F s.call.args S.cap s.mem) (F.params.map Prod.snd) s.call.args with
      | none => throw ["the sample does not read at the declared types"]
      | some ⟨xs, shown⟩ =>
        match run : exec sheet.Q sheet.lim fuel F.entry
            (Face.env ⟨F.entry, F.params.map Prod.fst, F.params.map Prod.snd, F.rets⟩ xs) with
        | none => throw ["the sample reaches a limit"]
        | some rs => return ⟨(xs, rs), ⟨⟨s, fits, hf, shown⟩, (exec_sound run).2⟩, outcome_eq (exec_sound run).1⟩
    else throw ["the sample is not a permitted start"]

/-- An artifact that is in the class for accepted runs, with the verifier's own prices. -/
abbrev InClass (p : V1.Sierra) (table : Gas.Costs) (c : V1.Casm) (cert : Cert) :=
  {A : Artifact // A.casm = c ∧ A.cert = cert ∧ Priced p table A ∧ Contained p A}

/-- Run the checker and the class check, once for all functions of a program. -/
def classify (p : V1.Sierra) (table : Gas.Costs) (c : V1.Casm) (cert : Cert) : Except String (InClass p table c cert) := do
  let ⟨md, priced⟩ ← Automatic.attach (gasOf p table)
  let ⟨r, checked⟩ ← Automatic.attach (checkComplete p c cert md)
  let A : Artifact := ⟨c, cert, md, r⟩
  if inside : contained p A = true then
    return ⟨A, rfl, rfl, priced, (checkComplete_ok checked).1, (checkComplete_ok checked).2, inside⟩
  else throw ((outside p A).getD "class")

/-- An answer of the check: the address-free program, one input with its result, and the proof. -/
structure Answer {p : V1.Sierra} (S : Setting p) (table : Gas.Costs) (F : SFunc) (A : Artifact) where
  /-- The address-free program. -/
  sheet : Sheet p A.md S.cap F
  /-- An input of the domain. -/
  input : List AVal
  /-- Its result. -/
  output : List TVal
  /-- The input is in the domain. -/
  holds : (S.terms table F sheet).dom input
  /-- This is its result. -/
  result : (S.terms table F sheet).spec input = output.map Prod.snd
  /-- **The sound half.** -/
  sound : SoundContents (S.terms table F sheet) A

/-- **Decide the sound half of exact contents.** The answer is a proof for this
code and these prices. A refusal lists what is missing. -/
def soundContents {p : V1.Sierra} (S : Setting p) {table : Gas.Costs} {c : V1.Casm} {cert : Cert}
    (A : InClass p table c cert) (F : SFunc) (gas : Int := 10 ^ 12) (fuel : Nat := 10 ^ 6) :
    Except (List String) (Answer S table F A.1) := do
  let sheet ← sheet p A.1.md S.cap S.small F
  if typed : (Declared.signature p F).isSome then
    let ⟨w, holds, result⟩ ← witness S table F sheet gas fuel
    return ⟨sheet, w.1, w.2, holds, result, sound_of_sheet S sheet A.2.2.2.2 A.2.2.2.1 typed ⟨_, holds⟩⟩
  else throw ["signature"]

end HairyCairoChecker.V1.Target
