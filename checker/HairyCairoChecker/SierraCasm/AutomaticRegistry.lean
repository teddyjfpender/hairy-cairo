import HairyCairoChecker.SierraCasm.Closed
import HairyCairoChecker.SierraCasm.MeteredLayout
import HairyCairoSpec.Refine.AutomaticOption
import HairyCairoSpec.Refine.AutomaticVariant
import HairyCairoSpec.Refine.AutomaticSigned
import HairyCairoSpec.Refine.AutomaticWide
import HairyCairoSpec.Refine.AutomaticTrim
import HairyCairoSpec.Refine.AutomaticInterval
import HairyCairoSpec.Refine.AutomaticInverse
import HairyCairoSpec.Refine.MathRedeposit
import HairyCairoSpec.Refine.AutomaticDomain

/-! # Recover semantic domains and executable rules from Sierra declarations

The dependency on the actual registry semantics is part of the type. A new
implementation has no rule until its precondition, preservation and progress
have been proved. A size alone never licenses a conversion.
-/

namespace HairyCairoChecker.V1.Automatic

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow

private def widths := [8, 16, 32, 64, 128]

private def addressKind (p : Sierra) (name suffix : String) : Option AddressKind := do
  let (kind, ty) ←
    if name == "contract_address" ++ suffix then some (AddressKind.contract, "ContractAddress")
    else if name == "class_hash" ++ suffix then some (.classHash, "ClassHash")
    else none
  guard (p.types.any fun (id, d) => d.generic == ty && plainType p id ty && p.typeSize id == some 1)
  return kind

private def integerCell (name suffix : String) : Option TypedFlow.Cell := do
  if let some b := widths.find? (fun b => name == s!"u{b}{suffix}") then return .word b
  let b ← widths.find? fun b => name == s!"i{b}{suffix}"
  return .signed b

/-- Compare concrete arguments, ignoring display names in type references. -/
def uniqueType {α : Type} [BEq α] (p : Sierra) (name : String)
    (arg : Lean.Json → Option α) (args : List α) (size := 1) : Option Nat := do
  let [(n, _)] := p.types.filter fun (_, d) => d.generic == name && d.args.mapM arg == some args
    | none
  guard (p.typeSize n == some size)
  return n

/-- Resolve the unique, ordinary storage address. Neither a base address nor
a contract address inhabits this nominal domain. -/
def storageId (p : Sierra) : Option Nat := do
  let n ← uniqueType p "StorageAddress" typeArg []
  guard ((p.declared.lookup n).all (· == [true,true,true,false]))
  return n

private def boundedArgs (p : Sierra) (id : Nat) (wrapped : Bool) : Option (Int × Int) := do
  let d ← p.types.lookup id
  guard (d.generic == "BoundedInt")
  let [lo, hi] ← d.args.mapM valueArg | none
  guard ((← uniqueType p "BoundedInt" valueArg [lo, hi]) == id)
  if wrapped then discard <| uniqueType p "NonZero" typeArg [id]
  return (lo, hi)

private def arithmeticInterval (lo hi : Int) (wrapped : Bool) : Option TypedFlow.Cell := do
  if !wrapped && lo == 0 then
    if h : 0 < hi.toNat ∧ hi.toNat < 2^128 then return .carry hi.toNat h
    else none
  else if h : 0 < lo ∧ lo ≤ hi ∧ hi < PRIME then return .positive lo hi h wrapped
  else if h : -(2^127) ≤ lo ∧ lo < 0 ∧ 0 < hi ∧ hi < 2^127 then return .crossing lo hi h wrapped
  else none

-- Keep the existing arithmetic dispatch restricted to its proven cases.
private def bounded (p : Sierra) (id : Nat) (wrapped : Bool) : Option TypedFlow.Cell := do
  let (lo, hi) ← boundedArgs p id wrapped
  arithmeticInterval lo hi wrapped

/-- Additional scalar domains for literals and movement. The ordinary
arithmetic lookup still excludes them. Signed rules check specific
specializations separately. NonZero<[0,h]> and NonZero<[1,h]> are distinct. -/
def dataInterval (lo hi : Int) (wrapped : Bool) : Option TypedFlow.Cell :=
  if h : Nonpositive lo hi wrapped then some (.nonpositive lo hi wrapped h)
  else if h : wrapped = true ∧ lo = 0 ∧ 0 < hi.toNat ∧ hi.toNat < 2^128 then
    some (.nonzeroCarry hi.toNat h.2.2)
  else none

theorem dataInterval_iff (lo hi : Int) (wrapped : Bool) :
    (dataInterval lo hi wrapped).isSome = true ↔ Nonpositive lo hi wrapped ∨
      (wrapped = true ∧ lo = 0 ∧ 0 < hi ∧ hi < 2^128) := by
  unfold dataInterval
  split
  next valid => exact iff_of_true rfl (.inl valid)
  split
  next valid => exact iff_of_true rfl (.inr ⟨valid.1, valid.2.1, by omega, by omega⟩)
  next invalid =>
    refine iff_of_false (by decide) ?_
    rintro (bad | ⟨w, zero, pos, small⟩)
    · contradiction
    · exact invalid ⟨w, zero, by omega, by omega⟩

private def boundedDomain (p : Sierra) (id : Nat) (wrapped : Bool) : Option TypedFlow.Cell := do
  let (lo, hi) ← boundedArgs p id wrapped
  arithmeticInterval lo hi wrapped <|> dataInterval lo hi wrapped

/-- A new interval has a domain for constants and movement, while the
ordinary arithmetic lookup rejects it on exactly the same declaration. -/
theorem dataInterval_dispatch {p : Sierra} {id : Nat} {lo hi : Int} {wrapped : Bool}
    {c : TypedFlow.Cell} (args : boundedArgs p id wrapped = some (lo, hi))
    (data : dataInterval lo hi wrapped = some c) :
    boundedDomain p id wrapped = some c ∧ bounded p id wrapped = none := by
  have valid := (dataInterval_iff lo hi wrapped).mp (by simp [data])
  have missing : arithmeticInterval lo hi wrapped = none := by
    rcases valid with h | ⟨rfl, rfl, _, _⟩
    · unfold Nonpositive at h
      have pos : ¬(0 < lo ∧ lo ≤ hi ∧ hi < PRIME) := by omega
      have carry : ¬(0 < hi.toNat ∧ hi.toNat < 2^128) := by omega
      have cross : ¬(-(2^127) ≤ lo ∧ lo < 0 ∧ 0 < hi ∧ hi < 2^127) := by omega
      simp only [arithmeticInterval, dite_eq_right pos, dite_eq_right carry, dite_eq_right cross]
      split <;> rfl
    · simp [arithmeticInterval]
  simp [boundedDomain, bounded, args, missing, data]

/-- Type parameters after the nominal struct or enum tag. -/
def members (d : Decl) (name : String) : Option (List Nat) := do
  guard (d.generic == name)
  let u :: args := d.args | none
  guard (u.getObjVal? "UserType").isOk
  args.mapM typeArg

private def variants (p : Sierra) (n : Nat) : Option (Nat × Nat) := do
  let [a, u] ← members (← p.types.lookup n) "Enum" | none
  guard ((members (← p.types.lookup u) "Struct") == some [] && p.typeSize u == some 0)
  return (a, u)

private def units (p : Sierra) (n : Nat) : Option Nat := do
  let (a, u) ← variants p n
  guard (a == u)
  return u

private def optionOf (p : Sierra) (get : Nat → Option Ty) (n : Nat) : Option Optional := do
  let (a, u) ← variants p n
  let t ← if a == u then some (Ty.mk (some u) []) else get a
  guard (a == u || !t.cells.isEmpty)
  let o ← optional? n u t
  guard (p.typeSize n == some o.ty.cells.length)
  return o

-- Bound depth and divide the expansion budget between members. Cycles and
-- repeated references to a large structure cannot force unbounded expansion.
private def decode (p : Sierra) : Nat → Nat → Nat → Option Ty
  | 0, _, _ => none
  | depth + 1, budget, n => do
    guard (budget > 0)
    let d ← p.types.lookup n
    let t : Ty ← match d.generic, d.args with
      | "felt252", [] => some (scalar .field)
      | "bytes31", [] => some (scalar (.word 248))
      | "ContractAddress", [] => some (scalar (.address .contract))
      | "ClassHash", [] => some (scalar (.address .classHash))
      | "StorageAddress", [] => do
        guard (storageId p == some n)
        return scalar (.address .storage)
      | "BoundedInt", _ => return scalar (← boundedDomain p n false)
      | "NonZero", [a] => do
        let id ← typeArg a
        if let some t := boundedDomain p id true then return scalar t
        if plainType p id "felt252" then return scalar .nonzero
        let b ← widths.find? fun b => plainType p id s!"u{b}"
        if h : 0 < b then return scalar (.divisor b h)
        else none
      | "RangeCheck", [] => some (scalar .rc)
      | "GasBuiltin", [] => some (scalar .gas)
      | "Enum", _ => do
        return (← optionOf p (decode p depth (budget - 1)) n).ty
      | "Struct", _ => do
        let ids ← members d "Struct"
        guard (ids.length ≤ budget)
        let ts ← ids.mapM (decode p depth (budget / ids.length))
        return .mk (some n) (ts.flatMap Ty.cells)
      -- A snapshot has exactly the cells and the domain of the snapshotted value.
      -- Arrays and other undecoded payloads stay refused.
      | "Snapshot", [a] => decode p depth (budget - 1) (← typeArg a)
      -- A box is one opaque address. Its contents are not tracked, but its
      -- drop and duplicate flags are those of a payload that must itself decode.
      | "Box", [a] => do
        let (drop, dup) := (← decode p depth (budget - 1) (← typeArg a)).flags
        return scalar (.handle (.box drop dup))
      | "Nullable", [a] => do
        let (drop, dup) := (← decode p depth (budget - 1) (← typeArg a)).flags
        return scalar (.handle (.nullable drop dup))
      | name, [] =>
        -- Builtin and system pointers move unchanged; nothing reads through them.
        if let some k := handleKind name then return scalar (.handle k)
        else return scalar (← integerCell name "")
      | _, _ => none
    guard (p.typeSize n == some t.cells.length)
    return t

/-- The concrete tag as its serialized limbs, independent of debug names. -/
def userId (d : Decl) : Option (List Nat) := do
  let u ← ((← d.args.head?).getObjVal? "UserType").toOption
  (u.getObjValAs? (List Nat) "id").toOption

-- Core integer layouts are nominal. A tuple or different struct with
-- the same cell sequence is not an operand of the wide arithmetic rules.
private def integerStruct (p : Sierra) (key : List Nat) (size : Nat) : Option Nat := do
  let limb ← uniqueType p "u128" typeArg []
  let [(n, d)] := p.types.filter fun (_, t) => t.generic == "Struct" && userId t == some key
    | none
  guard (members d "Struct" == some (List.replicate size limb) && p.typeSize n == some size)
  return n

/-- The unique nominal two-limb unsigned integer. -/
def pairId (p : Sierra) := integerStruct p
  [1436093362,3199161217,137809529,1090733744,1992983881,3635953396,3091818690,39726244] 2

private def quadId (p : Sierra) := integerStruct p
  [1158391078,2692734378,2558072099,912487349,3934671025,2351117406,1740169398,43022999] 4

private def divisorId (p : Sierra) : Option Nat := do
  uniqueType p "NonZero" typeArg [← pairId p] 2

/-- The product token never enters a function signature, aggregate or store. -/
def productToken (p : Sierra) : Option Nat := do
  discard <| uniqueType p "u128" typeArg []
  discard <| uniqueType p "RangeCheck" typeArg []
  uniqueType p "U128MulGuarantee" typeArg [] 4

/-- Exact nominal identities for the wide division shape. -/
def divisionIds (p : Sierra) : Option (Nat × Nat × Nat × Nat) := do
  return (← pairId p, ← quadId p, ← divisorId p, ← productToken p)

private def shapeTag :=
  [354708842,2745025232,3348699897,3513393562,1070792060,4068785707,1007145468,53544549]

private def tupleOf (p : Sierra) (fields : List Nat) : Option Nat := do
  let key := [1380714691,777545161,640624565,3564344830,2506258596,2515665124,462026948,49159723]
  let [(n,_)] := p.types.filter fun (_,d) =>
    userId d == some key && members d "Struct" == some fields | none
  guard (p.typeSize n == some fields.length)
  return n

/-- Resolve the nominal Shape declaration and all three of its payloads. Only the
certificates of named programs use it. Typing reads the declaration (`variantAt`). -/
def variantLayout (p : Sierra) : Option Variant := do
  let [(n,d)] := p.types.filter fun (_,t) => t.generic == "Enum" && userId t == some shapeTag | none
  let word ← uniqueType p "u32" typeArg []
  let pair ← tupleOf p [word,word]
  let unit ← tupleOf p []
  guard (members d "Enum" == some [word,pair,unit] && p.typeSize n == some 3)
  for i in [n,word,pair,unit] do
    guard (p.declared.lookup i == some [true,true,true,i == unit])
  return ⟨n,pair,unit,32⟩

/-- Read a three-way enum from its own declaration: a word, a pair of the same
word, and unit, for any unsigned width. The name plays no part. The enum keeps
its declared id in its type, and a second declaration of it is refused. -/
def variantAt (p : Sierra) (n : Nat) : Option Variant := do
  let d ← p.types.lookup n
  let [word,pair,unit] ← members d "Enum" | none
  let bits ← widths.find? fun b => uniqueType p s!"u{b}" typeArg [] == some word
  guard (tupleOf p [word,word] == some pair && tupleOf p [] == some unit && p.typeSize n == some 3)
  guard ((p.types.filter fun (_,t) => userId t == userId d && members t "Enum" == members d "Enum").length == 1)
  for i in [n,word,pair,unit] do
    guard (p.declared.lookup i == some [true,true,true,i == unit])
  return ⟨n,pair,unit,bits⟩

/-- Semantic type recovered from a declaration and checked against its actual layout. -/
def domain (p : Sierra) (n : Nat) : Option Ty :=
  if let some v := variantAt p n then some v.ty
  else decode p 64 4096 n <|> do
    guard (divisorId p == some n)
    return .divisor256 n

private def unaryId (d : Decl) : Option Nat := do
  let [a] := d.args | none
  typeArg a

private def structFields (p : Sierra) (d : Decl) : Option (Nat × List Ty) := do
  let n ← unaryId d
  let _ ← domain p n
  let ids ← members (← p.types.lookup n) "Struct"
  return (n, ← ids.mapM (domain p))

private def enumType (p : Sierra) (n : Nat) : Option Optional := do
  let o ← optionOf p (domain p) n
  guard ((← domain p n) == o.ty)
  return o

-- A flattened representation alone cannot distinguish a signed member
-- from an unsigned one. Check every nested Const against its declared type.
private def constTarget (p : Sierra) : Nat → Nat → Option Nat
  | 0, _ => none
  | depth + 1, c => do
    let cd ← p.types.lookup c
    guard (cd.generic == "Const")
    let arg :: values := cd.args | none
    let ty ← typeArg arg
    let d ← p.types.lookup ty
    let nested := fun a => typeArg a >>= constTarget p depth
    match d.generic, values with
    | "Struct", vs => guard ((← vs.mapM nested) == (← members d "Struct"))
    | "Enum", [index, payload] =>
      let i ← valueArg index
      guard ((i == 0 || i == 1) && (← nested payload) == (← units p ty))
    | "Enum", _ => none
    | "NonZero", [value] => guard ((← nested value) == (← unaryId d))
    | _, [v] => guard ((valueArg v).isSome)
    | _, _ => none
    return ty

-- Both copyable and droppable. For every domain without a handle this is the
-- previous test: no range-check token, gas token or zero padding cell.
private def unrestricted (t : Ty) : Bool := t.flags.1 && t.flags.2

private def layoutOf (p : Sierra) (n err : Nat) (t : Ty) : Option (Ty × Nat × Nat) := do
  guard (unrestricted t && p.typeSize n == some (1 + max 2 t.cells.length))
  let tuple ← p.types.lookup err
  let [panic, array] ← members tuple "Struct" | none
  guard (userId tuple == some
    [1380714691,777545161,640624565,3564344830,2506258596,2515665124,462026948,49159723])
  let marker ← p.types.lookup panic
  guard (userId marker == some
    [2208749170,1797821712,129214108,2539384922,764199911,1378060934,2080739472,23743629])
  guard (members marker "Struct" == some [] && p.typeSize panic == some 0)
  let a ← p.types.lookup array
  let field ← uniqueType p "felt252" typeArg []
  guard (a.generic == "Array" && unaryId a == some field)
  guard (p.typeSize array == some 2 && p.typeSize err == some 2)
  return (t, err, array)

/-- Structural result ABI, without inferring a source-language name. Require
the concrete Tuple and core::panics::Panic marker IDs. -/
def successLayout (p : Sierra) (n : Nat) : Option (Ty × Nat × Nat) := do
  let [ok, err] ← members (← p.types.lookup n) "Enum" | none
  let _ ← members (← p.types.lookup ok) "Struct"
  layoutOf p n err (← decode p 63 4095 ok)

/-- A unique direct range parameter retains its ordering relation. Never
flatten an arbitrary range within the generic struct decoder. -/
def orderedRange (p : Sierra) (id : Nat) : Option RangeKind := do
  let d ← p.types.lookup id
  let [t] ← d.args.mapM typeArg | none
  guard (d.generic == "IntRange" && uniqueType p "IntRange" typeArg [t] 2 == some id)
  if uniqueType p "u32" typeArg [] == some t then return .unsigned32
  guard (uniqueType p "i16" typeArg [] == some t)
  return .signed16

private def tupleMembers (p : Sierra) (n : Nat) : Option (List Nat) := do
  let d ← p.types.lookup n
  guard (userId d == some
    [1380714691,777545161,640624565,3564344830,2506258596,2515665124,462026948,49159723])
  members d "Struct"

/-- Only the exact successful return triple may contain a range. -/
def rangeTuple (p : Sierra) (n : Nat) : Option (Nat × RangeKind × Nat) := do
  let [r,f,u] ← tupleMembers p n | none
  guard (uniqueType p "felt252" typeArg [] == some f && tupleMembers p u == some [] &&
    p.typeSize u == some 0 && p.typeSize n == some 3)
  return (r,← orderedRange p r,u)

/-- Exact range-loop panic declaration and return size. This is separate
from ordinary result inference and admits no unguarded rule. -/
def rangeResult (p : Sierra) (n : Nat) : Option (Ty × Nat × Nat) := do
  let d ← p.types.lookup n
  let [ok,err] ← members d "Enum" | none
  let (_,k,_) ← rangeTuple p ok
  let key ← userId d
  guard (key == match k with
    | .signed16 => [3796236220,3820740332,4154342785,1368365222,3271928337,1830632998,1838777263,19437581]
    | .unsigned32 => [1080696532,3637502447,2378139006,3253402504,3587377050,2729681282,1234540564,51208243])
  layoutOf p n err (.mk (some ok) [k.cell,k.cell,.field])

/-- Only function results and their stores can use the success postcondition.
Ordinary domains, including nested parameters and copy operations, are unchanged. -/
def resultDomain (p : Sierra) (n : Nat) : Option Ty :=
  domain p n <|> (successLayout p n).map fun (t, _, _) => successTy n t

private def canonical : TypedFlow.Cell → Int → Bool
  | .carry hi _, k => 0 ≤ k && k ≤ hi
  | .nonzeroCarry hi _, k => 0 < k && k ≤ hi
  | .nonpositive lo hi nz _, k => lo ≤ k && k ≤ hi && (!nz || k != 0)
  | .word bits, k => 0 ≤ k && k < 2 ^ bits
  | .signed bits, k => -signedBound bits ≤ k && k < signedBound bits
  | .address .storage, _ => false
  | .address _, k => 0 ≤ k && k < 2 ^ 251
  | .divisor bits _, k => 0 < k && k < 2 ^ bits
  | .positive lo hi _ _, k => lo ≤ k && k ≤ hi
  | .crossing lo hi _ nz, k => lo ≤ k && k ≤ hi && (!nz || k != 0)
  | .bit, k => k == 0 || k == 1
  | .rc, _ | .gas, _ | .zero, _ | .hole, _ | .handle _, _ => false
  | .field, _ => true
  | .nonzero, k => Felt.ofInt k != 0

/-- For both new domains the signed literal guard accepts exactly the source
integers, and cell membership accepts exactly their field encodings. -/
theorem dataInterval_exact {lo hi : Int} {wrapped : Bool} {c : TypedFlow.Cell}
    (hc : dataInterval lo hi wrapped = some c) :
    (∀ z, canonical c z = true ↔ lo ≤ z ∧ z ≤ hi ∧ (wrapped = true → z ≠ 0)) ∧
    (∀ x, c.ok x ↔ ∃ z, canonical c z = true ∧ x = Felt.ofInt z) := by
  unfold dataInterval at hc
  split at hc
  next valid =>
    cases hc
    constructor
    · intro z
      cases wrapped <;> simp [canonical, and_assoc]
    · intro x
      rw [nonpositive_iff]
      cases wrapped <;> simp [canonical, and_assoc]
  split at hc
  next valid =>
    cases hc
    obtain ⟨rfl, rfl, pos, small⟩ := valid
    constructor
    · intro z
      simp only [canonical, Bool.and_eq_true, decide_eq_true_eq, true_implies]
      omega
    · intro x
      rw [nonzeroCarry_iff]
      simp [canonical, and_assoc]
  contradiction

private def constant (p : Sierra) (id : Nat) : Option (Ty × List Int) := do
  let t ← domain p (← constTarget p 8 id)
  guard (unrestricted t)
  let ks ← p.constCells 8 id
  guard (t.cells.length == ks.length && (t.cells.zip ks).all fun (c,k) => canonical c k)
  guard (decide (t.Valid (ks.map Felt.ofInt)))
  return (t, ks)

private def constType (p : Sierra) (d : Decl) (values : List Int) : Option Ty := do
  guard (d.generic == "const_as_immediate")
  let (t, raw) ← constant p (← unaryId d)
  guard (raw == values)
  return t

/-- Unique nominal guarantee accepted by the four-word verifier. -/
def wordToken (p : Sierra) := uniqueType p "BoundedIntGuarantee" valueArg [0, 2^32 - 1]

/-- The single nominal tuple presently supported as a one-cell local.
This does not give uninitialized storage an ordinary argument domain. -/
def fieldLocal (p : Sierra) (id : Nat) : Option Nat := do
  let field ← uniqueType p "felt252" typeArg []
  let t ← p.types.lookup id
  guard (userId t == some
    [1380714691,777545161,640624565,3564344830,2506258596,2515665124,462026948,49159723] &&
    members t "Struct" == some [field] && domain p id == some (.mk (some id) [.field]))
  uniqueType p "Uninitialized" typeArg [id]

/-- The slot of a unique `Uninitialized<T>` declaration, for any `T` with a nonempty
semantic domain. This is never a domain: a slot cannot be a parameter, a return
value or a field, and only `store_local<T>` and `drop` accept it. -/
def slotType (p : Sierra) (n : Nat) : Option (Ty × Ty) := do
  let d ← p.types.lookup n
  let [id] ← d.args.mapM typeArg | none
  guard (d.generic == "Uninitialized")
  let t ← domain p id
  let size := t.cells.length
  guard (0 < size && t.readable && uniqueType p "Uninitialized" typeArg [id] size == some n)
  return (slot n size, t)

/-- Infer storage, drop, copy and size from semantic domains and result layouts.
Linear tokens stay linear inside aggregates. Const is a type-level value. -/
def properties (p : Sierra) (n : Nat) : Option (List Bool) := do
  let d ← p.types.lookup n
  if d.generic == "Const" then
    discard <| constant p n
    return [false,false,false,false]
  if d.generic == "Uninitialized" then
    discard <| slotType p n
    return [false,true,false,false]
  if let some flags := MeteredLayout.arrayProperties p n then return flags
  -- A snapshot can always be copied and dropped, whatever the snapshotted value.
  if d.generic == "Snapshot" then
    let t ← domain p n
    return [true, true, true, t.cells.isEmpty]
  if let some t := domain p n then return [true, t.flags.1, t.flags.2, t.cells.isEmpty]
  if (orderedRange p n).isSome || (rangeTuple p n).isSome then return [true,true,true,false]
  if wordToken p == some n || productToken p == some n then return [true, false, false, false]
  -- These declarations describe the ABI without admitting any array values.
  guard (p.funcs.any fun f => f.rets.any fun r =>
    (successLayout p r <|> rangeResult p r).any fun (_, err, array) => n == r || n == err || n == array)
  return [true, true, false, false]

/-- Null type info allows inference, never an exemption from inference. -/
def propertiesMatch (p : Sierra) (n : Nat) : Bool :=
  (properties p n).any fun flags => (p.declared.lookup n).all (· == flags)

/-- Unique linear, one-cell gas declaration under the available-gas profile. -/
def gasId (p : Sierra) : Option Nat := do
  let id ← uniqueType p "GasBuiltin" typeArg []
  guard (domain p id == some (scalar .gas) && propertiesMatch p id)
  return id

private def gasSignature (p : Sierra) (d : Decl) : Bool :=
  d.args.isEmpty && ["GasBuiltin", "u128"].all fun ty =>
    p.types.any fun (id, t) => t.generic == ty && plainType p id ty && p.typeSize id == some 1

private def immediateType (p : Sierra) (d : Decl) (k : Int) : Option Ty := do
  if d.generic == "const_as_immediate" then return ← constType p d [k]
  guard (d.args.mapM valueArg == some [k])
  if d.generic == "felt252_const" then return scalar .field
  if d.generic == "bytes31_const" then return scalar (.word 248)
  if let some a := addressKind p d.generic "_const" then return scalar (.address a)
  return scalar (← integerCell d.generic "_const")

private def declaredWidth (d : Decl) (prefixName suffix : String) (small := false) : Option Nat := do
  guard d.args.isEmpty
  widths.find? fun b => (!small || b < 128) && d.generic == s!"{prefixName}{b}_{suffix}"

-- A width-dependent rule must match the actual implementation limit
-- and discharge its own arithmetic side condition before specialization.
private def widthRule (d : Decl) (suffix : String) (limit : Nat) (sem : Nat → Sierra.LibfuncSem)
    (valid : Nat → Prop) [DecidablePred valid]
    (rule : ∀ b, valid b → Rule (fun _ => sem (2 ^ b))) :
    Option (Rule (fun _ => sem limit)) := do
  let b ← declaredWidth d "u" suffix
  guard (b < 128 || suffix == "overflowing_sub")
  if h : 2 ^ b = limit ∧ valid b then return h.1 ▸ rule b h.2
  else none

private def zeroRule (d : Decl) : Option (Rule (fun _ => Sierra.felt252IsZero)) := do
  guard d.args.isEmpty
  if d.generic == "felt252_is_zero" then
    return zero .field .nonzero fun _ _ hx e => hx (congrArg Fin.val e)
  let b ← widths.find? fun b => d.generic == s!"u{b}_is_zero"
  if h : 0 < b then
    return zero (.word b) (.divisor b h) fun _ hx nz => ⟨Nat.pos_of_ne_zero nz, hx⟩
  else none

-- The nominal id of core::bool. The user-facing
-- debug name is deliberately ignored, as it is not part of the relation.
private def booleanId (p : Sierra) (d : Decl) (name : String) : Option Nat := do
  guard (d.generic == name && d.args.isEmpty)
  let key := [813480306,3301943960,3129481326,2959812592,2420049613,1538456759,1268401617,52989273]
  let (n, _) ← p.types.find? fun (_, t) => t.generic == "Enum" && userId t == some key
  let _ ← units p n
  let _ ← domain p n
  return n

private def noTracking : Rule (fun _ => Sierra.passthrough) :=
  single _ [] [] (fun _ => []) Sierra.passthrough_det fun _ h => by
    cases h
    exact ⟨.nil, trivial, rfl, rfl⟩

private def fieldName : CellOp → String
  | .add => "felt252_add"
  | .sub => "felt252_sub"
  | .mul => "felt252_mul"
  | .div => "felt252_div"

-- A fixed rule may be used only at the exact, argument-free declaration.
private def plain {α : Type} (d : Decl) (name : String) (r : α) : Option α :=
  if d.args.isEmpty && d.generic == name then some r else none

private def unsignedWidth (p : Sierra) (id : Nat) : Option Nat := do
  let bits ← widths.find? fun b => plainType p id s!"u{b}"
  guard ((← uniqueType p s!"u{bits}" typeArg []) == id)
  return bits

-- Check both nominal bounds against the inferred ordinary interval.
-- These unwrapped declarations are distinct from their NonZero wrappers.
private def plainInterval (p : Sierra) (lo hi : Int) (cell : TypedFlow.Cell) : Option Nat := do
  let n ← uniqueType p "BoundedInt" valueArg [lo,hi]
  guard (bounded p n false == some cell && propertiesMatch p n)
  return n

private def endpoint16 (p : Sierra) (d : Decl) (k : Int) :
    Option (Rule (fun _ => Sierra.boundedTrim k)) := do
  let word ← uniqueType p "u16" typeArg []
  guard (d.args.mapM typeArg == some [word] && propertiesMatch p word)
  if d.generic == "bounded_int_trim_min" then
    discard <| plainInterval p 1 (2^16-1) positive16
    if h : k = 0 then return h.symm ▸ trimMin16
    else none
  else
    guard (d.generic == "bounded_int_trim_max")
    discard <| plainInterval p 0 (2^16-2) belowMax16
    if h : k = 2^16-1 then return h.symm ▸ trimMax16
    else none

-- Data-only intervals do not participate in general arithmetic dispatch.
-- The signed rules below independently recover each exact input and output.
private def exactInterval (p : Sierra) (lo hi : Int) (cell : TypedFlow.Cell) : Option Nat := do
  let n ← uniqueType p "BoundedInt" valueArg [lo,hi]
  guard (domain p n == some (scalar cell) && propertiesMatch p n)
  return n

private def exactPrimitive (p : Sierra) (name : String) (cell : TypedFlow.Cell) : Option Nat := do
  let n ← uniqueType p name typeArg []
  guard (domain p n == some (scalar cell) && propertiesMatch p n)
  return n

private def trimmedInterval (p : Sierra) (bits : Nat)
    (fit : 2 ≤ signedBound bits ∧ signedBound bits ≤ 2^127) : Option Nat :=
  plainInterval p (1-signedBound bits) (signedBound bits-1) (trimmedSigned bits fit)

private def signedTrimAt (p : Sierra) (d : Decl) (k : Int) (bits : Nat)
    (fit : 2 ≤ signedBound bits ∧ signedBound bits ≤ 2^127) :
    Option (Rule (fun _ => Sierra.boundedTrim k)) := do
  let x ← exactPrimitive p s!"i{bits}" (.signed bits)
  guard (d.generic == "bounded_int_trim_min" && d.args.mapM typeArg == some [x])
  discard <| trimmedInterval p bits fit
  if h : k = -signedBound bits then return h.symm ▸ trimSigned bits fit
  else none

private def splitSignedAt (p : Sierra) (d : Decl) (k : Int) (bits : Nat) (fit : SignedWidth bits) :
    Option (Rule (fun _ => Sierra.constrainInt k)) := do
  let [t,b] := d.args | none
  let word ← exactPrimitive p s!"i{bits}" (.signed bits)
  discard <| exactPrimitive p "RangeCheck" .rc
  guard (d.generic == "bounded_int_constrain" && typeArg t == some word && valueArg b == some 0)
  discard <| exactInterval p (-signedBound bits) (-1) (signedNegative bits fit)
  discard <| plainInterval p 0 (signedBound bits-1) (signedNonnegative bits fit)
  if h : k = 0 then return h.symm ▸ splitSigned bits fit
  else none

private def signedMul (p : Sierra) (d : Decl) :
    Option (Rule (fun _ => Sierra.felt252BinOp (· * ·))) := do
  let [x,y] ← d.args.mapM typeArg | none
  guard (d.generic == "bounded_int_mul" && exactInterval p (-1) (-1) minusOne == some y)
  if trimmedInterval p 64 (by decide) == some x then return negateTrimmed 64 (by decide)
  if trimmedInterval p 8 (by decide) == some x then
    return negateTrimmed 8 (by decide)
  if exactInterval p (-128) (-1) (signedNegative 8 (by decide)) == some x then
    discard <| plainInterval p 1 128 magnitude8
    return negateNegative 8 (by decide)
  if exactInterval p (-(2^127)) (-1) (signedNegative 128 (by decide)) == some x then
    discard <| plainInterval p 1 (2^127) (signedMagnitude 128 (by decide))
    return negateNegative 128 (by decide)
  if plainInterval p 0 (2^127) (.carry (2^127) (by decide)) == some x then
    discard <| exactInterval p (-(2^127)) 0 (negativeCarry (2^127) (by decide))
    return negateCarry (2^127) (by decide)
  if plainInterval p 0 128 (.carry 128 (by decide)) == some x then
    discard <| exactInterval p (-128) 0 (negativeCarry 128 (by decide))
    return negateCarry 128 (by decide)
  guard (plainInterval p 0 126 (.carry 126 (by decide)) == some x)
  discard <| exactInterval p (-126) 0 (negativeCarry 126 (by decide))
  return negateCarry 126 (by decide)

private def restore8 (p : Sierra) (src dst : Nat) :
    Option (Rule (fun _ => Sierra.passthrough)) := do
  guard (exactPrimitive p "i8" (.signed 8) == some dst)
  if trimmedInterval p 8 (by decide) == some src then
    return restoreTrimmed 8 (by decide)
  if exactInterval p (-128) 0 (negativeCarry 128 (by decide)) == some src then
    return restoreNegative 8 128 (by decide)
  if exactInterval p (-126) 0 (negativeCarry 126 (by decide)) == some src then
    return restoreNegative 8 126 (by decide)
  if plainInterval p 0 127 nonnegative8 == some src then return restoreCarry 8 127 (by decide)
  guard (plainInterval p 0 126 (.carry 126 (by decide)) == some src)
  return restoreCarry 8 126 (by decide)

-- A positive signed result must be strictly smaller than 2^127. A
-- negative result may attain magnitude 2^127, including the minimum.
private def restore128 (p : Sierra) (src dst : Nat) :
    Option (Rule (fun _ => Sierra.passthrough)) := do
  guard (exactPrimitive p "i128" (.signed 128) == some dst)
  if plainInterval p 0 (2^127-1) (signedNonnegative 128 (by decide)) == some src then
    return restoreCarry 128 (2^127-1) (by decide)
  guard (exactInterval p (-(2^127)) 0 (negativeCarry (2^127) (by decide)) == some src)
  return restoreNegative 128 (2^127) (by decide)

private def magnitudeCast (p : Sierra) (x y src dst : Nat) :
    Option (Rule (fun _ => Sierra.downcast src dst)) := do
  guard (exactPrimitive p "u128" (.word 128) == some x)
  discard <| exactPrimitive p "RangeCheck" .rc
  if h : src = 2^128 ∧ dst = 2^127 then
    guard (plainInterval p 0 (2^127-1) (signedNonnegative 128 (by decide)) == some y)
    let rule : Rule (fun _ => Sierra.downcast (2^128) (2^127)) := narrowCarry (2^127-1) (by decide)
    return h.1.symm ▸ h.2.symm ▸ rule
  if h : src = 2^128 ∧ dst = 2^127+1 then
    guard (plainInterval p 0 (2^127) (.carry (2^127) (by decide)) == some y)
    return h.1.symm ▸ h.2.symm ▸ narrowCarry (2^127) (by decide)
  else none

private def signedDiv8 (p : Sierra) (d : Decl) (n limit : Nat) :
    Option (Rule (fun _ => Sierra.rangedDivmod n limit)) := do
  discard <| exactPrimitive p "RangeCheck" .rc
  let base ← plainInterval p 0 127 nonnegative8
  let wrapped ← uniqueType p "NonZero" typeArg [base]
  guard (propertiesMatch p wrapped && domain p wrapped == some (scalar divisor8))
  discard <| plainInterval p 0 126 (.carry 126 (by decide))
  if h : n = 129 ∧ limit = 128 then
    let input ← plainInterval p 1 128 magnitude8
    guard (d.args.mapM typeArg == some [input,base])
    discard <| plainInterval p 0 128 (.carry 128 (by decide))
    return h.1.symm ▸ h.2.symm ▸ divideMagnitude8
  if h : n = 128 ∧ limit = 128 then
    guard (d.args.mapM typeArg == some [base,base])
    return h.1.symm ▸ h.2.symm ▸ divideNonnegative8
  else none

/-- Rules for one named combination of declarations each. -/
private def exactRule (p : Sierra) (d : Decl) : (op : Impl) → Option (Rule op.sem)
  | .feltBinOp .add => do
    if d.generic != "bounded_int_add" then return ← plain d (fieldName .add) (binary .add)
    let [left, right] ← d.args.mapM typeArg | none
    let some (.carry a ha) := bounded p left false | none
    if let some (.positive 1 1 _ false) := bounded p right false then
      discard <| uniqueType p "BoundedInt" valueArg [1, (a+1 : Nat)]
      if h : a+1 < 2^128 then return incrementCarry a ha h
      else none
    let some (.carry b hb) := bounded p right false | none
    discard <| uniqueType p "BoundedInt" valueArg [0, (a + b : Nat)]
    if h : 0 < a + b ∧ a + b < 2^128 then return addCarries a b ha hb h
    else none
  | .feltBinOp .sub => do
    if d.generic != "bounded_int_sub" then return ← plain d (fieldName .sub) (binary .sub)
    let left ← plainInterval p 1 (2^16-1) positive16
    let one ← plainInterval p 1 1 (.positive 1 1 (by decide) false)
    guard (d.args.mapM typeArg == some [left,one])
    discard <| plainInterval p 0 (2^16-2) belowMax16
    return decrement16
  | .feltBinOp .mul => do
    if d.generic == "bounded_int_mul" then return ← signedMul p d
    plain d (fieldName .mul) (binary .mul)
  | .feltDiv => plain d (fieldName .div) fieldDivision
  | .feltOpConst op k => do
    guard (d.generic == fieldName op ++ "_const" && d.args.mapM valueArg == some [k])
    if safe : op = .div → Felt.ofInt k ≠ 0 then return fieldImmediate op k safe
    else none
  | .feltIsZero => do
    if d.generic != "bounded_int_is_zero" then return ← zeroRule d
    let some (.crossing lo hi valid true) := bounded p (← unaryId d) true | none
    return zero (.crossing lo hi valid false) (.crossing lo hi valid true) fun _ h nz =>
      ⟨h.1, h.2.1, fun _ => nz⟩
  | .trim k => do
    if (unaryId d).any (fun id => plainType p id "i8") then
      return ← signedTrimAt p d k 8 (by decide)
    if (unaryId d).any (fun id => plainType p id "i64") then
      return ← signedTrimAt p d k 64 (by decide)
    if (unaryId d).any (fun id => plainType p id "u16") then return ← endpoint16 p d k
    guard (d.generic == "bounded_int_trim_max" &&
      d.args.mapM typeArg == some [← uniqueType p "u128" typeArg []])
    discard <| uniqueType p "BoundedInt" valueArg [0,2^128-2]
    if h : k = 2^128-1 then return h.symm ▸ trimMaximum
    else none
  | .doubleIsZero => do
    plain d "u256_is_zero" (zeroPair (← pairId p) (← divisorId p))
  | .doubleRoot => do
    discard <| uniqueType p "RangeCheck" typeArg []
    plain d "u256_sqrt" (rootPair (← pairId p))
  | .verifyMul => do
    plain d "u128_mul_guarantee_verify" (consumeProduct (← productToken p))
  | .verifyU32 => do
    guard (d.generic == "bounded_int_guarantee_verify" && d.args.mapM valueArg == some [0, 2^32 - 1])
    return consumeWord (← wordToken p)
  | .boolNot => do return TypedFlow.negate (← booleanId p d "bool_not_impl")
  | .boolBinary op => do
    let tag := match op with | .conj => "and" | .disj => "or" | .xor => "xor"
    return TypedFlow.combine (← booleanId p d s!"bool_{tag}_impl") op
  | .rename => do
    guard (d.generic == "rename")
    return forward (← domain p (← unaryId d))
  | .storeTemp => do
    guard (d.generic == "store_temp")
    return forward (← resultDomain p (← unaryId d))
  | .jump => plain d "jump" skip
  | .branchAlign _ => plain d "branch_align" skip
  | .passthrough => do
    if d.generic == "upcast" then
      let [src, dst] ← d.args.mapM typeArg | none
      if let some a := unsignedWidth p src then
        let b ← unsignedWidth p dst
        if h : a < b then
          return TypedFlow.coerce (.word a) (.word b) fun _ hx =>
            Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt h))
        else none
      if plainType p dst "i128" then return ← restore128 p src dst
      if plainType p dst "i64" then
        guard (exactPrimitive p "i64" (.signed 64) == some dst &&
          trimmedInterval p 64 (by decide) == some src)
        return restoreTrimmed 64 (by decide)
      if plainType p dst "i8" then return ← restore8 p src dst
      if plainType p dst "u8" then
        guard ((← uniqueType p "u8" typeArg []) == dst && propertiesMatch p dst)
        guard ((← plainInterval p 0 255 (.carry 255 (by decide))) == src)
        return carryToByte
      if plainType p dst "u16" then
        guard ((← uniqueType p "u16" typeArg []) == dst && propertiesMatch p dst)
        if plainInterval p 1 (2^16-1) positive16 == some src then return positiveTo16
        guard ((← plainInterval p 0 (2^16-2) belowMax16) == src)
        return belowMaxTo16
      if plainType p dst "u128" then
        guard ((← uniqueType p "u128" typeArg []) == dst)
        if let some (.positive 1 hi valid false) := bounded p src false then
          if h : hi < 2^128 then
            return TypedFlow.coerce (.positive 1 hi valid false) (.word 128) fun x hx => by
              change 1 ≤ (x.val : Int) ∧ (x.val : Int) ≤ hi at hx
              change x.val < 2^128
              omega
          else none
        let some (.carry hi h) := bounded p src false | none
        return TypedFlow.coerce (.carry hi h) (.word 128) fun _ hx => Nat.lt_of_le_of_lt hx h.2
      guard ((← uniqueType p "felt252" typeArg []) == dst)
      return TypedFlow.coerce (← bounded p src false) .field fun _ _ => trivial
    let wrap := d.generic == "bounded_int_wrap_non_zero"
    if wrap || d.generic == "unwrap_non_zero" then
      let id ← unaryId d
      if let some (.positive lo hi valid true) := bounded p id true then
        return TypedFlow.coerce (.positive lo hi valid (!wrap)) (.positive lo hi valid wrap) fun _ h => h
      guard (!wrap)
      if let some (.crossing lo hi valid true) := bounded p id true then
        return TypedFlow.coerce (.crossing lo hi valid true) (.crossing lo hi valid false)
          fun _ h => ⟨h.1, h.2.1, by simp⟩
      let t ← domain p id
      guard t.tag.isNone
      match t.cells with
      | [.field] => return TypedFlow.coerce .nonzero .field fun _ _ => trivial
      | [.word b] =>
        if h : 0 < b then
          return TypedFlow.coerce (.divisor b h) (.word b) fun x hx =>
            (show 0 < x.val ∧ x.val < 2 ^ b from hx).2
        else none
      | _ => none
    else
      guard d.args.isEmpty
      if d.generic == "disable_ap_tracking" then return noTracking
      if d.generic == "bool_to_felt252" then return bitToField (← booleanId p d "bool_to_felt252")
      if d.generic == "storage_address_to_felt252" then
        discard <| storageId p
        discard <| uniqueType p "felt252" typeArg []
        return TypedFlow.coerce (.address .storage) .field fun _ _ => trivial
      if let some a := addressKind p d.generic "_to_felt252" then
        return TypedFlow.coerce (.address a) .field fun _ _ => trivial
      if d.generic == "bytes31_to_felt252" then return TypedFlow.coerce (.word 248) .field fun _ _ => trivial
      let a ← integerCell d.generic "_to_felt252"
      return TypedFlow.coerce a .field fun _ _ => trivial
  | .wideInterval n => do
    guard d.args.isEmpty
    if d.generic == "bytes31_try_from_felt252" then
      if h : 2^248 = n then return h ▸ checkedWord 248 3
      else none
    if d.generic == "storage_address_try_from_felt252" then
      discard <| storageId p
      discard <| uniqueType p "felt252" typeArg []
      discard <| uniqueType p "RangeCheck" typeArg []
      if h : 2^251 = n then return h ▸ checkedAddress .storage
      else none
    let a ← addressKind p d.generic "_try_from_felt252"
    if h : 2^251 = n then return h ▸ checkedAddress a
    else none
  | .revokeAp => plain d "revoke_ap_tracking" noTracking
  | .redepositGas k => do
    guard (d.generic == "redeposit_gas" && d.args.isEmpty)
    discard <| gasId p
    -- A positive credit needs headroom beyond the ordinary gas input type.
    if h : k = 0 then return h.symm ▸ MathRedeposit.unchanged
    else none
  | .unspentGas k => do
    guard (d.generic == "get_unspent_gas" && gasSignature p d)
    if safe : k + 2^64 ≤ 2^128 then return unspent k safe
    else none
  | .dup => do
    if d.generic == "get_available_gas" then
      guard (gasSignature p d)
      return availableGas
    guard (d.generic == "dup" || d.generic == "snapshot_take")
    let t ← domain p (← unaryId d)
    guard (unrestricted t)
    return TypedFlow.copy t
  | .drop => do
    guard (d.generic == "drop")
    let t ← domain p (← unaryId d)
    guard (unrestricted t)
    return TypedFlow.erase t
  | .const k => do
    let t ← immediateType p d k
    guard (canonical (← t.cells.head?) k)
    if h : t.Valid [Felt.ofInt k] then return literal t k h
    else none
  | .constCells ks => do
    let t ← constType p d ks
    if h : t.Valid (ks.map Felt.ofInt) then return aggregate t ks h
    else none
  | .structConstruct => do
    guard (d.generic == "struct_construct")
    let (n, ts) ← structFields p d
    return pack n ts
  | .structDeconstruct sizes => do
    let (n, ts) ← structFields p d
    guard (d.generic == "struct_deconstruct" ||
      (d.generic == "struct_snapshot_deconstruct" && ts.all unrestricted))
    if h : ts.map (·.cells.length) = sizes ∧ ts.all Ty.flat then return h.1 ▸ unpack n ts h.2
    else none
  | .enumInit k pad => do
    let [a, i] := d.args | none
    guard (d.generic == "enum_init")
    let n ← typeArg a
    if let some v := variantAt p n then return ← v.initRule (← valueArg i) k pad
    guard (valueArg i == some k)
    if let some o := enumType p n then return ← o.initRule k pad
    let (t, _, _) ← successLayout p n
    if h : k = 0 ∧ pad = 2 - t.cells.length then
      return (by rw [h.1, h.2]; exact initSuccess n t)
    else none
  | .enumMatchN 2 [1,2,0] _ => do
    guard (d.generic == "enum_match")
    return (← variantAt p (← unaryId d)).choose
  | .enumV2 false [1,2,0] _ => do
    guard (d.generic == "enum_match_v2")
    return (← variantAt p (← unaryId d)).choose
  | .enumMatch n l r => do
    guard (d.generic == "enum_match" || d.generic == "enum_snapshot_match")
    (← enumType p (← unaryId d)).matchRule n l r
  | .enumV2 false [l, r] _ => do
    guard (d.generic == "enum_match_v2")
    (← enumType p (← unaryId d)).matchRule (max l r) l r
  | .eq => do
    guard d.args.isEmpty
    return same (← integerCell d.generic "_eq")
  | .smallAdd n => widthRule d "overflowing_add" n Sierra.uintOverflowingAdd
      (fun b => 2 ^ b ≤ PRIME) TypedFlow.add
  | .u128Add => plain d "u128_overflowing_add" (TypedFlow.add 128 (by decide))
  | .sub n => widthRule d "overflowing_sub" n Sierra.uintOverflowingSub
      (fun b => 2 ^ b ≤ PRIME) TypedFlow.sub
  | .boundedDiv n limit => do
    guard (d.generic == "bounded_int_div_rem" && !p.compactDivisions)
    if limit == 128 then return ← signedDiv8 p d n limit
    let rc ← uniqueType p "RangeCheck" typeArg []
    let input ← uniqueType p "u16" typeArg []
    let divisor ← plainInterval p 256 256 (.positive 256 256 (by decide) false)
    let wrapped ← uniqueType p "NonZero" typeArg [divisor]
    guard (d.args.mapM typeArg == some [input,divisor] &&
      [rc,input,wrapped].all (propertiesMatch p) &&
      domain p wrapped == some (scalar (.positive 256 256 (by decide) true)))
    discard <| plainInterval p 0 255 (.carry 255 (by decide))
    if h : n = 65536 ∧ limit = 257 then return h.1.symm ▸ h.2.symm ▸ divideBytes
    else none
  | .divmod n => widthRule d "safe_divmod" n Sierra.uintSafeDivmod
      (fun b => 0 < b) divide
  | .uint128Divmod => plain d "u128_safe_divmod" divide128
  | .wideMul n => widthRule d "wide_mul" n Sierra.uintWideMul
      (fun b => 2 ^ b * 2 ^ b ≤ PRIME) wide
  | .uintSqrt => do
    let b ← declaredWidth d "u" "sqrt"
    if h : 2 ^ b ≤ 2 ^ 128 ∧ 2 ^ b ≤ 2 ^ rootBits b * 2 ^ rootBits b then return squareRoot b h
    else none
  | .downcastNonnegative limit => do
    let x ← exactPrimitive p "i64" (.signed 64)
    let y ← exactPrimitive p "u64" (.word 64)
    discard <| exactPrimitive p "RangeCheck" .rc
    guard (d.generic == "downcast" && d.args.mapM typeArg == some [x,y])
    if h : limit = ((2^64 : Nat) : Int) then
      return h.symm ▸ narrowSignedToWord 64 64 (by decide)
    else none
  | .downcastBoth lo hi => do
    let x ← exactPrimitive p "i16" (.signed 16)
    let y ← exactPrimitive p "i8" (.signed 8)
    discard <| exactPrimitive p "RangeCheck" .rc
    guard (d.generic == "downcast" && d.args.mapM typeArg == some [x,y])
    if h : lo = -128 ∧ hi = 128 then return h.1.symm ▸ h.2.symm ▸ narrowSigned8
    else none
  | .constrainInt k => do
    let t ← d.args.head? >>= typeArg
    if plainType p t "i128" then return ← splitSignedAt p d k 128 (by decide)
    splitSignedAt p d k 8 (by decide)
  | .downcast src dst => do
    guard (d.generic == "downcast")
    let [x, y] ← d.args.mapM typeArg | none
    if (p.types.lookup y).any (·.generic == "BoundedInt") then
      return ← magnitudeCast p x y src dst
    let a ← widths.find? fun b => plainType p x s!"u{b}"
    let b ← widths.find? fun b => plainType p y s!"u{b}"
    if h : 2^a = src ∧ 2^b = dst then return h.1 ▸ h.2 ▸ downcastWord a b
    else none
  | .narrowInterval 0 len => do
    let b ← declaredWidth d "u" "try_from_felt252" (small := true)
    if h : 2 ^ b = len ∧ narrowUses len = 2 then
      return by
        change Rule (fun _ => Sierra.intoInterval 0 len (narrowUses len) 3)
        rw [h.2, ← h.1]
        exact checkedWord b
    else none
  | .intDiff n => do
    let b ← declaredWidth d "i" "diff"
    if h : 2 ^ b = n ∧ ((2 ^ b : Nat) : Int) = 2 * signedBound b then
      return h.1 ▸ signedDifference b h.2
    else none
  | .signedOverflow minus half _ => do
    let op := if minus then "sub" else "add"
    let b ← declaredWidth d "i" s!"overflowing_{op}_impl"
    if h : signedBound b = half ∧ signedBound b ≤ 2 ^ 128 then
      return h.1 ▸ signedArith b minus h.2
    else none
  | .intWideMul => do
    let b ← declaredWidth d "i" "wide_mul" (small := true)
    if h : signedBound b * signedBound b < signedBound (b + b) ∧ signedBound (b + b) ≤ 2 ^ 128 then
      return signedWide b h
    else none
  | .narrowInterval shift len => do
    let b ← declaredWidth d "i" "try_from_felt252"
    if h : 2 ^ (b - 1) = shift ∧ 2 ^ b = len ∧ 2 ^ b = 2 * 2 ^ (b - 1) ∧ 2 ^ b ≤ 2 ^ 128 then
      return h.1 ▸ h.2.1 ▸ checkedSigned b _ h.2.2
    else none
  | .uint128sFromFelt => plain d "u128s_from_felt252" splitWords
  | _ => none

/-! ## Interval rules

These rules read the integer range of every operand and every result from its own
declaration. They apply to any ranges for which the inclusion between them is
decided to hold, and otherwise return nothing. -/

/-- A unique one-cell declaration and the integers that its cell encodes. -/
private structure Scalar where
  cell : TypedFlow.Cell
  span : Span
  same : cell.span = some span

private def scalarAt (p : Sierra) (id : Nat) : Option Scalar := do
  let d ← p.types.lookup id
  let unique ← if d.generic == "BoundedInt" then uniqueType p d.generic valueArg (← d.args.mapM valueArg)
    else uniqueType p d.generic typeArg (← d.args.mapM typeArg)
  guard (unique == id && propertiesMatch p id)
  let t ← domain p id
  let [c] := t.cells | none
  guard (t == scalar c)
  match h : c.span with
  | some s => return ⟨c, s, h⟩
  | none => none

private def intervalAt (p : Sierra) (lo hi : Int) : Option Scalar := do
  scalarAt p (← uniqueType p "BoundedInt" valueArg [lo, hi])

private def wrappedAt (p : Sierra) (id : Nat) : Option Scalar := do
  scalarAt p (← uniqueType p "NonZero" typeArg [id])

private def combineAt (p : Sierra) (d : Decl) (op : SpanOp) :
    Option (Rule (fun _ => Sierra.felt252BinOp op.field)) := do
  let name := match op with | .add => "add" | .sub => "sub" | .mul => "mul"
  let [x, y] ← d.args.mapM typeArg | none
  guard (d.generic == s!"bounded_int_{name}")
  let a ← scalarAt p x
  let b ← scalarAt p y
  let (lo, hi) := op.range a.span b.span
  let c ← intervalAt p lo hi
  if fit : c.span.covers (op.range a.span b.span).1 (op.range a.span b.span).2 false then
    return combineSpans op a.same b.same c.same fit
  else none

private structure Quotient (N D : Nat) where
  a : Scalar
  b : Scalar
  c : Scalar
  d : Scalar
  fit : a.span.divides b.span c.span d.span N D

private def quotientAt (p : Sierra) (decl : Decl) (N D : Nat) : Option (Quotient N D) := do
  let [x, y] ← decl.args.mapM typeArg | none
  guard (decl.generic == "bounded_int_div_rem")
  discard <| exactPrimitive p "RangeCheck" .rc
  let a ← scalarAt p x
  let b ← wrappedAt p y
  let divisor ← scalarAt p y
  -- The selected index must be the declared one, not merely wide enough.
  guard (a.span.hi + 1 == (N : Int) && divisor.span.hi + 1 == (D : Int))
  let c ← intervalAt p (a.span.lo / max divisor.span.hi 1) (a.span.hi / max divisor.span.lo 1)
  let d ← intervalAt p 0 (divisor.span.hi - 1)
  if fit : a.span.divides b.span c.span d.span N D then return ⟨a, b, c, d, fit⟩ else none

private def intervalRule (p : Sierra) (d : Decl) : (op : Impl) → Option (Rule op.sem)
  | .trim k => do
    let a ← scalarAt p (← unaryId d)
    let c ← if d.generic == "bounded_int_trim_min" then do
        guard (a.span.lo == k)
        intervalAt p (k + 1) a.span.hi
      else do
        guard (d.generic == "bounded_int_trim_max" && a.span.hi == k)
        intervalAt p a.span.lo (k - 1)
    if fit : a.span.trims c.span k then return trimSpan a.same c.same fit else none
  | .feltBinOp .add => combineAt p d .add
  | .feltBinOp .sub => combineAt p d .sub
  | .feltBinOp .mul => combineAt p d .mul
  | .constrainInt k => do
    let [t, b] := d.args | none
    guard (d.generic == "bounded_int_constrain" && valueArg b == some k)
    discard <| exactPrimitive p "RangeCheck" .rc
    let a ← scalarAt p (← typeArg t)
    let low ← intervalAt p a.span.lo (k - 1)
    let high ← intervalAt p k a.span.hi
    if fit : a.span.machine ∧ low.span.covers a.span.lo (k - 1) a.span.nonzero ∧
        high.span.covers k a.span.hi a.span.nonzero then
      return splitSpan a.same low.same high.same fit.1 fit.2.1 fit.2.2
    else none
  | .passthrough => do
    if d.generic == "enable_ap_tracking" then return ← plain d "enable_ap_tracking" noTracking
    if d.generic == "unwrap_non_zero" then
      let pair ← pairId p
      guard (d.args.mapM typeArg == some [pair])
      return unwrapPair pair (← divisorId p)
    let [x, y] ← d.args.mapM typeArg | none
    guard (d.generic == "upcast")
    let a ← scalarAt p x
    let b ← scalarAt p y
    -- Data-only ranges without a positive member stay out of conversions.
    guard (0 < a.span.hi)
    if fit : b.span.covers a.span.lo a.span.hi a.span.nonzero then return widen a.same b.same fit
    else none
  | .downcast src dst => do
    let [x, y] ← d.args.mapM typeArg | none
    guard (d.generic == "downcast")
    discard <| exactPrimitive p "RangeCheck" .rc
    let a ← scalarAt p x
    let b ← scalarAt p y
    guard (a.span.hi + 1 == (src : Int) && b.span.hi + 1 == (dst : Int))
    if fit : a.span.narrows b.span src dst then return narrowSpan a.same b.same fit else none
  | .positiveCast lower src dst => do
    let [x, y] ← d.args.mapM typeArg | none
    guard (d.generic == "downcast")
    discard <| exactPrimitive p "RangeCheck" .rc
    let a ← scalarAt p x
    let b ← scalarAt p y
    guard (a.span.lo == (lower : Int) && a.span.hi + 1 == (src : Int) && b.span.hi + 1 == (dst : Int))
    if fit : (lower : Int) ≤ a.span.lo ∧ a.span.narrows b.span src dst then
      return narrowPositive a.same b.same fit.1 fit.2
    else none
  | .fieldDowncast lo hi => do
    let [x, y] ← d.args.mapM typeArg | none
    guard (d.generic == "downcast" && uniqueType p "felt252" typeArg [] == some x)
    discard <| exactPrimitive p "RangeCheck" .rc
    let b ← scalarAt p y
    guard (b.span.lo == lo && b.span.hi + 1 == hi)
    if fit : hi - lo ≤ PRIME ∧ b.span.covers lo (hi - 1) false then
      return narrowField .field b.same fit.1 fit.2
    else none
  | .boundedDiv N D => do
    let q ← quotientAt p d N D
    return divideSpans q.a.same q.b.same q.c.same q.d.same q.fit
  | .wideDiv N D _ _ => do
    let q ← quotientAt p d N D
    return divideWideSpans q.a.same q.b.same q.c.same q.d.same q.fit
  | .constantDiv N k => do
    guard p.compactDivisions
    let q ← quotientAt p d N (k + 1)
    if only : q.b.span.lo = k ∧ q.b.span.hi = k then
      return divideConstantSpan q.a.same q.b.same q.c.same q.d.same only q.fit
    else none
  | .finalizeLocals _ => plain d "finalize_locals" skip
  | _ => none

/-- A rule is returned only at the exact semantic index of the selected implementation. -/
def ruleFor (p : Sierra) (d : Decl) : (op : Impl) → Option (Rule op.sem)
  -- Movement depends on the domain alone.
  | .dup => exactRule p d .dup
  | .drop => exactRule p d .drop
  | .rename => exactRule p d .rename
  | .storeTemp => exactRule p d .storeTemp
  | op => exactRule p d op <|> intervalRule p d op

/-- A step whose relation has a free unreadable operand or result. -/
def stepFor (p : Sierra) (d : Decl) : (op : Impl) → Option (Step op.sem)
  | .verifyMul => do plain d "u128_mul_guarantee_verify" (verifyProduct (← productToken p))
  | .allocLocal _ n => do
    guard (d.generic == "alloc_local")
    let id ← uniqueType p "Uninitialized" typeArg [← unaryId d] n
    discard <| slotType p id
    if pos : 0 < n then return allocSlot id n pos else none
  | .storeLocal => do
    guard (d.generic == "store_local")
    let t ← domain p (← unaryId d)
    let id ← uniqueType p "Uninitialized" typeArg [← unaryId d] t.cells.length
    discard <| slotType p id
    if read : t.readable then return fillSlot id t read else none
  | .drop => do
    guard (d.generic == "drop")
    let (t, _) ← slotType p (← unaryId d)
    return giveUp t
  | _ => none

/-- Every identity needed by the modular inversion and its verifiers. -/
def inverseStep (p : Sierra) (d : Decl) : Option (Step (fun _ => Sierra.guaranteedInverse)) := do
  let pair ← pairId p
  let divisor ← divisorId p
  discard <| exactPrimitive p "RangeCheck" .rc
  plain d "u256_guarantee_inv_mod_n" (invertPair pair divisor (← productToken p))

end HairyCairoChecker.V1.Automatic
