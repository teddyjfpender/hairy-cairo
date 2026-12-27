import HairyCairoSpec.Improve.Cells
import HairyCairoChecker.Improve.Verdict
import HairyCairoChecker.SierraCasm.RcSound
import HairyCairoChecker.SierraCasm.Recorded
import HairyCairoChecker.Trust.Host
import HairyCairoChecker.Trust.Provenance

/-! # From the CASM of the new program to the meaning of the old one

`improves_sound` compares two Sierra programs whose values are contents. `check_sound_recorded` says
that a run of the CASM is a run of raw Sierra, whose values are cells of the memory. This file says
when a raw run is a run on contents, and `Joined` is the resulting claim about both.

The unknown operations of `improves_sound` get a meaning here: an operation that the comparison
does not interpret does what raw Sierra allows in the memory of the run (`Join.others`). So arrays,
boxes and dictionaries need no translation. The operations that it does interpret must agree with
their raw relation, statement by statement, which `Join.ok` checks from the declarations.

What `Join.ok` cannot check is about the run and its surroundings. `Honest` lists it. This file
has the statement, and `Improve/JoinRun.lean` proves it. `tools/check_join.py` tests it on runs of the VM. See
docs/spec/25-improvement.md, section 25.6.
-/

namespace HairyCairoChecker.Improve

open HairyCairoChecker.V1 (Sierra Meta SFunc valueArg typeArg)
open HairyCairoSpec HairyCairoSpec.Improve HairyCairoSpec.EndToEnd HairyCairoSpec.Refine
open HairyCairoSpec.Sierra (Heap RunContext ExecSem SystemCall)
open HairyCairoSpec.Trust (AirFns)

/-! ## Types -/

private def bits : List (String × Nat) :=
  [("u8", 8), ("u16", 16), ("u32", 32), ("u64", 64), ("u128", 128)]

/-- Types of one number without a limit that a proof uses. -/
private def plainWords : List String := ["felt252", "i8", "i16", "i32", "i64", "i128", "bytes31",
  "ClassHash", "ContractAddress", "StorageAddress", "StorageBaseAddress"]

private def cursors : List String := ["RangeCheck", "Bitwise", "Pedersen", "Poseidon", "EcOp",
  "RangeCheck96", "AddMod", "MulMod"]

/-- The shape of a type whose parts have the shapes `known`. A type that this file does not know
keeps its cells. -/
def shapeOf (p : Sierra) (known : Std.HashMap Nat Shape) (t : Nat) (d : V1.Decl) : Option Shape := do
  let size ← p.typeSize t
  let inner : Option Nat := d.args.head? >>= typeArg
  let parts : Option (List Shape) := d.args.tail.mapM fun a => do known[← typeArg a]?
  if let some b := bits.lookup d.generic then return .word (some (2 ^ b))
  if plainWords.contains d.generic then return .word none
  if cursors.contains d.generic then return .blank 1
  match d.generic with
  | "BoundedInt" => match d.args.map valueArg with
    | [some lo, some hi] =>
      return .word (if 0 ≤ lo ∧ hi < PRIME then some (hi.toNat + 1) else none)
    | _ => none
  | "GasBuiltin" => return .gas
  | "System" => return .system
  | "BuiltinCosts" => return .prices
  | "U128MulGuarantee" => return .due
  | "Uninitialized" => return .blank size
  | "NonZero" | "Snapshot" => known[← inner]?
  | "Array" => return .array (← p.typeSize (← inner))
  | "Box" => return .box (← p.typeSize (← inner))
  | "Struct" => return .struct (← parts)
  | "Enum" => return .enum (← parts)
  | _ => return .cells size

/-- The shapes of all types. A type is declared after its parts. -/
def shapeTable (p : Sierra) : Std.HashMap Nat Shape :=
  p.types.foldl (init := {}) fun known (t, d) => match shapeOf p known t d with
    | some s => known.insert t s
    | none => known

/-- The types of a libfunc. Sierra declares it by name, so its types come from a table. -/
structure Signature where
  /-- Types of the operands. -/
  params : List Nat
  /-- Types of the results on each branch. -/
  results : List (List Nat)
deriving Repr, BEq, Inhabited

/-- What the join is about. -/
structure Join where
  /-- The two programs of the comparison. -/
  pair : Pair
  /-- The gas amounts with which the CASM of the new program was checked. -/
  md : Meta
  /-- The types of the libfuncs. The table is not trusted: for an operation that the comparison
  interprets `ok` checks it, and for another one it says how the claim reads its cells. -/
  signature : Std.HashMap Nat Signature
  /-- Shapes by type (`shapeTable`). -/
  shapes : Std.HashMap Nat Shape

namespace Join

variable (J : Join)

/-- The new program. -/
def code : Sierra := J.pair.new.sierra

/-- The shapes of these types. -/
def shapesOf (ts : List Nat) : Option (List Shape) := ts.mapM (J.shapes[·]?)

/-- Shapes of the operands of a libfunc. -/
def takes (lib : Nat) : Option (List Shape) := J.signature[lib]? >>= (J.shapesOf ·.params)

/-- Shapes of the results of a libfunc on one branch. -/
def gives (lib b : Nat) : Option (List Shape) :=
  J.signature[lib]? >>= (·.results[b]?) >>= J.shapesOf

/-- The implementation at a statement. -/
def impl (lib site : Nat) : Option Impl := do
  J.code.implFor (← J.code.libfuncs.lookup lib) (V1.metaCtx J.md site)

/-- The relation of raw Sierra at a statement. An append also says that its element is in memory
(`V1.recordedStrict`). -/
def raw (lib site : Nat) : Option ExecSem :=
  ((Matching.declarationsOf J.code).operation (Matching.sitesOf J.code J.md) lib site).map fun sem =>
    if (J.code.libfuncs.lookup lib).any (·.generic == "array_append")
    then recordSem sem else sem

/-! ## The unknown operations -/

/-- What raw Sierra allows, read as contents. The records of builtins are right. -/
def Allows (F : AirFns) (R : RunContext) (lib : Nat) (vs : List Val) (b : Nat) (outs : List Val) :
    Prop :=
  ∃ site sem op ins res ss ts, J.raw lib site = some sem ∧ J.impl lib site = some op ∧
    J.takes lib = some ss ∧ J.gives lib b = some ts ∧
    (sem R).pre ins ∧ (sem R).rel b ins res ∧ AllFit ss ins ∧ AllFit ts res ∧
    V1.Provenance.Post op F R.heap b ins res ∧ readings ss ins = vs ∧ readings ts res = outs

/-- The branch and the results that an implementation gives for these operands, without the cursors, where
they depend on the operands alone. It is the raw relation, read as contents (`Join.agrees_function`). -/
def outcome (F : AirFns) (i : Impl) (vs : List Val) : Option (Nat × List Val) :=
  let f (a : Nat) : Felt := Felt.ofNat' a
  let words (xs : Value) : List Val := xs.map (.word ·.val)
  -- The value itself on branch 0, or nothing on branch 1.
  let cast (a : Nat) (ok : Bool) : Nat × List Val := if ok then (0, [.word a]) else (1, [])
  match i with
  | .builtin .pedersen => match vs with
    | [.word a, .word b] => some (0, words (F.pedersen [f a, f b]))
    | _ => none
  | .builtin .poseidon => match vs with
    | [.word a, .word b, .word c] => some (0, words (F.poseidon [f a, f b, f c]))
    | _ => none
  | .storageBase => match vs with
    | [.word a] => some (0, words [f (a % HairyCairoSpec.Sierra.storageBound)])
    | _ => none
  | .const c => match vs with
    | [] => some (0, words [Felt.ofInt c])
    | _ => none
  | .feltBinOp op => match vs with
    | [.word a, .word b] => some (0, words [op.fn (f a) (f b)])
    | _ => none
  | .passthrough => match vs with
    | [.variant i .nil] => some (0, [.word i])
    | _ => none
  | .feltIsZero => match vs with
    | [.word a] => some (if a = 0 then (0, []) else (1, [.word a]))
    | _ => none
  | .boolBinary op => match vs with
    | [.variant i .nil, .variant j .nil] => some (0, [.variant (op.fn (i == 1) (j == 1)).toNat .nil])
    | _ => none
  | .eq => match vs with
    | [.word a, .word b] => some (if a = b then 1 else 0, [])
    | _ => none
  | .wideMul _ => match vs with
    | [.word a, .word b] => some (0, [.word (a * b)])
    | _ => none
  | .narrowInterval shift len => match vs with
    | [.word a] => some (cast a ((f a + Felt.ofInt shift).val < len))
    | _ => none
  | .wideInterval len => match vs with
    | [.word a] => some (cast a ((f a + Felt.ofInt (0 : Nat)).val < len))
    | _ => none
  | .fieldDowncast lo hi => match vs with
    | [.word a] => some (cast a ((f a + Felt.ofInt (-lo)).val < (hi - lo).toNat))
    | _ => none
  | .downcast _ limit | .positiveCast _ _ limit => match vs with
    | [.word a] => some (cast a (a < limit))
    | _ => none
  | .downcastNonnegative _ => match vs with
    | [.word a] => some (cast a (0 ≤ HairyCairoSpec.Sierra.asInt (f a)))
    | _ => none
  | .downcastBoth lo hi => match vs with
    | [.word a] => some (cast a (lo ≤ HairyCairoSpec.Sierra.asInt (f a) ∧ HairyCairoSpec.Sierra.asInt (f a) < hi))
    | _ => none
  | .constrainInt bound => match vs with
    | [.word a] => some (if HairyCairoSpec.Sierra.asInt (f a) < bound then 0 else 1, [.word a])
    | _ => none
  | .arrayLen n => match vs with
    | [.cons (.word a) (.cons (.word b) .nil)] =>
      if n = 1 then some (0, words [f b - f a]) else (Felt.div? (f b - f a) (f n)).map fun q => (0, words [q])
    | _ => none
  | .arrayGet n => match vs with
    | [.cons (.word a) (.cons (.word b) .nil), .word i] =>
      some (if (f b - f a - (f i * f n + 1)).val < 2 ^ 128 then (0, [Shape.kept [f a + f i * f n]]) else (1, []))
    | _ => none
  | _ => none

/-- Functions of their operands, without the cursors. The implementation of such a libfunc does not
depend on the statement, which `Join.joinable` checks. -/
def apply (F : AirFns) (lib : Nat) (vs : List Val) : Option (Nat × List Val) := do
  outcome F (← J.impl lib 0) vs

/-- The system call of a libfunc. Its record does not depend on the statement. -/
def call (lib : Nat) : Option SystemCall := do
  let .syscallFrame op ← J.impl lib 0 | none
  return op

/-- Values as a host sees them. -/
def contents (H : Heap) (ss : List Shape) (vs : List Val) : List (List Felt) :=
  List.zipWith (Shape.content H) ss vs

/-- What a system call sends, after the gas counter and the system pointer. -/
def request (H : Heap) (lib : Nat) (vs : List Val) : Option (Felt × List (List Felt)) := do
  let op ← J.call lib
  let ss ← J.takes lib
  let some (.syscall [_, _]) := J.pair.decl lib | none
  return (Felt.ofInt op.selector, contents H (ss.drop 2) (vs.drop 2))

/-- The answer in the results of a system call, after the gas counter and the system pointer. -/
def answer (H : Heap) (ss : List Shape) (b : Nat) (outs : List Val) : Answer :=
  let data := contents H ss outs
  if b = 0 then .done data else .failed data.flatten

/-- Values of these shapes, one after another in memory. -/
def valuesAt (H : Heap) : Nat → List Shape → Option (List Value)
  | _, [] => some []
  | a, s :: ss => do
    return (← (List.range s.size).mapM fun i => H (a + i)) :: (← valuesAt H (a + s.size) ss)

/-- The reply in the record at the system pointer, as a branch and its results. -/
def recorded (H : Heap) (lib : Nat) (vs : List Val) : Option (Nat × List Val) := do
  let op ← J.call lib
  let _ :: at_ :: _ := vs | none
  let [p] := at_.numbers | none
  let flag ← H (p + op.request + 1)
  let b := if flag = 0 then 0 else 1
  let ss := (← J.gives lib b).drop 2
  let data ← valuesAt H (p + op.request + 2) ss
  return (b, .token :: Shape.kept [Felt.ofNat' p + Felt.ofNat' (op.cells b)] :: readings ss data)

/-- How a program reads an answer. It finds it in the record. An answer that is not the one in the
record gives a failure without data. The host of an actual run never gives one
(`Honest.host`). -/
def reply (H : Heap) (lib : Nat) (vs : List Val) (a : Answer) : Option (Nat × List Val) := do
  let some (.syscall widths) := J.pair.decl lib | none
  let other := (1, List.replicate (widths.getD 1 0) .token)
  let some (b, outs) := J.recorded H lib vs | return other
  let some ss := J.gives lib b | return other
  if widths[b]? = some outs.length ∧ answer H (ss.drop 2) b (outs.drop 2) = a
  then return (b, outs) else return other

/-- **The operations that the comparison does not interpret, in the memory of one run.** `F` is what
the hash builtins compute and `refund` is what a squash pays back. There is no reference prover,
so the claim is about accepted runs only. -/
def others (F : AirFns) (R : RunContext) (refund : Nat → List Val → Nat) : Others where
  accept := J.Allows F R
  run _ _ := none
  sound := nofun
  apply := J.apply F
  earned := refund
  request := J.request R.heap
  reply := J.reply R.heap

/-- The replies always have the declared numbers of results. -/
theorem others_shaped (F : AirFns) (R : RunContext) (refund : Nat → List Val → Nat) :
    (J.others F R refund).Shaped J.pair.decl := by
  intro lib widths known vs a sent _
  have two : ∃ m n, widths = [m, n] := by
    simp only [others, request, known, Option.bind_eq_bind] at sent
    cases h : J.call lib with
    | none => simp [h] at sent
    | some op =>
      cases g : J.takes lib with
      | none => simp [h, g] at sent
      | some ss =>
        simp only [h, g, Option.bind_some] at sent
        split at sent
        · rename_i same; cases same; exact ⟨_, _, rfl⟩
        · simp at sent
  obtain ⟨m, n, rfl⟩ := two
  have fallback : ∃ b outs, some (1, List.replicate ([m, n].getD 1 0) Val.token) = some (b, outs) ∧
      [m, n][b]? = some outs.length := ⟨1, _, rfl, by simp⟩
  simp only [others, reply, known]
  split
  · split
    · split
      · rename_i ok; exact ⟨_, _, rfl, ok.1⟩
      · exact fallback
    · exact fallback
  · exact fallback

/-! ## What a raw run shows -/

/-- One invocation of the raw run: statement, branch, operands and results. -/
abbrev Entry := V1.Host.Inst

/-- The libfunc of an operation. Calls and silent moves have none. -/
def libAt (i : Nat) : Option Nat := match J.pair.new.listing.rows[i]? with
  | some (.op lib _ _ _) => some lib
  | _ => none

/-- What an invocation shows. The gas of an exchange is the number in the gas counter. -/
def shown (H : Heap) (x : Entry) : List Mark :=
  let found : Option (List Mark) := do
    let (i, b, ins, res) := x
    let lib ← J.libAt i
    match ← J.pair.decl lib with
    | .syscall _ =>
      let ss ← J.takes lib
      let ts ← J.gives lib b
      let (selector, args) ← J.request H lib (readings ss ins)
      return [.ask ⟨selector, gasIn ss ins, args⟩
        ⟨gasIn ts res, answer H (ts.drop 2) b ((readings ts res).drop 2)⟩]
    | .known .withdraw => return if b = 1 then [.short] else []
    | _ => return []
  found.getD []

/-- What the run shows. -/
def marks (H : Heap) (L : List Entry) : List Mark := L.flatMap (J.shown H)

/-! ## The premises about a run -/

/-- The prices of the builtins in the table of the runner, in the order of `Tariff.tokens`. -/
def pricesOf (R : RunContext) (i : Nat) : Nat :=
  (HairyCairoSpec.Sierra.Price.read R.heap R.priceTable (HairyCairoSpec.Sierra.Price.slots.getD i 0)).val

/-- **What the join needs to know about one run and its surroundings.** `L` lists every invocation
of the raw run. No checker establishes these facts. -/
structure Honest (R : RunContext) (F : AirFns) (refund : Nat → List Val → Nat)
    (e : EndToEnd.Env Request Reply) (L : List Entry) : Prop where
  /-- Every result is a value of its type. It can only fail for cells that come from memory or from
  the host. -/
  typed : ∀ x ∈ L, ∀ lib ts, J.libAt x.1 = some lib → J.gives lib x.2.1 = some ts →
    AllFit ts x.2.2.2
  /-- The records of the builtins that the run used are right (`air.pedersen`, `air.poseidon`,
  `air.bitwise`, `air.ec_op` and the others). -/
  builtins : ∀ x ∈ L, ∀ lib op, J.libAt x.1 = some lib → J.impl lib x.1 = some op →
    V1.Provenance.Post op F R.heap x.2.1 x.2.2.1 x.2.2.2
  /-- The runner gave a table of small prices (`runtime.builtin_costs`). -/
  costs : HairyCairoSpec.Trust.BuiltinCosts R
  /-- What a squash pays back depends on its operands alone. The operands contain the end of the
  log of accesses, and a pointer into the arena that no two squashes share. -/
  refunds : ∀ x ∈ L, ∀ lib ss ts, J.libAt x.1 = some lib → J.pair.decl lib = some .squash →
    J.takes lib = some ss → J.gives lib x.2.1 = some ts →
    gasIn ts x.2.2.2 = gasIn ss x.2.2.1 + refund lib (readings ss x.2.2.1)
  /-- The records of the system calls hold the replies of the host `e`, in the order of the
  run (`starknet_os.syscall_io`, `starknet_os.syscall_gas`). -/
  host : EndToEnd.Follows e [] (asks (J.marks R.heap L))

/-! ## The check of the declarations -/

/-- Both shapes read cells alike. Limits do not matter for that. -/
def alike : Shape → Shape → Bool
  | .word _, .word _ => true
  | s, t => s == t

/-- The same for lists. -/
def allAlike (ss ts : List Shape) : Bool :=
  ss.length == ts.length && (ss.zip ts).all fun (s, t) => alike s t

/-- The value is one number. -/
def number : Shape → Bool
  | .word _ => true
  | _ => false

/-- The value is a number that fits in 128 bits. -/
def small : Shape → Bool
  | .word (some n) => n ≤ 2 ^ 128
  | _ => false

private def gasFree (s : Shape) : Bool := s.closed || s == .prices

/-- The selectors of the variants can be told apart. -/
def selects (n : Nat) : Bool := (List.range n).all fun k => Shape.chosen n (Shape.selector n k) == k

/-- The amounts of the statement are those of the tariff, and a refund cannot leave the field. The
CASM side has no counts where they are all zero. -/
def priced (site k : Nat) (counts : List Nat) : Bool :=
  let tokens := J.pair.new.tariff.tokens site
  k == J.pair.new.tariff.amount site && (tokens == counts || counts.isEmpty && tokens.all (· == 0)) &&
    counts.length ≤ HairyCairoSpec.Sierra.Price.slots.length && k + counts.sum * HairyCairoSpec.Sierra.Price.cap < 2 ^ 128

/-- The raw relation of an interpreted operation is one that this file has compared with
`Op.accept`, on operands and results of these shapes. -/
def agrees (site : Nat) (i : Impl) (ss : List Shape) (tss : List (List Shape)) : Op → Bool
  | .keep => match i, ss, tss with
    | .storeTemp, [s], [[t]] | .rename, [s], [[t]] | .passthrough, [s], [[t]] => alike s t
    | _, _, _ => false
  | .store => match i, ss, tss with
    | .storeLocal, [.blank _, s], [[t]] => alike s t
    | _, _, _ => false
  | .dup => match i, ss, tss with
    | .dup, [s], [[t, u]] => gasFree s && alike s t && alike s u
    | _, _, _ => false
  | .drop => match i, ss, tss with
    | .drop, [s], [[]] => gasFree s
    | _, _, _ => false
  | .nothing => match i, ss, tss with
    | .jump, [], [[]] | .branchAlign _, [], [[]] | .passthrough, [], [[]] | .revokeAp, [], [[]]
    | .finalizeLocals _, [], [[]] => true
    | _, _, _ => false
  | .const v => match i, ss, tss with
    | .const c, [], [[t]] => t.closed && t.read [Felt.ofInt c] == v
    | .constCells cs, [], [[t]] => t.closed && t.read (cs.map Felt.ofInt) == v
    | .allocLocal _ _, [], [[.blank _]] => v == .token
    | _, _, _ => false
  | .build n => match i, tss with
    | .structConstruct, [[.struct ts]] => ss.length == n && allAlike ss ts && Shape.closedAll ss
    | _, _ => false
  | .split n => match i, ss, tss with
    | .structDeconstruct sizes, [.struct ms], [ts] =>
      ms.length == n && sizes == ms.map (·.size) && allAlike ms ts && Shape.closedAll ms
    | _, _, _ => false
  | .limbs => match i, ss, tss with
    | .structDeconstruct [1, 1], [.struct [lo, hi]], [[a, b]] =>
      small lo && small hi && number a && number b
    | _, _, _ => false
  | .init k => match i, ss, tss with
    | .enumInit sel pad, [s], [[.enum vs]] => (vs[k]?).any (alike s) && s.closed &&
      Felt.ofInt sel == Shape.selector vs.length k && Shape.chosen vs.length (Felt.ofInt sel) == k &&
      pad == Shape.widest vs - s.size
    | _, _, _ => false
  | .pick n => match i, ss with
    | .enumV2 false sizes _, [.enum vs] => vs.length == n && sizes == vs.map (·.size) &&
      selects n && Shape.closedAll vs && tss.length == n &&
      (vs.zip tss).all fun (v, ts) => match ts with
        | [t] => alike v t
        | _ => false
    | _, _ => false
  | .not => match i, ss, tss with
    | .boolNot, [.enum [.struct [], .struct []]], [[.enum [.struct [], .struct []]]] => true
    | _, _, _ => false
  | .mulClaim => match i, ss, tss with
    | .mulWitness, [a, b], [[hi, lo, .due]] => [a, b, hi, lo].all number
    | _, _, _ => false
  | .mulCheck => match i, ss, tss with
    | .verifyMul, [.blank 1, .due], [[.blank 1]] | .compactMul, [.blank 1, .due], [[.blank 1]] => true
    | _, _, _ => false
  | .addOver => match i, ss, tss with
    | .u128Add, [.blank 1, a, b], [[.blank 1, c], [.blank 1, d]] => [a, b, c, d].all number
    | _, _, _ => false
  | .subOver => match i, ss, tss with
    | .sub limit, [.blank 1, a, b], [[.blank 1, c], [.blank 1, d]] =>
      limit == 2 ^ 128 && [a, b, c, d].all number
    | _, _, _ => false
  | .addWord w => match i, ss, tss with
    | .smallAdd limit, [.blank 1, a, b], [[.blank 1, c], [.blank 1, d]] =>
      limit == 2 ^ w && [a, b, c, d].all number
    | _, _, _ => false
  | .subWord w => match i, ss, tss with
    | .sub limit, [.blank 1, a, b], [[.blank 1, c], [.blank 1, d]] =>
      limit == 2 ^ w && [a, b, c, d].all number
    | _, _, _ => false
  | .isZero => match i, ss, tss with
    | .feltIsZero, [a], [[], [b]] => small a && number b
    | _, _, _ => false
  | .wideZero => match i, ss, tss with
    | .doubleIsZero, [.struct [a, b]], [[], [.struct [c, d]]] =>
      small a && small b && number c && number d
    | _, _, _ => false
  | .wideDiv => match i, ss, tss with
    | .doubleDiv, [.blank 1, .struct [a, b], .struct [c, d]],
        [[.blank 1, .struct [x, y], .struct [z, w], .due]] => [a, b, c, d, x, y, z, w].all number
    | _, _, _ => false
  | .divRem => match ss, tss with
    | [.blank 1, a, b], [[.blank 1, c, d]] => [a, b, c, d].all number && match i with
      | .divmod _ | .uint128Divmod | .boundedDiv _ _ | .constantDiv _ _ | .wideDiv _ _ _ _ => true
      | _ => false
    | _, _ => false
  | .bits => match i, ss, tss with
    | .builtin .bitwise, [.blank 1, a, b], [[.blank 1, x, y, z]] =>
      small a && small b && [x, y, z].all number
    | _, _, _ => false
  | .feltAdd => match i, ss, tss with
    | .feltBinOp .add, [a, b], [[c]] => [a, b, c].all number
    | _, _, _ => false
  | .feltMul => match i, ss, tss with
    | .feltBinOp .mul, [a, b], [[c]] => [a, b, c].all number
    | _, _, _ => false
  | .feltSplit => match i, ss, tss with
    | .uint128sFromFelt, [.blank 1, a], [[.blank 1, b], [.blank 1, c, d]] => [a, b, c, d].all number
    | _, _, _ => false
  | .withdraw => match i, ss, tss with
    | .withdrawGas k, [.blank 1, .gas], [[.blank 1, .gas], [.blank 1, .gas]] => J.priced site k []
    | .pricedWithdrawal _ k counts, [.blank 1, .gas], [[.blank 1, .gas], [.blank 1, .gas]] =>
      J.priced site k counts
    | .withdrawGasAll k counts, [.blank 1, .gas, .prices], [[.blank 1, .gas], [.blank 1, .gas]] =>
      J.priced site k counts
    | _, _, _ => false
  | .refund => match i, ss, tss with
    | .redepositGas k, [.gas], [[.gas]] => J.priced site k []
    | .pricedRefund false _ k counts, [.gas], [[.gas]] => J.priced site k counts
    | _, _, _ => false

/-- The same for a function of its operands (`Join.apply`). -/
def computes (i : Impl) (ss : List Shape) (tss : List (List Shape)) : Bool :=
  match i with
  | .builtin .pedersen => match ss, tss with
    | [.blank 1, a, b], [[.blank 1, c]] => [a, b, c].all number
    | _, _ => false
  | .builtin .poseidon => match ss, tss with
    | [.blank 1, a, b, c], [[.blank 1, x, y, z]] => [a, b, c, x, y, z].all number
    | _, _ => false
  | .storageBase => match ss, tss with
    | [.blank 1, a], [[.blank 1, b]] => [a, b].all number
    | _, _ => false
  | .const _ => match ss, tss with
    | [], [[a]] => number a
    | _, _ => false
  | .feltBinOp _ | .wideMul _ => match ss, tss with
    | [a, b], [[c]] => [a, b, c].all number
    | _, _ => false
  | .passthrough => match ss, tss with
    | [.enum [.struct [], .struct []]], [[a]] => number a
    | _, _ => false
  | .feltIsZero => match ss, tss with
    | [a], [[], [b]] => [a, b].all number
    | _, _ => false
  | .boolBinary _ => match ss, tss with
    | [.enum [.struct [], .struct []], .enum [.struct [], .struct []]], [[.enum [.struct [], .struct []]]] => true
    | _, _ => false
  | .eq => match ss, tss with
    | [a, b], [[], []] => [a, b].all number
    | _, _ => false
  | .narrowInterval _ _ | .wideInterval _ | .downcast _ _ | .positiveCast _ _ _ | .downcastNonnegative _
  | .downcastBoth _ _ => match ss, tss with
    | [.blank 1, a], [[.blank 1, b], [.blank 1]] => [a, b].all number
    | _, _ => false
  | .fieldDowncast lo hi => match ss, tss with
    | [.blank 1, a], [[.blank 1, b], [.blank 1]] => hi - lo ≤ PRIME && [a, b].all number
    | _, _ => false
  | .constrainInt _ => match ss, tss with
    | [.blank 1, a], [[.blank 1, b], [.blank 1, c]] => [a, b, c].all number
    | _, _ => false
  | .arrayLen n => match ss, tss with
    | [.array _], [[a]] => number a && (Felt.inverse? (Felt.ofNat' n)).isSome
    | _, _ => false
  | .arrayGet _ => match ss, tss with
    | [.blank 1, .array _, a], [[.blank 1, .box _], [.blank 1]] => number a
    | _, _ => false
  | _ => false

/-- The operation `d` of the comparison is the implementation `i` read as contents, on operands `ss` and
results `tss`. -/
def joinable (lib site : Nat) (d : Decl) (i : Impl) (ss : List Shape) (tss : List (List Shape)) : Bool :=
  match d with
  | .known op => J.agrees site i ss tss op
  | .function n =>
    J.impl lib 0 == some i && computes i ss tss && n == (ss.filter (· == .blank 1)).length
  -- The reader never gives a function without its declared results.
  | .total _ _ => false
  | .squash => i == .dictSquash && match ss, tss with
    | [a, .gas, b, c], [[x, .gas, y, z]] => Shape.closedAll [a, b, c, x, y, z]
    | _, _ => false
  | .syscall ws => match i, ss, tss with
    | .syscallFrame op, .gas :: .system :: as, [.gas :: .system :: ds, [.gas, .system, f]] =>
      J.call lib == some op && as.map (·.size) == op.inputs && ds.map (·.size) == op.outputs && f.size == 2 &&
        Shape.closedAll as && Shape.closedAll ds && f.closed && ws == [ds.length + 2, 3]
    | _, _, _ => false
  | .other => Shape.closedAll ss && (tss.all Shape.closedAll || match i, tss with
    | .getBuiltinCosts _, [[.prices]] => true
    | _, _ => false)

/-- Why the operation of a statement cannot be joined, or nothing. -/
def refusal (lib site : Nat) : Option String :=
  let no (why : String) := some s!"{((J.code.libfuncs.lookup lib).map (·.generic)).getD s!"libfunc {lib}"}: {why}"
  match J.pair.decl lib, J.impl lib site, J.takes lib,
      J.signature[lib]? >>= (·.results.mapM J.shapesOf) with
  | none, _, _, _ => no "no meaning"
  | _, none, _, _ => no "no implementation"
  | _, _, none, _ | _, _, _, none => no "no signature"
  | some d, some i, some ss, some tss =>
    if J.joinable lib site d i ss tss then none
    else no "the raw relation is not the one of the comparison"

/-- The function of a statement and the types of its live variables. -/
abbrev Typing := Nat × List (Nat × Nat)

/-- Number of gas counters among these types. -/
def counters (ts : List Nat) : Nat := (ts.filter (J.shapes[·]? == some .gas)).length

/-- The variables `have_` include those recorded at statement `t`, and at most one of these is a
gas counter. -/
def lands (T : Array (Option Typing)) (fn : Nat) (have_ : Refine.Env Nat) (t : Nat) : Bool :=
  match T[t]? with
  | some (some (g, live)) => g == fn && live.all (fun (v, ty) => have_.find? v == some ty) &&
    J.counters (live.map (·.2)) ≤ 1
  | _ => false

/-- One statement: its operands have the declared types and its successors know their variables. -/
def types (T : Array (Option Typing)) (i : Nat) : Bool :=
  match T[i]? with
  | some (some (fn, live)) => match J.pair.new.listing.rows[i]? with
    | some (.op lib site args brs) => match J.signature[lib]? with
      | some g => site == i && Refine.Env.get live args == some g.params &&
        brs.length == g.results.length && (brs.zip g.results).all fun ((t, xs), ts) =>
          xs.length == ts.length && J.lands T fn ((Refine.Env.drop live args).setAll xs ts) t
      | none => false
    | some (.call entry ps args xs) =>
      match J.code.funcs.find? fun f => f.entry == entry && f.params.map (·.1) == ps with
      | some f => Refine.Env.get live args == some (f.params.map (·.2)) &&
        xs.length == f.rets.length &&
        J.lands T fn ((Refine.Env.drop live args).setAll xs f.rets) (i + 1)
      | none => false
    | some (.ret args) => (J.code.funcs[fn]?).any fun f => Refine.Env.get live args == some f.rets
    | some (.skip t) => J.lands T fn live t
    | none => false
  | _ => true

/-- An entry point gets no pointer to the prices, since its caller could choose another table. -/
def entrance (f : SFunc) : Bool :=
  !J.pair.new.listing.funcs.contains (f.entry, f.params.map (·.1)) ||
    f.params.all fun x => (J.shapes[x.2]?).any fun s => s.closed || s == .gas

/-- Each function starts with its parameters. The gas counter that it gets comes back, once. -/
def starts (T : Array (Option Typing)) : Bool :=
  J.code.funcs.all J.entrance &&
  J.code.funcs.zipIdx.all fun (f, k) => J.lands T k (Refine.Env.ofList (f.params.map (·.1)) (f.params.map (·.2)))
    f.entry && J.counters (f.params.map (·.2)) ≤ 1 && J.counters f.rets ≤ 1 &&
    J.counters (f.params.map (·.2)) == J.counters f.rets

/-- Find the types of all variables from the entries onward. The result is not trusted. -/
def typing : Array (Option Typing) := Id.run do
  let rows := J.pair.new.listing.rows
  let mut T : Array (Option Typing) := .replicate rows.size none
  let mut todo : List (Nat × Typing) := J.code.funcs.zipIdx.map fun (f, k) =>
    (f.entry, (k, Refine.Env.ofList (f.params.map (·.1)) (f.params.map (·.2))))
  -- Every row is visited once, and it adds at most its branches.
  let edges := rows.foldl (fun n r => n + match r with
    | HairyCairoSpec.Simulation.Row.op _ _ _ brs => brs.length + 1
    | _ => 2) 0
  for _ in [0:edges + todo.length + 1] do
    match todo with
    | [] => break
    | (i, fn, live) :: rest =>
      todo := rest
      if i < rows.size && T[i]?.join.isNone then
        T := T.set! i (some (fn, live))
        let next (t : Nat) (args xs ts : List Nat) :=
          (t, fn, (Refine.Env.drop live args).setAll xs ts)
        match rows[i]? with
        | some (.op lib _ args brs) =>
          if let some g := J.signature[lib]? then
            todo := (brs.zip g.results).map (fun ((t, xs), ts) => next t args xs ts) ++ todo
        | some (.call entry ps args xs) =>
          if let some f := J.code.funcs.find? fun f => f.entry == entry && f.params.map (·.1) == ps then
            todo := next (i + 1) args xs f.rets :: todo
        | some (.skip t) => todo := next t [] [] [] :: todo
        | _ => pure ()
  return T

/-- The operation of a reachable statement can be joined. -/
def joins (T : Array (Option Typing)) (i : Nat) : Bool :=
  match T[i]?, J.pair.new.listing.rows[i]? with
  | some (some _), some (.op lib site _ _) => (J.refusal lib site).isNone
  | _, _ => true

/-- For a report, the operations that stand in the way, with the first statement of each. -/
def refusals (T : Array (Option Typing)) : List (String × Nat) :=
  let rows := J.pair.new.listing.rows
  (List.range rows.size).foldl (init := []) fun out i => match T[i]?, rows[i]? with
    | some (some _), some (HairyCairoSpec.Simulation.Row.op lib site _ _) => match J.refusal lib site with
      | some why => if out.any (·.1 == why) then out else (why, i) :: out
      | none => out
    | _, _ => out

/-- **The check of the declarations.** The compared rows are those of the Sierra program, every
reachable statement has operands of the declared types, at most one gas counter is live, and each
operation agrees with its raw relation. -/
def ok : Bool :=
  let T := J.typing
  J.pair.new.listing.rows == (Matching.listing J.code).rows && J.starts T &&
    (List.range J.pair.new.listing.rows.size).all fun i => J.types T i && J.joins T i

/-- The join of a comparison with the amounts that its prices give. -/
def ofPair (x : Pair) (md : Meta) (signature : Std.HashMap Nat Signature) : Join :=
  ⟨x, md, signature, shapeTable x.new.sierra⟩

/-! ## The statement -/

/-- The raw meaning of the new program, about which `V1.check_sound_recorded` speaks. -/
def program : Nat → Option PStmt := V1.recordedStrict J.code J.md

/-- Every invocation is logged. -/
def all : Nat → Option V1.Host.Guard := fun _ => some fun _ _ _ _ => True

/-- The input of the comparison that belongs to a raw call of entry point `j`. -/
def input (ss : List Shape) (j : Nat) (args : List Value) (e : EndToEnd.Env Request Reply) :
    Input Val := ⟨j, readings ss args, gasIn ss args, e⟩

/-- Every input. -/
def Every (_ : Input Val) : Prop := True

/-- **A raw run is a run on contents.** Every raw run of the new program from an entry point shows
the same marks, results and gas on the machine of the comparison. -/
def Lifts : Prop :=
  ∀ (R : RunContext) (F : AirFns) (refund : Nat → List Val → Nat)
    (e : EndToEnd.Env Request Reply) (f : SFunc) (j : Nat) (ss ts : List Shape)
    (args vs : List Value) (L : List Entry) (decode : List Val → Ending),
    f ∈ J.code.funcs → J.pair.new.listing.funcs[j]? = some (f.entry, f.params.map (·.1)) →
    J.shapesOf (f.params.map (·.2)) = some ss → J.shapesOf f.rets = some ts → AllFit ss args →
    FieldMemory R.heap →
    V1.Host.Traced J.program all R f.entry (.ofList (f.params.map (·.1)) args) vs L →
    J.Honest R F refund e L →
    (level (model (J.others F R refund) J.pair.decl) decode Every
        (J.pair.new.tariff.price (pricesOf R))).runs J.pair.new.listing ⟨Join.input ss j args e, trivial⟩
      (J.marks R.heap L, some ⟨decode (readings ts vs), gasIn ts vs⟩)

end Join

open V1 (Casm Cert RcAir RcTail)
open HairyCairoSpec.Casm (Memory Registers Loaded RunS)

/-- **Range-checked cells of a run hold numbers below `2^128`.** Either the CASM checker followed the
range-check pointer through the whole program (`Report.rcSegment`), and the contracts of the builtin
(`RcAir`) and of the runner (`RcTail`) hold for this call. Or the bound is given at each statement that the
run reaches, as in `V1.check_sound`. The second form also covers programs that the first check refuses. -/
def Ranged (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (k : V1.Report) (f : SFunc) (mem : Memory)
    (base : Nat) (enabled : Bool) (s t : Registers) (N : Nat) : Prop :=
  (k.rcSegment = true ∧ N < 2 ^ 64 ∧ RcAir p f mem s t ∧ RcTail k c mem base) ∨
    ∀ m u i comp, RunS mem ((V1.annotOf p c cert md k.envs).Live mem enabled base s.fp) m s u →
      u.pc = base + V1.pcOfCert cert i → i < p.stmts.size → V1.compAt p c cert md k.envs i = some comp →
      RcHyp mem u comp

/-- **The CASM of the new program does what the old Sierra program does, for no more gas.** Take any
accepted run of the CASM from an entry point. Either the raw Sierra program applies an operation to
operands outside its precondition, or there is a list `L` of the raw invocations of the run, and
under `Honest` the old program has a run with the same requests, replies and result that is never
ahead in gas, up to where it lacks gas (`Upto`).

The premises, in order: the comparison and the join accept; the CASM checker accepts the new
program with a complete certificate; the call names an entry point of the
comparison with arguments of its types; the code is loaded, memory is total and indexed by field
elements, and the run goes from the entry to a return as in `V1.check_sound`; range-checked cells are in
range (`Ranged`); and the host gives back extra gas (`Lossless`). -/
def Joined : Prop :=
  ∀ (J : Join) (r : Summary) (c : Casm) (cert : Cert) (k : V1.Report),
    improves J.pair = .ok r → J.ok = true → J.shapes = shapeTable J.code →
    V1.check J.code c cert J.md = .ok k → cert.complete = true →
  ∀ (f : SFunc) (entry j : Nat) (ss ts : List Shape) (args : List Value),
    (f, some entry) ∈ J.code.funcs.zip cert.entries →
    J.pair.new.listing.funcs[j]? = some (f.entry, f.params.map (·.1)) →
    J.shapesOf (f.params.map (·.2)) = some ss → J.shapesOf f.rets = some ts → AllFit ss args →
    J.code.sizesOf (f.params.map (·.2)) = .ok (args.map List.length) →
  ∀ (mem : Memory) (base : Nat) (s t : Registers) (N : Nat) (enabled : Bool),
    let live := (V1.annotOf J.code c cert J.md k.envs).Live mem enabled base s.fp
    let R : RunContext := ⟨mem, base + c.bytecode.toList.length⟩
    let V := Refine.Env.ofList (f.params.map (·.1)) args
    Loaded mem base c.bytecode.toList → base + c.bytecode.size + 2 ^ 32 < 2 ^ 64 →
    (∀ a, (mem a).isSome) → FieldMemory R.heap →
    s.pc = base + entry → s.ap = s.fp →
    RefExpr.eval mem s (paramCells args.flatten.length) = some args.flatten →
    RunS mem live N s t → (V1.annotOf J.code c cert J.md k.envs).RetPc base t.pc → t.fp = s.fp →
    (∀ m u, RunS mem live m s u → u.ap < 2 ^ 64) →
    Ranged J.code c cert J.md k f mem base enabled s t N →
    IllTyped J.program R f.entry V ∨
    ∃ vs L, V1.Host.Traced J.program Join.all R f.entry V vs L ∧
      (stackRef vs.flatten.length).eval mem t = some vs.flatten ∧
      ∀ (F : AirFns) (refund : Nat → List Val → Nat) (e : EndToEnd.Env Request Reply) (σ : Starved)
        (decode : List Val → Ending), J.Honest R F refund e L → Lossless σ e →
        ∃ x, (level (model (J.others F R refund) J.pair.decl) decode Join.Every
            (J.pair.old.tariff.price (Join.pricesOf R))).runs J.pair.old.listing
              ⟨Join.input ss j args e, trivial⟩ x ∧
          Upto σ x (J.marks R.heap L, some ⟨decode (readings ts vs), gasIn ts vs⟩)

/-- If raw runs are runs on contents, then `Joined` holds. `Join.lifts` proves that they are. -/
theorem joined_of_lifts (lifts : ∀ J : Join, J.ok = true → J.Lifts) : Joined := by
  intro J r c cert k improved ok shapes checked complete f entry j ss ts args member named
    takes gives fit sizes mem base s t N enabled live R V loaded small total field pc ap params run
    final fp bound ranged
  have rc := ranged.elim (fun ⟨segment, steps, air, tail⟩ => V1.check_rc checked complete segment member loaded
    small total pc ap run final fp bound steps air tail) id
  rcases V1.check_sound_recorded J.code c cert J.md k checked complete f entry member args sizes mem
      base s t N loaded (by omega) total pc ap params enabled run final fp bound rc with
    ⟨vs, ret, out, -⟩ | bad
  · obtain ⟨L, traced⟩ := V1.Host.traced_of_returns (g := Join.all) ret
    refine .inr ⟨vs, L, traced, out, fun F refund e σ decode honest lossless => ?_⟩
    have new := lifts J ok R F refund e f j ss ts args vs L decode (List.of_mem_zip member).1
      named takes gives fit field traced honest
    exact (improves_sound improved (J.others_shaped F R refund) (Join.pricesOf R) decode Join.Every
      σ).1.reflect _ lossless _ new
  · exact .inl bad

end HairyCairoChecker.Improve
