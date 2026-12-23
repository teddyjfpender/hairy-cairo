#!/usr/bin/env python3
"""Run mathematical specification mutation controls without modifying the checkout.

Build the checker first. An unrelated Lean failure
(e.g. a stale import, a syntax error, or a timeout) cannot kill a mutant.
"""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
MATH = Path("spec/HairyCairoSpec/Math/Unsigned.lean")
BRIDGE = Path("spec/HairyCairoSpec/Refine/MathUnsigned.lean")
SIGNED = MATH.with_name("Signed.lean")
SIGNED_BRIDGE = BRIDGE.with_name("MathSigned.lean")
FIELD = MATH.with_name("Field.lean")
FIELD_BRIDGE = BRIDGE.with_name("MathField.lean")
AUTOMATIC = BRIDGE.with_name("Automatic.lean")
INTERVAL_REGISTRY = Path("checker/HairyCairoChecker/SierraCasm/AutomaticRegistry.lean")
RULES = BRIDGE.with_name("AutomaticRules.lean")
CHECK = Path("checker/HairyCairoChecker/Math/Integer.lean")
BOOLEAN = MATH.with_name("Boolean.lean")
BOOLEAN_BRIDGE = BRIDGE.with_name("MathBoolean.lean")
BOOLEAN_CHECK = CHECK.with_name("Boolean.lean")
ARITH = MATH.with_name("BoundedArithmetic.lean")
ARITH_BRIDGE = BRIDGE.with_name("MathBoundedArithmetic.lean")
ARITH_CHECK = CHECK.with_name("BoundedArithmetic.lean")
BOUNDED = MATH.with_name("Bounded.lean")
BOUNDED_BRIDGE = BRIDGE.with_name("MathBounded.lean")
BOUNDED_CHECK = CHECK.with_name("Bounded.lean")
MOVEMENT = MATH.with_name("Movement.lean")
MOVEMENT_CHECK = CHECK.with_name("Movement.lean")
STORE = MATH.with_name("Store.lean")
STORE_BRIDGE = BRIDGE.with_name("MathStore.lean")
STORE_CHECK = CHECK.with_name("Store.lean")
CURSOR = MATH.with_name("StoreCursor.lean")
CURSOR_BRIDGE = BRIDGE.with_name("MathStoreCursor.lean")
CURSOR_USE = CHECK.with_name("CursorUse.lean")
CURSOR_SIGNATURE = CHECK.with_name("CursorSignature.lean")
CURSOR_ORIGIN = CHECK.with_name("CursorOrigin.lean")
CURSOR_CHECK = CHECK.with_name("StoreCursor.lean")
RESULT_BRIDGE = BRIDGE.with_name("MathStoreResult.lean")
RESULT_CHECK = CHECK.with_name("StoreResult.lean")
STRUCT = MATH.with_name("Struct.lean")
STRUCT_BRIDGE = BRIDGE.with_name("MathStruct.lean")
STRUCT_CHECK = CHECK.with_name("Struct.lean")
STRUCTURAL = MATH.with_name("Structural.lean")
STRUCTURAL_BRIDGE = BRIDGE.with_name("MathStructural.lean")
STRUCTURAL_CHECK = CHECK.with_name("Structural.lean")
CAST = MATH.with_name("Cast.lean")
CAST_BRIDGE = BRIDGE.with_name("MathCast.lean")
CAST_CHECK = CHECK.with_name("Cast.lean")
REDEPOSIT = MATH.with_name("Redeposit.lean")
REFUND_BRIDGE = BRIDGE.with_name("MathRedeposit.lean")
REFUND_CHECK = CHECK.with_name("Redeposit.lean")
GAS_FLOW = CHECK.with_name("GasFlow.lean")
GAS_LEDGER = Path("spec/HairyCairoSpec/Gas/Ledger.lean")
GAS_DELTAS = GAS_LEDGER.with_name("Deltas.lean")
GAS_TOKENS = GAS_LEDGER.with_name("Tokens.lean")
GAS_COMPOSE = Path("checker/HairyCairoChecker/Gas/Compose.lean")
GAS_HOST = Path("spec/HairyCairoSpec/Gas/Host.lean")
GAS_RESERVE = GAS_HOST.with_name("Reserve.lean")
GAS_SQUASH = GAS_HOST.with_name("Squash.lean")
GAS_ARENA = GAS_HOST.with_name("Arena.lean")
GAS_CREDIT = GAS_HOST.with_name("Credit.lean")
GAS_CREDITS = GAS_COMPOSE.with_name("Credits.lean")
GAS_TARIFF = GAS_COMPOSE.with_name("Tariff.lean")
GAS_POINTERS = GAS_COMPOSE.with_name("Pointers.lean")
GAS_TRACE = GAS_LEDGER.with_name("Trace.lean")
GAS_READ = MATH.with_name("GasRead.lean")
READ_BRIDGE = BRIDGE.with_name("MathGasRead.lean")
READ_CHECK = CHECK.with_name("GasRead.lean")
LOCAL_BOX = MATH.with_name("LocalBox.lean")
LOCAL_BOX_BRIDGE = BRIDGE.with_name("MathLocalBox.lean")
LOCAL_BOX_CHECK = CHECK.with_name("LocalBox.lean")
LOCAL_MODEL = MATH.with_name("LocalStore.lean")
LOCAL_BRIDGE = BRIDGE.with_name("MathLocalStore.lean")
LOCAL_CHECK = CHECK.with_name("LocalStore.lean")
TOKEN = CHECK.with_name("LocalToken.lean")
LOCAL_SOURCE = CHECK.with_name("LocalSource.lean")
LOCAL_REPORT = CHECK.with_name("Coverage.lean")
DISPATCH = CHECK.with_name("Dispatch.lean")
LAYOUT = CHECK.with_name("Layout.lean")
DIRECT = CHECK.with_name("Direct.lean")
NARROWED = CHECK.with_name("Narrowed.lean")
TRIM = CHECK.with_name("Trim.lean")
WITHDRAW = CHECK.with_name("Withdraw.lean")
MUL_VERIFY = CHECK.with_name("MulVerify.lean")
MUL_WITNESS = CHECK.with_name("MulWitness.lean")
HEAP_DIRECT = CHECK.with_name("HeapDirect.lean")
ARRAY_READ = CHECK.with_name("ArrayRead.lean")
INVENTORY = Path("tools/check_math.lean")
BOX = CHECK.with_name("Box.lean")
RELATION = CHECK.with_name("Relation.lean")
HEAP_RELATION = CHECK.with_name("HeapRelation.lean")
ARRAY_SPAN = CHECK.with_name("ArraySpan.lean")
INT_INTERVAL = CHECK.with_name("Interval.lean")
DIVISION = CHECK.with_name("Division.lean")
WORD_PAIR = CHECK.with_name("WordPair.lean")
CURVE_POINT = CHECK.with_name("CurvePoint.lean")
CELL_TOKEN = CHECK.with_name("Token.lean")
STORAGE_KEY = CHECK.with_name("StorageKey.lean")
RESERVE = CHECK.with_name("Reserve.lean")
SNAPSHOT_MATCH = CHECK.with_name("SnapshotMatch.lean")
BUILTIN_RECORD = CHECK.with_name("BuiltinRecord.lean")
DICT_ACCESS = CHECK.with_name("DictAccess.lean")
BOXED_MATCH = CHECK.with_name("BoxedMatch.lean")
ACCUMULATOR = CHECK.with_name("Accumulator.lean")
CIRCUIT_DATA = CHECK.with_name("CircuitData.lean")
COEFFICIENTS = CHECK.with_name("Coefficients.lean")
HOST_REQUEST = CHECK.with_name("HostRequest.lean")
WIDE_DIVISION = CHECK.with_name("WideDivision.lean")
BLAKE_ROUND = CHECK.with_name("BlakeRound.lean")
BYTE_ORDER = CHECK.with_name("ByteOrder.lean")
PRICED_GAS = CHECK.with_name("PricedGas.lean")
PROGRAM_POINTER = CHECK.with_name("ProgramPointer.lean")
SYSCALL_RECORD = CHECK.with_name("SyscallRecord.lean")
CIRCUIT_RUN = CHECK.with_name("CircuitRun.lean")
CURVE_ROOT = CHECK.with_name("CurveRoot.lean")
MODULAR_INVERSE = CHECK.with_name("ModularInverse.lean")
DICT_SQUASH = CHECK.with_name("DictSquash.lean")
HOST_REPLY = CHECK.with_name("HostReply.lean")
UNWRAP = CHECK.with_name("Unwrap.lean")
ARRAY_BUILD = CHECK.with_name("ArrayBuild.lean")
SITED = CHECK.with_name("Sited.lean")
SITE_RULES = CHECK.with_name("SiteRules.lean")
EXECUTABLE = CHECK.parents[1] / "SierraCasm/Executable.lean"
CALL_SITE = BRIDGE.with_name("CallSite.lean")
CALL_SITES = EXECUTABLE.with_name("CallSites.lean")
CALL_RECEIPT = EXECUTABLE.with_name("CallReceipt.lean")
CALL_COUNTED = EXECUTABLE.with_name("CallCounted.lean")
TYPE_INFO = Path("spec/HairyCairoSpec/Sierra/TypeInfo.lean")
FRAME = MATH.with_name("Frame.lean")
FRAME_BRIDGE = BRIDGE.with_name("MathFrame.lean")
FRAME_CHECK = CHECK.with_name("Frame.lean")
FRAME_LAYOUT = CHECK.with_name("FrameLayout.lean")
ARRAY = MATH.with_name("Array.lean")
ARRAY_BRIDGE = BRIDGE.with_name("MathArray.lean")
ARRAY_CHECK = CHECK.with_name("Array.lean")
TRACKING = MATH.with_name("Tracking.lean")
TRACKING_BRIDGE = BRIDGE.with_name("MathTracking.lean")
TRACKING_CHECK = CHECK.with_name("Tracking.lean")
SITE = CHECK.with_name("Site.lean")
JUMP = MATH.with_name("Jump.lean")
JUMP_BRIDGE = BRIDGE.with_name("MathJump.lean")
JUMP_CHECK = CHECK.with_name("Jump.lean")
ALIGN = MATH.with_name("Align.lean")
ALIGN_BRIDGE = BRIDGE.with_name("MathAlign.lean")
PAIR = MATH.with_name("PairConstant.lean")
PAIR_BRIDGE = BRIDGE.with_name("MathPairConstant.lean")
PAIR_CHECK = CHECK.with_name("PairConstant.lean")
SCALAR = MATH.with_name("ScalarConstant.lean")
SCALAR_BRIDGE = BRIDGE.with_name("MathScalarConstant.lean")
SCALAR_CHECK = CHECK.with_name("ScalarConstant.lean")
ENUM = MATH.with_name("Enumeration.lean")
ENUM_BRIDGE = BRIDGE.with_name("MathEnumeration.lean")
ENUM_CHECK = CHECK.with_name("Enumeration.lean")
WORD = MATH.with_name("WordWitness.lean")
WORD_BRIDGE = BRIDGE.with_name("MathWordWitness.lean")
WORD_CHECK = CHECK.with_name("WordWitness.lean")
LOCAL = Path("spec/HairyCairoSpec/Refine/LocalWitness.lean")
PROOFS = LOCAL.parent / "Libfuncs"
NARROWING = MATH.with_name("Narrowing.lean")
NARROW_SHARED = BRIDGE.with_name("MathNarrowing.lean")
DOWNCAST_BRIDGE = BRIDGE.with_name("MathDowncast.lean")
NARROW_SOURCE = CHECK.with_name("NarrowSource.lean")
DOWNCAST_CHECK = CHECK.with_name("Downcast.lean")
ADDRESS = MATH.with_name("Address.lean")
ADDRESS_BRIDGE = BRIDGE.with_name("MathAddress.lean")
ADDRESS_CHECK = CHECK.with_name("Address.lean")

PACKET = MATH.with_name("Composite.lean")
PACKET_BRIDGE = BRIDGE.with_name("MathComposite.lean")
PACKET_SHAPE = CHECK.with_name("CompositeShape.lean")
PACKET_EDGES = CHECK.with_name("CompositeEdges.lean")
PACKET_SOURCE = CHECK.with_name("CompositeSource.lean")
PACKET_CHECK = CHECK.with_name("Composite.lean")

# Each row names the obligation whose proof must fail, and the single edit.
PACKED_BRIDGE = BRIDGE.with_name("MathPacked.lean")
REP_BRIDGE = BRIDGE.with_name("MathReinterpret.lean")

MUTATIONS = [
    (PACKED_BRIDGE, "unique", "z.add b = a", "z.add a = b"),
    (PACKED_BRIDGE, "unique", "z.mul b = a", "z.mul b ≠ a"),
    (PACKED_BRIDGE, "result", "op = .div → b ≠ base 0", "op = .div → a ≠ base 0"),
    (PACKED_BRIDGE, "result", "Qm.Domain scalar a ∧ Qm.Domain scalar b", "Qm.Domain false a ∧ Qm.Domain scalar b"),
    (PACKED_BRIDGE, "step", "[a.pack,b.pack,z.pack]", "[b.pack,a.pack,z.pack]"),
    (PACKED_BRIDGE, "step", "⟨1,13,10⟩", "⟨1,12,10⟩"),
    (PACKED_BRIDGE, "realized", "c.Setting sem unary mem plain xs", "c.Setting sem unary mem plain xs.reverse"),
    (REP_BRIDGE, "typed", ".base, [x] => x.val < 2^251 - 256", ".base, [x] => x.val ≤ 2^251"),
    (REP_BRIDGE, "typed", ".m31, [x] => x.val < 2^31 - 1\n", ".m31, [x] => x.val < 2^31\n"),
    (REP_BRIDGE, "typed", ".nullableBox, [x] => x ≠ 0", ".nullableBox, [x] => x = 0"),
    (REP_BRIDGE, "conditional", "steps [v] 0 [v] := by", "steps [v] 1 [v] := by"),
    (REP_BRIDGE, "realized", "s s 0 [v] 0 [v]", "s s 0 [v] 0 [v.reverse]"),
    (PACKET, "signedSelector", "else 2 * (count - index) - 1", "else 2 * (count - index) - 2"),
    (PACKET, "signedSelector", "if count ≤ 2 then index", "if count < 2 then index"),
    (PACKET, "Variant.recover", "List.replicate v.padding (embed 0) ++ payload",
     "payload ++ List.replicate v.padding (embed 0)"),
    (PACKET, "injected", "v.padding (embed 0)", "v.padding (embed 1)"),
    (PACKET, "nominal", "(s.1,cells),(view,cells)", "(s.1,cells),(s.1,cells)"),
    (PACKET, "nominal", ":= v.capacity - v.member.2", ":= v.capacity - v.member.2 + 1"),
    (PACKET, "Rule.read_iff", "if id = l.id then cut", "if id ≠ l.id then cut"),
    (PACKET, "agree", "ms, cells, cells.length, cells.length", "ms, cells.reverse, cells.length, cells.length"),
    (PACKET_BRIDGE, "agree", "=> storeTempImpl", "=> renameImpl"),
    (PACKET_BRIDGE, "agree", "=> dupImpl", "=> dropImpl"),
    (PACKET_BRIDGE, "injected", "=> enumInitImpl (selector v.count v.index) v.padding",
     "=> enumInitImpl (selector v.count v.index) (v.padding + 1)"),
    (PACKET_BRIDGE, "agree", "mem (s.ap + i) = some e.writes[i]", "mem (s.ap + i + 1) = some e.writes[i]"),
    (PACKET_SHAPE, "flags", "p.declared.lookup n == some [true,true,copy,width == 0]",
     "p.declared.lookup n == some [true,true,true,width == 0]"),
    (PACKET_SHAPE, "sem_eq", ".snapshot .. => .dup", ".snapshot .. => .drop"),
    # Layout domain: each operation needs the root's own declared permission.
    (PACKET_SHAPE, "layoutOp_store", '| "store_temp",[] => if store then some (.store s.slot) else none',
     '| "store_temp",[] => some (.store s.slot)'),
    (PACKET_SHAPE, "layoutOp_drop", '| "drop",[] => if drop then some (.move .drop s.slot) else none',
     '| "drop",[] => some (.move .drop s.slot)'),
    (PACKET_SHAPE, "layoutOp_dup", "if copy && s.copy then some (.move .dup s.slot)",
     "if s.copy then some (.move .dup s.slot)"),
    (PACKET_SHAPE, "opaqueShape_slot", "(opaqueTree p 64 4096 id).filter fun s => s.slot.1 == id",
     "(opaqueTree p 64 4096 id).filter fun s => s.slot.2 == id"),
    (PACKET_SHAPE, "layoutRule_permitted", "let (store,drop,copy,_) ← permissions p id",
     "let (store,drop,copy,_) ← permissions p (id+1)"),
    # Opaque-leaf permissions are recomputed from the declarations, never
    # taken from the producer's declared flags alone.
    (PACKET_SHAPE, "permissions_upstream", "if recompute p n == some ⟨store,drop,copy,empty⟩ then",
     "if (recompute p n).isSome then"),
    (PACKET_SHAPE, "infoTree_sound", "    HairyCairoSpec.Sierra.declInfo (declOf p) d cs\n",
     "    HairyCairoSpec.Sierra.declInfo (declOf p) d cs <|> some ⟨true,true,true,false⟩\n"),
    (PACKET_SHAPE, "layoutRule_upstream", "(declOf p) s.1 i ∧ i.storable = true) ∧",
     "(declOf p) s.1 i ∧ i.duplicatable = true) ∧"),
    (TYPE_INFO, "HasInfo.unique", "(step : declInfo decl d cs = some i)", "(step : (declInfo decl d cs).isSome)"),
    (PACKET_SHAPE, "build_eq", ".enumInit (selector v.count v.index) v.padding",
     ".enumInit (selector v.count v.index) (v.padding + 1)"),
    (PACKET_EDGES, "included", "List.range bs.length", "List.range 1"),
    (PACKET_EDGES, "included", "return (b.target.getD (i+1)", "return (b.target.getD (i+2)"),
    (PACKET_SOURCE, "producer_slot", "br.refsOut[pos]? == some ref", "br.refsOut[0]? == some ref"),
    (PACKET_SOURCE, "producer_slot", "types[pos]? == some a.2", "types[pos]? == some a.1"),
    (PACKET_SOURCE, "producer_slot", "let types ← k.outputs[e.number]?", "let types ← k.outputs[0]?"),
    (PACKET_SOURCE, "producer_slot", "if k.transport then prior else []", "if k.transport then [] else prior"),
    (PACKET_SOURCE, "origin", "prev.all fun e =>", "prev.any fun e =>"),
    (PACKET_SOURCE, "origin", "then entry u i a && prev.isEmpty", "then entry u i a"),
    (PACKET_CHECK, "actual", "(impl q.rule).build 0 q.inputs = some c",
     "(impl q.rule).build 0 q.outputs = some c"),
    (PACKET_CHECK, "layout_law", "(fit : r.Fits) {ms : List (Packet Felt)}",
     "(fit : r.Fits ∨ True) {ms : List (Packet Felt)}"),
    (LOCAL_REPORT, "packet_at", "compAt p c t m checked.val.envs i = some q.compiled := by",
        "compAt p c t m checked.val.envs (i+1) = some q.compiled := by"),
    (LOCAL_REPORT, "sited_at", "compAt p c t m checked.val.envs i = some q.compiled\n\n",
        "compAt p c t m checked.val.envs (i+1) = some q.compiled\n\n"),
    (CURSOR_SIGNATURE, "call_positions", "f.rets.count ty == 1", "f.rets.count ty == 2"),
    (CURSOR_SIGNATURE, "call_positions", "ins.idxOf ty,f.rets.idxOf ty", "ins.idxOf ty,ins.idxOf ty"),
    (CURSOR_SIGNATURE, "call_positions", "ins.count ty == 1", "ins.count ty == 0"),
    (CURSOR_ORIGIN, "parameter_unique", "v == x || t == u.q.ty) = [(x,u.q.ty)]", "v == x && t == u.q.ty) = [(x,u.q.ty)]"),
    (CURSOR_ORIGIN, "parameter_unique", "f.params.map Prod.fst).idxOf x]? = LocalStore.binding u.r i x\n",
     "f.params.map Prod.fst).idxOf x + 1]? = LocalStore.binding u.r i x\n"),
    (CURSOR_ORIGIN, "carry_value", "some (ref.shift n)", "some (ref.shift (n+1))"),
    (CURSOR_ORIGIN, "carry_value", "if ref.noAp then some ref", "if !ref.noAp then some ref"),
    (CURSOR_ORIGIN, "oneCell", "fun ref => ref.length == 1", "fun ref => ref.length == 2"),
    (CURSOR_ORIGIN, "before", "(List.range bs.length).all fun n", "(List.range 1).all fun n"),
    (CURSOR_ORIGIN, "before", "let j := b.target.getD (i+1)", "let j := b.target.getD (i+2)"),
    (CURSOR_ORIGIN, "before", "(mark w i).any", "(mark w j).any"),
    (CURSOR_ORIGIN, "rooted", "if Messages.owner u.p i == i then entry u i x",
     "if Messages.owner u.p i == i then true"),
    (CURSOR_ORIGIN, "incoming_refs", "x = y ∧ x ∉ args ∧ x ∉ b.results ∧\n    (arm",
     "x = y ∧ x ∉ args ∧ x ∈ b.results ∧\n    (arm"),
    (CURSOR_ORIGIN, "incoming_refs", "(carry edge.apChange)) = LocalStore.binding",
     "(carry (some 0))) = LocalStore.binding"),
    (CURSOR_ORIGIN, "incoming_refs", "br.refsOut[k.output]?", "br.refsOut[k.input]?"),
    (CURSOR_ORIGIN, "incoming_refs", "Connects k args bs b x y ∧", "Connects k args bs b y x ∧"),
    (CURSOR_ORIGIN, "incoming_refs", "i < j ∧ Messages.owner u.p i = Messages.owner u.p j ∧\n    (Pass",
     "i ≤ j ∧ Messages.owner u.p i = Messages.owner u.p j ∧\n    (Pass"),
    (CURSOR_CHECK, "complete", "Origin.FromEntry (scope receipt q) receipt.site.index q.input",
     "Origin.FromEntry (scope receipt q) receipt.site.index q.output"),
    (NARROW_SHARED, "selector", "f = 0 ↔ limit ≤ x", "f = 0 ↔ limit < x"),
    (DOWNCAST_BRIDGE, "flag", "mem s.ap = some f", "mem (s.ap+1) = some f"),
    (ADDRESS_BRIDGE, "flag", "mem (s.ap+4) = some f", "mem (s.ap+3) = some f"),
    (ADDRESS, "embed_iff", "if x < limit then some x", "if x ≤ limit then some x"),
    (ADDRESS, "bounded", "b < bound % top ∧ v = a * (bound / top) + b ∧",
     "b ≤ bound % top ∧ v = a * (bound / top) + b ∧"),
    (ADDRESS, "determined", "arm = 1 ∧ limit ≤ x", "arm = 0 ∧ limit ≤ x"),
    (ADDRESS, "exists_split", "top, v - top * (bound / top)", "top, v - top * (bound / top) + 1"),
    (ADDRESS_BRIDGE, "build", "choice.failure 28], 3, some", "choice.failure 29], 3, some"),
    (ADDRESS_BRIDGE, "split_read", "mem (p.val+1) = some lo", "mem (p.val+2) = some lo"),
    (ADDRESS_BRIDGE, "observation", "x.val) [a.val,b.val,c.val]", "x.val) [b.val,a.val,c.val]"),
    (ADDRESS_BRIDGE, "realized", "lo + d, 0, v] [hi, lo, lo + d]", "lo + d, 1, v] [hi, lo, lo + d]"),
    (ADDRESS_BRIDGE, "realized", "lo + d, 1] [hi, lo, lo + d]", "lo + d, 1] [lo, hi, lo + d]"),
    (ADDRESS_BRIDGE, "projected", ".literal n => [.imm n]", ".literal n => [.imm (n+1)]"),
    (ADDRESS_CHECK, "checkedCast", "if x < limit then [rc,k.addr]", "if x < limit then [rc,k.field]"),
    (ADDRESS_CHECK, "checkedProjection", "id = k.addr ∧ out = k.field", "id = k.field ∧ out = k.addr"),
    (LOCAL_REPORT, "address_at", 'if (Address.family d.generic).isSome then\n    address',
     'if d.generic = "storage_address_to_felt252" then\n    address'),
    (NARROWING, "forced", "else x - dst", "else x - dst + 1"),
    (NARROWING, "forced", "range : y < 2^128", "range : y ≤ 2^128"),
    (NARROWING, "forced", "b = 1 ∧ x = y + dst", "b = 0 ∧ x = y + dst"),
    (NARROW_SHARED, "answer_eq", "fromField limit p x uses uses", "fromField limit p x uses (uses + 1)"),
    (DOWNCAST_BRIDGE, "build", "⟨a.code 17, [a.success", "⟨a.code 18, [a.success"),
    (DOWNCAST_BRIDGE, "observation", "mem p.val = some y", "mem (p.val+1) = some y"),
    (DOWNCAST_BRIDGE, "realized", "realize [1, x + k] [x + k]", "realize [0, x + k] [x + k]"),
    (DOWNCAST_BRIDGE, "realized", "realize [0,y] [y]", "realize [0,y] [0]"),
    (NARROW_SOURCE, "included", "b.target.getD (i+1) == j", "b.target.getD (i+1) == j+1"),
    (NARROW_SOURCE, "verified", "prev.all fun e =>", "prev.any fun e =>"),
    (DOWNCAST_CHECK, "complete", "checks = [word (2^k.output) x]", "checks = [x]"),
    (LOCAL_REPORT, "downcast_at", 'if d.generic = "downcast" then narrowing',
     'if d.generic = "upcast" then narrowing'),
    (CURSOR, "offset", "-32768 ≤ i ∧ i < 32768", "-32768 ≤ i ∧ i ≤ 32768"),
    (CURSOR, "address", "(i ≤ -3 ∨ 0 ≤ i)", "(i ≤ -1 ∨ 0 ≤ i)"),
    (CURSOR, "materialize", "base + delta < 2^64", "base + delta ≤ 2^64"),
    (CURSOR, "evaluate", ".literal _ k => delta = k", ".literal _ k => delta = k+1"),
    (CURSOR, "size", ".literal _ _ => 2", ".literal _ _ => 1"),
    (CURSOR_BRIDGE, "built", "ResOperand.deref (location r)", "ResOperand.deref ⟨.fp, 0⟩"),
    (CURSOR_BRIDGE, "built", ".binOp .add (location r) (.imm k)\n    | .indexed",
     ".binOp .add (location r) (.imm (k + 1))\n    | .indexed"),
    (CURSOR_BRIDGE, "built", "[[.binOp .add ⟨.fp,f⟩", "[[.binOp .mul ⟨.fp,f⟩"),
    (CURSOR_BRIDGE, "built", ".assertEq ⟨.ap,0⟩ rhs, true", ".assertEq ⟨.ap,0⟩ rhs, false"),
    (CURSOR_BRIDGE, "built", "[instruction a], [⟨.fallthrough, 1, 1, [stackRef 1]", "[instruction a], [⟨.fallthrough, 0, 1, [stackRef 1]"),
    (CURSOR_BRIDGE, "base", "then Felt.ofNat' b else Felt.ofNat' d",
     "then Felt.ofNat' d else Felt.ofNat' d"),
    (CURSOR_BRIDGE, "step", "start.ap then Felt.ofNat' (b+d)", "start.ap then Felt.ofNat' b"),
    (CURSOR_USE, "unspent", "!xs.contains q.output && !branch.results.contains q.output",
     "!xs.contains q.input && !branch.results.contains q.output"),
    (CURSOR_USE, "unspent", "!branch.results.contains q.output", "!branch.results.contains q.input"),
    (CURSOR_USE, "unspent", "== some (ref.shift delta)", "== some (ref.shift (delta+1))"),
    (CURSOR_USE, "reaches", "xs.count q.output == 1", "xs.count q.output == 2"),
    (CURSOR_CHECK, "nominal", "q.ty, [true,false,false,false])] ∧\n    (p.libfuncs.lookup",
     "q.ty, [true,false,true,false])] ∧\n    (p.libfuncs.lookup"),
    (CURSOR_CHECK, "nominal", "j == q.ty || k.generic == q.kind", "j == q.ty && k.generic == q.kind"),
    (CURSOR_CHECK, "check_iff", "xs = [(q.ty,[Felt.ofNat' (b+d)])]",
     "xs = [(q.ty+1,[Felt.ofNat' (b+d)])]"),
    (CURSOR_CHECK, "check_iff", "width q.access,v.ap+1,v.fp,1", "width q.access,v.ap,v.fp,1"),
    (CURSOR_CHECK, "compiled", "e s.args) = some (refs q.access)", "e s.args) = some [stackRef 1]"),
    (LOCAL_REPORT, "cursor_at", "if StoreCursor.applies p d then cursorStore p d ctx receipt",
     "if StoreCursor.applies p d then store p d ctx"),
    (REDEPOSIT, "Lineage.conserved", "Handoff x [x] [y] y", "Handoff x [x,x] [y] y"),
    (REDEPOSIT, "Lineage.conserved", "Handoff x [x] [y] y", "Handoff x [x] [y,y] y"),
    (REDEPOSIT, "Lineage.conserved", "event.1.length ≤ 1", "event.1.length = 1"),
    (GAS_READ, "exact_read", "g < 2^64 ∧ token = g", "g ≤ 2^64 ∧ token = g"),
    (GAS_READ, "exact_read", "token = g ∧ value < 2^128", "token = value ∧ value < 2^128"),
    (GAS_READ, "exact_read", "(value : Int) - g = op.extra", "(g : Int) - value = op.extra"),
    (GAS_READ, "exact_read", "g : Nat) := g + op.extra", "g : Nat) := g + op.extra + 1"),
    (GAS_READ, "total", "∀ g, g < 2^64 → ∃ t z", "∀ g, g+1 < 2^64 → ∃ t z"),
    (GAS_READ, "same", "| .available => 0", "| .available => 1"),
    (GAS_READ, "exact_result", "| .unspent n => n", "| .unspent n => n + 1"),
    (READ_BRIDGE, "exact_result", "⟨0,[[g],[Felt.ofNat'", "⟨1,[[g],[Felt.ofNat'"),
    (READ_BRIDGE, "exact_result", "⟨0,[[g],[Felt.ofNat'", "⟨0,[[0],[Felt.ofNat'"),
    (READ_BRIDGE, "built", "then .deref c else", "then .imm 0 else"),
    (READ_BRIDGE, "built", "else .binOp .add c", "else .binOp .sub c"),
    (READ_BRIDGE, "built", "[⟨.fallthrough,0,0,output c op⟩]", "[⟨.fallthrough,1,0,output c op⟩]"),
    (READ_BRIDGE, "exited", "t = s ∧ n = 0", "t = s ∧ n = 1"),
    (READ_CHECK, "paid", "solution.amount i = (n : Int)", "solution.amount i = (n : Int)+1"),
    (READ_CHECK, "paid", "some [(i+1,.unspent 0)]", "some [(i+1,.regular 0)]"),
    (READ_CHECK, "binding", "a.table.usages.lookup i = some (List.replicate 7 0)",
     "a.table.usages.lookup i = some (List.replicate 7 1)"),
    (READ_CHECK, "binding", "md.gas.lookup i = amount op", "md.gas.lookup (i+1) = amount op"),
    (READ_CHECK, "binding", "ctx.gas = amount q.op ∧ ctx.tokens = []",
     "ctx.gas = amount q.op ∧ ctx.tokens = [1]"),
    (READ_CHECK, "binding", "d.args.length = 0 ∧ Automatic.gasId p = some q.gas",
     "d.args.length = 1 ∧ Automatic.gasId p = some q.gas"),
    (READ_CHECK, "binding", "wordId p = some q.word ∧ q.gas ≠ q.word ∧ q.token ≠ q.value",
     "wordId p = some q.gas ∧ q.gas ≠ q.word ∧ q.token ≠ q.value"),
    (READ_CHECK, "binding", "(s.index,.gas_metadata) ∈ r.uses", "(s.index+1,.gas_metadata) ∈ r.uses"),
    (READ_CHECK, "binding", "r.envs (s.index+1)", "r.envs s.index"),
    (READ_CHECK, "compiled", "some (refs q.cell) ∧", "some (refs ⟨.fp,-3⟩) ∧"),
    (READ_CHECK, "evaluator", "decide (u.inputs = [scalar .gas]", "decide (u.inputs = [scalar (.word 128)]"),
    (READ_CHECK, "provenance", "GasFlow.checked p r s.index q.gas q.input q.token",
     "GasFlow.checked p r s.index q.gas q.input q.value"),
    (READ_CHECK, "check_iff", "Law q.op g.val token.val value.val", "Law q.op g.val value.val token.val"),
    (READ_CHECK, "check_iff", "Placed q.cell s ∧ t = s ∧ n = 0)", "Placed q.cell s ∧ t.ap = s.ap ∧ n = 0)"),
    (READ_CHECK, "check_iff", "decide (rules = version ∧ x = q.gas ∧ branch = 0",
     "decide (rules = version ∧ x = q.gas ∧ branch = 1"),
    (LOCAL_REPORT, "gas_read_at", 'd.generic = "get_unspent_gas" then gasRead',
     'd.generic = "get_unspent_gas_extra" then gasRead'),
    (GAS_FLOW, "single", "let [(x,[_])] := env.filter", "let (x,[_]) :: _ := env.filter"),
    (GAS_FLOW, "handoff", "k.project xs = [] ∧ k.project ys = [] ∧ y = x",
     "k.project xs = [] ∧ k.project ys = [] ∧ y = y"),
    (GAS_FLOW, "handoff", "k.project xs = [x] ∧ k.project ys = [y]",
     "k.project xs = [x,x] ∧ k.project ys = [y]"),
    (GAS_FLOW, "refund", '"redeposit_gas" => plain 1 [1] (.move 0 0)',
     '"redeposit_gas" => plain 1 [1] (.move 0 1)'),
    (GAS_FLOW, "edge", "bs.all (allowed p r k i x xs a)", "bs.any (allowed p r k i x xs a)"),
    (GAS_FLOW, "returned", "xs[k.rets.idxOf k.ty]? = some x ∧ k.project xs = [x])",
     "xs[k.rets.idxOf k.ty]? = some x ∧ (k.project xs).contains x)"),
    (GAS_FLOW, "incoming", "¬ (k.start ≤ b.target.getD", "¬ (k.start < b.target.getD"),
    (GAS_FLOW, "reachable", "i == k.start || leads p (i-1) i", "i == k.start+1 || leads p (i-1) i"),
    (GAS_FLOW, "witness", "Owns p r k i x ∧ Owns p r k (i+1) y)",
     "Owns p r k i x ∧ Owns p r k i y)"),
    (REFUND_CHECK, "provenance", "GasFlow.checked p r s.index q.id q.input q.result",
     "GasFlow.checked p r s.index q.id q.result q.input"),
    (REFUND_CHECK, "funded_headroom", "solution.reserve entry < 2^64", "solution.reserve entry ≤ 2^64"),
    (REFUND_CHECK, "funded_headroom", "fees : 0 ≤ (es.map", "fees : -1 ≤ (es.map"),
    (REFUND_CHECK, "funded_headroom", "solution.amount)).sum ≤ initial)",
     "solution.amount)).sum ≤ initial+1)"),
    (REDEPOSIT, "exact_credit", "g + k < 2^64", "g + k ≤ 2^64"),
    (REDEPOSIT, "exact_credit", "(z : Int) - g = k", "(g : Int) - z = k"),
    (REDEPOSIT, "exact_credit", "def credit (k g : Nat) := g + k", "def credit (k g : Nat) := k"),
    (REDEPOSIT, "uniform", "∀ g, g < 2^64", "∀ g, g + 1 < 2^64"),
    (REDEPOSIT, "conservation", "before - (after + fee)", "before - after + fee"),
    (REFUND_BRIDGE, "exact_result", "⟨0, [[Felt.ofNat' (credit k g.val)]]⟩", "⟨1, [[Felt.ofNat' (credit k g.val)]]⟩"),
    (REFUND_BRIDGE, "built", "then .deref c else", "then .imm 0 else"),
    (REFUND_BRIDGE, "built", "else .binOp .add c (.imm k)", "else .binOp .sub c (.imm k)"),
    (REFUND_BRIDGE, "built", "[⟨.fallthrough,0,0,output c k⟩]", "[⟨.fallthrough,1,0,output c k⟩]"),
    (REFUND_BRIDGE, "exited", "t = s ∧ n = 0", "t = s ∧ n = 1"),
    (REFUND_BRIDGE, "start_placed", "⟨pc,2^15,2^15⟩", "⟨pc,2^15,2^15-1⟩"),
    (REFUND_CHECK, "transfer", "a.settlement.solution.amount i = (k : Int)",
     "a.settlement.solution.amount i = (k : Int)+1"),
    (REFUND_CHECK, "transfer", "some [(i+1,.redeposit 0)]", "some [(i+1,.redeposit 1)]"),
    (REFUND_CHECK, "binding", "a.table.usages.lookup i = some (List.replicate 7 0)",
     "a.table.usages.lookup i = some (List.replicate 7 1)"),
    (REFUND_CHECK, "binding", "md.usages.lookup i = none ∧ md.gas.lookup i = some k",
     "md.usages.lookup i = none ∧ md.gas.lookup (i+1) = some k"),
    (REFUND_CHECK, "binding", "ctx.gas = some q.amount ∧ ctx.tokens = []",
     "ctx.gas = some q.amount ∧ ctx.tokens = [1]"),
    (REFUND_CHECK, "binding", "d.args.length = 0 ∧ Automatic.gasId p = some q.id",
     "d.args.length = 1 ∧ Automatic.gasId p = some q.id"),
    (REFUND_CHECK, "binding", "r.envs (s.index+1)", "r.envs s.index"),
    (REFUND_CHECK, "binding", "(s.index,.gas_metadata) ∈ r.uses", "(s.index+1,.gas_metadata) ∈ r.uses"),
    (REFUND_CHECK, "compiled", "some (refs q.cell) ∧", "some (refs ⟨.fp,-3⟩) ∧"),
    (REFUND_CHECK, "check_iff", "branch = 0 ∧ out = q.id ∧\n      Balance",
     "branch = 1 ∧ out = q.id ∧\n      Balance"),
    (REFUND_CHECK, "check_iff", "Balance q.amount g.val z.val ∧ Placed", "Balance q.amount z.val g.val ∧ Placed"),
    (REFUND_CHECK, "check_iff", "t = s ∧ n = 0)", "t.ap = s.ap ∧ n = 0)"),
    (LOCAL_REPORT, "redeposit_at", 'if d.generic = "redeposit_gas" then redeposit',
     'if d.generic = "get_unspent_gas" then redeposit'),
    (LOCAL_BOX, "separate", "a.slot + a.width ≤ a.frame", "a.slot + a.width ≤ a.frame+1"),
    (LOCAL_BOX, "separate", "pc + a.width + a.depth ≤ fp", "pc + a.depth ≤ fp"),
    (LOCAL_BOX, "separate", "heap + a.width < 2^64", "heap < 2^64"),
    (LOCAL_BOX, "exact_result", "(0, [(id,xs)])", "(0, [(id,xs.reverse)])"),
    (LOCAL_BOX, "exited", "(pc + a.width, ap, fp, a.width)", "(pc + a.width, ap, fp, 1)"),
    (LOCAL_BOX, "exited", "(pc + a.width, ap, fp, a.width)", "(pc + a.width, ap+1, fp, a.width)"),
    (LOCAL_BOX_BRIDGE, "listed", ".doubleDeref (pointer a) j), false", ".doubleDeref (pointer a) j), true"),
    (LOCAL_BOX_BRIDGE, "built", ".fallthrough, 0, a.width, [localCells a.slot a.width]",
        ".fallthrough, 0, a.width, [localCells (a.slot+1) a.width]"),
    (LOCAL_BOX_BRIDGE, "read_iff", "mem (base + i) = some x[i]", "mem (base + i+1) = some x[i]"),
    (LOCAL_BOX_BRIDGE, "blocks", "x[i-base a]?.getD 0", "x[i-base a+1]?.getD 0"),
    (LOCAL_BOX_BRIDGE, "blocks", "x[i-(fp a + a.slot)]?.getD 0", "x[i-(fp a + a.slot)+1]?.getD 0"),
    (LOCAL_BOX_BRIDGE, "ptr_read", "else if i = 2+a.width then Felt.ofNat' (base a)",
        "else if i = 2+a.width then Felt.ofNat' (base a+1)"),
    (LOCAL_BOX_CHECK, "pointer_type", "src.var = q.ptrVar ∧ src.position = 1 ∧\n      produced",
        "src.var = q.ptrVar ∧ src.position = 0 ∧\n      produced"),
    (LOCAL_BOX_CHECK, "pointer_type", 'produced p md s src.producer = some ("array_snapshot_pop_front"',
        'produced p md s src.producer = some ("array_pop_front"'),
    (LOCAL_BOX_CHECK, "pointer_type", "q.key.plan.stop+1 ∧ q.depth = 3 ∧\n    (p.funcs.find?",
        "q.key.plan.stop+2 ∧ q.depth = 3 ∧\n    (p.funcs.find?"),
    (LOCAL_BOX_CHECK, "source", 'some ("Box", some q.key.item.ty)', 'some ("Snapshot", some q.key.item.ty)'),
    (LOCAL_BOX_CHECK, "source", 'q.ptrVar,q.source.var,"unbox"', 'q.ptrVar,q.source.var,"rename"'),
    (LOCAL_BOX_CHECK, "opening_at", "some [[.deref (pointer q.access)]]",
        "some [[.deref ⟨.ap,-3⟩]]"),
    (LOCAL_BOX_CHECK, "physical", "s.image.hintsIn s.pc (s.pc+a.width) = []\n\ninstance",
        "s.image.hintsIn s.pc (s.pc+1) = []\n\ninstance"),
    (LOCAL_BOX_CHECK, "check_iff", "old = x ∧ answer = result", "old.length = x.length ∧ answer = result"),
    (LOCAL_BOX_CHECK, "check_iff", "id = q.key.item.ty ∧\n      q.ty.Valid x ∧ old = x ∧ answer",
        "id = q.key.item.ty ∧\n      old = x ∧ answer"),
    (LOCAL_MODEL, "separate", "a.slot < a.frame ∧", "a.slot ≤ a.frame ∧"),
    (LOCAL_MODEL, "separate", "fp + a.frame + a.depth ≤ ap", "fp + a.frame ≤ ap"),
    (LOCAL_MODEL, "separate", "0 < a.depth ∧", "0 ≤ a.depth ∧"),
    (LOCAL_MODEL, "exact_result", "(0, [(id, [x])])", "(1, [(id, [x])])"),
    (LOCAL_MODEL, "exact_result", "(0, [(id, [x])])", "(0, [(id+1, [x])])"),
    (LOCAL_MODEL, "exited", "(pc+1, ap, fp, 1)", "(pc+1, ap+1, fp, 1)"),
    (LOCAL_MODEL, "exited", "(pc+1, ap, fp, 1)", "(pc+2, ap, fp, 1)"),
    (LOCAL_MODEL, "conserved", "(live i).toNat = uses i +", "(live i).toNat = uses j +"),
    (LOCAL_BRIDGE, "built", "(.deref (src a)), false", "(.deref (src a)), true"),
    (LOCAL_BRIDGE, "step", "(dstA := 16+a.slot)", "(dstA := 16+a.slot+1)"),
    (LOCAL_BRIDGE, "step", "⟨2, 16 + a.frame + a.depth, 16⟩", "⟨2, 17 + a.frame + a.depth, 16⟩"),
    (LOCAL_BRIDGE, "built", ".fallthrough, 0, 1, [[.deref (dst a)]]", ".fallthrough, 0, 1, [[.deref (src a)]]"),
    (LOCAL_BRIDGE, "cells", "addr = 16+a.slot ∨", "addr = 17+a.slot ∨"),
    (LOCAL_BRIDGE, "step", "(op1A := 16+a.frame)", "(op1A := 16+a.frame+1)"),
    (TOKEN, "token_reference", "(· == localCells k.slot k.item.width)", "(· == localCells (k.slot+1) k.item.width)"),
    (TOKEN, "never_redefined", "!b.results.contains k.item.result", "!b.results.contains k.item.wrapper"),
    (TOKEN, "edge_balance", "uses p k i + (live r k j).toNat)", "(live r k j).toNat)"),
    (TOKEN, "edge_balance", "decide (Owned p k j) &&", "decide (Owned p k i) &&"),
    (TOKEN, "single", "∧ live r k k.plan.stop ∧", "∧ live r k k.store ∧"),
    (TOKEN, "consumed", "!live r k i && !args.contains", "!args.contains"),
    (TOKEN, "consumption", 'd.generic == "drop" &&', 'd.generic == "dup" &&'),
    (TOKEN, "consumption", "Frame.argument d == some k.item.wrapper", "Frame.argument d == some k.item.ty"),
    (LOCAL_SOURCE, "producer", "data.2[src.position]?", "data.2[src.position+1]?"),
    (LOCAL_SOURCE, "producer", "data.1[src.position]?", "data.1[src.position+1]?"),
    (LOCAL_SOURCE, "at_origin", "(← st.branches.head?).refsOut[src.position]?", "(← st.branches.head?).refsOut[0]?"),
    (LOCAL_SOURCE, "no_join", "j ≤ src.producer || k.store < j", "j ≤ src.producer || k.store ≤ j"),
    (LOCAL_SOURCE, "survives", "!args.contains x && !ids.contains x", "!args.contains x && !args.contains x"),
    (LOCAL_SOURCE, "survives", "x == some (ref.shift delta)", "x == some (ref.shift (delta+1))"),
    (LOCAL_CHECK, "identity", "q.key.store = s.index ∧", "q.key.store = s.index+1 ∧"),
    (LOCAL_CHECK, "identity", "Frame.argument d = some q.key.item.ty ∧", "Frame.argument d = some q.key.item.wrapper ∧"),
    (LOCAL_CHECK, "identity", "s.args = [q.key.item.result, q.source.var]", "s.args = [q.source.var, q.key.item.result]"),
    (LOCAL_CHECK, "physical", "some (refs q.access) ∧\n    s.Fallthrough p .storeLocal 2 1 (some 0)", "some (refs q.access) ∧\n    s.Fallthrough p .storeLocal 2 1 (some 1)"),
    (LOCAL_CHECK, "physical", "s.image.slice s.pc 1 = wordsOf (fragment", "s.image.slice s.pc 2 = wordsOf (fragment"),
    (LOCAL_CHECK, "physical", "s.image.hintsIn s.pc (s.pc+1) = []\n\ninstance", "s.image.hintsIn s.pc (s.pc+2) = []\n\ninstance"),
    (LOCAL_CHECK, "check_iff", "old = x ∧ a = result id x", "a = result id x"),
    (LOCAL_CHECK, "check_iff", "id = q.key.item.ty ∧ q.ty.Valid [x] ∧\n      old", "id = q.key.item.ty ∧ q.ty.Valid [0] ∧\n      old"),
    (LOCAL_CHECK, "check_iff", "a = result id x ∧ Placed", "a = result u x ∧ Placed"),
    (LOCAL_CHECK, "compiled", "Refine.Env.get e s.args) = some", "Refine.Env.get e s.args.reverse) = some"),
    (LOCAL_REPORT, "local_store_at", 'if d.generic = "store_local" then\n    localStore p d ctx receipt',
        'if d.generic = "store_local" then store p d ctx'),
    (LOCAL_REPORT, "local_store_at", 'if d.generic = "store_local" then\n    localStore p d ctx receipt',
        'if d.generic = "store_local" then\n    localStore p d ctx (site := site) none'),
    (TOKEN, "from_entry", "=> args.count k.item.result", "=> 1 + args.count k.item.result"),
    (LOCAL_CHECK, "spent", "q.key.item.result ≠ q.source.var", "q.key.item.wrapper ≠ q.source.var"),
    (FRAME, "next", "size (xs.take i)", "size (xs.take (i+1))"),
    (FRAME, "next", "(xs.map Local.width).sum", "(xs.map Local.width).sum - 1"),
    (FRAME, "allocation_iff", "(0, [(x.wrapper, x.width)])", "(0, [(x.ty, x.width)])"),
    (FRAME, "finalized", "(pc + 2, fp + n, fp, 1)", "(pc + 2, fp + n + 1, fp, 1)"),
    (FRAME, "finalized", "(pc + 2, fp + n, fp, 1)", "(pc + 1, fp + n, fp, 1)"),
    (FRAME_BRIDGE, "allocation_iff", "(x.wrapper, v.length)", "(x.wrapper, 0)"),
    (FRAME_BRIDGE, "built", "[localCells slot width]", "[localCells (slot+1) width]"),
    (FRAME_BRIDGE, "reserve_built", ".addAp (.imm k), false", ".addAp (.imm (k+1)), false"),
    (FRAME_BRIDGE, "advance", "(op1A := s.pc+1)", "(op1A := s.pc+2)"),
    (FRAME_BRIDGE, "advance", "  fresh : s.ap = s.fp", "  fresh : s.ap = s.fp+1"),
    (FRAME_BRIDGE, "arbitrary", "v[a-(16+slot)]?", "v[a-(16+slot)+1]?"),
    (FRAME_LAYOUT, "layouts", "p.sizes.lookup id == some ⟨shape.width, true⟩",
     "p.sizes.lookup id == some ⟨shape.width, false⟩"),
    (FRAME_LAYOUT, "layouts", 'uniqueUnary p "Uninitialized" ty', 'uniqueUnary p "NonZero" ty'),
    (FRAME_LAYOUT, "layouts", "u).all (· == [false, true, false, false]", "u).all (· == [false, true, true, false]"),
    (FRAME_CHECK, "owner", "(entries p u).map SFunc.entry = [u.start]",
     "(entries p u).map SFunc.entry = [u.start+1]"),
    (FRAME_CHECK, "owner", "some (some (pcOfCert t u.start))", "some (some (pcOfCert t u.start + 1))"),
    (FRAME_CHECK, "no_target", "j < u.start || u.stop < j", "j ≤ u.start || u.stop < j"),
    (FRAME_CHECK, "no_predecessor", "bs.all (·.target.isSome)", "bs.all (·.target.isNone)"),
    (FRAME_CHECK, "confined", "(!frameRow p i || i ≤ u.stop)", "(!frameRow p i || i ≤ u.stop+1)"),
    (FRAME_CHECK, "confined", "else u.stop < j && j < u.limit p", "else u.stop ≤ j && j < u.limit p"),
    (FRAME_CHECK, "physical", "else pcOfCert t j < pc || pc+2", "else pcOfCert t j < pc || pc+1"),
    (FRAME_CHECK, "words", "s.image.slice s.pc 2 = wordsOf", "s.image.slice s.pc 1 = wordsOf"),
    (FRAME_CHECK, "words", "s.image.hintsIn s.pc (s.pc+2) = []", "s.image.hintsIn s.pc (s.pc+1) = []"),
    (FRAME_CHECK, "allocation_at", "atRow p s (u.start+i) fun d", "atRow p s (u.start+i+1) fun d"),
    (FRAME_CHECK, "reservation_at", "atRow p s u.stop (fun d ctx a", "atRow p s (u.stop+1) (fun d ctx a"),

    (ARRAY, "allocate_iff", "some ⟨0, [[choice,choice]], 2, 1, 1⟩", "some ⟨0, [[choice,0]], 2, 1, 1⟩"),
    (ARRAY, "append_iff", "some ⟨0, [[a,(e+1) % modulus]], 1, 0, 1⟩",
     "some ⟨0, [[a,(e+2) % modulus]], 1, 0, 1⟩"),
    (ARRAY, "Owned.append", "if j = endAt then some x", "if j = endAt+1 then some x"),
    (ARRAY, "fresh_iff", "start + capacity < modulus\n  /-- No sibling", "start + capacity ≤ modulus\n  /-- No sibling"),
    (ARRAY, "owned_iff", "!taken (start+j) && decide", "taken (start+j) && decide"),
    (ARRAY_BRIDGE, "model", "⟨0,[[p,p]],2,1,1⟩", "⟨0,[[p,p]],2,0,1⟩"),
    (ARRAY_BRIDGE, "append_exact", "return p.val + k", "return p.val + k + 1"),
    (ARRAY_BRIDGE, "Exact.owned", "(destination rs m s).any (· < PRIME)", "(destination rs m s).any (· ≤ PRIME)"),
    (ARRAY_BRIDGE, "append_step", "(o := ⟨x,e,x,some x⟩)", "(o := ⟨x,e,e,some e⟩)"),
    (ARRAY_BRIDGE, "new_step", "(op1A := base high+1)", "(op1A := base high+2)"),
    (ARRAY_CHECK, "resolve_iff", 'if d.generic == "array_new" then some .allocate',
     'if d.generic == "array_new" then some .append'),
    (ARRAY_CHECK, "permissions", 'p.declared.lookup k.array = some [true,true,false,false]\n\ninstance',
     'p.declared.lookup k.array = some [true,true,true,false]\n\ninstance'),
    (ARRAY_CHECK, "decode_iff", "if i = k.array ∧ j = k.field", "if i = k.field ∧ j = k.array"),
    (ARRAY_CHECK, "binding", "rules = version ∧ predict p d fresh xs", "True ∧ predict p d fresh xs"),
    (ARRAY_CHECK, "selected", "| .append => .arrayAppend", "| .append => .arrayNew"),
    (TRACKING, "reported", "| .revoke => none", "| .revoke => some 0"),
    (TRACKING, "reported", "| .disable => some 0", "| .disable => some 1"),
    (TRACKING, "exited", "(pc, ap, fp, 0)", "(pc+1, ap, fp, 0)"),
    (TRACKING, "exited", "(pc, ap, fp, 0)", "(pc, ap+1, fp, 0)"),
    (TRACKING, "exited", "(pc, ap, fp, 0)", "(pc, ap, fp, 1)"),
    (TRACKING_BRIDGE, "exact_result", "Answer := ⟨0, []⟩", "Answer := ⟨1, []⟩"),
    (TRACKING_BRIDGE, "exited", ".fallthrough, 0, 0, []", ".fallthrough, 1, 0, []"),
    (TRACKING_BRIDGE, "exited", ".fallthrough, 0, 0, []", ".fallthrough, 0, 1, []"),
    (TRACKING_BRIDGE, "progress", "s.pc fragment.size) 0 s s", "s.pc fragment.size) 1 s s"),
    (TRACKING_CHECK, "identify", "then some .enable", "then some .disable"),
    (TRACKING_CHECK, "complete", "| .revoke => .revokeAp", "| .revoke => .passthrough"),
    (TRACKING_CHECK, "check_iff", "rules = version ∧ Admitted d ctx op ∧ xs = [] ∧ a = answer",
     "rules = version ∧ Admitted d ctx op ∧ xs = [] ∧ True"),
    (TRACKING_CHECK, "check_iff", "s.fp ∧ ap = op.change)", "s.fp ∧ ap = some 0)"),
    (TRACKING_CHECK, "required", "0 0 op.change []", "0 1 op.change []"),
    (TRACKING_CHECK, "required", "0 0 op.change []", "0 0 (some 0) []"),
    (SITE, "Site.empty", "s.args.length = inputs", "True"),
    (SITE, "Site.empty", "[(none, outs.length)]", "[(some 1, outs.length)]"),
    (SITE, "Site.statement", "some (impl.certName, 0, [])", 'some ("uncertified", 0, [])'),
    (SITE, "Site.statement", "(st.impl, st.align, st.hints)", "(st.impl, st.align, ([] : List (Nat × String)))"),

    (AUTOMATIC, "nonpositive_roundtrip", "if x.val = 0 then 0 else (x.val : Int) - PRIME",
     "if x.val = 0 then -1 else (x.val : Int) - PRIME"),
    (AUTOMATIC, "nonpositive_roundtrip", "else (x.val : Int) - PRIME", "else (x.val : Int) - PRIME + 1"),
    (AUTOMATIC, "nonpositive_iff", "nonpositiveInt x ≤ hi", "nonpositiveInt x < hi"),
    (AUTOMATIC, "nonpositive_iff", "nz → nonpositiveInt x ≠ 0", "nz → nonpositiveInt x ≠ 1"),
    (AUTOMATIC, "nonzeroCarry_iff", "0 < x.val ∧ x.val ≤ hi", "0 ≤ x.val ∧ x.val ≤ hi"),
    (AUTOMATIC, "nonzeroCarry_iff", "0 < x.val ∧ x.val ≤ hi", "0 < x.val ∧ x.val < hi"),
    (AUTOMATIC, "Typed.inhabited", "wrapped = true → lo < 0)", "wrapped = true → lo ≤ 0)"),
    (INTERVAL_REGISTRY, "dataInterval_iff", "wrapped = true ∧ lo = 0 ∧ 0 < hi.toNat",
     "wrapped = false ∧ lo = 0 ∧ 0 < hi.toNat"),
    (INTERVAL_REGISTRY, "dataInterval_iff", "wrapped = true ∧ lo = 0 ∧ 0 < hi.toNat",
     "wrapped = true ∧ lo = 1 ∧ 0 < hi.toNat"),
    (INTERVAL_REGISTRY, "dataInterval_dispatch", "arithmeticInterval lo hi wrapped\n\n",
     "arithmeticInterval lo hi false\n\n"),
    (INTERVAL_REGISTRY, "dataInterval_dispatch", "arithmeticInterval lo hi wrapped <|> dataInterval lo hi wrapped",
     "arithmeticInterval lo hi wrapped"),
    (INTERVAL_REGISTRY, "dataInterval_exact", ".nonzeroCarry hi _, k => 0 < k", ".nonzeroCarry hi _, k => 0 ≤ k"),
    (INTERVAL_REGISTRY, "dataInterval_exact", ".nonpositive lo hi nz _, k => lo ≤ k",
     ".nonpositive lo hi nz _, k => lo < k"),
    (JUMP, "lands", "base + (offset %", "base + ((-offset) %"),
    (JUMP, "jump", "pc offset, ap, fp, 1)", "pc offset, ap, fp, 2)"),
    (JUMP, "jump", "pc offset, ap, fp, 1)", "pc offset, ap+1, fp, 1)"),
    (JUMP_BRIDGE, "built_eq", ".jump (.imm offset) true", ".jump (.imm offset) false"),
    (JUMP_BRIDGE, "exited", "(t.pc,t.ap,t.fp,steps)", "(t.pc,t.ap,t.fp,steps+1)"),
    (JUMP_BRIDGE, "forward", "(op1A := s.pc+1)", "(op1A := s.pc+2)"),
    (JUMP_BRIDGE, "realized", "target < pc ∨ pc+2 ≤ target", "target ≤ pc ∨ pc+2 ≤ target"),
    (JUMP_BRIDGE, "realized", "code)[a - pc]?", "code)[a - pc + 1]?"),
    (JUMP_CHECK, "displacement_eq", "(e.target : Int) - e.pc", "(e.pc : Int) - e.target"),
    (JUMP_CHECK, "displacement_eq", "guard (args.isEmpty &&", "guard (true &&"),
    (JUMP_CHECK, "displacement_eq", "pcOfCert t (index+1), pcOfCert t j⟩",
     "pcOfCert t (index+1), pcOfCert t (j+1)⟩"),
    (JUMP_CHECK, "required", 'd = ⟨"jump",[]⟩ ∧', 'd = ⟨"jump_rel",[]⟩ ∧'),
    (JUMP_CHECK, "required", "ctx.outs = [[]] ∧ e.next", "True ∧ e.next"),
    (JUMP_CHECK, "required", "take 2 = wordsOf (fragment e.displacement)", "take 2 = wordsOf (fragment 2)"),
    (JUMP_CHECK, "check_iff", "rules = version ∧ Located d ctx e", "rules ≠ version ∧ Located d ctx e"),
    (JUMP_CHECK, "check_iff", "a = answer ∧ s.pc = e.pc", "True ∧ s.pc = e.pc"),
    (WORD, "raw_iff", "p - upper b c d % p + x.val) % p, Nat.mod_lt",
     "p + upper b c d % p + x.val) % p, Nat.mod_lt"),
    (WORD, "split_spec", "digit large x 1, digit large x 2", "digit large x 2, digit large x 1"),
    (WORD, "canonical_iff", "w.c.val < 2^32 ∧", "w.c.val ≤ 2^32 ∧"),
    (WORD, "packed_iff", "(upper w.b w.c w.d + w.a.val) % p", "(upper w.b w.c w.d + w.a.val) % (p+1)"),
    (WORD_BRIDGE, "decode_iff", "some (v, ⟨a,b,c,d⟩)", "some (v, ⟨a,c,b,d⟩)"),
    (WORD_BRIDGE, "allows_iff", "v.val < 2^128 ∧ Raw v z)", "v.val ≤ 2^128 ∧ Raw v z)"),
    (WORD_BRIDGE, "settlement", "Verified w.c ∧ Verified w.d", "Verified w.b ∧ Verified w.d"),
    (WORD_BRIDGE, "physical", "m (start.ap + 7) = some z.c", "m (start.ap + 6) = some z.c"),
    (WORD_BRIDGE, "trace", "4 pc 7 at 70,68,73", "4 pc 7 at 70,68,72"),
    (WORD_BRIDGE, "each_required", "⟨0,0,debt,1⟩", "⟨0,0,debt,0⟩"),
    (WORD_CHECK, "resolve_iff", "if Declared p d s ∧ p.implFor", "if True ∧ p.implFor"),
    (WORD_CHECK, "check_iff", "rules == version &&", "rules != version &&"),
    (WORD_CHECK, "evaluator", "some (0,(answer (canonical x)).outputs)", "some (1,(answer (canonical x)).outputs)"),
    (WORD_CHECK, "strict_site", "if pairedAt p md i then", "if !pairedAt p md i then"),
    (WORD_CHECK, "paired", "rule.outputs = [List.replicate 4", "rule.outputs = [List.replicate 3"),
    (ENUM, "run_iff", "∧ (n,raw) = input op l tag body", "∧ True"),
    (ENUM, "result_id", "⟨1,(l.second,[]),1⟩", "⟨1,(l.first,[]),1⟩"),
    (ENUM, "exact_result", "List.replicate pad 0 ++ body", "List.replicate (pad + 1) 0 ++ body"),
    (ENUM, "exact_result", "1 :: List.replicate l.width 0", "0 :: List.replicate l.width 0"),
    (ENUM, "exact_result", "⟨1,(l.second,[]),1⟩", "⟨1,(l.second,body),1⟩"),
    (ENUM, "exact_result", "⟨0,(l.first,body),1⟩", "⟨1,(l.first,body),1⟩"),
    (ENUM, "all_exits", "⟨0,(l.first,body),1⟩", "⟨0,(l.first,body),0⟩"),
    (ENUM_BRIDGE, "sound", "enumMatch2Impl l.width l.width 0 target",
     "enumMatch2Impl l.width 0 0 target"),
    (ENUM_BRIDGE, "branches", "if i = 0 then .fallthrough", "if i = 1 then .fallthrough"),
    (ENUM_BRIDGE, "read_body", "v[i-3]?.getD 0", "v[i-2]?.getD 0"),
    (ENUM_BRIDGE, "advance", "(op0A := 2) (op1A := 1)", "(op0A := 1) (op1A := 1)"),
    (ENUM_CHECK, "builder_eq", ".enumV2 false [w,0]", ".enumV2 true [w,0]"),
    (ENUM_CHECK, "sem_eq", ".enumInit 1 w", ".enumInit 0 w"),
    (ENUM_CHECK, "declaration", 'guard ((V1.certFields b "variant" ["Value"]).isOk)', 'guard true'),
    (ENUM_CHECK, "match_layout", "else Structural.unrestricted p 64 4096 l.id ∧", "else True ∧"),
    (ENUM_CHECK, "result_only", "V1.Automatic.domain p l.id = none ∧", "True ∧"),
    (ENUM_CHECK, "found", '"enum_init", some 1 => some .second', '"enum_init", some 1 => some (.first false)'),
    (ENUM_CHECK, "resolve_iff", "if Declared p d ctx s then return s", "if True then return s"),
    (ENUM_CHECK, "check_iff", "if rules = version ∧", "if rules ≠ version ∧"),
    (ALIGN, "effect", "pc + 2 * cost k", "pc + 1 * cost k"),
    (ALIGN, "join", "ap + k, fp", "ap + k + 1, fp"),
    (ALIGN, "effect", "k = 0 then 0 else 1", "k = 0 then 1 else 1"),
    (ALIGN_BRIDGE, "step", "dstA := 9", "dstA := 8"),
    (ALIGN_BRIDGE, "realized", "by_cases hz : k = 0", "by_cases hz : k = 1"),
    (CAST, "included_iff", "(bounds p t).1 ≤ (bounds p s).1", "(bounds p t).1 < (bounds p s).1"),
    (CAST, "included_iff", "(bounds p s).2 ≤ (bounds p t).2", "(bounds p s).2 ≤ (bounds p t).2 + 1"),
    (CAST, "inhabited", "(bounds p r.source).1 < 0 ∨ 0 <", "(bounds p r.source).1 ≤ 0 ∨ 0 <"),
    (CAST, "same_cells", "r.source ≠ .pair ∧ r.target ≠ .pair", "r.source ≠ .pair ∧ r.source ≠ .pair"),
    (CAST, "small", ".pair => (0, 2^256-1)", ".pair => (0, 2^256)"),
    (CAST, "unwrap_nonzero", "(r.op = .unwrap → z ≠ 0)", "(r.op = .unwrap → z ≠ 1)"),
    (CAST, "read_encode", "PairConstant.split z.toNat", "(PairConstant.split z.toNat).reverse"),
    (CAST, "read_encode", "2^128 * cells[1]?.getD", "2^127 * cells[1]?.getD"),
    (CAST, "read_encode", "ScalarConstant.residue p z).toNat", "ScalarConstant.residue p z + 1).toNat"),
    (CAST, "read_input", "r.source = .scalar .field → 0 ≤ z", "r.source = .scalar .field → -1 ≤ z"),
    (CAST_BRIDGE, "argument_iff", "Input PRIME r z ∧ v = cells r.source z then",
     "Input PRIME r z then"),
    (CAST_BRIDGE, "exact_result", "⟨0, [cells r.target z]⟩", "⟨1, [cells r.target z]⟩"),
    (CAST_BRIDGE, "realized", "c.size) 0 s s", "c.size) 1 s s"),
    (CAST_CHECK, "found", "⟨.upcast, ← kind p a, ← kind p b⟩", "⟨.upcast, ← kind p b, ← kind p a⟩"),
    (CAST_CHECK, "found", "⟨wrapper, base, ⟨.unwrap", "⟨base, wrapper, ⟨.unwrap"),
    (CAST_CHECK, "wrapper", "some [base]).map Prod.fst", "some [base, base]).map Prod.fst"),
    (CAST_CHECK, "resolve_iff", "if Declared p d s ∧ p.implFor", "if True ∧ p.implFor"),
    (CAST_CHECK, "recover_iff", "if id = s.source then", "if id = s.target then"),
    (CAST_CHECK, "binding", "guard (rules = version)", "guard True"),
    (CAST_CHECK, "check_iff", "⟨0, [(s.target, cells s.rule.target z)]⟩",
     "⟨0, [(s.source, cells s.rule.target z)]⟩"),
    (CAST, "pair_iff", ".pair => (0, 2^256-1)", ".pair => (0, 2^256-2)"),
    (CAST_CHECK, "automatic_complete", "decide (Input PRIME s.rule z) &&", "decide True &&"),
    (PAIR, "bounded", "z < 2^128", "z ≤ 2^128"),
    (PAIR, "represents", "z < 2^128", "z < 2^127"),
    (PAIR, "nonzero", "lo ≠ 0 ∨ hi ≠ 0)", "lo ≠ 0 ∨ hi ≠ 1)"),
    (PAIR, "represents", "lo ≠ 0 ∨ hi ≠ 0)", "lo ≠ 0 ∧ hi ≠ 0)"),
    (PAIR, "decode_encode", "lo.toNat + 2^128 * hi.toNat", "hi.toNat + 2^128 * lo.toNat"),
    (PAIR, "decode_encode", "[n % 2^128, n / 2^128]", "[n / 2^128, n % 2^128]"),
    (PAIR_BRIDGE, "exact_cells", "Math.PairConstant.split (value lo hi)", "Math.PairConstant.split (value hi lo)"),
    (PAIR_BRIDGE, "exact_result", "⟨0, [(Math.PairConstant.split", "⟨1, [(Math.PairConstant.split"),
    (PAIR_BRIDGE, "realized", "c.size) 0 plain plain", "c.size) 1 plain plain"),
    (PAIR_BRIDGE, "realized", "[[.imm lo, .imm hi]]", "[[.imm hi, .imm lo]]"),
    (PAIR_CHECK, "shape_ok", "(result, some inner, pair, low, high)", "(pair, some inner, pair, low, high)"),
    (PAIR_CHECK, "found", "let (_, hi) ← raw p high", "let (_, hi) ← raw p low"),
    (PAIR_CHECK, "decoded", "Wrapper p s.result s.pair", "Wrapper p s.result s.result"),
    (PAIR_CHECK, "decoded", "ScalarConstant.Constant p s.high s.word", "ScalarConstant.Constant p s.low s.word"),
    (PAIR_CHECK, "resolve_iff", "if Declared p d s ∧ p.implFor", "if True ∧ p.implFor"),
    (PAIR_CHECK, "binding", "if rules = version ∧ xs = []", "if rules = version"),
    (PAIR_CHECK, "binding", "fun s => answer s.lo s.hi", "fun s => answer s.hi s.lo"),
    (SCALAR, "field_iff", "1-p, p-1", "2-p, p-1"),
    (SCALAR, "word_iff", "0, 2^bits-1", "0, 2^bits"),
    (SCALAR, "word_iff", "-(2^(bits-1))", "-(2^(bits-1)) + 1"),
    (SCALAR, "word_iff", "[8, 16, 32, 64, 128].contains", "[8, 16, 32, 64].contains"),
    (SCALAR, "bytes_iff", "2^248-1", "2^249-1"),
    (SCALAR, "address_iff", "2^251-1", "2^250-1"),
    (SCALAR, "address_iff", ".contract | .classHash => false", ".contract | .classHash => true"),
    (SCALAR, "canonical", "(interval p k).2 < p", "(interval p k).2 ≤ p"),
    (SCALAR, "recovers", "(interval p k).1 < p)", "(interval p k).1 ≤ p)"),
    (SCALAR, "nonzero", "wrappable k = true ∧ n ≠ 0)\n\n", "wrappable k = true ∧ n ≠ 1)\n\n"),
    (SCALAR, "canonical", "then n + p else n", "then n + p - 1 else n"),
    (SCALAR_BRIDGE, "output", "MathField.constant n]]", "MathField.constant (n+1)]]"),
    (SCALAR_CHECK, "scalar_found", '"ClassHash" => return .classHash', '"ClassHash" => return .contract'),
    (SCALAR_CHECK, "found", "outer, result, some id, base", "outer, result, some id, result"),
    (SCALAR_CHECK, "decoded", "Wrapper p s.result s.base", "Wrapper p s.result s.result"),
    (SCALAR_CHECK, "decoded", "Constant p s.outer s.result (.nested id)",
     "Constant p s.outer s.result (.nested s.base)"),
    (SCALAR_CHECK, "resolve_iff", "if Declared p d s ∧ p.implFor", "if True ∧ p.implFor"),
    (SCALAR_CHECK, "binding", "if rules = version ∧ xs = []", "if rules = version"),
    (SCALAR_CHECK, "complete", "c.size) 0 plain plain", "c.size) 1 plain plain"),
    (STRUCTURAL, "exact_result", ".drop => []", ".drop => [x]"),
    (STRUCTURAL, "exact_result", ".dup => [x,x]", ".dup => [x]"),
    (STRUCTURAL, "exact_result", ".rename => [x]", ".rename => []"),
    (STRUCTURAL, "erase_effect", "⟨0,result k (id,v)⟩", "⟨1,result k (id,v)⟩"),
    (STRUCTURAL_BRIDGE, "predict_iff", "n = id ∧ t.Valid v", "n = n ∧ t.Valid v"),
    (STRUCTURAL_BRIDGE, "predict_iff", "n = id ∧ t.Valid v", "n = id ∧ True"),
    (STRUCTURAL_BRIDGE, "input", "=> .deref ⟨.fp, i⟩", "=> .deref ⟨.fp, i+1⟩"),
    (STRUCTURAL_BRIDGE, "built", ".rename => renameImpl", ".rename => dropImpl"),
    (STRUCTURAL_CHECK, "selected", ".dup => .dup", ".dup => .drop"),
    (STRUCTURAL_CHECK, "permitted", "some [true,true,true,t.cells.isEmpty] ||",
     "some [true,true,false,t.cells.isEmpty] ||"),
    (STRUCTURAL_CHECK, "subtree", "k.args.all (eligible", "[].all (eligible"),
    (STRUCTURAL_CHECK, "typed_execution", "r.outputs = [result s.op s.ty])", "r.outputs = [[]])"),
    (STRUCTURAL_CHECK, "resolve_iff", "if Declared p d s ∧ p.implFor", "if True ∧ p.implFor"),
    (STRUCTURAL_CHECK, "checked", "if rules = version then", "if rules ≠ version then"),
    (STRUCTURAL_CHECK, "permitted", "op == .rename && V1.Automatic.properties",
     "op == .dup && V1.Automatic.properties"),
    (STRUCT, "cut_iff", "head.length = w then", "head.length ≤ w then"),
    (STRUCT, "cut_iff", "return (id, head) ::", "return (id + 1, head) ::"),
    (STRUCT, "cut_iff", "| [], _ :: _ => none", "| [], _ :: _ => some []"),
    (STRUCT, "run_iff", "if Legal op s then", "if True then"),
    (STRUCT, "run_iff", "if id = s.id then", "if id ≤ s.id then"),
    (STRUCT, "run_iff", "args.map stamp = s.fields then", "args.map stamp = s.fields.reverse then"),
    (STRUCT, "run_iff", "(s.id, args.flatMap Prod.snd)", "(s.id, (args.flatMap Prod.snd).reverse)"),
    (STRUCT, "run_iff", "fun ms => ⟨0, ms, [], 0, 0⟩", "fun ms => ⟨0, ms, [], 1, 0⟩"),
    (STRUCT_BRIDGE, "relation", "then [vs.flatten] else vs", "then [vs.flatten] else vs.reverse"),
    (STRUCT_BRIDGE, "preserves", "0, 0, outs⟩], 0, none⟩", "0, 0, outs⟩], 1, none⟩"),
    (STRUCT_BRIDGE, "built", "empty (if op = .pack then [r]", "empty (if op = .pack then [r.reverse]"),
    (STRUCT_BRIDGE, "ready", "(0 :: xs)[i]?", "(0 :: xs)[i+1]?"),
    (STRUCT_CHECK, "identity", "return (tag, ids)", "return (tag + 1, ids)"),
    (STRUCT_CHECK, "identity", 'members d "Struct" == some ids', 'members d "Struct" == some ids.reverse'),
    (STRUCT_CHECK, "snapshot_permission", "some [true, copy, copy, t.cells.isEmpty]",
     "some [true, copy, false, t.cells.isEmpty]"),
    (STRUCT_CHECK, "sized", "p.sizes.lookup n = some ⟨t.cells.length, true⟩",
     "p.sizes.lookup n = some ⟨t.cells.length+1, true⟩"),
    (STRUCT_CHECK, "nominal", "then [k.id] else k.fields.map Member.id",
     "then [k.id] else (k.fields.map Member.id).reverse"),
    (STRUCT_CHECK, "binding", "rules = version ∧ predict", "True ∧ predict"),
    (STRUCT_CHECK, "binding", "if Typed k.arguments (xs.map Prod.snd)",
     "if Typed k.arguments (xs.map Prod.snd).reverse"),
    (STRUCT_CHECK, "typed_execution", "r.outputs = [k.results])", "r.outputs = [k.results.reverse])"),
    (RESULT_BRIDGE, "read_iff", "else if s = 1 then", "else if s = 2 then"),
    (RESULT_BRIDGE, "active_iff", ".success _ x => (0,[x])", ".success pad _ => (0,[pad])"),
    (RESULT_BRIDGE, "active_iff", ".failure a b => (1,[a,b])", ".failure a b => (1,[b,a])"),
    (RESULT_BRIDGE, "failure_family", ".failure p (p+1)", ".failure p (p+2)"),
    (RESULT_BRIDGE, "post_iff", "x = cells (.success 0 a)", "x = cells (.success 1 a)"),
    (RESULT_BRIDGE, "frame", "s.ap+0,s.ap+1,s.ap+2", "s.ap+0,s.ap+2,s.ap+1"),
    (RESULT_CHECK, "resolve_iff", "return ⟨id,data,error,marker,array,field⟩",
     "return ⟨id,error,data,marker,array,field⟩"),
    (RESULT_CHECK, "binding", "rules = version ∧ predict", "True ∧ predict"),
    (RESULT_CHECK, "binding", "run ⟨k.id,3,true,false⟩", "run ⟨k.id,2,true,false⟩"),
    (RESULT_CHECK, "permissions", "p.declared.lookup k.id).all (· == [true,true,false,false])",
     "p.declared.lookup k.id).all (· == [true,true,true,false])"),
    (RESULT_CHECK, "automatic", "⟨k.id,k.success⟩", "⟨k.id,.mk (some k.id) [.field,.field,.field]⟩"),
    (STORE, "run_iff", "Legal s ∧ id = s.id ∧", "Legal s ∧ id = id ∧"),
    (STORE, "run_iff", "xs.length = s.width then", "xs.length ≤ s.width then"),
    (STORE, "run_iff", "some ⟨0, [(id,xs)]", "some ⟨1, [(id,xs)]"),
    (STORE, "run_iff", "some ⟨0, [(id,xs)], xs, xs.length", "some ⟨0, [(id,xs)], xs.reverse, xs.length"),
    (STORE, "run_iff", "some ⟨0, [(id,xs)], xs, xs.length, xs.length⟩",
     "some ⟨0, [(id,xs)], xs, xs.length, xs.length + 1⟩"),
    (STORE_BRIDGE, "shifted", "(.deref ⟨.ap, -(n : Int)⟩)", "(.deref ⟨.ap, 1 - (n : Int)⟩)"),
    (STORE_BRIDGE, "built", "⟨List.replicate w (instruction w),", "⟨List.replicate (w-1) (instruction w),"),
    (STORE_BRIDGE, "source", "xs[a - (n + 1)]?", "xs[a - (n + 2)]?"),
    (STORE_BRIDGE, "destination", "xs[a - (n + 1 + n)]?", "xs[a - (n + 2 + n)]?"),
    (STORE_BRIDGE, "step", "n + 1 + n + j, n + 1⟩", "n + 1 + n + 2*j, n + 1⟩"),
    (STORE_CHECK, "binding", "x.1 = k.id ∧ k.ty.Valid", "x.1 = k.id + 1 ∧ k.ty.Valid"),
    (STORE_CHECK, "permissions", "some [true, _, _, z]", "some [false, _, _, z]"),
    (STORE_CHECK, "typed_execution", "r.outputs = [[k.ty]])", "r.outputs = [[k.ty,k.ty]])"),
    (STORE_CHECK, "binding", "rules = version ∧ predict", "True ∧ predict"),
    (STORE_CHECK, "selected", 'd.generic = "store_temp" ∧', 'd.generic = "rename" ∧'),
    (ARITH, "unsigned_membership", "else ⟨0, ((2 ^ bits : Nat) : Int) - 1⟩",
     "else ⟨0, ((2 ^ bits : Nat) : Int)⟩"),
    (ARITH, "signed_membership", "⟨-half, half - 1⟩", "⟨1-half, half - 1⟩"),
    (ARITH_CHECK, "decrement_iff", "k = ⟨.sub, ⟨1, 2^16-1⟩, ⟨1, 1⟩⟩", "k.op = .sub"),
    (ARITH_CHECK, "decrement_iff", "k = ⟨.sub, ⟨1, 2^16-1⟩, ⟨1, 1⟩⟩", "k = ⟨.sub, ⟨1, 2^16-2⟩, ⟨1, 1⟩⟩"),
    (ARITH_CHECK, "negation_iff", "k.left ∈ negatedInputs", "k.right ∈ negatedInputs"),
    (ARITH_CHECK, "negation_iff", "k.left ∈ negatedInputs", "True"),
    (ARITH_CHECK, "negation_iff", "k.right = ⟨-1,-1⟩", "k.right = ⟨-1,0⟩"),
    (ARITH_CHECK, "machineOf_iff", '"u32" => some ⟨false, .u32⟩', '"u32" => some ⟨false, .u64⟩'),
    (ARITH_CHECK, "machineOf_iff", '"i64" => some ⟨true, .u64⟩', '"i64" => some ⟨false, .u64⟩'),
    (ARITH_CHECK, "Machine.encodes", "then .signed w.width.bits else", "then .word w.width.bits else"),
    (ARITH_CHECK, "operand_machine", "Bounded.ScalarAt p id t.generic true List.isEmpty",
     "Bounded.ScalarAt p id t.generic false List.isEmpty"),
    (ARITH_CHECK, "operand_cases", "| none => False\n      | some w", "| none => True\n      | some w"),
    (ARITH_CHECK, "operand_bounds", "return [w.interval.lo, w.interval.hi]",
     "return [w.interval.hi, w.interval.lo]"),
    (ARITH_CHECK, "found", "let [c, e] ← operandBounds p j", "let [c, e] ← bounds p j"),
    (ARITH_CHECK, "check_machine", "TypedMachine p s.right v", "TypedMachine p s.right u"),
    (ARITH, "enclosed", "a + c, b + d", "a + c, b + d - 1"),
    (ARITH, "tight", "a - d, b - c", "a - d, b - c + 1"),
    (ARITH, "enclosed", "min (a*c) (a*d)", "min (a*c) (b*d)"),
    (ARITH, "enclosed", "max (b*c) (b*d)", "max (a*c) (b*d)"),
    (ARITH, "implements", ".sub => x - y", ".sub => y - x"),
    (ARITH, "decode_encode", "i.hi - i.lo < p", "i.hi - i.lo ≤ p"),
    (ARITH, "recovers", "k.right.valid p ∧ (output k).valid p", "k.right.valid p ∧ k.left.valid p"),
    (ARITH_BRIDGE, "implements", ".mul => .mul", ".mul => .add"),
    (ARITH_BRIDGE, "exact_result", "Answer := ⟨0, [[Felt.ofInt", "Answer := ⟨1, [[Felt.ofInt"),
    (ARITH_BRIDGE, "predict_iff", "if Valid k ∧ Admits k x y", "if Valid k ∧ k.left.contains x"),
    (ARITH_CHECK, "selected", '=> "bounded_int_sub"', '=> "bounded_int_add"'),
    (ARITH_CHECK, "found", "Nominal p s.result (output s.rule)", "Nominal p s.result s.rule.left"),
    (ARITH_CHECK, "found", "⟨op, ⟨a, b⟩, ⟨c, e⟩⟩", "⟨op, ⟨c, e⟩, ⟨a, b⟩⟩"),
    (ARITH_CHECK, "resolve_iff", "if Declared p d s ∧ p.implFor", "if True ∧ p.implFor"),
    (ARITH_CHECK, "realized", "c.size) 0 plain plain", "c.size) 1 plain plain"),
    (ARITH_CHECK, "automatic_complete", "[← scalarType k.left, ← scalarType k.right]",
     "[← scalarType k.right, ← scalarType k.left]"),
    (MOVEMENT, "exact_result", ".copy => [v, v]", ".copy => [v]"),
    (MOVEMENT, "exact_result", ".erase => []", ".erase => [v]"),
    (MOVEMENT, "exact_result", ".store | .rename => [v]", ".store | .rename => []"),
    (MOVEMENT_CHECK, "constructed", "construct [x, 0, x]", "construct [x, 0, 0]"),
    (MOVEMENT_CHECK, "constructed", "⟨⟨1, 13, 10⟩, 1", "⟨⟨1, 12, 10⟩, 1"),
    (BOUNDED, "roundtrip", "if r ≤ k.hi then r", "if r < k.hi then r"),
    (BOUNDED, "roundtrip", "k.hi - k.lo < p", "k.hi - k.lo ≤ p"),
    (BOUNDED, "nonzero", ".wrap l h => 0 < l ∨ h < 0", ".wrap l h => 0 ≤ l ∨ h < 0"),
    (BOUNDED, "checks_iff", "r + (2^128 - 2^32)", "r + (2^128 - 2^32 + 1)"),
    (BOUNDED, "exact_result", "if z = 0 then (0, [])", "if z = 0 then (1, [])"),
    (BOUNDED, "exact_result", ".wrap .. => (0, [z])", ".wrap .. => (0, [z + 1])"),
    (BOUNDED, "exact_result", "((pointer + 2) % p : Nat)", "((pointer + 1) % p : Nat)"),
    (BOUNDED_BRIDGE, "verified_cells", "(mem (p.val + 1)).map Fin.val", "(mem (p.val + 0)).map Fin.val"),
    (BOUNDED_BRIDGE, "verify_constructed", "⟨⟨4, 68, 64⟩, 3", "⟨⟨5, 68, 64⟩, 3"),
    (BOUNDED_CHECK, "types_sound", 'scalar p "NonZero" true', 'scalar p "BoundedInt" true'),
    (BOUNDED_CHECK, "types_sound", 'scalar p "BoundedIntGuarantee" false',
     'scalar p "BoundedIntGuarantee" true'),
    (BOUNDED_CHECK, "selected", ".wrap .. => .passthrough", ".wrap .. => .feltIsZero"),
    (BOUNDED_CHECK, "selected", "then d.args.mapM V1.valueArg = some [0, 2^32 - 1]",
     "then d.args.mapM V1.valueArg = some [0, 2^32]"),
    (BOUNDED_CHECK, "found", 'then .zero lo hi else .wrap lo hi', 'then .zero hi lo else .wrap lo hi'),
    (BOUNDED_CHECK, "resolve_iff", "if Declared p d k ∧ p.implFor", "if True ∧ p.implFor"),
    (BOOLEAN, "exact_result", ".conj => if x then y.toNat else 0", ".conj => if x then 1 else y.toNat"),
    (BOOLEAN, "exact_result", ".disj => if x then 1 else y.toNat", ".disj => if x then y.toNat else 0"),
    (BOOLEAN, "exact_result", "if x = y then 0 else 1", "if x = y then 1 else 0"),
    (BOOLEAN, "exact_result", ".negate => if x then 0 else 1", ".negate => x.toNat"),
    (BOOLEAN, "exact_result", ".toField => x.toNat", ".toField => 0"),
    (BOOLEAN_BRIDGE, "predict_iff", "decide (xs = inputs k x y)", "decide (xs = inputs k x x)"),
    (BOOLEAN_BRIDGE, "disjunction", "construct [x, y, x + y, x * y]", "construct [x, y, x + y, x + y]"),
    (BOOLEAN_BRIDGE, "difference", "construct [x, y, x - y]", "construct [x, y, y - x]"),
    (BOOLEAN_BRIDGE, "negation", "construct [x, 0, 1]", "construct [x, 0, 0]"),
    (BOOLEAN_CHECK, "nominal_shape", "d.args.head?.any (matchesUserType boolKey)", "d.args.head?.isSome"),
    (BOOLEAN_CHECK, "nominal_shape", "matchesUserType tupleKey tag)", "matchesUserType boolKey tag)"),
    (BOOLEAN_CHECK, "nominal_shape", 't.generic == "felt252" && t.args.isEmpty', 't.generic == "u8" && t.args.isEmpty'),
    (BOOLEAN_CHECK, "selected", ".xor => .boolBinary .xor", ".xor => .boolBinary .conj"),
    (BOOLEAN_CHECK, "lookup_iff", "if d.args.isEmpty then inventory.find?", "if true then inventory.find?"),
    (BOOLEAN_CHECK, "resolve_iff", "guard (signature p k n)", "guard true"),
    (BOOLEAN_CHECK, "typed_execution", "r.outputs = [[resultType k n]])", "r.outputs = [[scalar .field]])"),
    (FIELD, "literal_zero", "(modulus : Int) ∣ k", "(modulus : Int) ∣ (k + 1)"),
    (FIELD, "constant_eq", "(k % (modulus : Int)).toNat", "k.toNat % modulus"),
    (FIELD_BRIDGE, "immediate_exact", ".sub => answer .sub x y", ".sub => answer .sub y x"),
    (CHECK, "evaluate", "(safe : op = .div → MathField.constant n ≠ 0)", "(safe : op = .div → n ≠ 0)"),
    (CHECK, "resolve_immediate", "immediateOps.map fun op => .immediate op n",
     "immediateOps.map fun op => .immediate op (n + 1)"),
    (CHECK, "resolve_immediate", '"felt252_div_const"', '"felt252_mul_const"'),
    (PROOFS / "Scalar.lean", "immediate_constructed", "Step (frame (immediateCode k) x 0 q)",
     "Step (frame (immediateCode (k + 1)) x 0 q)"),
    (FIELD, "divide_iff", "if x < modulus ∧ 0 < y", "if x < modulus ∧ 0 ≤ y"),
    (FIELD, "reconstruct", "x * Nat.powMod y", "(x + 1) * Nat.powMod y"),
    (FIELD_BRIDGE, "division_exact", "Exact felt252Div [[x], [y]] ⟨0", "Exact felt252Div [[x], [y]] ⟨1"),
    (BRIDGE, "zero_exact", "if equalNat x.val 0 then ⟨0, []⟩", "if equalNat x.val 0 then ⟨1, []⟩"),
    (CHECK, "evaluate", "(nz : y ≠ 0) : Domain .fieldDiv", "(nz : y = 0) : Domain .fieldDiv"),
    (RULES, "fieldDivision", "binaryRule .field .nonzero [[scalar .field]]",
     "binaryRule .field .field [[scalar .field]]"),
    (PROOFS / "Scalar.lean", "quotient_constructed", "Step (frame divCode x y q)",
     "Step (frame divCode x y (q + 1))"),
    (PROOFS / "Scalar.lean", "zero_step", "if x = 0 then 2 else 1000", "if x = 0 then 1000 else 2"),
    (FIELD, "answer", "17 * 2^192 + 1", "17 * 2^192 + 3"),
    (FIELD, "binary_exact", ".add => x + y", ".add => x + y + 1"),
    (FIELD, "binary_exact", "x + modulus - y", "x - y"),
    (FIELD, "binary_exact", ".mul => x * y", ".mul => x + y"),
    (FIELD_BRIDGE, "binary_exact", ".mul => .mul", ".mul => .add"),
    (RULES, "binary", "(MathField.answer op) fun x y _ _ =>",
     "(fun _ y => MathField.answer op y y) fun x y _ _ =>"),
    (CHECK, "resolve_of_mem", '"felt252_mul"', '"felt252_mul_const"'),
    (PROOFS / "Scalar.lean", "field_constructed", "felt252BinOpImpl op unary",
     "felt252BinOpImpl op (unary.take 1)"),
    (SIGNED, "overflowing_eq", "if z < -h then .lt", "if z ≤ -h then .lt"),
    (SIGNED, "overflowing_eq", "if h ≤ z then .gt", "if h < z then .gt"),
    (SIGNED, "overflowing_bounds", ".eq, (z + h) % (2*h) - h)", ".eq, (z + h) % (2*h) + h)"),
    (SIGNED, "difference_eq", "decide (x < y)", "decide (x ≤ y)"),
    (SIGNED, "overflow_exact", "if sub then x - y else x + y", "if sub then x + y else x - y"),
    (SIGNED, "wide_exact", "Int := x * y", "Int := (x * y) % 256"),
    (SIGNED, "fromField_exact", "if -h ≤ x ∧ x < h", "if -h < x ∧ x < h"),
    (SIGNED_BRIDGE, "overflow_exact", "| .lt => 1 | .gt => 2", "| .lt => 2 | .gt => 1"),
    (SIGNED_BRIDGE, "overflow_exact", "if h = 2^127 then 1 else 2", "if h = 2^127 then 2 else 1"),
    (SIGNED_BRIDGE, "diff_exact", "r.1.toNat, [[p + 1]", "r.1.toNat, [[p + 2]"),
    (SIGNED_BRIDGE, "fromField_exact", "none => ⟨1, [[p + Felt.ofNat' 3]]", "none => ⟨1, [[p + Felt.ofNat' 2]]"),
    (MATH, "carry", "decide (m ≤ a + b)", "decide (m < a + b)"),
    (MATH, "add_spec", "(a + b) % m", "(a + b) % (m + 1)"),
    (MATH, "borrow", "decide (a < b)", "decide (a ≤ b)"),
    (MATH, "sub_spec", "(a + m - b) % m", "(a - b) % m"),
    (MATH, "Sum.unique", "r.value < m ∧ a + b", "r.value ≤ m ∧ a + b"),
    (MATH, "divmod_iff", "if b = 0 then none", "if b = 0 then some (0, a)"),
    (MATH, "product_split", "decide (m ≤ a * b)", "decide (m < a * b)"),
    (MATH, "product_split", "(a * b) % m", "(a * b) % (m + 1)"),
    (MATH, "sqrt_iff", "x < (r + 1) *", "x ≤ (r + 1) *"),
    (MATH, "narrow_iff", "if x < m then some x", "if x ≤ m then some x"),
    (MATH, "equalNat_iff", "decide (a ≤ b ∧ b ≤ a)", "decide (a ≤ b ∨ b ≤ a)"),
    (BRIDGE, "add_result", "r.overflow.toNat", "(!r.overflow).toNat"),
    (BRIDGE, "add_result", "[[p + 1],", "[[p + 2],"),
    (BRIDGE, "eq_exact", "if equalNat x.val y.val then 1 else 0", "if equalNat x.val y.val then 0 else 1"),
    (BRIDGE, "mul_exact", "⟨0, [[Felt.ofNat' (x.val * y.val)]]", "⟨0, [[Felt.ofNat' ((x.val * y.val) % 256)]]"),
    (BRIDGE, "split_product_exact", "rangedDivmod (n * n) (n + 1)", "rangedDivmod (n * n) n"),
    (BRIDGE, "split_product_exact", "constantDivmod (n * n) n", "constantDivmod (n * n) (n + 1)"),
    (BRIDGE, "div_exact", "[Felt.ofNat' q], [Felt.ofNat' r]", "[Felt.ofNat' r], [Felt.ofNat' q]"),
    (BRIDGE, "sqrt_exact", "[Felt.ofNat' x.val.sqrt]", "[Felt.ofNat' (x.val.sqrt + 1)]"),
    (BRIDGE, "fromField_exact", "none => ⟨1, [[p + Felt.ofNat' failure]]", "none => ⟨1, [[p + Felt.ofNat' 2]]"),
    (BRIDGE, "downcast_exact", "(fromField n p x 1 1)", "(fromField n p x 1 2)"),
    (SIGNED_BRIDGE, "eq_exact", "if asInt x = asInt y then 1 else 0", "if asInt x = asInt y then 0 else 1"),
    (CHECK, "resolve_of_mem", "13 + (ctx.code ()).getD 14 0", "13 + (ctx.code ()).getD 13 0"),
    (CHECK, "resolve_of_mem", '"overflowing_sub_impl"', '"overflowing_add_impl"'),
    (CHECK, "resolve_sound", "(candidates d.args).find?", "(candidates []).find?"),
    (CHECK, "check_iff", "if rules = k.rules then", "if rules ≠ k.rules then"),
    (CHECK, "resolve_of_mem", '"u128s_from_felt252"', '"u128_from_felt252"'),
    (PROOFS / "Signed.lean", "intDiff_eq_sub", "else .binOp .add (tmp 1) (.imm L)",
     "else .binOp .add (tmp 1) (.imm (L + 1))"),
    (PROOFS / "Scalar.lean", "subtract_step", "Step (frame equalityCode x y (x - y)) plain",
     "Step (frame equalityCode x y (x + y)) plain"),
    (LOCAL, "construct", "v ∈ checks, v.val < 2 ^ 128", "v ∈ checks, v.val ≤ 2 ^ 128"),
    (PROOFS / "Uint.lean", "carryConstruct", "construct [x, y, 1, d, 0]", "construct [x, y, 0, d, 0]"),
    (PROOFS / "Uint.lean", "biasRange", "bias (L : Nat) := Felt.ofInt (2^128 - (L : Int))",
     "bias (L : Nat) := Felt.ofInt (2^128 - (L : Int) + 1)"),
    (PROOFS / "Divmod.lean", "divmod_advice", "let d := Felt.ofNat' (y.val - (r.val + 1))",
     "let d := Felt.ofNat' (y.val - r.val)"),
    (PROOFS / "Divmod128.lean", "splitBound", "splitBias : Felt := Felt.ofInt (2^128 - 2^64)",
     "splitBias : Felt := Felt.ofInt (2^128 - 2^64 + 1)"),
    (PROOFS / "Sqrt.lean", "sqrt_constructed", "let n := x.val.sqrt", "let n := x.val.sqrt + 1"),
    (PROOFS / "FromFelt.lean", "uint128sFromFelt_constructed", "construct [x, 0, 1] [x]",
     "construct [x, 0, 0] [x]"),
    (PROOFS / "Overflow.lean", "signedOverflow_constructed", "[x, y, d, 0, 1, w]", "[x, y, d, 0, 0, w]"),
    (PROOFS / "Interval.lean", "signedWords_eq", "(tail.take 3).set 1 bias", "(tail.take 3).set 1 (bias + 1)"),
    (PROOFS / "Interval.lean", "narrowWords_eq", "(base.set 3 len)", "(base.set 3 (len + 1))"),
    # Whole-program gas composition: every decided or assumed condition is load-bearing.
    (GAS_LEDGER, "Sound.costed", "L.retPos (i + 1) = L.retPos i ∧ L.w e + L.fee i 0 + L.w (i + 1) ≤ L.w i",
     "L.retPos (i + 1) = L.retPos i ∧ L.fee i 0 + L.w (i + 1) ≤ L.w i"),
    (GAS_LEDGER, "Sound.step", "(x ∉ args ∧ x ∉ xs ∧ L.owner t = some x ∧ Fits L H R i sem args b t ∧",
     "(x ∉ args ∧ L.owner t = some x ∧ Fits L H R i sem args b t ∧"),
    (GAS_DELTAS, "delta_redeposit", "(fit : (k : Int) + wt + c ≤ wi)", "(fit : wt + c ≤ wi)"),
    (GAS_DELTAS, "delta_withdraw_ok", "(fit : wt + c - k ≤ wi)", "(fit : wt + c - k ≤ wi + 1)"),
    (GAS_COMPOSE, "delta_of_impl", "| 0, .withdraw true _ => amount == n", "| 0, .withdraw true _ => true"),
    (GAS_COMPOSE, "delta_of_impl", "| .redeposit _ => amount == n", "| .redeposit _ => true"),
    (GAS_COMPOSE, "sound_invoke", "t' = t ∧ isCall k = false ∧ depositAt p md i ≤ base k ∧",
     "t' = t ∧ isCall k = false ∧"),
    # An access's constant holds the credit it deposits.
    (GAS_COMPOSE, "sound_invoke", "t' = t ∧ isCall k = false ∧ depositAt p md i ≤ base k ∧",
     "t' = t ∧ isCall k = false ∧ 0 ≤ base k ∧"),
    (GAS_COMPOSE, "sound_invoke", "else x ∉ xs ∧ ownerOf own t = some x ∧ zeroTransfer k = true",
     "else ownerOf own t = some x ∧ zeroTransfer k = true"),
    (GAS_COMPOSE, "discharges", "| some (.redepositGas k, _, _) => (k : Int) ≤ w j",
     "| some (.redepositGas k, _, _) => (k : Int) ≤ w j + 1"),
    (GAS_TARIFF, "Tariffed.within", "| some a => !isCall k && n == .fixed a && decide (realCost br.steps.upper a + 10 * h + x ≤ base k)",
     "| some a => (isCall k || isCall k) && n == .fixed a && decide (realCost br.steps.upper a + 10 * h + x ≤ base k)"),
    (GAS_TARIFF, "Tariffed.within", "| some a => !isCall k && n == .fixed a && decide (realCost br.steps.upper a + 10 * h + x ≤ base k)",
     "| some a => !isCall k && n == .fixed a && decide (realCost br.steps.upper a + 10 * h + x ≤ base k + 1)"),
    (GAS_TARIFF, "rcAdvance_value", "then some (v.toNat - k) else none",
     "then some (v.toNat - k - 1) else none"),
    # Runtime-priced gas: builtin tokens, the runtime table and pinned table variables.
    (GAS_LEDGER, "pins_enter", "args[a]? = some x ∧ x ∈ L.pin i) ∧", "args[a]? = some x) ∧"),
    (GAS_LEDGER, "pins_step", "(y ∈ L.pin i ∧ y ∉ args ∧ y ∉ xs) ∨", "(y ∈ L.pin i ∧ y ∉ args) ∨"),
    (GAS_LEDGER, "argsPinned_of", "x ∈ L.pin i → vals[q]? = some [L.table]", "x ∈ L.pin i → vals[q]? = some [0]"),
    (GAS_DELTAS, "delta_priced_ok", "(fit : wt + c - H.charge k counts ≤ wi) :\n    Delta (pricedWithdrawal",
     "(fit : wt + c - H.charge k counts ≤ wi + 1) :\n    Delta (pricedWithdrawal"),
    (GAS_DELTAS, "delta_refund", "(fit : (H.charge k counts : Int) + wt + c ≤ wi)", "(fit : wt + c ≤ wi)"),
    (GAS_DELTAS, "delta_all_ok", "(vals : List Value) : Prop := vals[2]? = some [H.priceTable]",
     "(vals : List Value) : Prop := vals[2]? = some [H.priceTable + 1]"),
    (GAS_TOKENS, "total_eq", "((Price.read H table (Price.slots.getD j 0)).val : Int)",
     "((Price.read H table (Price.slots.getD (j + 1) 0)).val : Int)"),
    (GAS_COMPOSE, "delta_of_impl", "| .pricedRefund false _ _ cs, _, j => (cs.getD j 0 : Int)",
     "| .pricedRefund false _ _ cs, _, j => -(cs.getD j 0 : Int)"),
    (GAS_COMPOSE, "delta_of_impl", "| .pricedWithdrawal _ n cs => shaped cs && withdrawFits n amount b k",
     "| .pricedWithdrawal _ n cs => withdrawFits n amount b k"),
    (GAS_COMPOSE, "sound_invoke", "  | .withdrawGasAll _ _ =>\n    match args[2]? with",
     "  | .withdrawGasAll _ _ =>\n    match args[1]? with"),
    (GAS_COMPOSE, "sound_invoke", "  (∀ j, j < tokenCount → 0 ≤ tokMoveAt p md i b j) ∧ squashAt p md i = false",
     "  (∀ j, j < tokenCount → -1 ≤ tokMoveAt p md i b j) ∧ squashAt p md i = false"),
    (GAS_COMPOSE, "pinOut_of_src", "    (o = 0 ∨ o = 1) ∧ match args[0]? with", "    (o = 0 ∨ o = 2) ∧ match args[0]? with"),
    (GAS_COMPOSE, "charge_le", "(cs.getD jj 0 : Int) ≤ twOf tw j jj", "(cs.getD jj 0 : Int) ≤ twOf tw j jj + 1"),
    (GAS_TARIFF, "Tariffed.records", "tokFeeAt p md i b j == tokFee impl b j", "tokFeeAt p md i b j == tokFeeAt p md i b j"),
    # Machine cost of a whole execution: pointer advances, call and return steps, local cells.
    (GAS_TRACE, "Cursors.Sound.advance", "| none => C.owner t = none ∧ ∀ vals outs, C.adv i b vals outs = 0", "| none => C.owner t = none"),
    (GAS_TRACE, "Cursors.Sound.advance", "C.retPos (i + 1) = C.retPos i ∧ C.adv i 0 [] [] = 0 ∧ Passes",
     "C.retPos (i + 1) = C.retPos i ∧ C.adv i 0 = C.adv i 0 ∧ Passes"),
    (GAS_TRACE, "Cursors.Sound.advance", "(x ∉ args ∧ x ∉ xs ∧ C.owner t = some x ∧ ∀ vals outs, C.adv i b vals outs = 0)",
     "(x ∉ args ∧ x ∉ xs ∧ C.owner t = some x)"),
    (GAS_TRACE, "Holes.Sound.balance", "h.held e = 0 ∧ (h.held (i + 1) : Int) ≤ h.held i + h.term i",
     "(h.held (i + 1) : Int) ≤ h.held i + h.term i"),
    (GAS_POINTERS, "rcCells_sound", "  | .verifyMul, _ => some 9", "  | .verifyMul, _ => some 8"),
    (GAS_POINTERS, "rcCells_sound", "some (if b = 0 then 9 else 7)", "some (if b = 0 then 9 else 6)"),
    (GAS_POINTERS, "ptrMove_sound", "if k = 3 then some (0, 0, .fixed 20) else none", "if k = 3 then some (0, 0, .fixed 15) else none"),
    (GAS_POINTERS, "ptrMove_sound", "  | .storeLocal => some (1, 0, .fixed 0)", "  | .storeLocal => some (0, 0, .fixed 0)"),
    (GAS_POINTERS, "moves_of", "| none => ownerOf t.own br.1 = none ∧ cellsAt p md t k i b = .fixed 0",
     "| none => ownerOf t.own br.1 = none"),
    (GAS_TARIFF, "Tariffed.row", "add = false ∧ realCost 2 0 ≤ c ∧", "add = false ∧ realCost 1 0 ≤ c ∧"),
    (GAS_TARIFF, "Tariffed.within", "| some a => !isCall k && n == .fixed a && decide (realCost br.steps.upper a + 10 * h + x ≤ base k)",
     "| some a => !isCall k && decide (realCost br.steps.upper a + 10 * h + x ≤ base k)"),
    (GAS_TARIFF, "Tariffed.call", "pcOfCert cert (i + 1) = pcOfCert cert i + 2 ∧ pcOfCert cert e ≤ cs.bytecode.size",
     "pcOfCert cert (i + 1) = pcOfCert cert i + 1 ∧ pcOfCert cert e ≤ cs.bytecode.size"),
    (GAS_TARIFF, "local_le_hole", "  | some (.allocLocal _ n, _, _) => n\n", "  | some (.allocLocal _ n, _, _) => n + 1\n"),
    (GAS_TARIFF, "Tariffed.locals", "h.held e = 0 ∧ (h.held (i + 1) : Int) ≤ h.held i + h.term i",
     "(h.held (i + 1) : Int) ≤ h.held i + h.term i"),
    (GAS_TARIFF, "Tariffed.total", "  F.held[f.entry]?.getD 0 = 0 ∧ ∀ k", "  0 = 0 ∧ ∀ k"),
    # Syscalls as opaque calls under STARKNET-SYSCALL-GAS-HOST: the contract, its slots and the
    # host-site flag that makes the theorem require it are each load-bearing.
    (GAS_HOST, "delta_syscall", "op.OutputAt H.heap a r → r.gas.val ≤ gas.val",
     "op.OutputAt H.heap a r → r.gas.val ≤ gas.val + 1"),
    (GAS_HOST, "delta_syscall", "(host : ∀ vals, ok vals → HostBound op H vals) (fit : c + wt ≤ wi)",
     "(host : ∀ vals, ok vals → HostBound op H vals) (fit : c + wt ≤ wi + 1)"),
    # The contract is tied to the System pointer the invocation itself passes: bounding the record
    # at any other address does not give the invocation's counter move.
    (GAS_HOST, "delta_syscall", "    vals = [gas] :: [ptr] :: args → op.Address ptr a →",
     "    vals = [gas] :: [ptr + 1] :: args → op.Address ptr a →"),
    # The reached-state index of the ledger is closed only because prefixes compose.
    (GAS_LEDGER, "closed_prefix", "  ∀ {i j : Nat} {V W : Env Value}, R i V → Prefix P H i V j W → R j W",
     "  ∀ {i j : Nat} {V W : Env Value}, R i V → R j W"),
    (GAS_COMPOSE, "delta_of_impl", "  | .syscallFrame _ => some (0, 0)", "  | .syscallFrame _ => some (0, 1)"),
    (GAS_COMPOSE, "host_of_syscall", "(List.range own.size).filter fun i => inDom own i && syscallAt p md i",
     "(List.range own.size).filter fun i => inDom own i && syscallAt p md (i + 1)"),
    # Gas reserves as the ledger's second account: conservation from create to utilize, the
    # reserve's bookkeeping across steps, calls and entries, and the decided reserve slots.
    (GAS_LEDGER, "resKeep_le", "  L.res t = none ∨ ∃ r, L.res t = some r ∧ L.res i = some r ∧ r ∉ args ∧ r ∉ xs",
     "  L.res t = none ∨ ∃ r, L.res t = some r ∧ L.res i = some r ∧ r ∉ xs"),
    (GAS_LEDGER, "resFlow", "      (rin = none ∧ ∃ r, L.res t = some r ∧", "      (∃ r, L.res t = some r ∧"),
    (GAS_LEDGER, "Sound.costed", "CallPins L i e ps args xs ∧ L.res e = none ∧", "CallPins L i e ps args xs ∧"),
    (GAS_RESERVE, "delta_reserve_ok", "(fit : wt + c ≤ wi) :\n    DeltaR (fun _ => gasReserveCreate) H ok 0 1 1 none (some 2)",
     "(fit : wt + c ≤ wi + 1) :\n    DeltaR (fun _ => gasReserveCreate) H ok 0 1 1 none (some 2)"),
    (GAS_RESERVE, "delta_reserve_utilize", "H ok b 0 0 (some 1) none wi wt c", "H ok b 0 0 none none wi wt c"),
    (GAS_COMPOSE, "deltaC_of_impl", "  | .gasReserveCreate, 0 => (none, some 2)", "  | .gasReserveCreate, 0 => (none, none)"),
    (GAS_COMPOSE, "resIn_of", "    | some r => resOf res i = some r\n    | none => False",
     "    | some _ => True\n    | none => False"),
    (GAS_COMPOSE, "discharges", "EntryOwner p pin own rp f ∧ resOf res f.entry = none", "EntryOwner p pin own rp f"),
    (GAS_SQUASH, "squash_refund_le", "      endGas.val ≤ gas.val + 4050 * (n - 1) := by",
     "      endGas.val ≤ gas.val + 4050 * (n - 2) := by"),
    # Receipt-free layout families: the universal theorem needs every admission conjunct.
    (DISPATCH, "agree", "decide (Aligned l c base k (exitOf c k)) && InspectTrace.ready l c base k",
     "InspectTrace.ready l c base k"),
    (DISPATCH, "agree", "Declared p d ctx (lfOf p d) l ∧ standalone ctx l = true", "standalone ctx l = true"),
    (DISPATCH, "agree", "Observation l k v c mem a t (steps l k) (exitOf c k)",
     "Observation l k v c mem a t (steps l k + 1) (exitOf c k)"),
    (LAYOUT, "complete", "d.generic ∈ F.names ∧ F.specialize p d ctx = some l ∧ F.Declared p d ctx l",
     "d.generic ∈ F.names ∧ F.specialize p d ctx = some l"),
    # Fixed-layout template: admission must include the real registry, and the
    # meaning must hold at the actual references of every build.
    (DIRECT, "agree", "D.Nominal p d l ∧ D.Legal l ∧ p.implFor d ctx = some (D.impl l)",
     "D.Nominal p d l ∧ D.Legal l"),
    (DIRECT, "agree", "(D.impl l).build T ins = some c → c.Implements (D.sem l) ins\n",
     "(D.impl l).build T ins = some c → c.Implements (D.sem l) []\n"),
    (DIRECT, "agree", "(D.exact = true → ∀ b' ys', (D.sem l).rel b' xs ys' → b' = b ∧ ys' = ys)",
     "(∀ b' ys', (D.sem l).rel b' xs ys' → b' = b ∧ ys' = ys)"),
    (NARROWED, "rule", "b = branch l.2 x.val", "b = branch l.1 x.val"),
    (TRIM, "encode", "def Legal (l : Shape) : Prop := -(2^128) ≤ l.lo",
     "def Legal (l : Shape) : Prop := -(2^129) ≤ l.lo"),
    (TRIM, "rule", "if l.max then l.lo ≤ z ∧ z < l.hi - 1", "if l.max then l.lo ≤ z ∧ z < l.hi - 2"),
    (TRIM, "witness_max", "(t := ⟨1001, 13, 10⟩)", "(t := ⟨1001, 12, 10⟩)"),
    (WITHDRAW, "rule", "r.val = if k ≤ g.val then g.val - k else g.val",
     "r.val = if k ≤ g.val then g.val - k + 1 else g.val"),
    (WITHDRAW, "witness", "(61, 7), (100, 7)", "(61, 7), (100, 8)"),
    (MUL_VERIFY, "rule", "ys = [[rc + Felt.ofNat' 9]] ∧", "ys = [[rc + Felt.ofNat' 8]] ∧"),
    (MUL_VERIFY, "witness", "(207, 0), (208, 15)", "(207, 0), (208, 14)"),
    (MUL_WITNESS, "rule", "∃ hi lo, ys = [[hi], [lo], [a, b, hi, lo]]", "∃ hi lo, ys = [[hi], [lo], [a, b, lo, hi]]"),
    # Heap-reading template and the width-generic array and box families.
    (HEAP_DIRECT, "agree", "D.Nominal p d l ∧ D.Legal l ∧ p.implFor d ctx = some (D.impl l)",
     "D.Nominal p d l ∧ D.Legal l"),
    (HEAP_DIRECT, "agree", "(D.impl l).build T ins = some c → c.ImplementsH (D.sem l) ins\n",
     "(D.impl l).build T ins = some c → c.ImplementsH (D.sem l) []\n"),
    (ARRAY_READ, "det", "  | .len n => 0 < n ∧ n < PRIME\n", "  | .len n => 0 < n ∧ 0 < PRIME\n"),
    (ARRAY_READ, "witness_wide", "[(50, 10), (51, 16), (60, 6)]", "[(50, 10), (51, 15), (60, 6)]"),
    (ARRAY_READ, "total", "i.val < 2 ^ 32 ∧ GetCase n a b i", "i.val < 2 ^ 32"),
    (ARRAY_READ, "witness_len", "[(50, 10), (51, 13)]", "[(50, 10), (51, 14)]"),
    (ARRAY_READ, "witness_pop", "(51, 14), (60, 4)]", "(51, 14), (60, 0)]"),
    (ARRAY_READ, "witness_empty", "(t := ⟨1001, 61, 50⟩) (n := 3)", "(t := ⟨6, 61, 50⟩) (n := 2)"),
    (ARRAY_READ, "witness_get", "(62, 1), (63, 3), (64, 1), (200, 1)]", "(62, 1), (63, 3), (64, 1), (200, 2)]"),
    (ARRAY_READ, "witness_outside", "(61, 4), (62, 0), (63, 0)", "(61, 4), (62, 1), (63, 0)"),
    (BOX, "law", "∃ v, ys = [v] ∧ H.read p n = some v", "∃ v, ys = [v] ∧ H.read p (n + 1) = some v"),
    (BOX, "dom", "xs = [v] ∧ v.length = n ∧ H.read p n = some v ∧ (n = 0 → p = 1)",
     "xs = [v] ∧ v.length = n + 1 ∧ H.read p n = some v ∧ (n = 0 → p = 1)"),
    (BOX, "witness_unbox", "(rs := [[.deref ⟨.fp, 0⟩]])", "(rs := [[.deref ⟨.fp, 1⟩]])"),
    (BOX, "witness_into", "(100, 7), (101, 9)])", "(100, 7), (101, 8)])"),
    # The inventory must reject an execution borrowed from another operation.
    (INVENTORY, "popFront", "\n  read \"array_pop_front\" 3 (.pop 2 false) (by decide +kernel) ⟨_, ArrayRead.witness_pop false⟩",
     "\n  read \"array_pop_front\" 3 (.pop 2 false) (by decide +kernel) ⟨_, ArrayRead.witness_len⟩"),
    (INVENTORY, "snapshotPopFront",
     "\"array_snapshot_pop_front\" 3 (.pop 2 false) (by decide +kernel) ⟨_, ArrayRead.witness_pop false⟩",
     "\"array_snapshot_pop_front\" 3 (.pop 2 false) (by decide +kernel) ⟨_, ArrayRead.witness_len⟩"),
    (INVENTORY, "popConsume", "⟨_, ArrayRead.witness_empty true⟩", "⟨_, ArrayRead.witness_empty false⟩"),
    (INVENTORY, "arrayGet",
     "private def arrayGet := read \"array_get\" 3 (.get 2) (by decide +kernel) ⟨_, ArrayRead.witness_get⟩",
     "private def arrayGet := read \"array_get\" 3 (.get 2) (by decide +kernel) ⟨_, ArrayRead.witness_len⟩"),
    (INVENTORY, "intoBox", "    _, Box.witness_into⟩, fun", "    _, Box.witness_unbox⟩, fun"),
    # Relational templates: a wrong relation, domain, evaluator or frame fails.
    (RELATION, "Relation.named", "Nominal := fun p d l => (d.generic ∈ D.names l ∧ d.args.length = D.arity l)",
     "Nominal := fun p d l => (d.generic ∈ D.inventory ∧ d.args.length = D.arity l)"),
    (RELATION, "Relation.rule", "Dom := fun l xs => (D.sem l).pre xs ∧ ∃ b ys, (D.sem l).rel b xs ys",
     "Dom := fun l xs => (D.sem l).pre xs"),
    (RELATION, "checkedCells_sound", "List.range (k + c.rcUses.eval mem s)", "List.range (c.rcUses.eval mem s)"),
    (RELATION, "checkedCells_sound", "decide (v.val < 2 ^ 128)", "decide (v.val < 2 ^ 129)"),
    (HEAP_RELATION, "agree", "∧ D.Legal l ∧ p.implFor d ctx = some (D.impl l)", "∧ D.Legal l"),
    (HEAP_RELATION, "agree", "c → c.ImplementsH (D.sem l) ins\n  /-- The relation has",
     "c → c.ImplementsH (D.sem l) []\n  /-- The relation has"),
    (HEAP_RELATION, "named", "(d.generic ∈ D.names l ∧ d.args.length = D.arity l) ∧ D.Legal l",
     "(d.generic ∈ D.inventory ∧ d.args.length = D.arity l) ∧ D.Legal l"),
    (HEAP_RELATION, "either_total", "f p.val <|> f (PRIME + p.val)", "f p.val"),
    (HEAP_RELATION, "Near.split", "a = PRIME + p.val ∧ p.val + 1 + n ≤ 2 ^ 15",
     "a = PRIME + p.val ∧ p.val + n ≤ 2 ^ 15"),
    (ARRAY_SPAN, "sample", "| .group _ n => 0 < n ∧ n < 2 ^ 32", "| .group _ n => n < 2 ^ 32"),
    (ARRAY_SPAN, "relation", "| .popBack n => arrayPopBack n", "| .popBack n => arrayPopBack (n + 1)"),
    (ARRAY_SPAN, "witness_slice", "(64, 0), (65, 2), (200, 0)]", "(64, 0), (65, 2), (200, 1)]"),
    (ARRAY_SPAN, "witness_back", "(51, 14), (60, 4)]", "(51, 14), (60, 0)]"),
    (ARRAY_SPAN, "witness_tuple", "(51, 12), (60, 2), (61, 0)]", "(51, 12), (60, 2), (61, 1)]"),
    (INT_INTERVAL, "sample", "| .index n => 0 < n", "| .index _ => True"),
    (INT_INTERVAL, "relation", "| .constrain b => constrainInt b", "| .constrain b => constrainInt (b + 1)"),
    (INT_INTERVAL, "witness_make", "(60, 2), (61, 1), (200, 2)]", "(60, 2), (61, 1), (200, 3)]"),
    (DIVISION, "sample", "| .three n d => 0 < n ∧ 1 < d", "| .three n d => 0 < n ∧ 0 < d"),
    (DIVISION, "relation", "| .three n d => rangedDivmod n d", "| .three n d => rangedDivmod d n"),
    (DIVISION, "quotient", "q.val = x.val / y.val ∧ r.val = x.val % y.val := by",
     "q.val = x.val / y.val ∧ r.val = x.val / y.val := by"),
    (DIVISION, "witness_three", "(63, 3), (64, 2),\n      (200, 2)", "(63, 2), (64, 3),\n      (200, 3)"),
    (WORD_PAIR, "relation", "| .isZero => doubleIsZero", "| .isZero => ecIsZero"),
    (WORD_PAIR, "witness_root", "(82, 6), (83, 6)", "(82, 6), (83, 5)"),
    (CURVE_POINT, "relation", "| .make => Curve.tryNew", "| .make => ecNeg"),
    (CURVE_POINT, "witness_add", "(67, tx), (68, ty)]", "(67, tx), (68, dy)]"),
    (CURVE_POINT, "witness_make", "[(50, gx), (51, gy), (60, gy * gy)", "[(50, gx), (51, dy), (60, gy * gy)"),
    (CELL_TOKEN, "relation", "| .packed c => felt252Const c", "| .packed _ => felt252Const 0"),
    (CELL_TOKEN, "witness_nonzero", "cells [(50, 9)]", "cells [(50, 0)]"),
    (STORAGE_KEY, "relation", "| .bytes => intoInterval 0 (2 ^ 248) 3 3", "| .bytes => intoInterval 0 (2 ^ 251) 3 3"),
    (STORAGE_KEY, "kept", "[x]] ys → x.val < 2 ^ 248)", "[x]] ys → x.val < 2 ^ 247)"),
    (STORAGE_KEY, "witness_base", "(65, 1), (66, 7), (200, 7)", "(65, 1), (66, 7), (200, 8)"),
    (RESERVE, "relation", "| .create => gasReserveCreate", "| .create => intRangeTryNew"),
    (RESERVE, "witness_create", "(61, 12), (200, 12)]", "(61, 12), (200, 11)]"),
    (SNAPSHOT_MATCH, "sample", "2 < sizes.length ∧ sizes.length < 2 ^ 30", "sizes.length < 2 ^ 30"),
    (SNAPSHOT_MATCH, "relation", "| .two n l r => enumMatch2 n l r", "| .two n l r => enumMatch2 n r l"),
    (SNAPSHOT_MATCH, "witness_two", "(50, 1), (51, 9)", "(50, 0), (51, 9)"),
    (BUILTIN_RECORD, "bitwise_reading", "[Felt.ofNat' (x.val ||| y.val)]] :=", "[Felt.ofNat' (x.val &&& y.val)]] :="),
    (BUILTIN_RECORD, "witness_bitwise", "(200, 12), (201, 10)", "(200, 10), (201, 12)"),
    (DICT_ACCESS, "leave", "0 < a ∧ H (a - 1) = some value", "0 < a ∧ H a = some value"),
    (DICT_ACCESS, "witness_new", "(203, 300), (204, 1), (300, 500)", "(203, 300), (204, 0), (300, 500)"),
    (DICT_ACCESS, "witness_get", "(200, 7), (201, 9)", "(200, 8), (201, 9)"),
    (DICT_ACCESS, "witness_finalize", "(202, 11)", "(203, 11)"),
    (BOXED_MATCH, "exact", "∧ l.sizes.length < 2 ^ 30", "∧ l.sizes.length < 2 ^ 31"),
    (BOXED_MATCH, "witness_two", "(60, 1), (100, 1)", "(60, 1), (100, 0)"),
    (ACCUMULATOR, "witness_init", "(300, gx), (301, gy)]\n    to ⟨9", "(300, gx), (301, gx)]\n    to ⟨9"),
    (ACCUMULATOR, "witness_add_mul", "(203, 6), (204, 7)", "(203, 7), (204, 6)"),
    (CIRCUIT_DATA, "split_total", "((v.drop n).drop (n - 1))", "((v.drop n).drop n)"),
    (CIRCUIT_DATA, "record", "Cells.Near 1 r a ∧ H a = some x", "Cells.Near 1 r a ∧ H (a + 1) = some x"),
    (CIRCUIT_DATA, "strict_total", "(record H r (s.y - s.x)).map fun stored =>\n        ⟨.done",
     "(none : Option (PLift (Circuit.Record96 H r (s.y - s.x)))).map fun stored =>\n        ⟨.done"),
    (CIRCUIT_DATA, "all_reading", "Circuit.word xs < Circuit.word ys := by", "Circuit.word ys < Circuit.word xs := by"),
    (CIRCUIT_DATA, "modulusStep", "if big : 1 < Circuit.word v then", "if big : 0 < Circuit.word v then"),
    (CIRCUIT_DATA, "witness_all", "(61, 0), (60, 1), (200, 1)]", "(61, 0), (60, 1), (200, 0)]"),
    (CIRCUIT_DATA, "witness_output", "(212, 1), (213, 2)", "(212, 2), (213, 1)"),
    (COEFFICIENTS, "digits_pack", "n / 2 ^ 72 % 2 ^ 36 < modulus", "n / 2 ^ 71 % 2 ^ 36 < modulus"),
    (COEFFICIENTS, "witness_unpack", "(202, 3), (203, 4)", "(202, 4), (203, 3)"),
    (HOST_REQUEST, "answer", "some ⟨0, [], ⟨r, h⟩", "some ⟨1, [], ⟨r, h⟩"),
    (WIDE_DIVISION, "wide_limbs", "(h : n < 2 ^ 256) : wideValue", "(h : n < 2 ^ 257) : wideValue"),
    (WIDE_DIVISION, "product", "MulOK a b (high a b) (low a b)", "MulOK a b (low a b) (high a b)"),
    (WIDE_DIVISION, "double_reading", "[r, s], [q, d, hi, lo]] ∧", "[r, s], [q, d, lo, hi]] ∧"),
    (WIDE_DIVISION, "witness_double", "(160, 3), (161, 0), (162, 2)", "(160, 2), (161, 0), (162, 7)"),
    (BLAKE_ROUND, "decode_total", "BitVec.ofNat 32 (v.getD i.val 0).val", "BitVec.ofNat 32 (v.getD (i.val + 1) 0).val"),
    (BLAKE_ROUND, "witness", "box 500 (Blake2s.cells (compress start message 64 last))",
     "box 500 (Blake2s.cells (compress start message 64 (!last)))"),
    (BYTE_ORDER, "lanes_total", "[p.val, PRIME + p.val].flatMap", "[p.val].flatMap"),
    (PRICED_GAS, "withdraw", "if enough : price l H table ≤ g.val", "if enough : price l H table ≤ g.val + 1"),
    (PRICED_GAS, "witness", "(300, 7), (63, 1)", "(300, 8), (63, 1)"),
    (PROGRAM_POINTER, "refines", "| .constant d k cs => ⟨d, .constant k cs⟩", "| .constant d k cs => ⟨d, .constant (k+1) cs⟩"),
    (PROGRAM_POINTER, "refines", "| .costs d | .local_ d _ => ⟨d, .runtime⟩", "| .costs d | .local_ d _ => ⟨d+1, .runtime⟩"),
    (PROGRAM_POINTER, "sample", "| .local_ _ n => 0 < n", "| .local_ _ n => 0 ≤ n"),
    (PROGRAM_POINTER, "witness_costs", "(61, 3), (62, 7)]", "(61, 4), (62, 7)]"),
    (SYSCALL_RECORD, "read", "op.widths (if f = 0 then 0 else 1)", "op.widths (if f = 0 then 1 else 0)"),
    (SYSCALL_RECORD, "relation", "(b = 0 ↔ r.flag = 0)", "(b = 1 ↔ r.flag = 0)"),
    (SYSCALL_RECORD, "witness", "(203 + n, 0)", "(203 + n, 1)"),
    (CIRCUIT_RUN, "evalAt", "if same : actual = q.nm then", "if same : actual ≠ q.nm then"),
    (CIRCUIT_RUN, "counts_total", "(H (PRIME + p.val + 6)).toList", "(H (PRIME + p.val + 5)).toList"),
    (CIRCUIT_RUN, "law", "(b = 0 ↔ actual = q.nm)", "(b = 1 ↔ actual = q.nm)"),
    (CIRCUIT_RUN, "tokenRun", "(68, 3), (69, 0)", "(68, 2), (69, 0)"),
    (CURVE_ROOT, "least_canonical", "if y.val < (PRIME + 1) / 2 then y else 0 - y", "if y.val < (PRIME + 1) / 2 then 0 - y else y"),
    (CURVE_ROOT, "answer", "some ⟨0, [[p + Felt.ofNat' 3]", "some ⟨0, [[p + Felt.ofNat' 2]"),
    (CURVE_ROOT, "witness", "(50, 200), (51, gx), (60, gy * gy)", "(50, 200), (51, gx), (60, gy)"),
    (MODULAR_INVERSE, "bezout", "(r.2 - r.1 * (b / (a + 1) : Nat), r.1)", "(r.2 + r.1 * (b / (a + 1) : Nat), r.1)"),
    (MODULAR_INVERSE, "solve", "if ok : 1 < m ∧ Nat.gcd n m = 1 then", "if ok : 1 < m ∧ Nat.gcd n m = 2 then"),
    (MODULAR_INVERSE, "reading", "(b = 1 ∧ ∀ r, r * wideValue x y % wideValue d e ≠ 1)", "(b = 1 ∧ ∀ r, r * wideValue x y % wideValue d e ≠ 0)"),
    (MODULAR_INVERSE, "witness_failure", "(150, 300), (151, 2), (152, 0), (153, 4)", "(150, 300), (151, 2), (152, 0), (153, 5)"),
    (DICT_SQUASH, "answer", "(w.val.2.2.space + 30 < 2 ^ 64)", "(w.val.2.2.space + 29 < 2 ^ 64)"),
    (DICT_SQUASH, "core", "(if big = 0 then 17 else 15)", "(if big = 0 then 15 else 17)"),
    (DICT_SQUASH, "witness_repeated", "(764, 1), (765, 2)", "(764, 0), (765, 2)"),
    (HOST_REPLY, "answer", "last : H (slot + 1) with", "last : H (slot + 2) with"),
    (HOST_REPLY, "witness", "(60, 300), (61, 301)]\n    to ⟨3, 62, 50⟩", "(60, 300), (61, 301)]\n    to ⟨3, 61, 50⟩"),
    (INVENTORY, "unwrapRows", '(30, ⟨"EcPoint",[]⟩)', '(30, ⟨"EcState",[]⟩)'),
    (UNWRAP, "witness", "to ⟨1, 60, 50⟩ steps 0", "to ⟨2, 60, 50⟩ steps 0"),
    (INVENTORY, "modularInverseRows", "⟨_, ModularInverse.witness_success⟩]", "⟨_, CurveRoot.witness⟩]"),
    (ARRAY_BUILD, "rule", "ys = [[s,e + Felt.ofNat' l.width]])", "ys = [[s,e + Felt.ofNat' (l.width+1)]])"),
    (ARRAY_BUILD, "stored", "mem (A+i) = some x", "mem (A+i+1) = some x"),
    (SITED, "placed", "compAt p s.image s.cert u.md u.report.envs s.index = some c ∧", "True ∧"),
    (SITED, "complete", "Verified u (candidate u (required u q)) (required u q)", "Verified u (candidate u []) []"),
    (SITE_RULES, "sample", ".sign hi => 0 < hi ∧", ".sign hi => 0 ≤ hi ∧"),
    (SITE_RULES, "relation", "| .convert => intoInterval 0 (2 ^ 251) 3 3", "| .convert => intoInterval 0 (2 ^ 250) 3 3"),
    (INVENTORY, "blakeRoundRows", "\"blake2s_finalize\" [] (true : Bool) (by decide +kernel)\n    ⟨_, BlakeRound.witness true⟩",
     "\"blake2s_finalize\" [] (true : Bool) (by decide +kernel)\n    ⟨_, BlakeRound.witness false⟩"),
    (EXECUTABLE, "table_total", "sel == Felt.ofInt (longSelector sizes.length k)", "sel == Felt.ofInt (longSelector sizes.length (k+1))"),
    (INVENTORY, "curvePointRows", "⟨_, CurvePoint.witness_coordinates⟩", "⟨_, CurvePoint.witness_finite⟩"),
    (INVENTORY, "builtinRecordRows", "\"pedersen\" [] (.pedersen : Builtin) (by decide +kernel)\n    ⟨_, BuiltinRecord.witness_pedersen⟩",
     "\"pedersen\" [] (.pedersen : Builtin) (by decide +kernel)\n    ⟨_, BuiltinRecord.witness_bitwise⟩"),
    (INVENTORY, "tokenRows", "⟨_, Token.witness_buy⟩", "⟨_, Token.witness_refund⟩"),
    # A receipt-bound rule must not share a version with a receipt-free one.
    (PACKET_CHECK, "version_mem", '| .store _ => "hc-math/packet-store/v1"', "| .store _ => Math.Store.version"),
    (LOCAL_REPORT, "families_free", "receiptBound : List String :=\n  [", "receiptBound : List String :=\n  [Dispatch.version, "),
    (LOCAL_REPORT, "independent_free", "receiptBound : List String :=\n  [",
     "receiptBound : List String :=\n  [HairyCairoSpec.Math.Enumeration.version, "),
    (LOCAL_REPORT, "classify_strength", "GasRead.version, StoreCursor.version,\n", "GasRead.version,\n"),
    (LOCAL_REPORT, "classify_strength", "independent p d ctx <|> layout p d ctx <|> packet p d ctx receipt g\n",
     "packet p d ctx receipt g <|> independent p d ctx <|> layout p d ctx\n"),
    (LOCAL_REPORT, "receiptless", "(some rules))) : rules ∉ receiptBound", "(some rules))) : rules ∈ receiptBound"),
    (LOCAL_REPORT, "classify_eq", "independentWith w p d ctx <|> layoutFrom w p d ctx families <|> packet",
     "layoutFrom w p d ctx families <|> independentWith w p d ctx <|> packet"),
    # Dictionary credit under SEGMENT-ARENA-VALIDATED: the validated table, the deposit, what a
    # squash draws and pays, and every way an atom moves.
    (GAS_ARENA, "Valid.ordered", "    s.val = e.val + 1", "    s.val = e.val"),
    (GAS_ARENA, "Valid.floor_stop", "H (A.row i + 1) = some e ∧ s.val ≤ e.val", "H (A.row i + 1) = some e"),
    (GAS_ARENA, "squash_cost", "def recordCredit : Nat := 5020", "def recordCredit : Nat := 5019"),
    (GAS_ARENA, "squash_cost", "def squashFixed : Nat := 5910", "def squashFixed : Nat := 4439"),
    (GAS_ARENA, "new_credit", "info = A.info ∧ count.val < A.size", "info = A.info ∧ count.val ≤ A.size"),
    (GAS_ARENA, "squash_cost", "info = A.info ∧ idx.val < A.size", "info = A.info ∧ idx.val ≤ A.size"),
    (GAS_CREDIT, "backed_le", "(O.filterMap fun a => (back a).join).Nodup ∧", "True ∧"),
    (GAS_CREDIT, "back_enumInit", "    if s = Felt.ofInt sel then", "    if s ≠ Felt.ofInt sel then"),
    (GAS_CREDITS, "branch_credit", "O = [] ∧ ((3, pointer) : Atom) ∈ I", "O = []"),
    (GAS_CREDITS, "branch_credit", "  | some (.dictGet, _, _) => recordCredit", "  | some (.dictGet, _, _) => recordCredit - 1"),
    (GAS_CREDITS, "ret_credit", "(c.retAt i).Nodup ∧ ∀ a", "True ∧ ∀ a"),
    (GAS_CREDITS, "call_credit", "∀ a ∈ named xs (c.credAt (i + 1)), a ∈ c.retAt e", "∀ a ∈ named xs (c.credAt (i + 1)), a = a"),
    (GAS_CREDITS, "outWidth_sound", "    else if consume = false ∧ o = 0 then some 2 else none",
     "    else if o = 0 then some 2 else none"),
    (GAS_COMPOSE, "arena_of_dict", "inDom own i && (newAt p md i || squashAt p md i || accessAt p md i)",
     "inDom own i && (newAt p md i || accessAt p md i)"),
    (GAS_COMPOSE, "arena_of_dict", "inDom own i && (newAt p md i || squashAt p md i || accessAt p md i)",
     "inDom own i && (newAt p md i || squashAt p md i)"),
    (GAS_POINTERS, "ptrMove_sound", "  | .dictNew => if k = 5 then some (0, 0, .fixed 3)",
     "  | .dictNew => if k = 5 then some (0, 0, .fixed 2)"),
    (GAS_TARIFF, "Tariffed.row", "isCall k = false ∧ (HairyCairoSpec.Gas.squashFixed : Int) ≤ base k ∧",
     "isCall k = false ∧ (HairyCairoSpec.Gas.squashFixed : Int) ≤ base k + 1 ∧"),
    (GAS_TARIFF, "Tariffed.row", "  depositAt p md i + arenaPrice * newsAt p md i", "  arenaPrice * newsAt p md i"),
    (GAS_TARIFF, "Tariffed.row", "  depositAt p md i + arenaPrice * newsAt p md i", "  depositAt p md i"),
    # A returned call. The callee, both frames, the results and the ill-typed alternative.
    (CALL_SITE, "Annot.ValidC.callSite", "landed : a.pc = base + A.pcOf entry", "landed : a.pc = base + A.pcOf i"),
    (CALL_SITE, "Annot.ValidC.callSite", "opened : a.fp = u.ap + 2", "opened : a.fp = u.ap + 3"),
    (CALL_SITE, "Annot.ValidC.callSite", "some (Felt.ofNat' (u.pc + 2))", "some (Felt.ofNat' (u.pc + 1))"),
    (CALL_SITE, "Annot.ValidC.callSite", "next : v.pc = base + A.pcOf (i + 1)", "next : v.pc = base + A.pcOf i"),
    (CALL_SITE, "Annot.ValidC.callSite", "frame : v.fp = u.fp", "frame : v.fp = a.fp"),
    (CALL_SITE, "Annot.ValidC.callSite", "own : w.fp = a.fp", "own : a.fp = a.fp"),
    (CALL_SITE, "Annot.ValidC.callSite", "above : u.ap + 2 ≤ v.ap", "above : u.ap + 3 ≤ v.ap"),
    (CALL_SITE, "Annot.ValidC.callSite", "exactAp : ∀ d, fe.apRet = some d → v.ap = u.ap + 2 + d",
     "exactAp : ∀ d, fe.apRet = some d → v.ap = u.ap + d"),
    (CALL_SITE, "Annot.ValidC.callSite", "shape : rets.map List.length = fe.ret ∧ rets.length = xs.length",
     "shape : rets.map List.length = fe.ret ∧ rets.length = args.length"),
    (CALL_SITE, "Annot.ValidC.callSite", "      IllTyped P ⟨mem, base + A.words.length⟩ entry (Env.ofList ps vals))\n\nvariable",
     "      False)\n\nvariable"),
    (CALL_SITES, "resolve", "xs.length = f.rets.length) ∧ ns = fe.ret then", "xs.length = f.rets.length) ∧ ns = ns then"),
    (CALL_SITES, "resolve", "some ⟨(f, args, xs), ok, target,", "some ⟨(f, xs, args), ok, target,"),
    (CALL_RECEIPT, "site?", "⟨⟨i, f, args, xs, h⟩, rfl⟩", "⟨⟨i + 1, f, args, xs, h⟩, rfl⟩"),
    (CALL_RECEIPT, "policy", "some ⟨mode, by", "some ⟨.deterministic, by"),
    (CALL_RECEIPT, "collect", "(site? ok i).isNone", "(site? ok i).isSome"),
    (CALL_RECEIPT, "Receipt.typed", "(good : Automatic.Admissible p s.callee vals)", "(good : p.sizesOf [] = .ok [])"),
    (CALL_RECEIPT, "Receipt.returned", "mem base s.index s.callee.entry\n", "mem base s.index s.index\n"),
    # A counted call. The typing policy, the callee's domain, its returns and the caller's bindings.
    (CALL_COUNTED, "sound", "  policy : Semantic.Accepted p c cert md r mode", "  policy : checkComplete p c cert md = .ok r"),
    (CALL_COUNTED, "sound", "∀ vals, Automatic.Admissible p s.callee vals → ∃ o,", "∀ vals, vals = vals → ∃ o,"),
    (CALL_COUNTED, "sound", "    rets.length = results.length\n", "    rets.length = vals.length\n"),
    (CALL_COUNTED, "sound", "  returns : ∃ rets, Returns", "  returns : ∀ rets, Returns"),
    (CALL_COUNTED, "rendered", "(AutomaticOutcome.post p f).map Post.arity", "(AutomaticOutcome.post p f).map fun _ => 1"),
    (CALL_COUNTED, "code", "plain : sourceAt p md s.index = none", "plain : sourceAt p md (s.index + 1) = none"),
    (CALL_COUNTED, "along", "(tree : AllPaths P H root initial) :", "(tree : ∃ rets, Returns P H root initial rets) :"),
    (CALL_COUNTED, "reached", "(good : Automatic.Admissible p g start)", "(good : start = start)"),
    (CALL_COUNTED, "machine", "(good : Automatic.Admissible p s.callee vals)", "(good : vals = vals)"),
    (CALL_COUNTED, "count?", "(sourceAt p md s.index).isNone = true ∧", "true = true ∧"),
    (CALL_COUNTED, "count?", "width p s.callee mode = some s.results.length then", "(width p s.callee mode).isSome = true then"),
    (CALL_COUNTED, "counted_none", "(open_ : R.typing = none)", "(open_ : R.unresolved = [])"),
]

DECL = re.compile(r"^(?:private )?(?:theorem|def|structure|inductive) (\S+)", re.M)
ERROR = re.compile(r"^<stdin>:(\d+):\d+: error(?:\([^)]+\))?: (.*)$", re.M)


def compile_lean(path, text):
    return subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        cwd=ROOT / ("checker" if path.parts[0] == "tools" or path == MOVEMENT else path.parts[0]),
        input=text, text=True, timeout=90,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )


def obligation_at(text, line):
    declarations = DECL.findall("\n".join(text.splitlines()[:line]))
    return declarations[-1] if declarations else None


def dependencies(text):
    result = subprocess.run(
        ["lake", "env", "lean", "--deps", "--stdin"], cwd=ROOT / "spec",
        input=text, text=True, stdout=subprocess.PIPE, timeout=30, check=True,
    )
    return result.stdout.splitlines()


def include_bridge(source, bridge, name):
    # Re-elaborate the bridge against the mutated definition, never against
    # a cached olean. Keep all other imports of the bridge and source.
    marker = f"import HairyCairoSpec.{name}\n"
    if bridge.count(marker) != 1:
        raise ValueError(f"review the specification dependency for {name}")
    lines = bridge.replace(marker, "").splitlines(keepends=True)
    imports = "".join(line for line in lines if line.startswith("import "))
    body = "".join(line for line in lines if not line.startswith("import "))
    return imports + source + "\n" + body


def main():
    jobs = int(os.environ.get("HC_CHECK_JOBS", "1"))
    if jobs < 1:
        raise ValueError("HC_CHECK_JOBS must be positive")
    files = {path: (ROOT / path).read_text() for path in dict.fromkeys(m[0] for m in MUTATIONS)}
    # Lean parses the imports. The empty module has only the default prelude.
    prelude = dependencies("")
    for path in (MATH, SIGNED, FIELD, BOOLEAN, BOUNDED, ARITH, MOVEMENT, STORE, STRUCT, STRUCTURAL, SCALAR, PAIR, ENUM, ALIGN, JUMP, WORD, TRACKING, FRAME, ARRAY, LOCAL_MODEL, LOCAL_BOX, REDEPOSIT, GAS_READ, NARROWING, ADDRESS):
        if not prelude or dependencies(files[path]) != prelude:
            raise ValueError(f"{path} gained a dependency, review its independence")
    packet_imports = "".join(f"import HairyCairoSpec.Math.{name}\n"
                             for name in ("Store", "Struct", "Structural"))
    if dependencies(files[PACKET]) != dependencies(packet_imports):
        raise ValueError("packet transport must use only independent physical specifications")
    if dependencies(files[CURSOR]) != dependencies("import HairyCairoSpec.Math.Store\n"):
        raise ValueError("cursor materialization must use only the independent stack specification")
    cast_imports = "import HairyCairoSpec.Math.ScalarConstant\nimport HairyCairoSpec.Math.PairConstant\n"
    if dependencies(files[CAST]) != dependencies(cast_imports):
        raise ValueError("cast arithmetic must use only its two independent numerical specifications")
    for source, bridge in ((PACKET, PACKET_BRIDGE), (SIGNED, SIGNED_BRIDGE), (FIELD, FIELD_BRIDGE), (BOOLEAN, BOOLEAN_BRIDGE),
                           (BOUNDED, BOUNDED_BRIDGE), (ARITH, ARITH_BRIDGE), (MOVEMENT, MOVEMENT_CHECK),
                           (STORE, STORE_BRIDGE), (CURSOR, CURSOR_BRIDGE), (STRUCT, STRUCT_BRIDGE), (STRUCTURAL, STRUCTURAL_BRIDGE),
                           (SCALAR, SCALAR_BRIDGE), (PAIR, PAIR_BRIDGE), (CAST, CAST_BRIDGE),
                           (ENUM, ENUM_BRIDGE), (ALIGN, ALIGN_BRIDGE),
                           (JUMP, JUMP_BRIDGE), (WORD, WORD_BRIDGE), (TRACKING, TRACKING_BRIDGE),
                           (FRAME, FRAME_BRIDGE), (ARRAY, ARRAY_BRIDGE), (LOCAL_MODEL, LOCAL_BRIDGE),
                           (LOCAL_BOX, LOCAL_BOX_BRIDGE), (REDEPOSIT, REFUND_BRIDGE), (GAS_READ, READ_BRIDGE),
                           (NARROWING, NARROW_SHARED), (ADDRESS, ADDRESS_BRIDGE)):
        files[source] = include_bridge(files[source], files[bridge], "Math." + source.stem)
    if dependencies("import HairyCairoSpec.Sierra.Libfuncs.Uint\n" + files[MATH]) == prelude:
        raise ValueError("dependency check missed an injected primitive relation")
    def check_baseline(item):
        path, text = item
        baseline = compile_lean(path, text)
        if baseline.returncode:
            raise ValueError(f"baseline failure in {path}\n{baseline.stdout[:1400]}")

    def reject(trial):
        path, obligation, before, after = trial
        source = files[path]
        if source.count(before) != 1:
            raise ValueError(f"expected one anchor for {path} {obligation} {before!r}")
        changed = source.replace(before, after)
        run = compile_lean(path, changed)
        if run.returncode == 0:
            raise ValueError(f"surviving mutation in {path} {before!r} → {after!r}")
        errors = ERROR.findall(run.stdout)
        fatal = ("unexpected token", "unknown identifier", "unknown constant", "timeout",
                 "maximum recursion depth", "maximum number of heartbeats", "invalid import")
        if run.returncode != 1 or not errors or any(
            marker in message.lower() for _, message in errors for marker in fatal
        ):
            raise ValueError(f"invalid mutation trial for {obligation}\n{run.stdout[:1400]}")
        failed = [obligation_at(changed, int(line)) for line, _ in errors]
        if obligation not in failed:
            raise ValueError(f"expected failure of {path} {obligation}, got {failed}\n{run.stdout[:1400]}")
        return f"  rejected {after!r} in {path.stem}.{obligation}"

    # Each process reads the same immutable baseline on stdin. Consume both
    # iterators completely so a worker failure always fails the gate.
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(check_baseline, files.items()))
        for result in pool.map(reject, MUTATIONS):
            print(result)
    print(f"Rejected {len(MUTATIONS)} mathematical mutations at their named proof obligations.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as error:
        detail = " ".join(str(error).split())
        raise SystemExit(f"[OBL-LF-REFINE] tools/check_math_mutations.py: {detail}") from None
