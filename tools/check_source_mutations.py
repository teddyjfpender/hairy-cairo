"""Mutate the actual Lean source interpreter, policy, resource check and ABI.

Every mutation must fail a specified theorem or independent executable guard.
No files in spec/ or checker/ are changed. Unrelated errors never count.
"""

from concurrent.futures import ThreadPoolExecutor
import os
import re
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from check_math_mutations import ERROR, compile_lean, dependencies, include_bridge, obligation_at  # noqa: E402

BASE = Path("spec/HairyCairoSpec")
CORE = BASE / "Source/Closed.lean"
ADDITION = BASE / "Source/Addition.lean"
MACHINE = Path("checker/HairyCairoChecker/Source/CompiledAdd.lean")
FIELD = BASE / "Source/FieldMix.lean"
MIX = Path("checker/HairyCairoChecker/Source/CompiledField.lean")
FINITE = BASE / "Source/FiniteSource.lean"
GUARANTEES = BASE / "Source/GuaranteeSource.lean"
READER = BASE / "Source/Reader.lean"
POLICY = BASE / "Source/Policy.lean"
PRICE = BASE / "Gas/Path.lean"
TRANSLATION = Path("checker/HairyCairoChecker/Source/Translation.lean")
CONSTANTS = TRANSLATION.with_name("Constants.lean")
METERED = TRANSLATION.with_name("Metered.lean")
GAS_SPEC = BASE / "Source/GasBalance.lean"
GAS_CORE = TRANSLATION.with_name("CompiledGas.lean")
GAS_POLICY = TRANSLATION.with_name("GasBalance.lean")
PLAIN = BASE / "Source/PlainField.lean"
SCALAR_CORE = TRANSLATION.with_name("CompiledScalar.lean")
SCALAR_POLICY = TRANSLATION.with_name("ScalarPrograms.lean")
LEAF = TRANSLATION.with_name("Leaf.lean")
OBLIGATIONS = Path("checker/HairyCairoChecker/SierraCasm/Obligations.lean")
SEMANTIC = OBLIGATIONS.with_name("Semantic.lean")
TRIALS = OBLIGATIONS.with_name("TypedRuns.lean")
RUNS = OBLIGATIONS.with_name("EntryRuns.lean")
MEMO = OBLIGATIONS.with_name("AutomaticOutcome.lean")
OBL_KERNEL = OBLIGATIONS.with_name("Kernel.lean")
INVOCATIONS = TRANSLATION.with_name("Invocations.lean")
PAIRING = TRANSLATION.with_name("Pairing.lean")
DIRECT_CALL = TRANSLATION.with_name("DirectCall.lean")
PAYLOAD = TRANSLATION.with_name("CompiledPayload.lean")
SPLIT = TRANSLATION.with_name("CompiledSplit.lean")
LAW = TRANSLATION.with_name("SplitLaw.lean")
CALLER = TRANSLATION.with_name("CallerLaw.lean")
WIDE = BASE / "Refine/AutomaticWide.lean"
OUTCOME = BASE / "Refine/AutomaticOutcome.lean"
OUTCOME_MATCH = BASE / "Refine/AutomaticOutcomeMatch.lean"
TRIM = BASE / "Refine/AutomaticTrim.lean"
AUTOMATIC = BASE / "Refine/Automatic.lean"
INTERVAL = BASE / "Refine/AutomaticInterval.lean"
INVERSE_RULES = BASE / "Refine/AutomaticInverse.lean"
INVERSE_MATH = BASE / "Math/Inverse.lean"
BOOK = BASE / "Refine/AutomaticBook.lean"
BOOK_CALLS = BASE / "Refine/AutomaticBookCalls.lean"
BOOK_MOVES = BASE / "Refine/AutomaticBookMoves.lean"
SAFE = BASE / "Refine/AutomaticSafe.lean"
SAFE_RULES = BASE / "Refine/AutomaticSafeRules.lean"
BYTE = BASE / "Refine/AutomaticByte.lean"
SIGNED = BASE / "Refine/AutomaticSigned.lean"
MIX_MATH = BASE / "Math/SignedMix.lean"
MIX_BODY = BASE / "Refine/SignedMix.lean"
MIX_CHECK = Path("checker/HairyCairoChecker/SierraCasm/SignedMix.lean")
STEPS = MIX_BODY.with_name("OutcomeSteps.lean")
STEP_CHECK = MIX_CHECK.with_name("OutcomeSteps.lean")
DISTANCE = MIX_MATH.with_name("Manhattan.lean")
POINT = MIX_BODY.with_name("Manhattan.lean")
POINT_CHECK = MIX_CHECK.with_name("Manhattan.lean")
VARIANT = BASE / "Refine/AutomaticVariant.lean"
AREA_MATH = MIX_MATH.with_name("Area.lean")
AREA = MIX_BODY.with_name("Area.lean")
AREA_CHECK = MIX_CHECK.with_name("Area.lean")
ACCESS = BASE / "Casm/Access.lean"
OWNERSHIP = BASE / "Refine/Ownership.lean"
OWN_CHECK = MIX_CHECK.with_name("Ownership.lean")
CELL_SPEC = BASE / "Refine/OwnershipCell.lean"
MEMORY_CHECK = MIX_CHECK.with_name("OwnershipMemory.lean")
ONCE_SPEC = BASE / "Refine/WriteOnce.lean"
ARENA_CHECK = BASE / "Refine/ArenaCheck.lean"
ARENA_LINK = BASE / "Refine/Squash/Arena.lean"
ARENA_LOG = BASE / "Refine/ArenaLog.lean"
ARENA_DEMO = MIX_CHECK.with_name("ArenaControls.lean")
DICT_FLOW = BASE / "Refine/DictFlow.lean"
DICT_RUN = BASE / "Refine/DictRun.lean"
DICT_CHECK = MIX_CHECK.with_name("Dictionaries.lean")
DICT_DEMO = MIX_CHECK.with_name("DictionaryControls.lean")
DICT_TRACE = MIX_CHECK.with_name("DictionaryRun.lean")
RECORDED = BASE / "Refine/Recorded.lean"
RECORDED_CHECK = MIX_CHECK.with_name("Recorded.lean")
WORDS = BASE / "Target/Words.lean"
WORDS_CHECK = Path("checker/HairyCairoChecker/Target/Words.lean")
SIERRA_CLAIM = Path("checker/HairyCairoChecker/SourceSierra/Claim.lean")
SIERRA_RECORDED = SIERRA_CLAIM.with_name("Recorded.lean")
SIERRA_CASM = SIERRA_CLAIM.with_name("EndToEnd.lean")
SIERRA_METERED = SIERRA_CLAIM.with_name("WholeMetered.lean")
ARRAY_FLOW = BASE / "Refine/ArrayFlow.lean"
ARRAY_CHECK = MIX_CHECK.with_name("ArrayContents.lean")
ARRAY_DEMO = MIX_CHECK.with_name("ArrayControls.lean")
PROV_CHECK = MIX_CHECK.with_name("OwnershipProvenance.lean")
ADVERSARY = MIX_CHECK.with_name("OwnershipAdversary.lean")
TRACE_CHECK = MIX_CHECK.with_name("OwnershipTrace.lean")
OWN_CODE = BASE / "Refine/OwnershipCode.lean"
OWN_SITES = MIX_CHECK.with_name("OwnershipSites.lean")
OWN_RUN = BASE / "Refine/OwnershipRun.lean"
OWN_VERIFY = MIX_CHECK.with_name("OwnershipRun.lean")
ALLOC_SPEC = BASE / "Trust/Allocator.lean"
ALLOC_CHECK = MIX_CHECK.with_name("Allocator.lean")
FRESH_SPEC = BASE / "Refine/OwnershipFresh.lean"
FRESH_CHECK = MIX_CHECK.with_name("OwnershipFresh.lean")
FLOW_CHECK = MIX_CHECK.with_name("OwnershipFlow.lean")
WRITE_CHECK = MIX_CHECK.with_name("OwnershipWrite.lean")
PROV_SPEC = BASE / "Trust/Provenance.lean"
TOKEN_SPEC = BASE / "Refine/OwnershipToken.lean"
SHAPE_SPEC = BASE / "Refine/OwnershipShape.lean"
APPEND_SPEC = BASE / "Refine/OwnershipArray.lean"
COMPOSED_SPEC = BASE / "Refine/OwnershipComposed.lean"
COMPOSED_CHECK = MIX_CHECK.with_name("OwnershipComposed.lean")
RIGHTS_SPEC = BASE / "Refine/OwnershipAbstract.lean"
RIGHTS_CHECK = MIX_CHECK.with_name("OwnershipAppend.lean")
RIGHTS_DEMO = MIX_CHECK.with_name("OwnershipAppendControls.lean")
ENTRY_SPEC = BASE / "Trust/Entry.lean"
REGION_SPEC = BASE / "Refine/OwnershipRegion.lean"
FRAME_SPEC = BASE / "Refine/OwnershipFrame.lean"
FRAME_SOUND = BASE / "Refine/OwnershipFrameSound.lean"
CALLS_CHECK = MIX_CHECK.with_name("OwnershipCalls.lean")
CALLS_SOUND = MIX_CHECK.with_name("OwnershipCallsSound.lean")
CALLS_MEMORY = MIX_CHECK.with_name("OwnershipCallsMemory.lean")
CALLS_DEMO = MIX_CHECK.with_name("OwnershipCallsControls.lean")
ENTRY_CHECK = MIX_CHECK.with_name("OwnershipEntry.lean")
CONV_SPEC = BASE / "Source/Conversions.lean"
CONV_POLICY = TRANSLATION.with_name("Conversions.lean")
CONV_LAW = TRANSLATION.with_name("ConversionLaw.lean")
CONV_RUN = TRANSLATION.with_name("CompiledConversions.lean")
RANGE_TRACE = TRANSLATION.with_name("RangeTrace.lean")
RANGE_RUN = TRANSLATION.with_name("RangeRun.lean")
RC_EXITS = BASE / "Refine/RcExits.lean"
RC_FLOW = RC_EXITS.with_name("RcFlow.lean")
RC_LOOP = RC_EXITS.with_name("RcLoop.lean")
SPLIT_FELT = BASE / "Refine/Libfuncs/FromFelt.lean"
NARROW_FELT = SPLIT_FELT.with_name("Interval.lean")
FIELD_CAST = SPLIT_FELT.with_name("FieldCast.lean")
SIGNED_OVERFLOW = SPLIT_FELT.with_name("Overflow.lean")
CURVE_ROOT = SPLIT_FELT.with_name("CurveRoot.lean")
INVERSE = SPLIT_FELT.with_name("ModInverse.lean")


ROOM = MIX_MATH.with_name("Charged.lean")
ROUND = MIX_BODY.with_name("Charged.lean")
DEBITS = MIX_BODY.with_name("ChargedSteps.lean")
DESCENT = MIX_BODY.with_name("ChargedCalls.lean")
CHARGED_VISIT = MIX_CHECK.with_name("ChargedVisit.lean")
CHARGED_GATE = MIX_CHECK.with_name("Charged.lean")
CHARGED_RUN = MIX_CHECK.with_name("ChargedRun.lean")
FUNDED = MIX_CHECK.with_name("Funded.lean")
BLIND = MIX_BODY.with_name("ChargedLocal.lean")
LOCAL_FLOW = MIX_BODY.with_name("ChargedLocalSteps.lean")
NET = MIX_BODY.with_name("ChargedNetwork.lean")
NET_STEPS = MIX_BODY.with_name("ChargedNetworkSteps.lean")
NET_CALLS = MIX_BODY.with_name("ChargedNetworkCalls.lean")
ORDERED = MIX_BODY.with_name("ChargedRanges.lean")
NET_WIDTH = MIX_BODY.with_name("ChargedWidths.lean")
NET_VISIT = MIX_CHECK.with_name("ChargedNetworkVisit.lean")
NET_GATE = MIX_CHECK.with_name("ChargedNetwork.lean")
NET_RUN = MIX_CHECK.with_name("ChargedNetworkRun.lean")
ADDR_SPEC = BASE / "Source/Addresses.lean"
ADDR_LAW = TRANSLATION.with_name("AddressLaw.lean")
ADDR_CALLER = TRANSLATION.with_name("AddressCaller.lean")
ADDR_RETURN = TRANSLATION.with_name("AddressReturn.lean")
ADDR_CODE = TRANSLATION.with_name("CompiledAddresses.lean")
DERIVED = TRANSLATION.with_name("Derived.lean")
SIGNED_SPLIT = TRANSLATION.with_name("SignedSplit.lean")
INT_PATHS = TRANSLATION.with_name("IntPaths.lean")
INT_FRAMES = TRANSLATION.with_name("IntFrames.lean")
INT_DERIVED = TRANSLATION.with_name("IntDerived.lean")
INT_CORE = BASE / "Source/Core/Int.lean"
INT_PROGRAM = BASE / "Source/Core/IntProgram.lean"
CORE_PROGRAM = BASE / "Source/Core/Program.lean"
CONTRACT = BASE / "Source/Contract.lean"
E2E_VIEW = BASE / "EndToEnd/Observation.lean"
E2E_CLAIM = BASE / "EndToEnd/Statement.lean"
E2E_DIRECT = BASE / "EndToEnd/Direct.lean"
AIR_STEP = BASE / "Air/Step.lean"
AIR_CODE = BASE / "Air/Code.lean"
E2E_FIELD = BASE / "EndToEnd/Field.lean"
E2E_ADD = Path("checker/HairyCairoChecker/EndToEnd/Addition.lean")
LEVELS = BASE / "Target/Levels.lean"
PLATFORM = BASE / "Target/Platform.lean"
WHOLE_E2E = BASE / "Target/EndToEnd.lean"
LENGTH = Path("checker/HairyCairoChecker/Target/Length.lean")
WHOLE_PASS = Path("checker/HairyCairoChecker/Target/Pass.lean")
GAIN_VALUES = BASE / "Improve/Values.lean"
GAIN_OPS = GAIN_VALUES.with_name("Operations.lean")
GAIN_GRAPH = GAIN_VALUES.with_name("Graph.lean")
GAIN_READ = Path("checker/HairyCairoChecker/Improve/Read.lean")


INDEPENDENT = {
    CORE_PROGRAM: ["Source.FieldProgram", "Source.Contract", "Sierra.Libfunc"],
    INT_CORE: ["Source.SignedCast", "Source.Contract", "Sierra.Libfunc"],
    INT_PROGRAM: ["Source.Core.IntReader"],
    ADDR_SPEC: ["Math.Address", "Math.Field"],
    ROOM: [],
    CONV_SPEC: ["Math.Narrowing"],
    CONTRACT: [],
    ADDITION: ["Felt", "Math.Unsigned", "Source.Contract"],
    FIELD: ["Math.Field"],
    PLAIN: ["Math.Field"],
    GAS_SPEC: ["Math.GasRead"],
    FINITE: [],
    GUARANTEES: [],
    MIX_MATH: [],
    DISTANCE: [],
    AREA_MATH: [],
    CORE: ["Source.Contract", "Math.Unsigned"],
    READER: ["Source.Closed"],
    POLICY: ["Source.Reader"],
    PRICE: ["Gas.Cost"],
}
LEAD = "\nopen HairyCairoSpec.Source.Closed\n"
PROFILE = LEAD + """
#guard !Dispatch.forwarded.permitted .cairo222 false
#guard !Dispatch.composite.permitted .cairo222 false
#guard !(Dispatch.direct false).permitted .cairo222 false
#guard (Dispatch.direct true).permitted .cairo222 false
#guard !(Dispatch.direct true).permitted .cairo222 true
"""
PROBE = """#[derive(Copy, Drop)] struct R { a: u8, b: u8 }
impl Choice of PartialEq<R> { fn eq(lhs: @R, rhs: @R) -> bool { lhs.b == rhs.a } }
const B: bool = @R { a: 1, b: 8 } == @R { b: 9, a: 8 };
fn main() -> (bool, bool) { (B, @R { a: 1, b: 8 } != @R { b: 9, a: 8 }) }"""
# The same comparisons at run time, which 2.22.0 accepts.
LEGAL = PROBE.replace("(B, @R", "(@R { a: 1, b: 8 } == @R { b: 9, a: 8 }, @R").replace(
    "const B: bool = @R { a: 1, b: 8 } == @R { b: 9, a: 8 };\n", "")
REPLAY = LEAD + f"""
private def probe := "{PROBE.replace(chr(10), ' ')}".toUTF8
private def legal := "{LEGAL.replace(chr(10), ' ')}".toUTF8
#guard ((read probe).toOption.map Program.result) == some [true,false]
#guard ((admitSource .cairo222 legal).toOption.map Program.result) == some [true,false]
#guard (admitSource .cairo222 probe).toOption.isNone
#guard (admitSource .cairo222 "{PROBE.replace(chr(10), ' ').replace('(B, @R', '(1_u8 == 1_u8, @R')}".toUTF8).toOption.isNone
#guard (read (probe ++ " more".toUTF8)).toOption.isNone
"""
APPEND = {
    SPLIT_FELT: "",
    NARROW_FELT: "",
    FIELD_CAST: "",
    SIGNED_OVERFLOW: "",
    CURVE_ROOT: "",
    INVERSE: "",
    RC_EXITS: "",
    RC_FLOW: "",
    RC_LOOP: "",
    ARENA_LINK: "",
    ADDR_SPEC: """
open HairyCairoSpec.Source.Addresses
#guard (Input.cast .address (raw (-1))).value == 1
#guard (Input.cast .hash (raw (-5))).value == 2
#guard Input.caller.value == 7720
""",
    ADDR_LAW: "",
    ADDR_CALLER: "",
    ADDR_RETURN: "",
    ADDR_CODE: "",
    DERIVED: "",
    SIGNED_SPLIT: "",
    INT_PATHS: """
#guard [HairyCairoSpec.Source.Core.Int.Cmp.lt, .le, .eq, .ne].map (·.cost) == [1, 1, 0, 0]
""",
    INT_FRAMES: "",
    INT_DERIVED: "",
    INT_PROGRAM: "",
    CORE_PROGRAM: "",
    CONTRACT: "",
    E2E_VIEW: """
open HairyCairoSpec.EndToEnd
#guard !decide (Ending.Settled .malformed)
#guard !decide (Ending.Settled .diverged)
theorem gas_kept : ¬ (hosted (I := Unit) (fun _ _ _ _ => True) 1).ok () [] ⟨0, 1, []⟩ ⟨2, .failed []⟩ :=
  fun h => absurd h.1 (by decide)
theorem short_reason :
    ¬ (hosted (I := Unit) (fun _ _ _ _ => True) 1).ok () [] ⟨0, 1, []⟩ ⟨1, .failed [0, 0]⟩ :=
  fun h => absurd h.2 (by decide)
theorem no_garbled : ¬ (hosted (I := Unit) (fun _ _ _ _ => True) 1).ok () [] ⟨0, 1, []⟩ ⟨1, .garbled⟩ :=
  fun h => h.2
theorem exact_count : ¬ Allowance.exact.Holds 1 2 := (by decide : ¬ 1 = 2)
theorem at_most : ¬ Allowance.atMost.Holds 2 1 := (by decide : ¬ 2 ≤ 1)
""",
    E2E_CLAIM: "",
    # The range rule on three cells: pointer 10, returned pointer 11 and one unchecked value.
    E2E_DIRECT: """
open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.EndToEnd
private def segment (first checked : Felt) : Memory := fun a =>
  some (if a = 0 then first else if a = 1 then 11 else checked)
theorem rule_checks : ¬ RangeRule (segment 10 (Felt.ofNat' (2 ^ 128))) (some (⟨.fp, 0⟩, 1))
    ⟨0, 0, 0⟩ ⟨0, 2, 0⟩ := by
  intro h
  obtain ⟨P, hP, -, rest⟩ := h _ _ rfl
  have same : (10 : Felt) = P := Option.some.inj (Eq.trans (by decide +kernel) hP)
  subst same
  obtain ⟨-, -, cells⟩ := rest 11 (by decide +kernel)
  exact absurd (cells 10 (by decide) (by decide) (Felt.ofNat' (2 ^ 128)) rfl) (by decide +kernel)
theorem rule_bounds : ¬ RangeRule (segment (Felt.ofNat' (2 ^ 64)) 0) (some (⟨.fp, 0⟩, 1))
    ⟨0, 0, 0⟩ ⟨0, 2, 0⟩ := by
  intro h
  obtain ⟨P, hP, low, -⟩ := h _ _ rfl
  have same : Felt.ofNat' (2 ^ 64) = P := Option.some.inj (Eq.trans (by decide +kernel) hP)
  subst same
  exact absurd low (by decide +kernel)
""",
    E2E_ADD: "",
    LEVELS: "",
    PLATFORM: "",
    WHOLE_E2E: "",
    LENGTH: "",
    WHOLE_PASS: "",
    AIR_STEP: "",
    AIR_CODE: "",
    E2E_FIELD: "",
    GAIN_VALUES: """
open HairyCairoSpec.Improve HairyCairoSpec.EndToEnd
private def host : Env Request Reply := fun _ q => ⟨q.gas - 1, .garbled⟩
private def after (act : Act Nat) (gas : Nat) : Option (Nat × Nat) :=
  (act.eval host (fun _ => 7) 0 ⟨gas, []⟩ [1, 2]).map fun r => (r.2.1, r.2.2.2.gas)
#guard after .withdraw 7 == some (0, 0)
#guard after .withdraw 6 == some (1, 6)
#guard after .refund 6 == some (0, 13)
#guard after (.earn (fun _ _ _ => True) (fun _ => some (0, [])) (fun _ => trivial) List.sum) 6 == some (0, 9)
#guard after (.ask (fun _ => some (0, [])) fun _ _ => some (0, [])) 6 == some (0, 5)
""",
    GAIN_OPS: """
open HairyCairoSpec.Improve
private def top : Nat := wordBound - 1
#guard Op.addOver.run [.token, .word top, .word 1] == some (1, [.token, .word 0])
#guard Op.subOver.run [.token, .word 0, .word 1] == some (1, [.token, .word top])
#guard (Op.subWord 8).run [.token, .word 0, .word 1] == some (1, [.token, .word 255])
#guard Op.isZero.run [.word 0] == some (0, [])
#guard Op.not.run [.variant 0 .nil] == some (0, [.variant 1 .nil])
#guard Op.mulClaim.run [.word top, .word 2] == some (0, [.word 1, .word (top - 1), .due top 2 1 (top - 1)])
#guard Op.mulCheck.run [.token, .due 2 3 0 6] == some (0, [.token])
#guard Op.mulCheck.run [.token, .due 2 3 0 7] == none
#guard Op.wideDiv.run [.token, .wide 7 0, .wide 2 0] ==
  some (0, [.token, .wide 3 0, .wide 1 0, .due 3 2 0 6])
#guard Op.divRem.run [.token, .word 7, .word 0] == none
#guard Op.feltAdd.run [.word (HairyCairoSpec.PRIME - 1), .word 1] == some (0, [.word 0])
#guard Op.feltSplit.run [.token, .word wordBound] == some (1, [.token, .word 1, .word 0])
#guard Op.bits.run [.token, .word 12, .word 10] == some (0, [.token, .word 8, .word 6, .word 14])
theorem squash_earns {o : Others} : model o (fun _ => some .squash) 0 =
    some (.earn (o.accept 0) (o.run 0) o.sound (o.earned 0)) := rfl
""",
    GAIN_GRAPH: """
open HairyCairoSpec.Improve
#guard Decl.pays [5] [7] [2] 0 [0] (.known .withdraw)
#guard !Decl.pays [5] [8] [2] 1 [2] (.known .withdraw)
#guard !Decl.pays [5] [7] [2] 0 [1] (.known .withdraw)
#guard !Decl.pays [5] [4] [2] 0 [2] (.known .refund)
#guard !Decl.pays [] [] [-1] 0 [-1] (.syscall [])
#guard !Decl.pays [] [] [0] 0 [1] .squash
#guard !Decl.pays [] [] [0] 0 [1] .other
#guard !Decl.ready [0, 1] [(1, [2, 3])] (.known .withdraw)
#guard !Decl.ready [0] [(1, [2, 3])] (.syscall [2, 2])
""",
    GAIN_READ: """
open HairyCairoChecker.Improve HairyCairoSpec.Improve
private def none_ : HairyCairoChecker.V1.Sierra := ⟨[], [], #[], [], [], [], false, false⟩
private def reads (name : String) (widths : List Nat := [1]) := meaning none_ ⟨name, []⟩ widths
#guard ["get_unspent_gas", "get_available_gas", "gas_reserve_create", "gas_reserve_utilize",
  "coupon_buy", "coupon_refund", "coupon_call", "dummy_function_call", "cheatcode",
  "function_call"].all fun n => reads n == none
#guard reads "felt252_dict_squash" == some .squash
#guard reads "storage_read_syscall" [3, 3] == some (.syscall [3, 3])
#guard reads "redeposit_gas" == some (.known .refund)
#guard reads "withdraw_gas" == some (.known .withdraw)
#guard reads "withdraw_gas_all" == some (.known .withdraw)
#guard reads "u128_overflowing_add" == some (.known .addOver)
#guard reads "u128_overflowing_sub" == some (.known .subOver)
#guard reads "pedersen" [2] == some (.function 1)
#guard reads "bounded_int_div_rem" == some .other
#guard reads "u128_sqrt" == some .other
""",
    BLIND: "",
    LOCAL_FLOW: "",
    NET: "",
    NET_STEPS: "",
    NET_CALLS: "",
    ORDERED: "",
    NET_WIDTH: "",
    NET_VISIT: "",
    NET_GATE: "",
    NET_RUN: "",

    FUNDED: "",
    ROOM: "",
    ROUND: "",
    DEBITS: "",
    DESCENT: "",
    CHARGED_VISIT: "",
    CHARGED_GATE: "",
    CHARGED_RUN: "",

    CONV_SPEC: """
open HairyCairoSpec.Source.Conversions
#guard (narrow 256).cells == [1,0,0,256,0,256,256]
#guard (narrow (2^64)).sum == 2^64 + 6
""",
    CONV_POLICY: "",
    CONV_LAW: "",
    CONV_RUN: "",
    RANGE_TRACE: "",
    RANGE_RUN: "",
    ADDITION: """
open HairyCairoSpec.Source.Addition
#guard (encode ⟨42, false⟩).flatten.map (·.val) == [129,42,0]
#guard (encode ⟨0, true⟩).flatten.map (·.val) == [129,0,1]
#guard (String.fromUTF8! (text 128)).contains "x.overflowing_add(y)"
""",
    MACHINE: "",
    METERED: "",
    GAS_SPEC: "",
    GAS_CORE: "",
    GAS_POLICY: "",
    SCALAR_CORE: "",
    SCALAR_POLICY: "",
    LEAF: "",
    OBLIGATIONS: "",
    SEMANTIC: "",
    RUNS: "",
    TRIALS: "",
    MEMO: "",
    OBL_KERNEL: "",
    INVOCATIONS: "",
    PAIRING: "",
    DIRECT_CALL: "",
    CONSTANTS: "",
    MIX: "",
    PAYLOAD: "",
    SPLIT: "",
    LAW: "",
    CALLER: "",
    WIDE: "",
    OUTCOME: "",
    OUTCOME_MATCH: "",
    TRIM: "",
    AUTOMATIC: "",
    INTERVAL: "",
    INVERSE_RULES: "",
    BOOK: "",
    BOOK_CALLS: "",
    BOOK_MOVES: "",
    SAFE: "",
    SAFE_RULES: "",
    BYTE: "",
    SIGNED: "",
    MIX_BODY: "",
    MIX_CHECK: "",
    STEPS: "",
    STEP_CHECK: "",
    POINT: "",
    POINT_CHECK: "",
    VARIANT: "",
    AREA: "",
    AREA_CHECK: "",
    ACCESS: "",
    OWNERSHIP: "",
    OWN_CHECK: "",
    OWN_CODE: "",
    OWN_SITES: "",
    OWN_RUN: "",
    OWN_VERIFY: "",
    ALLOC_SPEC: "",
    ALLOC_CHECK: "",
    FRESH_SPEC: "",
    FRESH_CHECK: "",
    FLOW_CHECK: "",
    WRITE_CHECK: "",
    PROV_SPEC: "",
    TOKEN_SPEC: "",
    SHAPE_SPEC: "",
    APPEND_SPEC: "",
    COMPOSED_SPEC: "",
    COMPOSED_CHECK: "",
    RIGHTS_SPEC: "",
    RIGHTS_CHECK: "",
    RIGHTS_DEMO: "",
    ENTRY_SPEC: "",
    REGION_SPEC: "",
    FRAME_SOUND: "",
    CALLS_SOUND: "",
    CALLS_MEMORY: "",
    CALLS_DEMO: "",
    ENTRY_CHECK: "",
    CELL_SPEC: "",
    MEMORY_CHECK: "",
    ONCE_SPEC: "",
    ARENA_CHECK: "",
    ARENA_LOG: "",
    ARENA_DEMO: "",
    DICT_FLOW: "",
    DICT_RUN: "",
    DICT_CHECK: "",
    DICT_DEMO: "",
    DICT_TRACE: "",
    RECORDED: "",
    RECORDED_CHECK: "",
    WORDS: "",
    WORDS_CHECK: "",
    SIERRA_RECORDED: "",
    SIERRA_CASM: "",
    SIERRA_METERED: "",
    ARRAY_FLOW: "",
    ARRAY_CHECK: "",
    ARRAY_DEMO: "",
    PROV_CHECK: "",
    ADVERSARY: "",
    TRACE_CHECK: "",
    GUARANTEES: """
open HairyCairoSpec.Source.GuaranteeSource
#guard (Call.zero 0).values == [-5]
#guard (Call.zero 5).values == [1000]
#guard (Call.zero 10).values == [5]
#guard (Call.split 0x100000000).rangeCells ==
  [0, 2^128-2^32, 1, 2^128-2^32+1, 0, 2^128-2^32, 0, 2^128-2^32]
#guard Call.caller.rangeCells == checks sample ++ checks 0
#guard ((String.fromUTF8! text).splitOn "#[allow(extern_outside_corelib)]").length == 4
""",
    FINITE: """
open HairyCairoSpec.Source.FiniteSource
#guard boolean.encode (false, true) == [0, 1]
#guard boolean.result none == [0, 1, 1, 1, 1, 0]
#guard bounded.result none == [17]
#guard bounded.result (some 41) == [42]
#guard (bounded.inputs.map bounded.encode) == (List.range 42).map (fun n => [n + 1])
#guard (String.fromUTF8! bounded.text).contains "#[allow(extern_outside_corelib)]"
""",
    CORE: PROFILE,
    READER: REPLAY,
    POLICY: REPLAY + """
#guard ((read legal).toOption.map (fun p =>
    Policy.strict.accept .cairo222 p [true,false] [true,false])) == some true
#guard ((read legal).toOption.map (fun p =>
    Policy.strict.accept .cairo222 p [true,false] [false,true])) == some false
#guard ((read legal).toOption.map (fun p =>
    Policy.repriced.accept .cairo222 p [true,false] [true,false])) == some false
""",
    PRICE: """
open HairyCairoSpec.Gas
#guard !funded #[some [(0,.withdraw true 3)]] (fun _ => 3) (fun _ => 4)
#guard transfer (fun _ => 9) (0,1,.redeposit 0) == -9
#guard fee (fun _ => 5) (.call 0 2 true) == -7
""",
    TRANSLATION: """
open HairyCairoChecker.Source.Translation
#guard (encode [true,false,true]).flatten.map (·.val) == [1,0,1]
""",
}

# A guard name identifies the independent executable obligation. Other rows
# name the theorem that must fail when only this definition changes.
MUTANTS = [
    # The contract, and the end-to-end claim with its controls. Statement and Direct are compiled
    # together with their control modules, so a control may be what refuses the change.
    (CONTRACT, "Preserves.target", "  total : ∀ i, ∃ o, s.honest a i (some o)", "  total : ∀ i, ∃ o, s.possible a i o"),
    (CONTRACT, "Preserves.honest_iff", "  safe : ∀ i, ¬ t.honest b i none", "  safe : Nonempty I → True"),
    (CONTRACT, "Preserves.possible_iff", "  reflect : ∀ i o, t.possible b i o → s.possible a i o", "  reflect : ∀ i o, t.honest b i (some o) → s.possible a i o"),
    (CONTRACT, "Preserves.map", "    | some v => ∃ o, s.honest a i (some o) ∧ f o = v\n    | none => s.honest a i none", "    | some v => ∃ o, s.honest a i (some o) ∧ f o = v\n    | none => False"),
    (E2E_VIEW, "settled", "  | .diverged | .malformed => False", "  | .diverged | .malformed => True"),
    (E2E_VIEW, "gas_kept", "r.gas ≤ q.gas ∧ match", "r.gas ≤ q.gas + 1 ∧ match"),
    (E2E_VIEW, "short_reason", "| .failed reason => reason.length ≤ limit", "| .failed reason => reason.length ≤ limit + 1"),
    (E2E_VIEW, "no_garbled", "    | .garbled => False\n  answer", "    | .garbled => True\n  answer"),
    (E2E_VIEW, "exact_count", "| .exact, target, source => target = source", "| .exact, target, source => target ≤ source"),
    (E2E_VIEW, "at_most", "| .atMost, target, source => target ≤ source", "| .atMost, target, source => target ≤ source + 1"),
    (E2E_CLAIM, "partial_memory", "  total : ∀ a, (mem a).isSome\n", "  total : ∀ a, (mem a).isSome ∨ True\n"),
    (E2E_CLAIM, "no_rules", "  rules : m.rules b i l mem n t\n", "  rules : m.rules b i l mem n t ∨ True\n"),
    (E2E_CLAIM, "no_room", "Nonempty I ∧ ∀ i, ∃ l, m.fits b i l\n", "Nonempty I ∧ ∀ i, (∃ l, m.fits b i l) ∨ True\n"),
    (E2E_DIRECT, "rule_checks", "= some Q → RcSegment mem P.val Q.val", "= some Q → P.val ≤ Q.val ∧ Q.val < 2 ^ 64 ∧\n      ∀ k : Nat, P.val ≤ k → k < Q.val → ∀ v : Felt, mem k = some v → True"),
    (E2E_DIRECT, "rule_bounds", "= some P ∧ P.val < 2 ^ 64 ∧", "= some P ∧ P.val ≤ 2 ^ 64 ∧"),
    (E2E_DIRECT, "Accepts.returns", "outside : l.halt < l.base ∨ l.base + words ≤ l.halt", "outside : l.halt < l.base ∨ l.base < l.halt"),
    (E2E_DIRECT, "Calls.correct", "fun | .steps => n | .rangeChecks => e.used", "fun | .steps => n + 1 | .rangeChecks => e.used"),
    (E2E_DIRECT, "dropped_entry", ":= b.entries[k]?.join", ":= b.entries[k]?.map (·.getD 0)"),
    (AIR_STEP, "Word.dst_of", "Felt.ofInt ((o.toNat : Int) - 2 ^ 15)", "Felt.ofInt (o.toNat : Int)"),
    (AIR_STEP, "Word.flags_of", "2 ^ 12 * i.opcodeCall.toNat +\n    2 ^ 13 * i.opcodeRet.toNat", "2 ^ 13 * i.opcodeCall.toNat +\n    2 ^ 12 * i.opcodeRet.toNat"),
    (AIR_STEP, "Word.op0_of", "bif i.op0Reg then m (s.fp + offset i.offOp0)", "bif i.op0Reg then m (s.ap + offset i.offOp0)"),
    (AIR_STEP, "Word.asserts_of", "i.op0 m s = s.pc + i.size ∧ i.dst m s = s.fp", "i.dst m s = s.fp"),
    (AIR_STEP, "jnz_assert", "Agrees (i.res m s) (i.dst m s)", "i.res m s = some (i.dst m s)"),
    (AIR_STEP, "two_jumps", "  | _, _, _ => none\n\n/-- `nextApAux`", "  | _, _, _ => some s.pc\n\n/-- `nextApAux`"),
    (AIR_STEP, "call_ret", "  | _, _, _ => none\n\n/-- `nextFp`", "  | _, _, _ => some s.ap\n\n/-- `nextFp`"),
    (AIR_STEP, "Word.nextFp_of", "| false, true, false => some (i.dst m s)", "| false, true, false => some s.fp"),
    (AIR_STEP, "extension_iff", "i.opcode = .assertEq ∧ i.op1Addr ≠ .op0 ∧", "i.opcode = .assertEq ∧"),
    (AIR_STEP, "blake_iff", "(m.at (s.base i.dstRegister) i.off0).val = t.toNat", "(m.at (s.base i.op0Register) i.off0).val = t.toNat"),
    (AIR_STEP, "blake_iff", "Words m (m s.ap) (Casm.Blake.compress", "Words m (m s.fp) (Casm.Blake.compress"),
    (AIR_STEP, "blake_iff", "(Casm.Blake.compress h b t last)", "(Casm.Blake.compress h b t true)"),
    (AIR_STEP, "extension_iff", "| .blake2sFinalize => Blake m i s true", "| .blake2sFinalize => Blake m i s false"),
    (AIR_STEP, "extended_of", "ap := s.ap + if i.apUpdate = .add1 then 1 else 0", "ap := s.ap + 1"),
    (AIR_STEP, "extended_of", "pc := s.pc + Felt.ofNat' i.size", "pc := s.pc + 1"),
    (AIR_STEP, "Step.to_casm", "(upd : Casm.extUpdates i) (holds", "(upd : i.pcUpdate = .regular) (holds"),
    (AIR_STEP, "Step.to_casm", "(upd : Casm.extUpdates i) (holds", "(upd : i.apUpdate = .regular ∨ i.apUpdate = .add1) (holds"),
    (AIR_STEP, "Step.to_casm", "(far : ¬ s.Narrow) : Step", "(far : ¬ s.Narrow ∨ s.Narrow) : Step"),
    (AIR_STEP, "Near.of_lt", "s.ap.val < 2 ^ 29 ∧ s.fp.val < 2 ^ 29", "s.ap.val < 2 ^ 29 ∧ s.fp.val < 2 ^ 28"),
    # The code check of Air/Code must imply each condition of a step, and the field-level claim must keep
    # the public cells, the rules and the reader.
    (AIR_CODE, "listed", "decide (Determined i) && c.reads i o &&", "c.reads i o &&"),
    (AIR_CODE, "conditions", "    | .op0 => decide (0 ≤ i.off2.val) || c.deep.contains o", "    | .op0 => true"),
    (AIR_CODE, "conditions", "decide (-(c.low : Int) ≤ off.val)", "decide (-(c.low : Int) - 1 ≤ off.val)"),
    (AIR_CODE, "keep", "c.jumps ws i o && c.goes (o + i.size) &&\n      i.dstRegister", "c.jumps ws i o &&\n      i.dstRegister"),
    (AIR_CODE, "keep", "decide (0 ≤ v ∧ v < 2 ^ 32)", "decide (v < 2 ^ 32)"),
    (AIR_CODE, "keep", "      | .jump => false\n      | .jumpRel => i.res == .op1 && c.jumps ws i o\n      | .jnz => c.goes (o + i.size) && c.jumps ws i o\n\n/-- The check of one", "      | .jump => true\n      | .jumpRel => i.res == .op1 && c.jumps ws i o\n      | .jnz => c.goes (o + i.size) && c.jumps ws i o\n\n/-- The check of one"),
    (AIR_CODE, "keep", "  | _ => 2\n\n/-- `ap` grows by at most", "  | _ => 1\n\n/-- `ap` grows by at most"),
    (AIR_CODE, "conditions", "fun i => i.opcodeExtension == .stone", "fun i => i.opcodeExtension != .qm31"),
    (AIR_CODE, "Layout.covers", "bottom + n * c.rise ws < 2 ^ 29\n\ninstance", "bottom + n * c.rise ws < 2 ^ 30\n\ninstance"),
    (E2E_FIELD, "FieldAccepts.casm", "mem (Felt.ofNat' c.1) = c.2\n  /-- The run", "mem (Felt.ofNat' (c.1 + 1)) = c.2\n  /-- The run"),
    (E2E_FIELD, "FieldAccepts.casm", "  rules : m.rules b i l mem.lower n t.regs", "  rules : True"),
    (E2E_FIELD, "Correct.field", "FieldAccepts m b i l mem n t →\n      m.read b i l mem.lower n t.regs = (tr, o, k)", "FieldAccepts m b i l mem n t →\n      m.read b i l mem.lower (n + 1) t.regs = (tr, o, k)"),
    (E2E_ADD, "shown", "    | q :: _ => q.val - cursor", "    | q :: _ => q.val - cursor + 1"),
    (E2E_ADD, "meets", "  | .steps => 9\n", "  | .steps => 8\n"),
    (E2E_ADD, "fit", "  pointer _ := some (⟨.fp, -5⟩, 3)", "  pointer _ := some (⟨.fp, -5⟩, 2)"),
    # The connections between the simulation library, Target and the end-to-end platforms.
    (LEVELS, "sierra_level", "id (fun _ _ _ => []) fun _ vs r => r = vs.flatten", "id (fun _ _ _ => []) fun _ vs r => r = vs.reverse.flatten"),
    (LEVELS, "trace_steps", "    t.clock = s.clock + 1\n", "    t.clock = s.clock\n"),
    (LEVELS, "completes_iff", "  Tight σ.mem σ.reg (abi.base i) (abi.slot i) ∧ (result", "  True ∧ (result"),
    (LEVELS, "casm_level", "    | .fixed _ m => ∀ a, (m a).isSome\n", "    | .fixed _ m => ∀ a, (m a).isSome ∨ True\n"),
    (LEVELS, "fixed_possible", "(fun b i w => (∀ a, (w.mem a).isSome) ∧", "(fun b i w => (∀ a, (w.mem a).isSome ∨ True) ∧"),
    (PLATFORM, "cells_iff", "[(l.fp - 2, Felt.ofNat' l.old),", "[(l.fp - 2, Felt.ofNat' l.fin),"),
    (PLATFORM, "accepts_iff", "    s.layout.fp + n * maxGrowth < 2 ^ 64\n", "    s.layout.fp + n < 2 ^ 64\n"),
    (PLATFORM, "accepts_iff", "  room : (abi.args i).length + 2 ≤ s.layout.fp\n", "  room : (abi.args i).length + 1 ≤ s.layout.fp\n"),
    (PLATFORM, "legal_iff", "⟨l.base, l.fp, l.halt, l.saved⟩", "⟨l.base, l.fp, l.saved, l.halt⟩"),
    (PLATFORM, "direct_iff", "  base i := i.2\n", "  base i := i.2 + 1\n"),
    # Whole programs as passes of the end-to-end statement.
    (WHOLE_E2E, "atMost_trans", ": Prop := target ≤ source", ": Prop := target ≤ source + 1"),
    (WHOLE_E2E, "Finishes.shows", "    Tight σ.mem σ.reg (abi.base i) (abi.slot i) ∧ (result abi i σ.mem σ.reg).isSome\n", "    True ∧ (result abi i σ.mem σ.reg).isSome\n"),
    (WHOLE_E2E, "shows_finishes", "h.choose.mem.fill else fun _ => none", "h.choose.mem.fill else fun _ => some 0"),
    (WHOLE_E2E, "blur_iff", "  | .panicked _ => .panicked o.gas\n", "  | .panicked _ => .panicked 0\n"),
    (LENGTH, "pace_step", ".all fun x => w x + w (o + i.size) + 1 ≤ w o", ".all fun x => w x + 1 ≤ w o"),
    (LENGTH, "pace_step", "(target o v).all fun x => w x + 1 ≤ w o\n  | .call", "true\n  | .call"),
    (LENGTH, "pace_pos", "  | .ret => decide (1 ≤ w o)\n", "  | .ret => true\n"),
    (WHOLE_PASS, "settled_blurred", "  | .outcome _ => .panicked 0\n", "  | .outcome _ => .exactly ⟨.panicked [], 0⟩\n"),
    (WHOLE_PASS, "blurred_exactly", "⟨.returned (returned p mode i.f vs), gasLeft p i.f vs⟩", "⟨.returned (returned p mode i.f vs), 0⟩"),
    # What the gas improvement checker trusts: the wallet, the operations, the names and the rules.
    (GAIN_VALUES, "Act.eval_iff", "      Does m host price site .refund w vs [] 0 vs { w with gas := w.gas + price site }", "      Does m host price site .refund w vs [] 0 vs w"),
    (GAIN_VALUES, "Act.eval_iff", "        { w with gas := w.gas + gain vs }\n  /--", "        w\n  /--"),
    (GAIN_VALUES, "Act.eval_iff", "  | paid {w vs} : m.free = true ∨ price site ≤ w.gas →", "  | paid {w vs} : m.free = true ∨ price site < w.gas →"),
    (GAIN_VALUES, "Act.eval_iff", "  (gas = w.gas ∧ h = w.history) ∨", "  (gas ≤ w.gas ∧ h = w.history) ∨"),
    (GAIN_OPS, "Op.run_accept", "      (q0 * d0 = hi * wordBound + lo ∧ lo < wordBound →\n        pack n0 n1 =", "      (q0 * d0 = hi * wordBound + lo ∧ lo < wordBound →\n        1 + pack n0 n1 ="),
    (GAIN_OPS, "squash_earns", "(o.earned lib))", "(fun _ => 0))"),
    (GAIN_OPS, "not", "  | .not, [.variant 0 x] => some (0, [.variant 1 x])", "  | .not, [.variant 0 x] => some (0, [.variant 0 x])"),
    (GAIN_OPS, "subtract", "some (if a < b then 1 else 0, [rc, .word ((wordBound", "some (if a ≤ b then 0 else 1, [rc, .word ((wordBound"),
    (GAIN_OPS, "subtract word", "some (if a < b then 1 else 0, [rc, .word ((2 ^ w", "some (if a ≤ b then 0 else 1, [rc, .word ((2 ^ w"),
    (GAIN_OPS, "zero divisor", "    if d = 0 then none else some (0, [rc, .word (a / d)", "    if d = 1 then none else some (0, [rc, .word (a / d)"),
    (GAIN_OPS, "product claim", "if a * b = hi * wordBound + lo ∧ lo < wordBound then some (0, [rc]) else none", "if lo < wordBound then some (0, [rc]) else none"),
    (GAIN_GRAPH, "withdraw-edge", "  | .known .withdraw => k'.le (k.add r) ∧ r'", "  | .known .withdraw => r'"),
    (GAIN_GRAPH, "refund", "  | .known .refund => r'.le ((r.add k').sub k)", "  | .known .refund => r'.le (r.add k')"),
    (GAIN_GRAPH, "request", "  | .syscall _ => Lead.le [] r ∧ r'.le r", "  | .syscall _ => r'.le r"),
    (GAIN_GRAPH, "other", "  | .syscall _ => Lead.le [] r ∧ r'.le r\n  | _ => r'.le r", "  | .syscall _ => Lead.le [] r ∧ r'.le r\n  | _ => true"),
    (GAIN_GRAPH, "ready", "  | .syscall widths => brs.map (·.2.length) = widths", "  | .syscall _ => true"),
    (GAIN_READ, "available", ':= ["get_unspent_gas", "get_available_gas",', ':= ["get_unspent_gas",'),
    (GAIN_READ, "reserve", '"gas_reserve_create",\n', '\n'),
    (GAIN_READ, "utilize", '  "gas_reserve_utilize", "coupon_buy"', '  "coupon_buy"'),
    (GAIN_READ, "squash-name", '  | "felt252_dict_squash" => some .squash\n', ''),
    (GAIN_READ, "syscall", '  if d.generic.endsWith "_syscall" then some (.syscall widths) else\n', ''),
    (GAIN_READ, "direction", '  | "redeposit_gas" => known .refund', '  | "redeposit_gas" => known .withdraw'),
    (GAIN_READ, "unbounded", "if isNatural p x && isNatural p y then known .divRem else other\n    | _ => other", "if isNatural p x && isNatural p y then known .divRem else other\n    | _ => known .divRem"),
    # Write-site freshness: the untouched tail of AppendProvenance, the
    # artifact's into_box hint and code checks, and the decided demo contract
    # must each be load-bearing.
    (FRESH_SPEC, "_root_.HairyCairoSpec.Trust.AllocatorContract.append_fresh", "a.seg.has c && decide (e ≤ c)", "a.seg.has c && decide (e < c)"),
    (FRESH_SPEC, "AppendProvenance.not_of_read", "∀ k, a.step ≤ k → k < k₀ →", "∀ k, a.step < k → k < k₀ →"),
    (FRESH_CHECK, "box_fresh", "else sites.contains ⟨pcOfCert cert i, tmp 0, some nc⟩)", "else true)"),
    (FRESH_CHECK, "loaded_slice", "(ws.drop o).take L.length == L", "(ws.drop o).take (L.length - 1) == L"),
    # Control flow: the return-site rule, fallthrough closure, function
    # entries, the modeled-statement rule and the demo table are load-bearing.
    (FLOW_CHECK, "inv_step", "  | .ret => rets o", "  | .ret => true"),
    (FLOW_CHECK, "inv_step", "| .assertEq .. | .qm31 .. | .blake .. | .addAp _ => t.start (o + ins.size)",
     "| .assertEq .. | .qm31 .. | .blake .. | .addAp _ => true"),
    (FLOW_CHECK, "flow_trace", "entries.all t.start", "true"),
    (FLOW_CHECK, "modeledOk_at", "f.any fun g => g != .unmodeled", "true"),
    (FLOW_CHECK, "demo_flow", "demoAppend.code ++ [retInstr]", "demoAppend.code"),
    # Write freshness at every write site: the guard clauses, the blake2s
    # refusal, the into_box artifact check and the jump control are load-bearing.
    (WRITE_CHECK, "guard_entry", "entries.all (fun e => !prot g e) &&", "true &&"),
    (WRITE_CHECK, "guard_func", "e.1 != e'.1 || e.2 == e'.2", "true"),
    (WRITE_CHECK, "transfer_call", "| .call tg _ => !prot g (o + ins.size) && tgtOk g o tg",
     "| .call tg _ => tgtOk g o tg"),
    (WRITE_CHECK, "fall_back", "!prot g (o + ins.size) || g.contains (o + ins.size, o)", "true"),
    (WRITE_CHECK, "write_fresh", "Fresh.boxOk p c cert md envs sites && newOk", "newOk"),
    (WRITE_CHECK, "demo_guard_jump", "#[some (⟨.jump (.imm 2) true, false⟩, none)", "#[some (⟨.jump (.imm 3) true, false⟩, none)"),
    (WRITE_CHECK, "demo_blake", "    | some (ins, _) => !isBlake ins", "    | some (ins, _) => true"),
    (FRESH_CHECK, "demo_box_contractB", "[⟨0, tmp 0, some 2⟩]", "[⟨0, tmp 0, some 3⟩]"),
    # Inner code, constant segments, makers, prior memory, blake2s and the
    # composed theorem: every new clause must be load-bearing.
    (FLOW_CHECK, "innerOk_edge", "    | some (ins, _) => innerEdge inner o ins", "    | some (_, _) => true"),
    (FLOW_CHECK, "demo_inner_refused", "  entries.all (fun e => !inner e) && (List.range", "  true && (List.range"),
    (FLOW_CHECK, "demo_inner_refused", "decide (0 ≤ v) && decide (v < 2 ^ 64) && stays", "true && decide (v < 2 ^ 64) && stays"),
    (FLOW_CHECK, "depth_step", "def stays (inner : Nat → Bool) (o a : Nat) : Bool := !inner a || inner o",
     "def stays (_ : Nat → Bool) (_ _ : Nat) : Bool := true"),
    (OWN_VERIFY, "codeWords_length", "c.bytecode.toList.take (pcOfCert cert p.stmts.size)",
     "c.bytecode.toList.take (pcOfCert cert p.stmts.size + 1)"),
    (FRESH_CHECK, "box_empty", "ins.through.isNone && ins.valid", "true && ins.valid"),
    (WRITE_CHECK, "write_fresh", "      sites.contains ⟨pcOfCert cert i, tmp 0, some 8⟩ && blakeCode",
     "      true && blakeCode"),
    (RIGHTS_CHECK, "append_fresh", "noBlake (table p c cert md envs) &&", "true &&"),
    (ALLOC_SPEC, "layout_ordered", "segsFrom R.builtinBase (R.builtins ++ R.prior)", "segsFrom R.builtinBase R.builtins"),
    (ALLOC_CHECK, "classify_maker", "else if makerHint s then some .maker else none", "else some .maker"),
    (ALLOC_CHECK, "demo_prior", "⟨0, 2, 58, [], [42]⟩", "⟨0, 2, 58, [], [40]⟩"),
    (ALLOC_CHECK, "demo_maker", "demoImage [] [0] demoAppendMemory", "demoImage [] [1] demoAppendMemory"),
    (CELL_SPEC, "first_reader_unique", "(u₂ : Untouched m (only c) tr k₂) : k₁ = k₂", "(u₂ : Untouched m (only (c + 1)) tr k₂) : k₁ = k₂"),
    (CELL_SPEC, "OwnedCell.not_of_read", "Reads m (tr k) c ∧ Untouched m (only c) tr k\n",
     "Reads m (tr k) c ∧ Trace m k tr\n"),
    (CELL_SPEC, "blake_owned", "m s.ap = some p ∧ ∃ j, j < 8", "m s.ap = some p ∧ ∃ j, j < 7"),
    (MEMORY_CHECK, "memory_sound", "(ok : Append.appendOk p c cert md r.envs = true)", "(ok : contractOk p c cert md r.envs = true)"),
    (OWN_VERIFY, "accessCells_complete", "if i.op1Addr = .op0 then", "if i.op1Addr = .fp then"),
    (ONCE_SPEC, "append_stores", "Heap.read mem b v.length = some v := by", "Heap.read mem a v.length = some v := by"),
    (ONCE_SPEC, "Chained.lt", "start (i + 1) = stop i + 1", "start (i + 1) ≠ start i"),
    # The wrapper's arena check: the constant its loop asserts, the range
    # check of a squash's index, linear use, forward pointers, and the table
    # cell that refuses the dishonest dictionary run must be load-bearing.
    (ARENA_CHECK, "loop", "⟨.assertEq (ap (-1)) (.binOp .add (ap (-2)) (.imm 1)), false⟩",
     "⟨.assertEq (ap (-1)) (.binOp .add (ap (-2)) (.imm 2)), false⟩"),
    (ARENA_LOG, "Log.closes", "Checked H rc.val (rc.val + 2) →", "Checked H rc.val (rc.val + 1) →"),
    (ARENA_LOG, "Log.validated", "fin d = fin e → d = e", "fin d = fin e → d = d"),
    (ARENA_LOG, "Log.validated", "∃ m, m < 2 ^ 64 ∧ ends[fin d].2", "∃ m, m < PRIME ∧ ends[fin d].2"),
    (ARENA_DEMO, "dict_refused", "mem 543 = dictMemory 543)", "mem 544 = dictMemory 544)"),
    # Whole-run dictionaries: linear use, the shapes a move hands on, the
    # ledger's own dictionary, each clause of the arena condition, the live
    # slots at a call and a return, and the operation of each libfunc.
    (DICT_FLOW, "Move.sound", "| .other, _, _ => if ins.all tokenless then", "| .other, _, _ => if true then"),
    (DICT_FLOW, "Move.sound", "if tokenless u ∧ v.1 = w then", "if v.1 = w then"),
    (DICT_FLOW, "payload_tokens", "if p = pad then some a else none", "some a"),
    (DICT_RUN, "lastWrite_append", "((log.reverse.find? fun a", "((log.find? fun a"),
    (DICT_CHECK, "opOf_sound", "  | .storeLocal => .move .store", "  | .storeLocal => .move .keep"),
    (DICT_CHECK, "opOf_sound", "  | .dictGet => .get", "  | .dictGet => .finalize"),
    (DICT_DEMO, "twice_track", "[⟨7, 0, 5⟩, ⟨7, 5, 9⟩], .done 0⟩]", "[⟨7, 0, 5⟩, ⟨7, 0, 9⟩], .done 0⟩]"),
    (DICT_DEMO, "refuse_open", "(1, .cell .arena), (1, .cell .entry)]", "(1, .cell .arena), (1, .cell .dict)]"),
    # The dictionary theorem on a recorded run: the argument types, the helper
    # return, the range-check cells, every bound of the arena condition, the
    # order of the visits, and the place and end of the arena check.
    (DICT_TRACE, "typedB_sound", "ctx.charge k counts < 2 ^ 128", "ctx.charge k counts < 2 ^ 129"),
    (DICT_TRACE, "liveB_sound", "!(returnB A T base u.pc && u.fp == F)", "(!(returnB A T base u.pc && u.fp == F) || true)"),
    # The wrapper's link names the start of every row, the last one too, and only nonempty rows.
    (ARENA_LINK, "Pinned.registered", "∀ i, i < count.val → H (info.val + i*3 + 1)", "∀ i, i + 1 < count.val → H (info.val + i*3 + 1)"),
    (ARENA_LINK, "indexed", "H rc.val = some index ∧ H (info.val + index.val*3) = some start ∧\n    Alone",
     "H rc.val = some index ∧ H (info.val + index.val*3 + 3) = some start ∧\n    Alone"),
    (DICT_TRACE, "rangeB_sound", "(List.range (k + c.rcUses.eval mem u))", "(List.range k)"),
    (DICT_TRACE, "realB_sound", "out.val < 2 ^ 64 ∧ gas.val < 2 ^ 128) && checkedB", "out.val < 2 ^ 64 ∧ gas.val < PRIME) && checkedB"),
    (DICT_TRACE, "realB_sound", "&& checkedB H rc.val rc'.val", "&& (checkedB H rc.val rc'.val || true)"),
    (DICT_TRACE, "visitsB_sound", "decide (l < j) ||", "decide (l ≤ j) ||"),
    (DICT_TRACE, "enforced", "== some q\n      | none => false)", "== some q || true\n      | none => false)"),
    (DICT_TRACE, "enforced", "decide (¬InRange (x.late 0).pc 24 (x.late x.checkSteps).pc)",
     "(decide (¬InRange (x.late 0).pc 24 (x.late x.checkSteps).pc) || true)"),
    # Whole-run arrays: where the element is stored, which statements record it,
    # the cells an append costs, the content of an element and of a payload, the
    # claims at a return, and the operation of each libfunc.
    (RECORDED, "append_stored", "vals = [[a, b], v] → Stored H b v", "vals = [[a, b], v] → Stored H a v"),
    (RECORDED_CHECK, "append_at", 'fun d => d.generic == "array_append"', 'fun d => d.generic == "array_new"'),
    # Panic words: the address of the element, the offset of the end pointer,
    # which appends must be checked and recorded, the word the flow computes,
    # the cells that the reader takes, and whether it compares them.
    (RECORDED, "append_placed", "vals = [[a, b], v] → H.Cells b.val v", "vals = [[a, b], v] → H.Cells a.val v"),
    (RECORDED, "append_placed", "(·.2 == 0)", "(·.2 == 1)"),
    (RECORDED_CHECK, "annot_placed", "all fun i => !appendsAt p i ||", "all fun i => appendsAt p i ||"),
    (MEMO, "panicWord_told", "if w.sites.all (appendsAt p) then some", "if w.sites.all (fun _ => true) then some"),
    (OUTCOME, "MakePayload.speaks", "| out => ∃ p, vs = out.render p ∧ heap p.val = some w",
     "| out => ∃ p, vs = out.render p ∧ heap (p + 1).val = some w"),
    (WORDS, "payload_one", "(List.range (b - a).val).mapM", "(List.range ((b - a).val + 1)).mapM"),
    (WORDS_CHECK, "spoken_told", "| .outcome _, some ws => ⟨.panicked ws, 0⟩", "| .outcome _, some _ => ⟨.panicked [], 0⟩"),
    (WORDS_CHECK, "spoken_told", "| .outcome (.panic vs _ _), some ws => ⟨.panicked ws, gasLeft p i.f vs⟩",
     "| .outcome (.panic vs _ _), some ws => ⟨.panicked ws, 0⟩"),
    (WHOLE_PASS, "wrapped_core", "if (p.types.lookup t).any AutomaticBook.corePanicResult then",
     "if (p.types.lookup t).isSome then"),
    # From source bytes to CASM: what a recorded append says, which appends must be recorded, the words that a claim
    # compares, and the only message that a run out of gas may have.
    (SIERRA_RECORDED, "placed_runs", "ctx.heap.read e v.length = some v", "ctx.heap.read a v.length = some v"),
    (SIERRA_RECORDED, "placed_runs", "!isAppend p md i || appendsAt p i", "!isAppend p md i || true"),
    (SIERRA_CASM, "PanicWords.last", "words.length < PRIME ∧ ∃ front", "True ∧ ∃ front"),
    (SIERRA_CASM, "PanicWords.last", "heap ((a.val + k) % PRIME) = some x", "heap ((a.val + k + 1) % PRIME) = some x"),
    (SIERRA_CASM, "Validated.exactWords", "(full → PanicWords heap vs.flatten words)", "(False → PanicWords heap vs.flatten words)"),
    (SIERRA_CASM, "Validated.everyRunWords", "(full → PanicWords heap vs.flatten words)", "(False → PanicWords heap vs.flatten words)"),
    (SIERRA_CASM, "Link.eq", "base : ∀ j, (place j).rc = j.2.1", "base : ∀ j, (place j).rc = (place j).rc"),
    (SIERRA_CASM, "withWords_blur", "| .panicked g => ⟨.panicked ws, g⟩", "| .panicked g => ⟨.panicked [], g⟩"),
    (SIERRA_METERED, "panic_told", "w = Cairo.gasMessage ∧\n          ∃ k", "True ∧\n          ∃ k"),
    (ARRAY_FLOW, "Op.effect", "| .append, e => (e.ins.getD 1 []).length", "| .append, _ => 0"),
    (ARRAY_FLOW, "payload_valid", "if s = sel then if p = pad then a else .plain else b.payload", "if s = sel then a else b.payload"),
    (ARRAY_FLOW, "Op.step", "[(2, .array n (c.meet d))]", "[(2, .array n c)]"),
    (ARRAY_FLOW, "Plan.contents", "| some ss => slotsLe (F.ret i) ss", "| some ss => slotsLe (F.ret i) ss || true"),
    (ARRAY_CHECK, "opOf_sound", "  | .storeLocal => .store", "  | .storeLocal => .keep"),
    (ARRAY_CHECK, "opOf_sound", "if hint.append then .append else .other", "if hint.append then .append else .append"),
    (ARRAY_DEMO, "demo_runs", "= 65 then 7 else 0", "= 65 then 8 else 0"),
    (ARRAY_DEMO, "refuse_width", "[cells, (2, .plain)]", "[cells, (1, .plain)]"),
    (PROV_CHECK, "of_closed", "!T o.op0 || seg.has o.op1)", "!T o.op0 || seg.has o.op1 || true)"),
    (PROV_CHECK, "of_closed", "T o.dst == T o.op1)", "T o.dst == T o.op1 || true)"),
    # Both contracts on a recorded VM run: the opcode extensions, the words a
    # blake2s step reads, the time of an allocation, its place, and the
    # segment of each pointer must each be load-bearing.
    (TRACE_CHECK, "stepB_sound", "extensionB m i s o && decide (opcodeHolds i s o)", "extensionB m i s o && (decide (opcodeHolds i s o) || true)"),
    (TRACE_CHECK, "packedB_sound", "| .mul => z == (a.mul b).pack", "| .mul => z == (a.mul b).pack || true"),
    (TRACE_CHECK, "blakeB_sound", "wordsB m output (Blake.compress h b t last)",
     "(wordsB m output (Blake.compress h b t last) || true)"),
    (TRACE_CHECK, "hide_of_cells", "accessCells m s ++ wordCells m s", "accessCells m s"),
    (TRACE_CHECK, "Witness.holds_sound", "a.seg.has c && decide (a.step ≤ k)",
     "a.seg.has c && (decide (a.step ≤ k) || true)"),
    (TRACE_CHECK, "contractB_sound", "decide (W.allocs.toList.Pairwise fun a b => Alloc.disjB a.seg b.seg = true)",
     "decide (W.allocs.toList.Pairwise fun a b => Alloc.disjB a.seg b.seg = true) || true"),
    (TRACE_CHECK, "contractB_sound", "(directCells m (tr k)).all Lay.direct",
     "(directCells m (tr k)).all Lay.direct || true"),
    (TRACE_CHECK, "provenanceB_sound", "a.seg.has o.op1)", "a.seg.has o.op1 || true)"),
    (TRACE_CHECK, "demo_check", "own c := if c = 9 then 1 else 0", "own c := if c = 10 then 1 else 0"),
    (ADVERSARY, "twice_reflect", "WriteOnce.Holds m 1 q (q + 1) [[x]] := by", "WriteOnce.Holds m 1 q (p + 1) [[x]] := by"),
    (ADVERSARY, "dict_contracts", "⟨13, ⟨563, 566⟩⟩", "⟨13, ⟨562, 566⟩⟩"),
    (MEMORY_CHECK, "demo_not_owned", "(traceOf demoAppendStates) 2 100 1 :=", "(traceOf demoAppendStates) 2 101 1 :="),
    # Append tokens: the segment premise, the unread tail, exclusivity, the
    # quiet rule, the snapshot rule, linearity of arrays, each clause of the
    # program check, and the demo's segment must each be load-bearing.
    (PROV_SPEC, "SegmentProvenance.not_of_escape",
     "∀ h : i < allocs.length, allocs[i].seg.has c = true", "∀ _ : i < allocs.length, True"),
    (TOKEN_SPEC, "Live.revoked", "t.stop ≤ c → ¬H.Touched k c", "t.stop < c → ¬H.Touched k c"),
    (TOKEN_SPEC, "Owned.not_twice", "exclusive : (ts.map Token.id).Nodup",
     "exclusive : (ts.map Token.id).length = ts.length"),
    (TOKEN_SPEC, "Owned.quiet", "k₀ ≤ H.allocs[i].step ∧ H.allocs[i].seg.has c = true",
     "0 ≤ H.allocs[i].step ∧ H.allocs[i].seg.has c = true"),
    (SHAPE_SPEC, "Has.free", "  | array _ => true", "  | array _ => false"),
    (SHAPE_SPEC, "Has.free", "  | .snap t, _, ws, ts => Has H k t false ws ts",
     "  | .snap t, own, ws, ts => Has H k t own ws ts"),
    (APPEND_SPEC, "stored", "  element : Les elem (refWords H (H.tr k) er)", "  element : Les elem elem"),
    (COMPOSED_SPEC, "target_iff", "decide (c.env.map Prod.fst).Nodup", "true"),
    (COMPOSED_SPEC, "uses_iff", "args.length == shapes.length && env.isPerm (args.zip shapes ++ unused env args)",
     "args.length == shapes.length"),
    (COMPOSED_SPEC, "Good.step", "usesB c.env args c.rets && (unused c.env args).isEmpty",
     "usesB c.env args c.rets && true"),
    (COMPOSED_SPEC, "check_fn", "P.at? f.entry == some ⟨f.rets, f.params⟩", "true"),
    (COMPOSED_CHECK, "quietB_sound", "decide (c < H.floor) || (List.range j)", "true || (List.range j)"),
    (COMPOSED_CHECK, "run_provenance", "21, [⟨0, ⟨100, 104⟩⟩]⟩", "21, [⟨0, ⟨100, 102⟩⟩]⟩"),
    # Append rights read off the bytecode: the end test, its advance, the loss
    # of rights at an unknown pointer, the offset bound, the hint kind, the ap
    # bound, the join, and each clause of the invariant and store checks.
    (RIGHTS_SPEC, "Rep.atEnd", "  decide (0 ≤ off) && t.contains", "  true && t.contains"),
    (RIGHTS_SPEC, "Rep.advance", "t.map fun e => (e.1, e.2 + 1)", "t.map fun e => (e.1, e.2)"),
    (RIGHTS_SPEC, "Holds.access", "(grow b off s).getD [] else []", "(grow b off s).getD s else []"),
    (RIGHTS_SPEC, "Holds.access", "(grow b off s).getD [] else []", "(grow b off s).getD [] else s"),
    (RIGHTS_SPEC, "Rep.learned", "decide (0 ≤ v) && decide (v ≤ e.2)", "decide (0 ≤ v) && true"),
    (RIGHTS_SPEC, "Holds.mint", "a.pc == o && a.size == none", "a.pc == o && true"),
    (RIGHTS_SPEC, "moves_sound", "if 0 ≤ v ∧ v < 2 ^ 64 then", "if 0 ≤ v ∧ v < 2 ^ 256 then"),
    (RIGHTS_SPEC, "Reps.covers", "(t'.all (fun e => t.contains e) && covers ts ts')", "(true && covers ts ts')"),
    (RIGHTS_CHECK, "rights_trace", "entries.all (fun e => (σ.at e).isEmpty) &&", "true &&"),
    (RIGHTS_CHECK, "rightsOk_retSite", "    (σ.at (o + ins.size)).isEmpty && (target", "    true && (target"),
    (RIGHTS_CHECK, "edge_holds", "(target o v).all fun x => (σ.at x).isEmpty", "true"),
    (RIGHTS_CHECK, "append_fresh", "(fun e => e.1 == ins) && ins.isAssert &&", "(fun e => e.1 == ins) && true &&"),
    # Rights across calls. The frame domain and the check are elaborated again
    # with their proofs: one right for one parameter, the caller's share, the
    # unclean callee, every edge of the plan and the entry contract are load-bearing.
    (FRAME_SOUND, "take_count", "if follows u s t then some ss else", "if follows u s t then some (s :: ss) else"),
    (FRAME_SOUND, "Frame.give_unclean", "let k := Frame.release (fun t => !clean ||", "let k := Frame.release (fun t => false ||"),
    (FRAME_SOUND, "growAt_ok", "some (advance t :: ts)", "some (t :: ts)"),
    (FRAME_SOUND, "Holds.read", "s.any fun e => e.1 == c && e.2.fits off", "s.any fun e => e.1 == c && e.2.fits (off - off)"),
    (FRAME_SOUND, "Holds.resume", "Kind.code back)]", "Kind.code (back + 1))]"),
    (FRAME_SOUND, "dead_ok", "a == b && decide (0 < v) &&", "a == b && true &&"),
    (CALLS_SOUND, "at_arrive", "π.fn a == x && s.coversAny (π.at a)", "π.fn a == x && true"),
    (CALLS_SOUND, "at_call", "  | none => false\n  | some k => c.posts", "  | none => true\n  | some k => c.posts"),
    (CALLS_SOUND, "at_step", "      ((π.claim t y).clean || !(π.claim t x).clean) &&\n        (!t.start y ||",
     "      true &&\n        (!t.start y ||"),
    (CALLS_SOUND, "at_step", "  | .ret => (π.at o).all (returnOk (π.claim t x))", "  | .ret => true"),
    (CALLS_SOUND, "at_step", "  (r.2 || !(π.claim t x).clean) &&", "  true &&"),
    (CALLS_SOUND, "At.store", "r.contains (norm s.up b, .at off.toNat)", "r.any fun e => e.1 == norm s.up b"),
    (CALLS_SOUND, "stores_fresh", "arrives π e e (shapeFrame (shapeOf p f))\n", "true\n"),
    (CALLS_SOUND, "stores_fresh", "m tr N allocs (shapeOf p f) lent) :\n    StoresFresh",
     "m tr N allocs ⟨[], []⟩ lent) :\n    StoresFresh"),
    (CALLS_SOUND, "Stack.unclean", "∨ mine = [] ∧ (π.claim t x').clean = false) →", "∨ mine = [] ∧ (π.claim t x').clean = true) →"),
    (CALLS_MEMORY, "calls_sound", "(ok : callsOk p c cert md r.envs = true)", "(ok : contractOk p c cert md r.envs = true)"),
    (REGION_SPEC, "Owns.not_twice", "  exclusive : (ts.map Right.label).Nodup", "  exclusive : (ts.map fun t => (t.label, t.stop)).Nodup"),
    (ENTRY_SPEC, "not_of_shared", "lent.Pairwise fun g g' => g.Disjoint g'", "lent.Pairwise fun _ _ => True"),
    (ENTRY_SPEC, "not_of_alias", "Reaches m tr n s fun c => c < R.floor ∧ ∀ g ∈ lent, g.has c = false",
     "Reaches m tr n s fun c => c < R.floor ∧ ∀ g ∈ lent, g.stop ≤ R.floor"),
    (ENTRY_CHECK, "flow_color", "(T.color o.op1 == 0 || T.color o.dst == T.color o.op1)) &&", "true) &&"),
    (ENTRY_CHECK, "steps_at", "(o.code.opcode != .call || T.color ((tr k).ap + 1) == 1)", "true"),
    (ENTRY_CHECK, "entryB_sound", "    T.color (base + len + 1) == 1 &&", "    true &&"),
    (ENTRY_CHECK, "entryB_sound", "decide (T.lent.toList.Pairwise fun a b => Alloc.disjB a b = true) &&", "true &&"),
    (CALLS_DEMO, "demo_plan", "held ⟨.fp, -3⟩ 1 (some 1), held", "held ⟨.fp, -3⟩ 0 (some 1), held"),
    (CALLS_DEMO, "push_plan", "held ⟨.fp, 1⟩ 0 (some 3), []", "held ⟨.fp, -4⟩ 1 (some 3), []"),
    (CALLS_DEMO, "demo_entry", "c ∈ [15, 34, 39]", "c ∈ [15, 34]"),
    (CALLS_DEMO, "refuse_kept", "[⟨[[(⟨.ap, -1⟩, .at 0)], [(⟨.fp, -4⟩, .at 1)]], [], [], none⟩]", "[⟨[[(⟨.ap, -1⟩, .at 0)]], [], [], none⟩]"),
    (CALLS_DEMO, "refuse_shared_entry", "(i := 0) (j := 1)", "(i := 0) (j := 0)"),
    (CALLS_DEMO, "refuse_two_wants", "(two : 2 ≤", "(two : 1 ≤"),
    (RIGHTS_DEMO, "demo_rights", "top 2 1, top 3 1, []", "top 2 1, top 3 0, []"),
    (RIGHTS_DEMO, "demo_second_store", "top 1 0, top 2 0, top 1 0, top 1 1", "top 1 0, top 2 0, [], []"),
    # The allocator contract: the floor bound, freshness, disjointness, the
    # derived floor, the exact hint rendering, the decided freshness and the
    # degenerate-layout control must each be load-bearing.
    (ALLOC_SPEC, "alloc_above",
     "above : ∀ a ∈ allocs, R.floor ≤ a.seg.base ∧ a.seg.base ≤ a.seg.stop",
     "above : ∀ a ∈ allocs, a.seg.base ≤ a.seg.stop"),
    (ALLOC_SPEC, "no_early",
     "fresh : ∀ a ∈ allocs, Untouched m a.seg.has tr a.step",
     "fresh : ∀ a ∈ allocs, Trace m a.step tr"),
    (ALLOC_SPEC, "apart",
     "disjoint : allocs.Pairwise fun a b => a.seg.Disjoint b.seg",
     "disjoint : allocs.Pairwise fun _ _ => True"),
    (ALLOC_SPEC, "layout_floor", "  floor := R.floor", "  floor := R.execBase"),
    (ALLOC_SPEC, "layout_loaded",
     "List.range' R.execBase (fp - R.execBase)", "List.range' R.execBase (fp + 1 - R.execBase)"),
    (ALLOC_CHECK, "classify_alloc",
     "if renderAlloc d size == s then some (.alloc d size) else none", "some (.alloc d size)"),
    (ALLOC_CHECK, "contractB_sound", "      untouchedB m a.seg.has tr a.step) &&", "      true) &&"),
    (ALLOC_CHECK, "demo_degenerate", "⟨0, 2, 2^64 - 3, [], []⟩", "⟨0, 2, 62, [], []⟩"),
    # Whole-execution segment ownership: freshness, exclusivity, non-wrapping,
    # separation from the runner layout and the concrete witness must each be
    # load-bearing.
    (ACCESS, "Step.avoids", "| fetch : Accesses m s s.pc", "| fetch : Accesses m s (s.pc + 1)"),
    (OWNERSHIP, "Reservation.Valid.not_of_early_access",
     "Accesses m (tr r.steps[j]) (r.start + j) ∧ Untouched m (only (r.start + j)) tr r.steps[j]",
     "Accesses m (tr r.steps[j]) (r.start + j) ∧ Trace m r.steps[j] tr"),
    (OWNERSHIP, "Ledger.Valid.claim_unique",
     "distinct : ∀ {i j c k i' j' c'}, L.Claims i j c k → L.Claims i' j' c' k → i = i' ∧ j = j'",
     "distinct : ∀ {i j c k i' j' c'}, L.Claims i j c k → L.Claims i' j' c' k → i = i'"),
    (OWNERSHIP, "Ledger.Valid.descriptor", "bound : r.start + r.values.length < 2^64",
     "bound : r.start + r.values.length < 2^252"),
    (OWNERSHIP, "Layout.Ordered.below", "program : Lay.program.stop ≤ Lay.floor",
     "program : Lay.program.base ≤ Lay.floor"),
    (OWNERSHIP, "SegHyp.direct_runner",
     "direct : ∀ k, k < n → ∀ c, Direct m (tr k) c → Lay.direct c = true",
     "direct : ∀ k, k < n → ∀ c, Direct m (tr k) c → True"),
    (OWN_CHECK, "directCells_complete", "(addr (s.base i.dstRegister) i.off0.val).toList ++", "[] ++"),
    (OWN_CHECK, "demo_check", "⟨101, [9], [2]⟩]", "⟨10, [5], [0]⟩]"),
    (OWN_CHECK, "demo_check", "⟨101, [9], [2]⟩]", "⟨101, [9], [1]⟩]"),
    (OWN_CHECK, "demo_check", "[0, 1, 2, 3, 4, 5, 7, 8, 9], 64⟩", "[0, 1, 2, 3, 4, 5, 7, 8, 9], 4⟩"),
    (OWN_CHECK, "distinctB_sound", "r.steps[j]? != r'.steps[j']? || (i == i' && j == j')", "true"),
    # Compiled code to ledger claims: the pointer operand, its address and the
    # per-site write offsets must each be load-bearing.
    (OWN_CODE, "Instr.op1Addr_ne", "  | .assertEq _ r => r.through", "  | .assertEq _ r => none"),
    (OWN_CODE, "Instr.repr_through", "  | .doubleDeref c k => some (c, k)", "  | .doubleDeref c k => some (c, k + 1)"),
    (OWN_CODE, "Ledger.Placed.stackOnly", "code.all fun i => i.through.isNone", "code.all fun _ => true"),
    (OWN_SITES, "writeSite_claim", "    | [_] => some (tmp 0, 0)", "    | [_] => some (tmp 0, 1)"),
    (OWN_SITES, "demo_append_check", "[⟨100, [7, 9], [0, 1]⟩]", "[⟨100, [7, 9], [1, 0]⟩]"),
    (OWN_SITES, "classify_writes", "  | .arrayAppend => .extend", "  | .arrayAppend => .stack"),
    (OWN_SITES, "classify_allocation", "  | .arrayNew | .intoBox _ => .alloc", "  | .arrayNew | .intoBox _ => .read"),
    # The realized ledger of every run and the static site check: freshness,
    # the floor, the bound, the frame split and the listed sites must each be
    # load-bearing.
    (OWN_RUN, "realizeAt_valid", "  k < n ∧ Lay.floor ≤ c ∧ Accesses m (tr k) c ∧ Untouched m (only c) tr k",
     "  k < n ∧ Lay.floor ≤ c ∧ Accesses m (tr k) c"),
    (OWN_RUN, "realize_claims", "  k < n ∧ Lay.floor ≤ c ∧ Accesses m (tr k) c ∧ Untouched m (only c) tr k",
     "  k < n ∧ Lay.floor ≤ c + 1 ∧ Accesses m (tr k) c ∧ Untouched m (only c) tr k"),
    (OWN_RUN, "realizeAt_valid", "  ∀ k, k < n → ∀ c, Accesses m (tr k) c → c + 1 < 2^64",
     "  ∀ k, k < n → ∀ c, Accesses m (tr k) c → c < 2^64"),
    (OWN_RUN, "Execution.suffix", "fun k hk c d => e.seg.direct (n₁ + k) (by omega) c d",
     "fun k hk c d => e.seg.direct k (by omega) c d"),
    (OWN_VERIFY, "verify_allowed", "  (List.range ws.length).all fun k => !deref ws k || allowed k",
     "  (List.range ws.length).all fun k => !deref ws k || allowed (k + 1)"),
    (OWN_VERIFY, "demo_unlisted", "  | .through f => f != .unmodeled", "  | .through _ => true"),
    (OWN_VERIFY, "demo_sites", "      (if ins.through.isSome then [(o, .through f)] else []) ++",
     "      (if ins.through.isSome then [(o + 1, .through f)] else []) ++"),
    (OWN_VERIFY, "mem_writeStatements",
     "filter fun i => ((footprintAt p c cert md i).map Footprint.writes) == some true",
     "filter fun i => ((footprintAt p c cert md i).map (· == .alloc)) == some true"),
    # The generic derived arm: its exact empty scope list, closed-kind
    # precedence, ABI, source model, cell encoding and entry mapping.
    (METERED, "Kind.scopes_exact", "  | .derived .felt _ => []\n", "  | .derived .felt _ => [(0,.range_check)]\n"),
    (METERED, "select_derived", "| .ok (_ :: _) => .ok ⟨.derived .felt bytes, rfl⟩",
     "| .ok _ => .ok ⟨.derived .felt bytes, rfl⟩"),
    (METERED, "distinct", "| .derived .felt _ => fun i => Derived.cells i.args",
     "| .derived .felt _ => fun _ => []"),
    (METERED, "Kind.specification_iff", "| .derived .felt src => Core.result src",
     "| .derived .felt src => fun _ => []"),
    (METERED, "policy_source", "| .derived .felt src => Core.model src",
     "| .derived .felt src => Core.model ByteArray.empty"),
    # Signed split at every width; the integer core's scopes and precedence.
    (SIGNED_SPLIT, "split_spec", "if bound * scale w ≤ v then", "if bound * scale w < v then"),
    (SIGNED_SPLIT, "refused", "2^128 - rest w", "2^128 - rest w + 1"),
    (METERED, "Kind.scopes_exact", "| .derived .int src => IntDerived.required src p",
     "| .derived .int src => (0,.deferred) :: IntDerived.required src p"),
    (METERED, "select_derived", "| .ok _ => .ok ⟨.derived .int bytes, rfl⟩",
     "| _ => .ok ⟨.derived .int bytes, rfl⟩\n      | .ok _ => .ok ⟨.derived .int bytes, rfl⟩"),
    # Every operation of the symbolic evaluator, on the source and on the machine side.
    (INT_PATHS, "valuation_split", "  | 5 => (SignedSplit.witness .i32 x).1", "  | 5 => (SignedSplit.witness .i64 x).1"),
    (INT_PATHS, "Key.valid", "(z.add (num (2^128 - w.half)))]", "(z.add (num (2^128 + w.half)))]"),
    (INT_PATHS, "Key.valid", ".nonzero (.minus (quotient w i) (num SignedSplit.top))",
     ".nonzero (.minus (quotient w i) (num 0))"),
    (INT_PATHS, "Key.valid", ".small (diff y x (o == .gt))]", ".small (diff y x (o != .lt))]"),
    (INT_PATHS, "diff_small", "(Term.minus x y).add (num (2^128)) else", "(Term.minus x y).add (num (2^127)) else"),
    (INT_PATHS, "answer_option", "  | .cast _ _ => [.eq, .lt]", "  | .cast _ _ => [.eq]"),
    (INT_PATHS, "answer_option", "  | _ => [.lt, .eq, .gt]", "  | _ => [.lt, .eq]"),
    (INT_PATHS, "reuse_sound", "(stored known (.cmp w y x)).map Ordering.swap", "stored known (.cmp w y x)"),
    (INT_PATHS, "holds_test", "  | .le, o => o != .gt", "  | .le, o => o == .lt"),
    (INT_PATHS, "holds_test", "  | .le => decide (a ≤ b)", "  | .le => decide (a < b)"),
    (INT_PATHS, "compare_sound", '(w.name ++ "_diff") op.cost 1', '(w.name ++ "_diff") 0 1'),
    (INT_PATHS, "checked_sound", "(advance w r.1) (advance w .eq)", "(advance w .eq) (advance w .eq)"),
    (INT_PATHS, "checked_sound", "  | .gt => .minus z (num (2 * w.half))", "  | .gt => .minus z (num w.half)"),
    (INT_PATHS, "checked_sound", ".bool (r.1 != .eq)]", ".bool (r.1 == .eq)]"),
    (INT_PATHS, "convert_sound", "(consumption w (r.1 = .eq)) 3", "(consumption w true) 3"),
    (INT_PATHS, "sym_sound", "  | .i w => (converted w a, consumption w (fits w a))",
     "  | .i w => (converted w a, consumption w true)"),
    (INT_PATHS, "comparison-cost", "  | .lt | .le => 1\n", "  | .lt => 1\n  | .le => 0\n"),
    (INT_PATHS, "sym_sound", "[(.int u (.times a b), s)]", "[(.int u (.plus a b), s)]"),
    (INT_PATHS, "sym_sound", "[(.felt (a.add b), s)]", "[(.felt (a.add a), s)]"),
    (INT_PATHS, "sym_sound", "    | .bool true => sym env t s", "    | .bool true => sym env f s"),
    (INT_PATHS, "sym_sound", "    | .some v => sym (v :: env) t s", "    | .some v => sym (v :: env) f s"),
    (INT_PATHS, "sym_sound", "sym (vs.reverse ++ env) body s", "sym (vs ++ env) body s"),
    (INT_PATHS, "cell_eval", "if b then .lit 1 else .lit 0", "if b then .lit 0 else .lit 1"),
    (INT_PATHS, "paths_sound", "sym env.reverse d.body {}", "sym env d.body {}"),
    (INT_FRAMES, "entails", "if yes : b = true then", "if yes : b = false then"),
    (INT_FRAMES, "recheck", "sameAll ptr [num (rc + path.state.used)]", "sameAll ptr [num rc]"),
    (INT_FRAMES, "recheck", "sameAll out path.cells", "sameAll out out"),
    (INT_DERIVED, "justified_exact", "if names.contains decl.generic then some (i, .range_check) else none",
     "some (i, .range_check)"),
    (INT_DERIVED, "justified_exact", "if names.contains decl.generic then some (i, .range_check) else none",
     "if names.contains decl.generic && i != 0 then some (i, .range_check) else none"),
    (INT_DERIVED, "chosen_some", "ps.find? fun q => q.state.facts.all (met e) && decide", "ps.find? fun q => true && decide"),
    (INT_DERIVED, "classify_closed", "if d.params = [] then some", "if d.ranged then some"),
    (INT_DERIVED, "typed_domains", "  | .int (.i w) => .signed w.bits", "  | .int (.i _) => .signed 8"),
    (INT_PROGRAM, "defined", "admissible bytes := bytes = src ∧ Admitted src",
     "admissible bytes := bytes = src ∧ Admitted src ∧ bytes ≠ src"),
    (DERIVED, "values_cells", "xs.map fun x => [x]", "xs.map fun x => [x, x]"),
    (DERIVED, "Bound.distinct", "p.funcs.getD i.entry missing", "p.funcs.getD 0 missing"),
    (CORE_PROGRAM, "Input.lookup", "    | some f => f.2.body.eval (env i.args)", "    | some f => f.2.body.eval (env [])"),
    (CORE_PROGRAM, "defined", "admissible bytes := bytes = src ∧ Admitted src",
     "admissible bytes := bytes = src ∧ Admitted src ∧ bytes ≠ src"),
    (ADDR_SPEC, "resolves_iff", "(x.val < limit ∧ y = x.val)", "(x.val ≤ limit ∧ y = x.val)"),
    (ADDR_SPEC, "resolves_iff", "(limit ≤ x.val ∧ y = k.fallback)", "(limit < x.val ∧ y = k.fallback)"),
    (ADDR_SPEC, "resolves_iff", "(embed x.val).getD k.fallback", "(embed (x.val+1)).getD k.fallback"),
    (ADDR_SPEC, "constants_iff", "def constants := residue .add 0xabc 0xdef",
     "def constants := residue .add 0xabc 0xdee"),
    (ADDR_SPEC, "returns_iff", "Resolves .address (raw limit) c", "Resolves .hash (raw limit) c"),
    (ADDR_SPEC, "#fallback", "| .address => 1", "| .address => 2"),
    (ADDR_SPEC, "#literal", "| .hash => 2", "| .hash => 1"),
    (ADDR_SPEC, "#sum", "(residue .add a b) c", "(residue .add b b) c"),
    (METERED, "Kind.scopes_exact", "| .addresses => [(0,.range_check), (11,.range_check)]",
     "| .addresses => [(2,.range_check), (11,.range_check)]"),
    # Each function of a source file is the one Sierra function with its full name.
    (PAIRING, "Pairing.unique", "named : ks.map (debug[·]?) = d.functions.map (some <| path home ·)",
     "named : ks.map (debug[·+1]?) = d.functions.map (some <| path home ·)"),
    (PAIRING, "Pairing.unique", "once : ∀ x ∈ d.functions, debug.count (path home x) = 1",
     "once : ∀ x ∈ d.functions, debug.count (path home x) ≥ 1"),
    (INVOCATIONS, "address_positions", "let first := 179 - 118", "let first := 180 - 118"),
    (INVOCATIONS, "address_positions", "⟨41,cast .address (raw (2^251))", "⟨41,cast .hash (raw (2^251))"),
    (INVOCATIONS, "address_positions", "⟨45,cast .hash (raw 0x456),first+9⟩",
     "⟨45,cast .hash (raw 0x456),first+8⟩"),
    (INVOCATIONS, "address_positions", "⟨49,cast .hash (raw (-5))", "⟨49,cast .hash (raw (-4))"),
    (INVOCATIONS, "address_positions", "⟨50,HairyCairoSpec.Source.Addresses.Input.consts",
     "⟨51,HairyCairoSpec.Source.Addresses.Input.consts"),
    (ADDR_RETURN, "Bound.all_inputs", "xs = atCursor rc i := by", "xs = atCursor (rc+1) i := by"),
    (ADDR_RETURN, "Bound.obligations", "[(\"range_check\",2)]", "[(\"range_check\",1)]"),
    (ADDR_RETURN, "Bound.composed", "(steps i + 1) start (Automatic.exit u)",
     "(steps i + 2) start (Automatic.exit u)"),
    (ADDR_RETURN, "Bound.returning", "    Observed mem base s u (Felt.ofNat' (cursor i)) i := by",
     "    Observed mem base s u (Felt.ofNat' (cursor i+1)) i := by"),
    (ADDR_RETURN, "Bound.witnesses", "AddressLaw.Observed mem s.ap rc x",
     "AddressLaw.Observed mem (s.ap+1) rc x"),
    (ADDR_RETURN, "Bound.witnesses", "AddressCaller.Calls mem s.ap rc samples",
     "AddressCaller.Calls mem s.ap (rc+1) samples"),
    (ADDR_LAW, "cast", "mem (ap+4) = some f", "mem (ap+3) = some f"),
    (ADDR_LAW, "cast", "(f = 0 ↔ limit ≤ x.val)", "(f = 0 ↔ limit < x.val)"),
    (ADDR_LAW, "cast", "v.pc = s.pc+28 ∧ v.ap = s.ap+6", "v.pc = s.pc+28 ∧ v.ap = s.ap+5"),
    (ADDR_CALLER, "invoke", "mem (ap+10) = some (rc+3)", "mem (ap+10) = some (rc+2)"),
    (ADDR_CALLER, "caller", "Calls mem (ap+12) (rc+3) rest", "Calls mem (ap+12) (rc+4) rest"),
    (ADDR_CALLER, "caller", "invoke (n := -5) (d := -61)", "invoke (n := -5) (d := -60)"),
    (ADDR_CODE, "path", "(state k 0 110) (final k (accepted x)) := by",
     "(state k 0 111) (final k (accepted x)) := by"),
    (ORDERED, "ordered_iff", "asInt a ≤ asInt b ∧ asInt b < k.upper", "a.val ≤ b.val ∧ asInt b < k.upper"),
    (ORDERED, "ordered_iff", "k.lower ≤ asInt a ∧ asInt a ≤", "k.lower < asInt a ∧ asInt a ≤"),
    (ORDERED, "advance", "asInt (x+1) = asInt x + 1", "(x+1).val = x.val + 1"),
    (ORDERED, "create", "if asInt x ≤ asInt y then", "if x.val ≤ y.val then"),
    (ORDERED, "create", "if asInt x ≤ asInt y then", "if asInt x < asInt y then"),
    (ORDERED, "create", "else (1,[[p+1],[y,y]])", "else (1,[[p+1],[x,y]])"),
    (ORDERED, "create", "then (0,[[p+1],[x,y]])", "then (0,[[p],[x,y]])"),
    (ORDERED, "pop", "if x = y then (0,[])", "if x ≠ y then (0,[])"),
    (ORDERED, "pop", "else (1,[[x+1,y],[x]])", "else (1,[[x,y],[x]])"),
    (ORDERED, "pop", "else (1,[[x+1,y],[x]])", "else (1,[[x+1,y],[x+1]])"),
    (BLIND, "slot_any", "(some id) [.word 252]", "(some id) [.word 128]"),
    (BLIND, "allocation", "(tail : ∀ a, Exact P (i+1) ((V.drop []).set x [a])",
     "(tail : ∀ _a : Felt, Exact P (i+1) ((V.drop []).set x [0])"),
    (LOCAL_FLOW, "Flow.initialize", "set z ((V.find? y).getD [])", "set z ((V.find? x).getD [])"),
    (LOCAL_FLOW, "Flow.initialize", "(width : t.cells.length = 1)", "(width : t.cells.length = 2)"),
    (LOCAL_FLOW, "Flow.alloc", "(V.drop []).set x [0]", "(V.drop []).set x []"),
    (NET, "Bodies.program", "invoke bodies (rank s vs + 1) s vs", "invoke bodies (rank s vs) s vs"),
    (NET, "reduce", "(strict : d + child.room < s.room)", "(strict : d + child.room ≤ s.room)"),
    (NET, "reduce", "Within start (d + child.room) (call child vs).gas.val",
     "Within start d (call child vs).gas.val"),
    (NET, "reduce", "(live : Within start d (counter vs))", "(live : Within start (d+1) (counter vs))"),
    (NET_STEPS, "Flow.debit", "if k ≤ x.val then paid.run", "if k < x.val then paid.run"),
    (NET_STEPS, "Flow.debit", "[Felt.ofNat' (x.val-k)]", "[Felt.ofNat' (x.val+k)]"),
    (NET_STEPS, "Flow.credit", "tail.run call ((V.drop [g]).set y [x + Felt.ofNat' k])",
     "tail.run call ((V.drop [g]).set y [x + Felt.ofNat' (k+1)])"),
    (NET_CALLS, "Flow.project", "[o.rc] [o.gas]).set good", "[o.gas] [o.rc]).set good"),
    (NET_CALLS, "Flow.project", "raw.tail.drop (2-child.data.cells.length)",
     "raw.tail.drop (3-child.data.cells.length)"),
    (NET_CALLS, "Flow.project", "⟨o.rc,o.gas,.failure none", "⟨o.rc,0,.failure none"),
    (NET_CALLS, "Failure.drop", "(tail : Failure P (i+1) (T.drop [z])", "(tail : Failure P (i+1) (T.drop [g])"),
    (NET_WIDTH, "decrement", "(vs.headD []) 0 - part", "(vs.headD []) 0 + part"),
    (NET_VISIT, "callAt", "d + child.room < s.room ∧", "d + child.room ≤ s.room ∧"),
    (NET_VISIT, "callAt", "(live.set good child.data) b (d+child.room)", "(live.set good child.data) b d"),
    (NET_VISIT, "visit", "g ∉ actual ∧ rule.inputs.all readable", "g ∉ actual ∧ True"),
    (NET_VISIT, "visit", "T.find? x = some (slot id) ∧ T.find? y = some t",
     "T.find? y = some (slot id) ∧ T.find? x = some t"),
    (NET_GATE, "evaluate_sound", "Typed a.ins vs ∧ Admits (reserve rates f).toNat", "Typed a.ins vs ∧ Admits 0"),
    (NET_RUN, "Realized.total", "(w.steps+1) start (Automatic.exit w.stop)", "w.steps start (Automatic.exit w.stop)"),
    (NET_RUN, "Realized.total", "(stackRef w.results.flatten.length).eval mem (Automatic.exit w.stop)",
     "(stackRef w.results.flatten.length).eval mem start"),
    (FUNDED, "Checked.entries_exact", "⟨f.id,f.entry,a.policy.required",
     "⟨f.entry,f.entry,a.policy.required"),
    (FUNDED, "Checked.entries_exact", "⟨f.id,f.entry,a.policy.required",
     "⟨f.id,f.entry+1,a.policy.required"),
    (FUNDED, "Checked.entries_exact", "let wallet := (reserve rates f).toNat",
     "let wallet := (reserve rates f).toNat + 1"),
    (FUNDED, "Checked.entries_exact", "p.funcs.map a.limit",
     "p.funcs.reverse.map a.limit"),
    (FUNDED, "Checked.entries_exact", "a.policy.required wallet ((a.post f).getD .payload)",
     "0"),
    (FUNDED, "Checked.entries_exact", "Admits (a.limit f).headroom (counter vs)",
     "Admits ((a.limit f).headroom+1) (counter vs)"),
    (FUNDED, "Checked.sound", "(space : Admits (a.limit f).headroom (counter args)) :\n    ∃ g o,",
     "(space : Admits 0 (counter args)) :\n    ∃ g o,"),
    (FUNDED, "Checked.sound", "(o.render ptr).flatten.length).eval mem u",
     "(o.render ptr).flatten.length).eval mem s"),
    (FUNDED, "Checked.funded", "(small : budget < 2^64)",
     "(small : budget ≤ 2^64)"),
    (FUNDED, "Checked.funded", "(paid : counter args + (a.limit f).wallet = budget)",
     "(paid : counter args = budget)"),
    (FUNDED, "Checked.funded", "x.gas.val ≤ budget",
     "x.gas.val < budget"),
    (FUNDED, "Checked.placed", "(layout.point f.entry) V ys ↔",
     "(layout.point (f.entry+1)) V ys ↔"),
    (ROOM, "threshold", "refund - charge", "refund + charge"),
    (ROOM, "threshold", "gas + room < 2^64", "gas + room ≤ 2^64"),
    (ROOM, "Within.decreases", "(strict : offset < 0)", "(strict : offset ≤ 0)"),
    (ROOM, "Within.credit", "(budget : offset + k ≤ room)", "(budget : offset + k ≤ room+1)"),
    (ROUND, "close", "rounds s.ps flow.run (counter vs+1) vs", "rounds s.ps flow.run (counter vs) vs"),
    (DEBITS, "Flow.credit", "tail.run ((V.drop [g]).set y [x + Felt.ofNat' k])",
     "tail.run ((V.drop [g]).set y [x + Felt.ofNat' (k+1)])"),
    (DEBITS, "Flow.debit", "if k ≤ x.val then paid.run", "if k < x.val then paid.run"),
    (DEBITS, "Flow.debit", "[[q+1],[Felt.ofNat' (x.val-k)]]", "[[q+1],[Felt.ofNat' (x.val+k)]]"),
    (DEBITS, "Flow.debit", "low.run (rest.setAll [u,v] [[q+1],[x]])", "low.run (rest.setAll [u,v] [[q],[x]])"),
    (DEBITS, "Flow.ret", ".success [(V.find? x).getD []]", ".success [(V.find? g).getD []]"),
    (DESCENT, "Flow.recur", "(strict : d < 0)", "(strict : d ≤ 0)"),
    (DESCENT, "Flow.recur", ".again ((V.get (r::g::args)).getD [])", ".again ((V.get (g::r::args)).getD [])"),
    (DESCENT, "Flow.project", "[o.rc] [o.gas]).set good", "[o.gas] [o.rc]).set good"),
    (DESCENT, "Flow.project", "raw.tail.drop (2-child.data.cells.length)",
     "raw.tail.drop (3-child.data.cells.length)"),
    (DESCENT, "Flow.project", "⟨o.rc,o.gas,.failure none", "⟨o.rc,0,.failure none"),
    (CHARGED_VISIT, "callAt", "some s.ins ∧ d < 0 then", "some s.ins ∧ d ≤ 0 then"),
    (CHARGED_VISIT, "visit", "∧ d + k ≤ s.room then", "∧ d + k ≤ s.room+1 then"),
    (CHARGED_VISIT, "visit", "[a,b] types) b (d-k)", "[a,b] types) b (d+k)"),
    (CHARGED_VISIT, "visit", "[u,v] types) v d", "[u,v] types) v (d-k)"),
    (CHARGED_GATE, "evaluate_sound", "Typed a.ins vs ∧ Admits a.goal.room (counter vs)",
     "Typed a.ins vs ∧ Admits 0 (counter vs)"),
    (CHARGED_GATE, "of_funded", "Admits (reserve rates f).toNat (counter args)", "Admits 0 (counter args)"),
    (CHARGED_RUN, "Realized.total", "(w.steps+1) start (Automatic.exit w.stop)",
     "w.steps start (Automatic.exit w.stop)"),
    (CHARGED_RUN, "Boundary.excluded", "hi.results[1]? = some [x] ∧ ¬ Cell.gas.ok x",
     "hi.results[1]? = some [x] ∧ Cell.gas.ok x"),
    (CHARGED_RUN, "Boundary.excluded", "    counter hi.args + s.room = 2^64",
     "    counter hi.args + s.room = 2^64-1"),
    (CONV_SPEC, "converts_iff", "none => n ≤ x", "none => n < x"),
    (CONV_SPEC, "converts_iff", "x = y ∧ y < n", "x = y ∧ y ≤ n"),
    (CONV_SPEC, "narrow_iff", "Converts (2^32) x.val v.small", "Converts (2^31) x.val v.small"),
    (CONV_SPEC, "narrow_iff", "attempt (2^64) x.val", "attempt (2^63) x.val"),
    (CONV_SPEC, "narrow_iff", "v.field = x.val", "v.field = x.val+1"),
    (CONV_SPEC, "encode_injective", "some x => [0,x]", "some x => [0,0]"),
    (CONV_SPEC, "width", "++ [t.field]", "++ [t.field,t.field]"),
    (CONV_SPEC, "returns_iff", "[(narrow sample).sum]", "[(narrow sample).sum+1]"),
    (CONV_SPEC, "#tag", "none => [1,0]", "none => [0,1]"),
    (CONV_SPEC, "#order", "encode t.byte ++ encode t.small", "encode t.small ++ encode t.byte"),
    (CONV_SPEC, "#default", "t.wide.getD 3", "t.wide.getD 2"),
    (METERED, "Kind.scopes_exact", "(13,.range_check), (25,.range_check)",
     "(13,.range_check), (26,.range_check)"),
    (INVOCATIONS, "conversion_position", "⟨44, HairyCairoSpec.Source.Conversions.Input.helper",
     "⟨43, HairyCairoSpec.Source.Conversions.Input.helper"),
    (INVOCATIONS, "conversion_position", "[[150], (HairyCairoSpec.Source.Conversions.narrow",
     "[[149], (HairyCairoSpec.Source.Conversions.narrow"),
    (CONV_RUN, "trace", "⟨24,119,114⟩ ⟨47,124,114⟩", "⟨24,119,114⟩ ⟨48,124,114⟩"),
    (CONV_RUN, "trace", "live 29 (body.start", "live 28 (body.start"),
    (CONV_RUN, "cells", "[a.check.val,b.check.val,d.check.val]", "[a.check.val,d.check.val,b.check.val]"),
    (CONV_LAW, "slice32", "Slices 23 .joined (2^32)", "Slices 24 .joined (2^32)"),
    (CONV_LAW, "slice64", "Slices 46 .joined (2^64)", "Slices 46 .joined (2^63)"),
    (CONV_LAW, "child", "(← mem (p+1+1).val).val", "(← mem (p+1).val).val"),
    (CONV_LAW, "caller", "(start : s.pc = base+78) : readCells mem rc",
     "(start : s.pc = base+78) : readCells mem (rc+1)"),
    (CONV_POLICY, "Bound.obligations", "[(\"range_check\",3)]", "[(\"range_check\",2)]"),
    (CONV_POLICY, "Bound.range_values", "ConversionLaw.readCells mem rc = some i.checks",
     "ConversionLaw.readCells mem (rc+1) = some i.checks"),
    (CONV_POLICY, "Bound.returning", "(result i).flatten ∧\n    ConversionLaw.readCells mem 147",
     "(result i).flatten ∧\n    ConversionLaw.readCells mem 148"),
    (CONV_POLICY, "Bound.composed", "(steps i + 1) start (Automatic.exit u)",
     "(steps i + 2) start (Automatic.exit u)"),
    (CONV_POLICY, "Bound.cells", "[147+j]?", "[148+j]?"),
    (CONV_POLICY, "Bound.all_inputs", "xs = atCursor rc i := by", "xs = atCursor (rc+1) i := by"),
    (RANGE_RUN, "Tail.pushed", "u.fp = s.fp ∧ CellRef.read mem u ⟨.ap,-1⟩",
     "u.fp = s.fp ∧ CellRef.read mem u ⟨.ap,-2⟩"),
    (RANGE_TRACE, "Access.one", "endAp ≤ a.base ∧ a.base +", "endAp < a.base ∧ a.base +"),
    (SCALAR_CORE, "preserve_eq", "residue .add saved x", "residue .add saved y"),
    (SCALAR_CORE, "preserve_eq", "if x < modulus ∧ y < modulus then", "if 0 < x ∧ y < modulus then"),
    (SCALAR_CORE, "preserve_main", "Nat × Nat := (14,6)", "Nat × Nat := (14,7)"),
    (SCALAR_CORE, "unsigned_eq", "(8,255),(16,65535)", "(8,256),(16,65535)"),
    (SCALAR_CORE, "unsigned_eq", "[(8,255),(16,65535)", "[(8,255),(16,65534)"),
    (SCALAR_CORE, "signed_eq", "[(8,-128),(16,32767)", "[(8,-129),(16,32767)"),
    (SCALAR_CORE, "signed_eq", "-(2^(bits-1)) ≤ v", "-(2^(bits-1)) < v"),
    (SCALAR_CORE, "signed_eq", "(32,-2147483648),(64,-5)", "(32,-2147483648),(64,5)"),
    (SCALAR_CORE, "constants_main", "map fun x => [u,i,x]", "map fun x => [i,u,x]"),
    (SCALAR_CORE, "numerator_eq", "let b := residue .sub a (Math.Field.literal (-3))",
     "let b := residue .add a (Math.Field.literal (-3))"),
    (SCALAR_CORE, "times_five", "(4 * PRIME + 1) / 5", "(4 * PRIME + 1) / 4"),
    (SCALAR_CORE, "constants_trace", "[x,60,60] ++ values x", "[x,60,61] ++ values x"),
    (SCALAR_CORE, "constants_trace", "⟨37,60,53⟩ := by", "⟨37,59,53⟩ := by"),
    (SCALAR_CORE, "preserve_trace", "[x,y,17,17,x*y,retained x y]", "[y,x,17,17,x*y,retained x y]"),
    (SCALAR_CORE, "preserve_trace", "⟨3,17,15⟩ := by", "⟨3,17,16⟩ := by"),
    (SCALAR_POLICY, "meaning_eq", "[[unsignedSum,signedSum,expression 12345]]",
     "[[signedSum,unsignedSum,expression 12345]]"),
    (SCALAR_POLICY, "meaning_eq", "| .pair x y => [[retained x y]]", "| .pair x y => [[retained y x]]"),
    (SCALAR_POLICY, "distinct", "| .unsignedSum => l.pos", "| .unsignedSum => l.neg"),
    (SCALAR_POLICY, "all_inputs", "| .pair x y => [[x],[y]]", "| .pair x y => [[y],[x]]"),
    (SCALAR_POLICY, "run", "| .openValue .. => 7 | .main", "| .openValue .. => 6 | .main"),
    (SCALAR_POLICY, "run", "| .openValue .. => 22 | .main", "| .openValue .. => 23 | .main"),
    (LEAF, "Trace.execution", "(b.image stack) steps vs r b.offset stop",
     "(b.image stack) (steps+1) vs r b.offset stop"),
    (LEAF, "Trace.execution", "b.words.length + 3 + args.flatten.length",
     "b.words.length + 2 + args.flatten.length"),
    (LEAF, "Trace.safe", "c.rcBase = none ∧ c.rcUses = 0", "c.rcBase = none ∨ c.rcUses = 0"),
    (LEAF, "Trace.safe", "s.pc < b.last ∧ s.ap ≤ ap", "s.pc ≤ b.last ∧ s.ap ≤ ap"),
    (GAS_SPEC, "read_iff", "(.unspent reserve) after token u", "(.unspent reserve) g token a"),
    (GAS_SPEC, "evaluates", "g.val,observe .available g.val", "g.val+1,observe .available g.val"),
    (GAS_SPEC, "bounded", "(result g).2.2 < 2^128", "(result g).2.2 < 2^64"),
    (GAS_SPEC, "prepaid", "= (budget-reserve,budget-reserve,budget)", "= (budget-reserve,budget,budget-reserve)"),
    (GAS_CORE, "possible_iff", "[[gas g],[gas g,Felt.ofNat' (g.val + reserve)]]",
     "[[gas g],[Felt.ofNat' (g.val + reserve),gas g]]"),
    (GAS_CORE, "gas_val", "(g : Input) := Felt.ofNat' g.val", "(g : Input) := Felt.ofNat' (g.val+1)"),
    (GAS_CORE, "trace", "[gas g,12,12,gas g,gas g,Felt.ofNat'", "[gas g,12,12,gas g,gas g+1,Felt.ofNat'"),
    (GAS_POLICY, "Bound.read_sites", "CheckedRead b 1 (.unspent reserve) 1 3 4",
     "CheckedRead b 1 (.unspent reserve) 1 4 3"),
    (GAS_POLICY, "Bound.obligations", "md.gas = [(1,300)] ∧ md.usages", "md.gas = [(1,299)] ∧ md.usages"),
    (GAS_POLICY, "Bound.composed", "(u.val : Int) - a.val = solution.reserve 1",
     "(u.val : Int) - a.val = solution.reserve 0 + 1"),
    (GAS_POLICY, "Bound.composed", "(Automatic.exit CompiledGas.final) = some [x,a,u]",
     "(Automatic.exit CompiledGas.final) = some [x,u,a]"),
    (GAS_POLICY, "Bound.composed", "Casm.Run m 4 s (Automatic.exit", "Casm.Run m 3 s (Automatic.exit"),
    (DIRECT_CALL, "Replayed.effect", "w.resume.ap = w.before.ap+4", "w.resume.ap = w.before.ap+3"),
    (DIRECT_CALL, "Replayed.effect", "w.resume.ap = w.before.ap + n", "w.resume.ap = w.before.ap + n + 1"),
    (DIRECT_CALL, "Replayed.effect", "revocation p cert child ∧ change = 4",
     "revocation p cert child ∧ change = 5"),
    (INVOCATIONS, "scalar_positions", "⟨12, ScalarPrograms.Keep.Input.pair 14 6",
     "⟨12, ScalarPrograms.Keep.Input.pair 14 7"),
    (INVOCATIONS, "scalar_positions", "⟨55, ScalarPrograms.Integers.Input.signedSum",
     "⟨55, ScalarPrograms.Integers.Input.unsignedSum"),
    (INVOCATIONS, "scalar_positions", "⟨58, ScalarPrograms.Integers.Input.openValue 12345",
     "⟨58, ScalarPrograms.Integers.Input.openValue 12346"),
    (METERED, "Kind.scopes_exact", "| .gas => [(1,.gas_metadata)]", "| .gas => [(0,.gas_metadata)]"),
    (METERED, "Kind.specification_iff", "| .gas => GasBalance.answer",
     "| .gas => fun g => (GasBalance.answer g).tail"),
    (SCALAR_CORE, "literal_order", "(32,4000000000),(64,18000000000000000000)",
     "(64,4000000000),(64,18000000000000000000)"),
    (SCALAR_CORE, "literal_order", "[255,65535,4000000000", "[254,65536,4000000000"),
    (TRIALS, "checkOne", "f.id = w.fid ∧ f.entry = w.sierra", "f.id = w.fid+1 ∧ f.entry = w.sierra"),
    (TRIALS, "checkOne", "verify (e = w.entry ∧ t = w.stop)", "verify (e = w.entry+1 ∧ t = w.stop)"),
    (TRIALS, "checkOne", "p f.rets w.results", "p f.rets w.args"),
    (TRIALS, "checkOne", "verify (vs = w.results)", "verify (vs = w.args)"),
    (TRIALS, "checkCoverage", "verify (rows.map Trial.key).Nodup", "verify (rows.tail.map Trial.key).Nodup"),
    (TRIALS, "checkCoverage", "rows.any (fun w => w.index == i)", "rows.any (fun w => w.index == i+1)"),
    (TRIALS, "Batch.total", "∃ w ∈ rows, Realized p c cert md r w f := by",
     "∃ w ∈ rows.tail, Realized p c cert md r w f := by"),
    (TRIALS, "Realized.total", "mem (w.steps + 1) start", "mem w.steps start"),
    (TRIALS, "Realized.total", "mem w.stop = some w.results.flatten", "mem start = some w.results.flatten"),
    (TRIALS, "Realized.total", "H f.entry V ∧", "H (f.entry+1) V ∧"),
    (RUNS, "realize", "Casm.Run mem (steps+1) start", "Casm.Run mem steps start"),
    (RUNS, "realize", "eval mem (Automatic.exit stop) = some vs.flatten", "eval mem start = some vs.flatten"),
    (RUNS, "realize", "Semantic.Exact p md f args o ∧", "Semantic.Exact p md f vs o ∧"),
    (RUNS, "deterministic", "r .deterministic f args vs img", "r .family f args vs img"),
    (RUNS, "family", "r .family f args (o.render ptr)", "r .family f args (o.render 0)"),
    (RUNS, "Covered.placed", "let g := layout.scope f.entry", "let g := layout.scope (f.entry+1)"),
    (RUNS, "Covered.placed", "g (layout.point f.entry)", "g (layout.point (f.entry+1))"),
    (RUNS, "checkOne", "verify (w.pointer = 0 ∧ w.word = none)", "verify (w.pointer = 0 ∧ w.word = some 0)"),
    (RUNS, "checkOne", "verify (w.results = o.render w.pointer)", "verify (w.results = o.render 0)"),
    (RUNS, "checkOne", "verify (entry = w.entry ∧ last = w.stop)", "verify (entry = w.entry+1 ∧ last = w.stop)"),
    (RUNS, "checkOne", "verify (AutomaticOutcome.payload w.image w.stop w.pointer o w.word)",
     "verify (AutomaticOutcome.payload w.image w.stop w.pointer o none)"),
    (RUNS, "checkOne", "TypedRuns.widths p f.rets w.results", "TypedRuns.widths p f.rets w.args"),
    (RUNS, "check", "TypedRuns.checkCoverage p (rows.map Claim.toTrial)",
     "TypedRuns.checkCoverage p (rows.tail.map Claim.toTrial)"),
    (RUNS, "check", "(checkOne accepted) rows", "(checkOne accepted) rows.tail"),
    (RUNS, "Batch.sound", "Covered p c cert md r mode := by", "Covered p c cert md r .deterministic := by"),
    (INVOCATIONS, "Complete.executions", "EntryRuns.Covered p c t md (report b.kind b.binding) .deterministic",
     "EntryRuns.Covered p c t md (report b.kind b.binding) .family"),
    (SEMANTIC, "check", "⟨(.deterministic,r),.deterministic h⟩", "⟨(.family,r),.deterministic h⟩"),
    (SEMANTIC, "check", "⟨(.family,r),.family g⟩", "⟨(.deterministic,r),.family g⟩"),
    (SEMANTIC, "Accepted.complete", "checkComplete p c t md = .ok r", "checkComplete p c t {} = .ok r"),
    (SEMANTIC, "Allowed.unique", "o = .success vs ∧", "o = .payload ∧"),
    (SEMANTIC, "Accepted.sound", "Typed types vs", "Typed types []"),
    (SEMANTIC, "Accepted.sound", "∀ H, ¬ IllTyped P H f.entry V", "∀ H, ¬ IllTyped P H (f.entry+1) V"),
    (SEMANTIC, "Accepted.sound", "Returns P H f.entry V ys ↔ ∃ x, ys = o.render x",
     "Returns P H f.entry V ys ↔ ys = o.render 0"),
    (SEMANTIC, "Accepted.sound", "u.fp = s.fp", "u.fp = s.fp+1"),
    (SEMANTIC, "Accepted.sound", "flatten.length).eval m u", "flatten.length).eval m s"),
    (SEMANTIC, "Accepted.placed", "let g := layout.scope f.entry", "let g := layout.scope (f.entry+1)"),
    (SEMANTIC, "Accepted.placed", "g (layout.point f.entry) V ys", "g (layout.point (f.entry+1)) V ys"),
    (MEMO, "visit", "done.index = i ∧", "done.index = i+1 ∧"),
    (MEMO, "visit", "done.types = T ∧", "done.types = [] ∧"),
    (MEMO, "visit", "done.post = goal then", "done.post = .payload then"),
    (MEMO, "visit", "Subtree.mk i T goal (depth+1-w.remaining)", "Subtree.mk (i+1) T goal (depth+1-w.remaining)"),
    (PAYLOAD, "family", "[[x]]) .payload := by", "[[x]]) (.success []) := by"),
    (PAYLOAD, "flow", "n = 4 ∧ Returned m ⟨", "n = 5 ∧ Returned m ⟨"),
    (PAYLOAD, "flow", "element : m ptr.val = some x", "element : m (ptr.val+1) = some x"),
    (PAYLOAD, "flow", "eval m t = some [ptr,ptr+1]", "eval m t = some [ptr+1,ptr]"),
    (PAYLOAD, "all_returns", "Casm.Run m 5 s u", "Casm.Run m 4 s u"),
    (PAYLOAD, "trace", "ptr,ptr+1,0,x]", "ptr,ptr+2,0,x]"),
    (PAYLOAD, "execute", "ptr,ptr+1,0,x]", "ptr,ptr+1,0,x+1]"),
    (PAYLOAD, "Returned.owned", "b size s.fp other) ptr ptr x cap",
     "b size s.fp other) ptr ptr (x+1) cap"),
    (PAYLOAD, "execution", "h.report (fresh c) (some x) .payload",
     "h.report (fresh c) (some (x+1)) .payload"),
    (PAYLOAD, "word_exact", "n = 4 ∧ word = some x", "n = 4 ∧ word = some (x+1)"),
    (PAYLOAD, "word_exact", "n = 4 ∧ word = some x", "n = 3 ∧ word = some x"),
    (PAYLOAD, "allocated", "Appended old m (reserved b c.bytecode.size s.fp other) ptr ptr x",
     "Appended old m (reserved b c.bytecode.size s.fp other) ptr (ptr+1) x"),
    (PAYLOAD, "alias_possible", "size entry.fp other) ptr.val cap",
     "size (entry.fp+1) other) ptr.val cap"),
    (INVOCATIONS, "split_positions", "let start := 118 - 82", "let start := 119 - 82"),
    (INVOCATIONS, "split_positions", "start + first.rangeCells.length", "start + first.rangeCells.length - 1"),
    (INVOCATIONS, "split_positions", "⟨23, GuaranteeSource.Call.split 0", "⟨23, GuaranteeSource.Call.split 1"),
    (INVOCATIONS, "split_positions", "⟨29, GuaranteeSource.Call.zero 2", "⟨29, GuaranteeSource.Call.zero 1"),
    (INVOCATIONS, "split_positions", "⟨32, GuaranteeSource.Call.zero 9", "⟨31, GuaranteeSource.Call.zero 9"),
    (INVOCATIONS, "split_positions", "(ptr.val + shift)", "(ptr.val + shift + 1)"),
    (INVOCATIONS, "Complete.call_iff", ".filter (callsAt p)", ".filter (fun i => callsAt p (i+1))"),
    (INVOCATIONS, "Complete.invocation", "some (.invoked _ _ (some _)) => true", "some (.invoked _ _ _) => true"),
    (INVOCATIONS, "Complete.coordinates_exact", "e.index, (d.function (layout", "e.index+1, (d.function (layout"),
    (DIRECT_CALL, "Replayed.embedded", "w.preceding + (w.inner+2) + after", "w.preceding + (w.inner+1) + after"),
    (DIRECT_CALL, "Replayed.embedded", "RunS m live after w.resume t", "RunS m live after w.final t"),
    (DIRECT_CALL, "Replayed.effect", "w.before.ap+1) = some (Felt.ofNat' (w.before.pc", "w.before.ap+2) = some (Felt.ofNat' (w.before.pc"),
    (DIRECT_CALL, "Replayed.effect", "w.entry.fp = w.before.ap+2", "w.entry.fp = w.before.ap+1"),
    (DIRECT_CALL, "Replayed.effect", "w.resume.pc = 1 + pcOfCert cert (site+1)", "w.resume.pc = 1 + pcOfCert cert site"),
    (DIRECT_CALL, "Replayed.effect", "w.final = some outs.flatten ∧", "w.final = some args.flatten ∧"),
    (DIRECT_CALL, "Replayed.effect", "w.resume = some outs.flatten", "w.resume = some args.flatten"),
    (METERED, "Kind.scopes_exact", "[(10,.deferred), (11,.range_check)", "[(9,.deferred), (11,.range_check)"),
    (METERED, "Kind.scopes_exact", "(11,.range_check), (12,.range_check)",
     "(12,.range_check), (11,.range_check)"),
    (METERED, "Kind.scopes_exact", "(13,.range_check), (14,.range_check)",
     "(13,.range_check), (13,.range_check)"),
    (METERED, "Kind.scopes_exact", "| .field | .boolean | .bounded | .constants | .ap | .integers => []",
     "| .field | .boolean | .bounded | .constants | .ap | .integers => [(0,.external_system)]"),
    (OBLIGATIONS, "ProofScope.label_injective", '| .range_check => "range_check"',
     '| .range_check => "deferred"'),
    (OBLIGATIONS, "countScope_at", "(key, n + 1) :: xs", "(key, n + 2) :: xs"),
    (OBLIGATIONS, "ScopeUses.exact", "countScope row.2.label acc) []", "countScope row.2.label acc) [(\"deferred\",1)]"),
    (OBLIGATIONS, "ScopeUses.collect_at", "(atSite i).map (i, ·)", "(atSite i).map (i+1, ·)"),
    (OBLIGATIONS, "ScopeUses.collect_at", "pair.1 == i", "pair.1 == i+1"),
    (OBLIGATIONS, "ProofScope.static_only", "| .enumMatchZero => some .external_empty_enum",
     "| .enumMatchZero => some .range_check"),
    (OBL_KERNEL, "obligationsAt.range_iff", "fun comp => 0 < comp.rcUses.upper", "fun comp => 1 < comp.rcUses.upper"),
    # Per-path range-check counts. Claiming fewer cells than a path relies on
    # must break the refinement theorem of that libfunc.
    (SPLIT_FELT, "uint128sFromFeltImpl_sound", "(.test (tmp 0) 3 1)", "(.test (tmp 0) 2 1)"),
    (SPLIT_FELT, "uint128sFromFeltImpl_sound", "(.test (tmp 0) 3 1)", "(.test (tmp 0) 3 0)"),
    (SPLIT_FELT, "uint128sFromFeltImpl_sound", "(.test (tmp 0) 3 1)", "(.test (tmp 0) 1 3)"),
    (NARROW_FELT, "splitTwo_bound", "atPtr x rc (k+2),", "atPtr x rc (k+3),"),
    (NARROW_FELT, "narrow_bound", "if len = 2 ^ 128 then 1 else 2", "if len = 2 ^ 128 then 1 else 1"),
    (FIELD_CAST, "fieldDowncastImpl_sound", "(.test (tmp 0) 3 2)", "(.test (tmp 0) 3 1)"),
    (SIGNED_OVERFLOW, "signedOverflowImpl_sound", "(.test (tmp 1) 1 (signedChecks h))",
     "(.test (tmp 1) 0 (signedChecks h))"),
    (SIGNED_OVERFLOW, "downcastBothImpl_sound", "(.test (tmp 0) 1 2)", "(.test (tmp 0) 1 1)"),
    (CURVE_ROOT, "ecFromXImpl_sound", "(.test (tmp 6) 3 0)", "(.test (tmp 6) 2 0)"),
    (INVERSE, "inverseImpl_sound", "(.test (tmp 0) 9 7)", "(.test (tmp 0) 8 7)"),
    (INVERSE, "inverseImpl_sound", "(.test (tmp 0) 9 7)", "(.test (tmp 0) 9 6)"),
    (RC_EXITS, "usesOn_sound", "else max z nz", "else min z nz"),
    (RC_EXITS, "usesOn_sound", "if fs.contains (.test cell true) then z", "if fs.contains (.test cell true) then nz"),
    (RC_EXITS, "stuck_sound", "Felt.ofInt n != 0", "Felt.ofInt n == 0"),
    (RC_EXITS, "stepW_sound", ".test (toEntry d c) true :: fs", ".test (toEntry d c) false :: fs"),
    (RC_FLOW, "rcCarOk_step", "decide (k + usesOn fs c.rcUses ≤ k')", "decide (k ≤ k')"),
    # Helper calls: the target, the return word, the resumed ap and the exits.
    (RC_EXITS, "callW_sound", "decide (a.stop ≤ o + v.toNat)", "decide (0 ≤ o + v.toNat)"),
    (RC_EXITS, "callW_sound", "&& a.ret (o + v.toNat)", "&& a.ret (o + v.toNat + 1)"),
    (RC_EXITS, "walk_sound", "walk T code fuel (o + ins.size) (d + 2) fs", "walk T code fuel (o + ins.size) (d + 3) fs"),
    (RC_EXITS, "walk_sound", "T.all (fun a => decide (o < a.stop))", "T.all (fun a => decide (o ≤ a.stop))"),
    (RC_FLOW, "rcArea_loaded", "|| (R.tail && a == A.words.length)", "|| a == A.words.length"),
    (RC_FLOW, "rcArea_loaded", "(A.words.drop a).take retInstr.words.length == retInstr.words",
     "((A.words.drop a).take retInstr.words.length).length == retInstr.words.length"),
    (RC_FLOW, "rcArea_outside", "some ⟨A.pcOf A.n - A.pcOf i, fun k", "some ⟨0, fun k"),
    # The data-dependent advance of a dictionary squash.
    (RC_LOOP, "squash_pointer", "p.val + x.rc.2 + 2 ≤ r.val", "p.val + x.rc.2 + 3 ≤ r.val"),
    (RC_LOOP, "squashOf_code", "if code = x.push.emit 0 ++ Squash.body ∧",
     "if code.length = (x.push.emit 0 ++ Squash.body).length ∧"),
    (RC_LOOP, "groups_space", "stop u) : u.space ≤ u.steps", "stop u) : u.steps ≤ u.space"),
    (RC_LOOP, "trace_advance", "rc.val + 2 ≤ endRc.val ∧ endRc.val ≤ rc.val + u.space",
     "rc.val + 3 ≤ endRc.val ∧ endRc.val ≤ rc.val + u.space"),
    (RC_FLOW, "rcSquashOk_facts", "rcWindow c == 0 && R.car i == some x.rc",
     "rcWindow c == rcWindow c && R.car i == some x.rc"),
    (RC_FLOW, "rcSquashOk_facts", "rcWindow c == 0 && R.car i == some x.rc",
     "rcWindow c == 0 && (R.car i).isSome"),
    (RC_FLOW, "rcSquashOk_facts", "R.off t == none && R.car t == some squashOut",
     "rcOffOk (R.off i) (R.off t) 0 && R.car t == some squashOut"),
    (OBL_KERNEL, "obligationsAt.static", "(ProofScope.classify op).toList", "([] : List ProofScope)"),
    (OBL_KERNEL, "check_linked", "unless decide (r.uses = obligationsFor p c cert md r.envs) do",
     "unless decide (r.uses.length = (obligationsFor p c cert md r.envs).length) do"),
    # The segment verdict is evaluated late. Any other late verdict must break the link that
    # check_rc uses.
    (OBL_KERNEL, "check_linked", ".mk fun _ => rcSegmentB p c cert md r.envs r.rcTail", ".mk fun _ => true"),
    (OBL_KERNEL, "check_linked", ".mk fun _ => rcSegmentB p c cert md r.envs r.rcTail",
     ".mk fun _ => rcSegmentB p c cert md r.envs true"),
    (OBL_KERNEL, "check_return_shape", 'st.impl == "return" && st.branches.isEmpty', 'st.impl == "return"'),
    (CONSTANTS, "canonical", "Felt.ofNat' (PRIME - 11)", "Felt.ofNat' 11"),
    (CONSTANTS, "canonical", "Felt.ofNat' 0x89abcdef", "Felt.ofNat' 0x89abcdee"),
    (METERED, "policy_source", "| .constants => Constants.model version",
     "| .constants => { Constants.model version with admissible := fun _ => True }"),
    (METERED, "Kind.specification_iff", "| .constants => Constants.result",
     "| .constants => fun _ => [[0, 0]]"),
    (TRIM, "trimEndpoint", "0).val = endpoint then (0,[])", "0).val = endpoint then (1,[])"),
    (TRIM, "trimEndpoint", "outputs := [[], [scalar out]]", "outputs := [[scalar out], []]"),
    (TRIM, "trimMax16", ".carry (2^16-2)", ".carry (2^16-3)"),
    (TRIM, "trimMin16", ".positive 1 (2^16-1)", ".positive 2 (2^16-1)"),
    (TRIM, "decrement16", "0 - part (vs[1]?.getD [])", "0 + part (vs[1]?.getD [])"),
    (TRIM, "decrement16", "[scalar positive16, scalar", "[scalar belowMax16, scalar"),
    (TRIM, "positiveTo16", "coerce positive16 (.word 16)", "coerce positive16 (.word 8)"),
    (TRIM, "belowMaxTo16", "coerce belowMax16 (.word 16)", "coerce belowMax16 (.word 8)"),
    (OUTCOME_MATCH, "Flow.callOrdinary", "resume.run ((V.drop args).setAll xs values)",
     "resume.run ((V.drop args).setAll xs values.reverse)"),
    (OUTCOME_MATCH, "Flow.callOrdinary", "resume.says ((V.drop args).setAll xs values)",
     "resume.says ((V.drop args).setAll xs values.reverse)"),
    (OUTCOME_MATCH, "Flow.callOrdinary", "resume.run ((V.drop args)", "resume.run ((V.drop ps)"),
    (OUTCOME, "Post.Admit.length", "| .ordinary ts => ts.length", "| .ordinary _ => 2"),
    # General interval rules: each output range must contain every result.
    (INTERVAL, "Cell.span_iff", "| .nonzeroCarry hi _ => some ⟨0, hi, true⟩", "| .nonzeroCarry hi _ => some ⟨0, hi, false⟩"),
    (INTERVAL, "widen", "(fit : t.covers s.lo s.hi s.nonzero) : Rule", "(fit : t.covers s.lo (s.hi-1) s.nonzero) : Rule"),
    (INTERVAL, "trimSpan", "then (0, []) else (1, vs)", "then (1, vs) else (0, [])"),
    (INTERVAL, "SpanOp.bounds", "op.int s.hi t.lo, op.int s.hi t.hi]", "op.int s.hi t.lo]"),
    (INTERVAL, "splitSpan", "(if asInt x < k then 0 else 1", "(if asInt x ≤ k then 0 else 1"),
    (INTERVAL, "Span.narrows.keeps", "t.covers s.lo ((dst : Int) - 1)", "t.covers s.lo ((dst : Int) - 2)"),
    (INTERVAL, "narrowField", "else (1, [[p + Felt.ofNat' 3]])", "else (1, [[p + Felt.ofNat' 2]])"),
    (INTERVAL, "divisionRule", "r.covers 0 (t.hi - 1) false", "r.covers 0 (t.hi - 2) false"),
    # Free tokens and inverses.
    (INVERSE_RULES, "modInverse_some", "if 1 < n ∧ Nat.gcd a n = 1", "if 0 < n ∧ Nat.gcd a n = 1"),
    (INVERSE_RULES, "invertPair", "[digit r 0, digit r 1] :: List.replicate 8", "[digit r 1, digit r 0] :: List.replicate 8"),
    (INVERSE_RULES, "invertPair", "(1, [p + Felt.ofNat' 7]", "(1, [p + Felt.ofNat' 9]"),
    # Uninitialized locals: unreadable, of the declared width and overwritten by the value.
    (AUTOMATIC, "slot_blind", "| t => !t.cells.contains .hole", "| _ => true"),
    (AUTOMATIC, "allocSlot", "eval _ := (0, [List.replicate n 0])", "eval _ := (0, [List.replicate (n+1) 0])"),
    (AUTOMATIC, "fillSlot", "eval vs := (0, [vs[1]?.getD []])", "eval vs := (0, [vs[0]?.getD []])"),
    (AUTOMATIC, "Rule.step", "eval := r.eval\n  valid vs hv", "eval vs := (0, (r.eval vs).2)\n  valid vs hv"),
    # Recursion: a call must be smaller, and only withdrawn or prepaid gas is spare.
    (BOOK_CALLS, "Funded.spend", "(c.level = s.level ∧ (c.credit < a ∨ c.rank < s.rank))",
     "(c.level = s.level ∧ (c.credit ≤ a ∨ c.rank < s.rank))"),
    (BOOK_CALLS, "Funded.spend", "(pays : c.credit ≤ a)", "(pays : c.credit ≤ a + 1)"),
    (BOOK_CALLS, "Funded.spend", "some (a - c.credit) else none) := by", "some (a - c.credit + 1) else none) := by"),
    (BOOK_CALLS, "Funded.spend", "(same : g = s.gauge) (pays", "(same : g = g) (pays"),
    (BOOK_CALLS, "Funded.lower", "(level : c.level < s.level)", "(level : c.level ≤ s.level)"),
    (BOOK_CALLS, "Funded.lower", "(credit : c.credit = 0)", "(credit : c.credit ≤ 1)"),
    (BOOK_CALLS, "Moves.withdraw", ".spare b₀ (a+k) ::", ".spare b₀ (a+k+1) ::"),
    (BOOK_CALLS, "Moves.withdraw", "else .spare b₁ a ::", "else .spare b₁ (a+k) ::"),
    (BOOK_CALLS, "Body.redeposit", "(pays : k ≤ a)", "(pays : k ≤ a + 1)"),
    (BOOK_CALLS, "Sig.enter", "| some x => [.spare x s.credit]", "| some x => [.spare x (s.credit + 1)]"),
    (BOOK_CALLS, "Bodies.cons", "body.run F (Env.ofList s.params vs)", "body.run F (Env.ofList s.params vs.reverse)"),
    (BOOK, "ends_errorCells", "(part v (v.length - 2), part v (v.length - 1))", "(part v (v.length - 1), part v (v.length - 1))"),
    (BOOK, "Handles.append", "⟨id,none⟩ ⟨id,none⟩ e.cells.length", "⟨id,none⟩ ⟨id,none⟩ 0"),
    (BOOK_MOVES, "Moves.lower", "b₁ : Nat} {d : Felt}\n    (h : .spare x a ∈ fs) (hd : .value c [d] ∈ fs) :",
     "b₁ : Nat} {d : Felt}\n    (h : .spare x a ∈ fs) (hd : .value x [d] ∈ fs) :"),
    (BOOK_MOVES, "Moves.raise", "(fit : limit ≤ top + 1)", "(fit : limit ≤ top + 2)"),
    (BOOK_MOVES, "Moves.lowerInterval", "(enough : d.val ≤ lo)", "(enough : d.val ≤ lo + 1)"),
    (BOOK_MOVES, "Moves.raiseInterval", "(enough : hi + d.val ≤ top)", "(enough : hi ≤ top)"),
    (SAFE, "Shape.covers_valid", "decide (b ≤ a)", "decide (a ≤ b)"),
    (SAFE, "Shape.free_valid", "| .field | .rc | .handle _ | .hole => true", "| .field | .rc | .handle _ | .hole | .bit => true"),
    (SAFE, "passes_valid", "decide (c + d ≤ a)", "decide (c ≤ a)"),
    (SAFE, "keeps_le", "| .gas a => decide (d ≤ a)", "| .gas a => decide (a ≤ d)"),
    (SAFE, "lift_valid", "| .gas a => .gas (a + d)", "| .gas a => .gas (a + d + 1)"),
    (SAFE_RULES, "withdraw", "[[.cells 1, .gas (a + k)], [.cells 1, .gas a]]", "[[.cells 1, .gas (a + k)], [.cells 1, .gas (a + k)]]"),
    (SAFE_RULES, "popFront", "[[2, 1], if consume then [] else [2]]", "[if consume then [] else [2], [2, 1]]"),
    (SAFE_RULES, "length", "arrayLength k) := counted _ [2] [[1]]", "arrayLength k) := counted _ [2] [[2]]"),
    (SAFE_RULES, "unboxed", "counted _ [1] [[k]]", "counted _ [1] [[k + 1]]"),
    (SAFE_RULES, "squash", "[[1, 1, 1, 2]]", "[[1, 1, 1, 1]]"),
    (SAFE_RULES, "choose", "|| k == j", "|| true"),
    (SAFE_RULES, "two_selects", "size [a, b] := by", "size [b, a] := by"),
    (SAFE_RULES, "Shape.accepts_valid", "s == k && q == pad &&", "s == k &&"),
    (SAFE_RULES, "indexes_small", "decide (hi < count)", "decide (hi ≤ count)"),
    (OUTCOME_MATCH, "FailurePath.dropSaved", "(fun _ => dropValue) [z]", "(fun _ => dropValue) [bad]"),
    (OUTCOME_MATCH, "ResultMatch.success", "[(i+1,[good]),(j,[bad])]", "[(i+1,[bad]),(j,[good])]"),
    (OUTCOME_MATCH, "ResultMatch.failure", "(fun _ => enumMatch2 (max w 2) w 2)", "(fun _ => enumMatch2 (max w 2) w 1)"),
    (OUTCOME_MATCH, "FailurePath.wrap", "Total P H i (V.set bad [p,p+1])", "Total P H i (V.set bad [p,p+2])"),
    (OUTCOME_MATCH, "Flow.matchResult", "dataCells := raw.tail.drop (2-data.cells.length)", "dataCells := raw.tail.drop 0"),
    (OUTCOME_MATCH, "Flow.matchResult", "success.run ((afterMatch V args r x [q]).set good",
     "success.run ((afterMatch V args r x [q+1]).set good"),
    (OUTCOME_MATCH, "Flow.matchResult", "| .failure _ _ => callee.says (Env.ofList ps ((V.get args).getD []))",
     "| .failure _ _ => 0"),
    (OUTCOME_MATCH, "Flow.matchResult", "success.says ((afterMatch V args r x [q])",
     "success.says ((afterMatch V args r x [q+1])"),
    (OUTCOME_MATCH, "Flow.matchResult", ".failure rc _ => .failure rc", ".failure rc _ => .failure (some 0)"),
    (OUTCOME_MATCH, "Flow.matchResult", ".failure rc (result.cells.length-2)", ".failure rc (data.cells.length-2)"),
    (OUTCOME, "Family.success", "| .success values => values", "| .success values => values.reverse"),
    (OUTCOME, "Family.multiple", "| .payload => [[p,p+1]]", "| .payload => [[0,1]]"),
    # The allocator is polymorphic in the outcome now. The concrete one-word
    # shape is discharged where MakePayload instantiates the allocator.
    (OUTCOME, "MakePayload.family", "| .payload => [[p,p+1]]", "| .payload => [[p,p+2]]"),
    (OUTCOME, "Family.allocate", "((V.drop []).set x [p,p]) (out.render p)",
     "((V.drop []).set x [p,p]) (out.render 0)"),
    (OUTCOME, "Wrap.total", "[1 :: (List.replicate n 0", "[0 :: (List.replicate n 0"),
    (OUTCOME, "Wrap.total", "List.replicate n 0 ++ [p,p+1]", "List.replicate n 1 ++ [p,p+1]"),
    (OUTCOME, "Wrap.total", "rc.toList.map (fun x => [x])", "rc.toList.map (fun x => [x+1])"),
    (METERED, "policy_source", "| .guarantees => GuaranteeProof.model version",
     "| .guarantees => { GuaranteeProof.model version with admissible := fun _ => True }"),
    (METERED, "policy_source", "| .bounded => FiniteTranslation.model FiniteSource.bounded",
     "| .bounded => { FiniteTranslation.model FiniteSource.bounded with admissible := fun _ => True }"),
    (METERED, "distinct", "| .field => CompiledField.Case.args", "| .field => fun _ => []"),
    (METERED, "policy_abi", "| .boolean => FiniteTranslation.args FiniteSource.boolean",
     "| .boolean => fun _ => [[0], [0]]"),
    (METERED, "Kind.specification_iff", "| .guarantees => GuaranteeProof.result",
     "| .guarantees => fun i => (GuaranteeProof.result i).drop 1"),
    (METERED, "Kind.specification_iff", "| .field => CompiledField.answer",
     "| .field => fun _ => [[0, 0, 0]]"),
    (WIDE, "boundedAddition", "0 + part (vs[1]?.getD []) 0", "0 + part (vs.headD []) 0"),
    (WIDE, "trimMaximum", "0).val = 2^128-1 then (0,[])", "0).val = 2^128-2 then (0,[])"),
    (WIDE, "trimMaximum", "then (0,[]) else (1,vs)", "then (1,vs) else (0,[])"),
    (WIDE, "incrementCarry", "boundedAddition (.carry a ha) (.positive 1 1",
     "boundedAddition (.carry a ha) (.positive 1 2"),
    (WIDE, "pair_eq", "n / (2^128)^j", "n / (2^128)^(j+1)"),
    (WIDE, "quad_eq", "n / (2^128)^j", "n / (2^128)^(min j 2)"),
    (WIDE, "token_valid", "[a, b, hi a b, lo a b]", "[a, b, lo a b, hi a b]"),
    (WIDE, "produceProduct", "[[hi a b], [lo a b], token a b]", "[[lo a b], [hi a b], token a b]"),
    (WIDE, "consumeProduct", "Felt.ofNat' 9", "Felt.ofNat' 8"),
    (WIDE, "divideIntervals", "0 + 3],[Felt.ofNat' (x / y)", "0 + 2],[Felt.ofNat' (x / y)"),
    (WIDE, "divideIntervals", "Felt.ofNat' (x / y)", "Felt.ofNat' (x / (y+1))"),
    (WIDE, "divideIntervals", "Felt.ofNat' (x % y)", "Felt.ofNat' (x % (y+1))"),
    (WIDE, "divideBytes", "(.positive 256 256", "(.positive 255 256"),
    (WIDE, "divideBytes", "255 255 (by decide)", "254 255 (by decide)"),
    (WIDE, "carryToByte", "coerce (.carry 255", "coerce (.carry 256"),
    (STEPS, "Payload.family", "(.call maker [0] [0] [1])", "(.call maker [0] [1] [1])"),
    (STEPS, "terminal", "[(r,[q])] (.failure (some q) 0)", "[(r,[q])] (.failure (some q) 1)"),
    (STEP_CHECK, "agreement_of_family", "args = .ok expected", "args = .ok .payload"),
    (VARIANT, "variant_iff", "v = [5,0,x]", "v = [5,1,x]"),
    (VARIANT, "variant_iff", "v = [1,0,0] := by", "v = [0,0,0] := by"),
    (VARIANT, "second", "[3 :: vs.headD []]", "[5 :: vs.headD []]"),
    (VARIANT, "choose", "(1, [[part arg 1, part arg 2]])", "(1, [[part arg 2, part arg 1]])"),
    (AREA, "overflow_iff", "if measure s < 2^32", "if measure s ≤ 2^32"),
    (AREA, "Body.family", ".square x => x.val * x.val", ".square x => x.val + x.val"),
    (AREA, "Product.family", ".rect x y => x.val * y.val", ".rect x y => y.val * y.val"),
    (AREA, "Product.family", "if checks s = 0 then q else q+1", "if checks s = 0 then q else q+2"),
    (AREA, "Product.family", "(fun _ => downcast (2^64) (2^32))", "(fun _ => downcast (2^64) (2^31))"),
    (AREA, "Success.family", "Next P (i+1) (enumInit 0 1)", "Next P (i+1) (enumInit 0 0)"),
    (AREA, "Body.family", "[(1,[2]),(15,[3]),(33,[4])]", "[(1,[2]),(33,[4]),(15,[3])]"),
    (AREA, "Body.family", "Next P 35 (felt252Const 0)", "Next P 35 (felt252Const 1)"),
    (AREA_CHECK, "dispatchAt", "(.enumV2 false [1,2,0]", "(.enumV2 false [2,1,0]"),
    (AREA_CHECK, "productAt", "(.wideMul (2^32))", "(.wideMul (2^31))"),
    (AREA_CHECK, "bodyAt", "direct p md 28 105", "direct p md 28 109"),
    (AREA_CHECK, "Source.evaluation_iff", "o = result q shape := by", "o = result q .empty := by"),
    (AREA_CHECK, "Source.installed", "w.results = (result q shape).render w.pointer",
     "w.results = (result q shape).render (w.pointer+1)"),
    (AREA_CHECK, "Source.installed", "(stackRef 4).eval (Automatic.memoryAt w.image)",
     "(stackRef 3).eval (Automatic.memoryAt w.image)"),
    (POINT, "magnitude_bound", "x.natAbs < 2^63 := by omega", "x.natAbs < 2^63-1 := by omega"),
    (POINT, "distance_bound", "≤ 2^64 - 2 := by", "≤ 2^64 - 3 := by"),
    (POINT, "success_iff", "(5,some (x.natAbs + y.natAbs))", "(5,some (x.natAbs + x.natAbs))"),
    (POINT, "panic_iff", "then (1,none)", "then (3,none)"),
    (POINT, "First.family", "[[rc],[Felt.ofInt x,Felt.ofInt y]]", "[[rc],[Felt.ofInt y,Felt.ofInt x]]"),
    (POINT, "First.family", "Next P 1 (felt252Const 0)", "Next P 1 (felt252Const 1)"),
    (POINT, "First.family", "nothing) [] [(55,[])])", "nothing) [] [(92,[])])"),
    (POINT, "Second.family", "Next P 61 (felt252Const (-1))", "Next P 61 (felt252Const 1)"),
    (POINT, "Sum.family", "(2^64)) [33,15,34]", "(2^64)) [33,15,15]"),
    (POINT, "Sum.family", "Next P 71 (enumInit 0 0)", "Next P 71 (enumInit 1 0)"),
    (POINT, "no_empty", "some n => .success [[q],[0,0,", "some n => .success [[q],[0,1,"),
    (POINT, "panic_pointer", "none => .failure (some q) 0", "none => .failure (some (q+1)) 0"),
    (POINT_CHECK, "firstAt", "(.downcastNonnegative (2^64))", "(.downcastNonnegative (2^63))"),
    (POINT_CHECK, "bodyAt", "direct p md 55 157", "direct p md 55 161"),
    (POINT_CHECK, "Source.evaluation_iff", "o = result q x y", "o = result q y x"),
    (POINT_CHECK, "Source.machine", "(stackRef 4).eval mem t", "(stackRef 3).eval mem t"),
    (POINT_CHECK, "Source.realized", "payload image t ptr (result", "payload image t (ptr+1) (result"),
    (MIX_BODY, "operand_exact", "(i.val : Int) - 128", "(i.val : Int) - 127"),
    (MIX_BODY, "success_iff", "let d := a-b", "let d := b-a"),
    (MIX_BODY, "panic_iff", "if d = -128 then (3,none)", "if d = -127 then (3,none)"),
    (MIX_BODY, "success_iff", "some ((-d)/2)", "some ((-d)/3)"),
    (MIX_BODY, "checks_iff", "then (1,none)", "then (2,none)"),
    (MIX_BODY, "checks_iff", "else (4,none)", "else (5,none)"),
    (MIX_BODY, "Body.family", "rc + Felt.ofNat' steps", "rc + Felt.ofNat' (steps+1)"),
    (MIX_BODY, "Body.family", "none => .failure (some q) 0", "none => .failure (some q) 1"),
    (MIX_BODY, "Body.family", "signedOverflow true 128) [0,1,2]", "signedOverflow false 128) [0,1,2]"),
    (MIX_BODY, "Compare.family", "intDiff 256) [3,10,9]", "intDiff 256) [3,9,10]"),
    (MIX_BODY, "Double.family", "Next P 8 (felt252Const 2)", "Next P 8 (felt252Const 3)"),
    (MIX_BODY, "Double.family", "Finish P 13 17 18 20 21", "Finish P 13 18 17 20 21"),
    (MIX_BODY, "Negate.family", "Next P 34 (felt252Const (-1))", "Next P 34 (felt252Const 1)"),
    (MIX_BODY, "Negate.family", "(58,[33,34])", "(40,[33,34])"),
    (MIX_BODY, "Halve.family", "Next P 60 (felt252Const 2)", "Next P 60 (felt252Const 1)"),
    (MIX_BODY, "Halve.family", "Next P 63 passthrough [50]", "Next P 63 passthrough [51]"),
    (MIX_BODY, "Panic.family", "Wrap P (i+1) x y 0", "Wrap P (i+1) x y 1"),
    (MIX_CHECK, "bodyAt", "(.signedOverflow true 128 target)", "(.signedOverflow false 128 target)"),
    (MIX_CHECK, "panicAt", "direct p md i fault.entry", "direct p md i 135"),
    (MIX_CHECK, "Source.evaluation_iff", "o = result q (operand i) (operand j)",
     "o = result q (operand j) (operand i)"),
    (MIX_CHECK, "Source.machine", "(stackRef 4).eval mem t", "(stackRef 3).eval mem t"),
    (MIX_CHECK, "Source.realized", "payload image t ptr (result", "payload image t (ptr+1) (result"),
    (SIGNED, "nonpositiveSigned", "asInt x = nonpositiveInt x", "asInt x = nonpositiveInt x + 1"),
    (SIGNED, "trimSigned", "then (0,[]) else (1,vs)", "then (1,vs) else (0,[])"),
    (SIGNED, "trimSigned", "0 = Felt.ofInt (-signedBound bits) then", "0 = Felt.ofInt (1-signedBound bits) then"),
    (SIGNED, "minusOneProduct", "x * y = Felt.ofInt (-(asInt x))", "x * y = Felt.ofInt (asInt x)"),
    (SIGNED, "multiplyMinusOne", "0 * part (vs[1]?.getD []) 0", "0 * part (vs.headD []) 0"),
    (SIGNED, "splitSigned", "if asInt x < 0 then 0 else 1", "if asInt x ≤ 0 then 0 else 1"),
    (SIGNED, "splitSigned", "else 1, [[p+1],[x]]", "else 1, [[p+2],[x]]"),
    (SIGNED, "narrowSigned8", "if -128 ≤ asInt x", "if -128 < asInt x"),
    (SIGNED, "narrowSigned8", "asInt x < 128 then", "asInt x ≤ 128 then"),
    (SIGNED, "narrowSigned8", "Felt.ofNat' 2],[x]", "Felt.ofNat' 1],[x]"),
    (SIGNED, "narrowSigned8", "else ⟨1,[[p+1]]⟩", "else ⟨1,[[p+1],[x]]⟩"),
    (SIGNED, "negateNegative", "multiplyMinusOne (signedNegative bits fit) (signedMagnitude bits fit)",
     "multiplyMinusOne (signedNegative bits fit) (signedNonnegative bits fit)"),
    (SIGNED, "restoreCarry", "0 < cap ∧ (cap : Int) < signedBound bits", "0 < cap ∧ (cap : Int) ≤ signedBound bits"),
    (SIGNED, "restoreNegative", "0 < cap ∧ (cap : Int) ≤ signedBound bits",
     "0 < cap ∧ (cap : Int) ≤ signedBound bits + 1"),
    (SIGNED, "negateCarry", "multiplyMinusOne (.carry cap (by omega))",
     "multiplyMinusOne (.carry (cap+1) (by omega))"),
    (SIGNED, "narrowCarry", "downcast (2^128) (cap+1)", "downcast (2^128) cap"),
    (SIGNED, "narrowCarry", "(.carry cap fit) (cap+1) 1 1", "(.carry cap fit) cap 1 1"),
    (SIGNED, "narrowCarry", "(.carry cap fit) (cap+1) 1 1", "(.carry cap fit) (cap+1) 2 1"),
    (SIGNED, "narrowCarry", "(.carry cap fit) (cap+1) 1 1", "(.carry cap fit) (cap+1) 1 2"),
    (SIGNED, "divide8", "128 input divisor8 q 126", "128 input nonnegative8 q 126"),
    (SIGNED, "divide8", "128 input divisor8 q 126", "128 input divisor8 q 125"),
    (SIGNED, "divideMagnitude8", "divide8 magnitude8 128", "divide8 nonnegative8 128"),
    (SIGNED, "divideNonnegative8", "divide8 nonnegative8 127", "divide8 magnitude8 127"),
    (SIGNED, "narrowSignedToWord", "signedBound src ≤ ((2^dst : Nat) : Int)",
     "signedBound src ≤ ((2^dst : Nat) : Int) + 1"),
    (SIGNED, "narrowSignedToWord", "if 0 ≤ asInt x then", "if 0 < asInt x then"),
    (SIGNED, "narrowSignedToWord", "then ⟨0, [[p+1],[x]]", "then ⟨0, [[p+2],[x]]"),
    (SIGNED, "narrowSignedToWord", "then ⟨0, [[p+1],[x]]", "then ⟨0, [[p+1],[0]]"),
    (SIGNED, "narrowSignedToWord", "else ⟨1, [[p+1]]⟩", "else ⟨1, [[p+1],[x]]⟩"),
    (SIGNED, "narrowSignedToWord", "else ⟨1, [[p+1]]⟩", "else ⟨1, [[p]]⟩"),
    (BYTE, "Answers.record", "heap p [x,y] [a,z,b]", "heap p [x,y] [z,a,b]"),
    (BYTE, "Body.invoke", ".call entry [0,1,2] [0,2,3]", ".call entry [0,1,2] [0,3,2]"),
    (BYTE, "Body.success", "Stage P (i+10) 1 9 10 13 14 15 16", "Stage P (i+10) 1 9 10 13 15 14 16"),
    (BYTE, "Body.success", "Stage P (i+14) 13 15 11", "Stage P (i+14) 13 15 12"),
    (BYTE, "Body.success", "Stage P (i+18) 17 19 12", "Stage P (i+18) 13 19 12"),
    (BYTE, "Body.success", "ys = [[r],[p+5+5+5],[0,0,w]]", "ys = [[r],[p+5+5+4],[0,0,w]]"),
    (BYTE, "lift_unique", "2^15 ≤ ptr.val)\n    (step", "0 ≤ ptr.val)\n    (step"),
    (BYTE, "pin_at", "(outputs : heap.Cells (ptr.val + 2)", "(outputs : heap.Cells (ptr.val + 1)"),
    (BYTE, "three_of_cells", "(data : heap.Cells ptr.val (records a b c d))",
     "(data : heap.Cells ptr.val (records a c b d))"),
    (BYTE, "total_records", "ptr.val + 15 ≤ i → h i = background i", "ptr.val + 14 ≤ i → h i = background i"),
    (BYTE, "Body.failure", "Next P (i+30) identity [1] [1]", "Next P (i+30) identity [4] [1]"),
    (BYTE, "Body.answers", "2, ys => ∃ q : Felt, ys = [[r],[p],[1,q,q+1]]",
     "2, ys => ∃ q : Felt, ys = [[r],[p],[1,q,q+2]]"),
    (BYTE, "Three.exact", "Pinned heap (ptr+5+5)", "Pinned heap (ptr+5+4)"),
    (BYTE, "realizable", "let y := lane x c", "let y := lane x b"),
    (WIDE, "pairLaw", "Felt.ofNat' 6", "Felt.ofNat' 5"),
    (WIDE, "pairLaw", "token (digit q 0) d", "token (digit q 1) d"),
    (WIDE, "pairLaw", "pairAnswer p (part y 0)", "pairAnswer p (part y 1)"),
    (WIDE, "pairLaw", "(numerator / denominator)", "(numerator / (denominator + 1))"),
    (WIDE, "pairLaw", "(numerator % denominator)", "(numerator % (denominator + 1))"),
    (WIDE, "pairLaw", "wideValue (part x 0) (part x 1)", "wideValue (part x 1) (part x 0)"),
    (WIDE, "pairLaw", "[digit q 0, digit q 1], [digit r", "[digit q 1, digit q 0], [digit r"),
    (WIDE, "quadLaw", "Felt.ofNat' 12", "Felt.ofNat' 11"),
    (WIDE, "quadLaw", "token b e, token c d", "token b e, token c e"),
    (WIDE, "quadLaw", "(n / m) (n % m)", "(n / m) (n % (m+1))"),
    (WIDE, "zeroPair", "if vs = [[0,0]] then", "if vs = [[0,1]] then"),
    (WIDE, "zeroPair", "then (0,[]) else (1, vs)", "then (1,[]) else (0, vs)"),
    (WIDE, "zeroPair", "else (1, vs)", "else (1, [[0,0]])"),
    (WIDE, "zeroPair", "outputs := [[], [.divisor256 divisor]]", "outputs := [[.divisor256 divisor], []]"),
    (WIDE, "zeroPair_exact", "if wideValue lo hi = 0 then", "if wideValue hi hi = 0 then"),
    (WIDE, "zeroPair_exact", "if wideValue lo hi = 0 then", "if wideValue lo lo = 0 then"),
    (WIDE, "zeroPair_exact", "else (1,[[lo,hi]]) := by", "else (1,[[hi,lo]]) := by"),
    (WIDE, "rootPair", "Felt.ofNat' 7", "Felt.ofNat' 6"),
    (WIDE, "rootPair", "wideValue (part v 0) (part v 1)", "wideValue (part v 1) (part v 0)"),
    (CALLER, "runs", "SplitLaw.readCells mem (rc + 8)", "SplitLaw.readCells mem (rc + 7)"),
    (CALLER, "runs", "(n := sample.val)", "(n := sample.val + 1)"),
    (CALLER, "runs", "(n := 0) (k := -37)", "(n := 1) (k := -37)"),
    (CALLER, "runs", "(k := -33)", "(k := -34)"),
    (CALLER, "runs", "(k := -37)", "(k := -38)"),
    (CALLER, "Program.distinct", "(List.range 9).all", "(List.range 8).all"),
    (CALLER, "runs", "(← SplitLaw.readCells mem rc) ++ (← SplitLaw.readCells mem (rc + 8))",
     "(← SplitLaw.readCells mem (rc + 8)) ++ (← SplitLaw.readCells mem rc)"),
    (CALLER, "runs", "(v := .deref ⟨.fp,-3⟩)", "(v := .deref ⟨.fp,-4⟩)"),
    (LAW, "limbs_iff", "n / 2^64 % 2^32", "n / 2^63 % 2^32"),
    (LAW, "verified", "[a, a + (2^128 - 2^32)]", "[a + (2^128 - 2^32), a]"),
    (LAW, "verified", "[a, a + (2^128 - 2^32)]", "[a, a + (2^128 - 2^32 + 1)]"),
    (LAW, "verified", "(List.range 8).mapM", "(List.range 7).mapM"),
    (LAW, "pair", "ranges : RcValid mem rc 8) (qs", "ranges : RcValid mem rc 7) (qs"),
    (LAW, "body_image", "pointer (.imm 8)", "pointer (.imm 9)"),
    (LAW, "first_image", "pointer (2*j+1)", "pointer (2*j)"),
    (LAW, "toReturn", "mem t = some [rc + 8]", "mem t = some [rc + 7]"),
    (LAW, "toReturn", "Run mem 20 s t", "Run mem 19 s t"),
    (LAW, "toReturn", "t.pc = s.pc + 29", "t.pc = s.pc + 30"),
    (SPLIT, "packed_eq", "x.val / 2^(32*j)", "x.val / 2^(31*j)"),
    (SPLIT, "unpack", "290341444919459839, 3,", "290341444919459839, 4,"),
    (SPLIT, "trace", "z.d + bias, 90]", "z.d + bias, 89]"),
    (SPLIT, "ret", "[82, z.packed, 82, 82,", "[82, z.packed, 82, 83,"),
    (SPLIT, "range_cells", "fun a : Fin 90", "fun a : Fin 89"),
    (GUARANTEES, "signed_iff", "(i.val : Int) - 5", "(i.val : Int) - 6"),
    (GUARANTEES, "caller", "if x = 0 then 1000", "if x = 0 then 999"),
    (GUARANTEES, "caller", "def sample : Word := 0x0123456789abcdef0011223344556677",
     "def sample : Word := 0x0123456789abcdef0011223344556676"),
    (GUARANTEES, "digits_iff", "2^(32*j) % 2^32", "2^(32*j) % 2^33"),
    (GUARANTEES, "digits_iff", "b * 2^32 + c * 2^64", "c * 2^32 + b * 2^64"),
    (GUARANTEES, "digits_iff", "a < 2^32 ∧ b", "a ≤ 2^32 ∧ b"),
    (GUARANTEES, "fits", "2^32) < 2^128) ↔ n", "2^32) ≤ 2^128) ↔ n"),
    (GUARANTEES, "range-cell", "[n, n + (2^128 - 2^32)]", "[n, n + (2^128 - 2^33)]"),
    (GUARANTEES, "caller-order", "| .caller => checks sample ++ checks 0", "| .caller => checks 0 ++ checks sample"),
    (GUARANTEES, "release-attribute", 'let allow := "#[allow(extern_outside_corelib)]\\n"', 'let allow := ""'),
    (FINITE, "Spec.complete", "none :: s.inputs.map some", "s.inputs.map some"),
    (FINITE, "boolean", "(true, false), (true, true)]", "(true, false), (true, false)]"),
    (FINITE, "bounded", "inputs := List.finRange 42", "inputs := (List.finRange 42).drop 1"),
    (FINITE, "boolean", "[ab.1.toNat, ab.2.toNat]", "[ab.1.toNat, ab.1.toNat]"),
    (FINITE, "bool-order", "[ab.1.toNat, ab.2.toNat]", "[ab.2.toNat, ab.1.toNat]"),
    (FINITE, "table", "(a && b).toNat", "(a || b).toNat"),
    (FINITE, "table", "(xor a b).toNat", "(a && b).toNat"),
    (FINITE, "bool-caller", "mix false true ++ mix true true", "mix true true ++ mix false true"),
    (FINITE, "bounded-caller", "| none => [17]", "| none => [18]"),
    (FINITE, "bounded-input", "encode i := [(positive i).val]", "encode i := [i.val]"),
    (FINITE, "bounded-output", "| some i => [(positive i).val]", "| some i => [i.val]"),
    (FINITE, "release-attribute", 'let allow := "#[allow(extern_outside_corelib)]\\n"', 'let allow := ""'),
    (MIX, "literal_normal", "if r = 0 then none", "if raw = 0 then none"),
    (MIX, "literal_normal", "else some (Felt.ofNat' r)", "else some (Felt.ofNat' (r + 1))"),
    (MIX, "eval_eq", "(residue .mul a b) a) b", "(residue .mul a b) b) b"),
    (MIX, "eval_eq", "(divide c 7).map fun d", "(divide c 8).map fun d"),
    (MIX, "eval_eq", "(residue .mul d 7) c) d", "(residue .mul d 7) d) c"),
    (MIX, "caller_inputs", "Nat × Nat := (1234567, 89)", "Nat × Nat := (1234567, 90)"),
    (MIX, "quotient_iff", "q * 7 % PRIME =", "q * 8 % PRIME ="),
    (MIX, "quotient_iff", "= (a * b + a + PRIME - b) % PRIME", "= (a * b + b + PRIME - b) % PRIME"),
    (MIX, "unit", "(6 * PRIME + 1) / 7", "(5 * PRIME + 1) / 7"),
    (MIX, "meaning_eq", "[[0, 0, quotient w.pair.1 w.pair.2]]", "[[0, 0, w.pair.1]]"),
    (MIX, "body", "push 0, push 0", "push 1, push 0"),
    (MIX, "body", "push 0, push 0", "push 0, push 1"),
    (MIX, "body", ".binOp .mul next (.imm 7)", ".binOp .mul next (.imm 8)"),
    (MIX, "trace", "callInstr (-18)", "callInstr (-17)"),
    (MIX, "trace", "push 1234567", "push 1234568"),
    (MIX, "trace", "[37, 37, a, b, 24, 21]", "[37, 37, a, b, 25, 21]"),
    (MIX, "body", "[37, 37, a, b, 24, 21]", "[37, 37, a, b, 24, 20]"),
    (MIX, "body", "[a, b, 35, 35]", "[a, b, 35, 36]"),
    (MIX, "trace", "| .caller => 13", "| .caller => 12"),
    (ADDITION, "source", "x.overflowing_add(y) }", "x.overflowing_sub(y) }"),
    (ADDITION, "carry", "if r.overflow then 1 else 0", "if r.overflow then 0 else 1"),
    (ADDITION, "pointer", "[[129],", "[[128],"),
    (MACHINE, "overflow", "smallAddCode n r 0 a b 18", "smallAddCode n r 0 a b 17"),
    (MACHINE, "overflow", "u128AddCode r 0 a b 17", "u128AddCode r 0 a b 16"),
    (MACHINE, "ordinary", "tail (-3) 0", "tail (-2) 0"),
    (MACHINE, "overflow", "tail (-2) 1", "tail (-2) 0"),
    (MACHINE, "overflow", "if carry then [0, x + y, z]", "if carry then [1, x + y, z]"),
    (MACHINE, "ordinary", ":= z + Felt.ofInt (2^128 - (n : Int))", ":= z + Felt.ofInt (2^128 + (n : Int))"),
    (MACHINE, "completeFrame", "Felt.ofNat' ((x.val + y.val) % n), if",
     "Felt.ofNat' ((x.val + y.val) % (n+1)), if"),
    (MACHINE, "image_eq", "fun a : Fin 129", "fun a : Fin 128"),
    (MACHINE, "path", "c.rcUses = 1", "c.rcUses = 2"),
    (MACHINE, "ret", "let saved := Felt.ofNat' (size wide + 12)", "let saved := Felt.ofNat' (size wide + 13)"),
    (CORE, "profile-222", "| .cairo222 => false", "| .cairo222 => true"),
    (CORE, "default-ne", "declared && !callNe", "declared || callNe"),
    (CORE, "Comparison.core_correct", "invert x.callNe (invert", "invert (!x.callNe) (invert"),
    (CORE, "Comparison.core_correct", "if x.bodyNe == x.callNe", "if x.bodyNe != x.callNe"),
    (CORE, "Expr.fold_correct", ":= .flag e.eval", ":= .flag (!e.eval)"),
    (CORE, "Expr.simulation", ".bit (x == y)", ".bit (x != y)"),
    (READER, "projection", "x, y, d.lhs, d.rhs", "x, y, d.lhs, d.lhs"),
    (READER, "unused-initializer", "⟨(vars.map Prod.snd).reverse, outputs⟩", "⟨[], outputs⟩"),
    (READER, "operator", 'if ← eat "!=" then return true', 'if ← eat "!=" then return false'),
    (READER, "trailing-input", "(← get).isEmpty && outputs", "true && outputs"),
    (POLICY, "Policy.sound", "decide (candidate = p.result)", "decide (candidate = reference)"),
    (POLICY, "Policy.strict_iff", "| .strict => decide (reference = p.result)", "| .strict => true"),
    (POLICY, "repriced", "| .repriced => false", "| .repriced => true"),
    (PRICE, "withdrawal", "amount i == max gap 0", "amount i >= max gap 0"),
    (PRICE, "redeposit", "=> -(amount e.1)", "=> amount e.1"),
    (PRICE, "coupon", "then -(w i + c)", "then w i + c"),
    (TRANSLATION, "abi-tag", "if b then 1 else 0", "if b then 0 else 1"),
]

PROOFS = {
          "justified_exact", "split_spec", "refused", "valuation_split", "Key.valid", "diff_small", "answer_option",
          "reuse_sound", "holds_test", "compare_sound", "checked_sound", "convert_sound", "sym_sound", "cell_eval",
          "paths_sound", "entails", "recheck", "chosen_some", "classify_closed", "typed_domains",
          "Pinned.registered", "indexed", "loop", "Log.closes", "Log.validated", "dict_refused",
          "accessCells_complete", "append_stores", "Chained.lt", "provB_sound", "twice_reflect", "dict_contracts",
          "sierra_level", "trace_steps", "completes_iff", "casm_level", "fixed_possible", "cells_iff",
          "accepts_iff", "legal_iff", "direct_iff",
          "atMost_trans", "Finishes.shows", "shows_finishes", "blur_iff", "pace_step", "pace_pos",
          "settled_blurred", "blurred_exactly",
          "Preserves.target", "Preserves.honest_iff", "Preserves.possible_iff", "Preserves.map",
          "gas_kept", "short_reason", "no_garbled", "exact_count", "at_most", "partial_memory",
          "no_rules", "no_room", "rule_checks", "rule_bounds", "Accepts.returns", "Calls.correct",
          "dropped_entry", "shown", "meets", "fit", "Act.eval_iff", "Op.run_accept", "squash_earns",
          "listed", "conditions", "keep", "FieldAccepts.casm", "Correct.field",
          "Word.dst_of", "Word.flags_of", "Word.op0_of", "Word.asserts_of", "jnz_assert", "two_jumps",
          "call_ret", "Word.nextFp_of", "extension_iff", "blake_iff", "extended_of", "Step.to_casm", "Near.of_lt",
          "Layout.covers",
          "resolves_iff", "constants_iff", "address_positions", "Bound.witnesses",
          "cast", "invoke", "caller", "path",
          "ordered_iff", "advance", "create", "pop",
          "slot_any", "allocation", "Flow.initialize", "Flow.alloc", "Bodies.program", "reduce",
          "Failure.drop", "decrement",
          "Checked.entries_exact", "Checked.sound", "Checked.funded", "Checked.placed",
          "converts_iff", "narrow_iff", "encode_injective", "width",
          "returns_iff", "Kind.scopes_exact", "conversion_position", "trace",
          "cells", "slice32", "slice64", "child",
          "caller", "Bound.obligations", "Bound.range_values", "Bound.returning",
          "Bound.composed", "Bound.cells", "Bound.all_inputs", "Tail.pushed",
          "Access.one",
          "preserve_eq", "preserve_main", "unsigned_eq", "signed_eq", "constants_main",
          "numerator_eq", "times_five", "constants_trace", "preserve_trace", "all_inputs",
          "run", "Trace.execution", "Trace.safe", "read_iff", "evaluates",
          "prepaid", "possible_iff", "gas_val", "Bound.read_sites", "Bound.obligations",
          "Bound.composed", "scalar_positions", "literal_order",
          "checkOne", "checkCoverage", "Batch.total", "Realized.total", "realize", "deterministic",
          "family", "Covered.placed", "Batch.sound", "Complete.executions",
          "check", "Accepted.complete", "Allowed.unique", "Accepted.sound", "Accepted.placed", "visit",
          "family", "flow", "all_returns", "execute", "Returned.owned", "alias_possible",
          "allocated", "execution", "word_exact",
          "trimEndpoint", "trimMax16", "trimMin16", "decrement16", "positiveTo16", "belowMaxTo16",
          "FailurePath.dropSaved", "ResultMatch.success", "ResultMatch.failure", "FailurePath.wrap", "Flow.matchResult",
          "canonical", "Family.success", "Family.multiple", "MakePayload.family", "Family.allocate", "Wrap.total",
          "Kind.scopes_exact", "ProofScope.label_injective", "countScope_at", "ScopeUses.exact",
          "ScopeUses.collect_at", "ProofScope.static_only", "obligationsAt.range_iff", "obligationsAt.static",
          "check_linked", "check_return_shape",
          "split_positions", "Complete.call_iff", "Complete.invocation", "Complete.coordinates_exact",
          "Replayed.embedded", "Replayed.effect",
          "policy_source", "policy_abi", "distinct", "Kind.specification_iff",
          "boundedAddition", "trimMaximum", "incrementCarry", "pair_eq", "quad_eq", "token_valid",
          "lift_unique", "pin_at", "three_of_cells", "total_records",
          "Flow.callOrdinary", "Post.Admit.length", "pairLaw",
          "divideIntervals", "divideBytes", "carryToByte", "Answers.record", "Body.invoke", "Body.success",
          "Body.failure", "Body.answers", "Three.exact", "realizable",
          "nonpositiveSigned", "trimSigned", "minusOneProduct", "multiplyMinusOne", "splitSigned",
          "narrowSigned8", "negateNegative", "restoreCarry", "divide8", "divideMagnitude8", "divideNonnegative8",
          "narrowSignedToWord", "restoreNegative", "negateCarry", "narrowCarry",
          "produceProduct", "consumeProduct", "quadLaw", "rootPair", "zeroPair", "zeroPair_exact",
          "Program.distinct", "runs", "limbs_iff", "verified", "pair", "body_image", "first_image", "toReturn", "packed_eq",
          "unpack", "range_cells", "signed_iff", "caller", "digits_iff", "fits",
          "Spec.complete", "table", "boolean", "bounded",
          "overflow", "epilogue", "first", "ordinary", "completeFrame", "image_eq", "path", "ret",
          "eval_eq", "caller_inputs", "literal_normal", "quotient_iff", "unit", "meaning_eq", "body", "trace",
          "Payload.family", "terminal", "agreement_of_family", "magnitude_bound", "distance_bound",
          "First.family", "Second.family", "Sum.family", "no_empty", "panic_pointer", "firstAt",
          "operand_exact", "success_iff", "panic_iff", "checks_iff", "Body.family", "Compare.family",
          "Double.family", "Negate.family", "Halve.family", "Panic.family", "bodyAt", "panicAt",
          "Source.evaluation_iff", "Source.machine", "Source.realized", "Source.installed",
          "variant_iff", "second", "choose", "overflow_iff", "Product.family", "Success.family",
          "dispatchAt", "productAt",
          "threshold", "Within.decreases", "Within.credit", "close", "Flow.credit", "Flow.debit", "Flow.ret",
          "Flow.recur", "Flow.project", "callAt", "evaluate_sound", "of_funded", "Boundary.excluded",
          "Comparison.core_correct", "Expr.fold_correct", "Expr.simulation",
          "Policy.sound", "Policy.strict_iff",
          "Step.avoids", "Reservation.Valid.not_of_early_access", "Ledger.Valid.claim_unique",
          "Ledger.Valid.descriptor", "demo_check", "distinctB_sound",
          "Layout.Ordered.below", "SegHyp.direct_runner", "directCells_complete",
          "Instr.op1Addr_ne", "Instr.repr_through", "Ledger.Placed.stackOnly", "writeSite_claim",
          "demo_append_check", "classify_writes", "classify_allocation",
          "realize_claims", "realizeAt_valid", "Execution.suffix", "verify_allowed",
          "demo_unlisted", "demo_sites", "mem_writeStatements",
          "alloc_above", "no_early", "apart", "layout_floor", "layout_loaded", "classify_alloc",
          "contractB_sound", "demo_degenerate",
          "_root_.HairyCairoSpec.Trust.AllocatorContract.append_fresh", "AppendProvenance.not_of_read", "box_fresh", "loaded_slice",
          "demo_box_contractB", "inv_step", "flow_trace", "modeledOk_at", "demo_flow",
          "guard_entry", "guard_func", "transfer_call", "fall_back", "program_write_fresh",
          "demo_guard_jump", "demo_blake",
          "select_derived", "values_cells", "Bound.distinct", "Input.lookup", "defined",
          "Cell.span_iff", "widen", "trimSpan", "SpanOp.bounds", "splitSpan", "Span.narrows.keeps",
          "narrowField", "divisionRule", "modInverse_some", "invertPair", "slot_blind", "allocSlot",
          "fillSlot", "Rule.step",
          "Funded.spend", "Funded.lower", "Moves.withdraw", "Body.redeposit", "Sig.enter", "Bodies.cons",
          "ends_errorCells", "Handles.append", "Moves.lower", "Moves.raise", "Moves.lowerInterval",
          "Moves.raiseInterval", "Shape.covers_valid", "Shape.free_valid", "passes_valid", "keeps_le",
          "lift_valid", "withdraw", "popFront", "length", "unboxed", "squash", "two_selects",
          "Shape.accepts_valid", "indexes_small",
          "valid",
          "uint128sFromFeltImpl_sound", "splitTwo_bound", "narrow_bound",
          "fieldDowncastImpl_sound", "signedOverflowImpl_sound", "downcastBothImpl_sound",
          "ecFromXImpl_sound", "inverseImpl_sound", "usesOn_sound", "stuck_sound", "stepW_sound",
          "rcCarOk_step", "squash_pointer", "squashOf_code", "groups_space", "trace_advance",
          "rcSquashOk_facts",
          "layout_ordered", "innerOk_edge", "demo_inner_refused", "depth_step", "codeWords_length", "box_empty", "write_fresh",
          "append_fresh", "classify_maker", "demo_prior", "demo_maker", "first_reader_unique",
          "OwnedCell.not_of_read", "blake_owned", "memory_sound", "demo_not_owned",
          "SegmentProvenance.not_of_escape", "Live.revoked", "Owned.not_twice", "Owned.quiet", "Has.free",
          "stored", "target_iff", "uses_iff", "Good.step", "check_fn", "quietB_sound", "run_provenance",
          "Rep.atEnd", "Rep.advance", "Holds.access", "Rep.learned", "Holds.mint", "moves_sound", "Reps.covers",
          "rights_trace", "rightsOk_retSite", "edge_holds", "program_append_fresh", "demo_rights", "demo_second_store",
          "of_closed", "stepB_sound", "packedB_sound", "blakeB_sound", "hide_of_cells", "Witness.holds_sound",
          "provenanceB_sound", "callW_sound", "walk_sound", "rcArea_loaded", "rcArea_outside",
          "take_count", "growAt_ok", "Frame.give_unclean", "Holds.read", "Holds.resume", "dead_ok", "at_arrive", "at_call",
          "at_step", "At.store", "stores_fresh", "Stack.unclean", "calls_sound", "Owns.not_twice", "not_of_shared",
          "not_of_alias", "flow_color", "steps_at", "entryB_sound", "demo_plan", "push_plan", "demo_entry",
          "refuse_kept", "refuse_shared_entry", "refuse_two_wants",
          "Move.sound", "payload_tokens", "lastWrite_append", "opOf_sound", "twice_track", "refuse_open",
          "typedB_sound", "liveB_sound", "rangeB_sound", "realB_sound", "visitsB_sound", "enforced",
          "append_stored", "append_at", "Op.effect", "payload_valid", "Op.step", "Plan.contents",
          "demo_runs", "refuse_width",
          "append_placed", "annot_placed", "panicWord_told", "MakePayload.speaks", "payload_one", "spoken_told",
          "wrapped_core", "placed_runs", "PanicWords.last", "Validated.exactWords", "Validated.everyRunWords", "Link.eq", "withWords_blur",
          "panic_told",
          "Pairing.unique"}


def trial(path, original, obligation, before, after):
    if original.count(before) != 1:
        raise ValueError(f"{obligation} expected exactly one mutation anchor")
    changed = original.replace(before, after)
    run = compile_lean(path, changed)
    failures = ERROR.findall(run.stdout)
    if run.returncode != 1 or not failures or re.search(
            "unexpected token|unknown identifier|unknown constant|heartbeats|invalid import|recursion depth",
            run.stdout, flags=re.I):
        raise ValueError(f"{obligation} survived or had an unrelated failure\n{run.stdout[:800]}")
    if obligation in PROOFS:
        caught = any(obligation_at(changed, int(line)) == obligation for line, _ in failures)
    else:
        caught = any(changed.splitlines()[int(line) - 1].startswith("#guard ")
                     and message == "Expression" for line, message in failures)
    if not caught:
        raise ValueError(f"wrong failure for {obligation} {failures[:5]}\n{run.stdout[:600]}")


def include_check(source, proof, name):
    """`include_bridge` for a definition module of the checker."""
    marker = f"import HairyCairoChecker.SierraCasm.{name}\n"
    return include_bridge(source, proof.replace(marker, f"import HairyCairoSpec.{name}\n"), name)


def main():
    jobs = int(os.environ.get("HC_CHECK_JOBS", "1"))
    if jobs < 1:
        raise ValueError("HC_CHECK_JOBS must be positive")
    for path, allowed in INDEPENDENT.items():
        imports = "".join(f"import HairyCairoSpec.{name}\n" for name in allowed)
        if dependencies((ROOT / path).read_text()) != dependencies(imports):
            raise ValueError(f"unreviewed dependency in {path}")
    sources = {p: (ROOT / p).read_text() + extra for p, extra in APPEND.items()}
    sources[AREA] = include_bridge((ROOT / AREA_MATH).read_text(), sources[AREA], "Math.Area")
    sources[INVERSE_RULES] = include_bridge((ROOT / INVERSE_MATH).read_text(), sources[INVERSE_RULES], "Math.Inverse")
    sources[POINT] = include_bridge((ROOT / DISTANCE).read_text(), sources[POINT], "Math.Manhattan")
    sources[MIX_BODY] = include_bridge((ROOT / MIX_MATH).read_text(), sources[MIX_BODY], "Math.SignedMix")
    sources[SCALAR_CORE] = include_bridge((ROOT / PLAIN).read_text(), sources[SCALAR_CORE], "Source.PlainField")
    # The claim about Sierra is compiled together with its composition with the CASM pass.
    sources[SIERRA_CASM] = include_bridge(
        (ROOT / SIERRA_CLAIM).read_text(), sources[SIERRA_CASM].replace(
            "import HairyCairoChecker.SourceSierra.Claim\n", "import HairyCairoSpec.SourceSierra.Claim\n"), "SourceSierra.Claim")
    for path, controls in ((E2E_CLAIM, "Controls"), (E2E_DIRECT, "DirectControls")):
        sources[path] = include_bridge(sources[path], (ROOT / path.with_name(f"{controls}.lean")).read_text(),
                                       f"EndToEnd.{path.stem}")
    # The model of the AIR step is compiled together with its bridge to Casm.Step and its controls.
    for name, below in (("Bridge", "Step"), ("Controls", "Bridge")):
        sources[AIR_STEP] = include_bridge(sources[AIR_STEP],
                                           (ROOT / AIR_STEP.with_name(f"{name}.lean")).read_text(),
                                           f"Air.{below}")
    sources[MIX] = include_bridge((ROOT / FIELD).read_text(), sources[MIX], "Source.FieldMix")
    sources[INT_PATHS] = include_bridge((ROOT / INT_CORE).read_text(), sources[INT_PATHS], "Source.Core.Int")
    sources[FRAME_SOUND] = include_bridge((ROOT / FRAME_SPEC).read_text(), sources[FRAME_SOUND], "Refine.OwnershipFrame")
    sources[CALLS_SOUND] = include_check((ROOT / CALLS_CHECK).read_text(), sources[CALLS_SOUND], "OwnershipCalls")
    # Look at every anchor first, so that one stale row does not hide another.
    stale = [f"{path} {obligation} {before!r}: found {sources[path].count(before)} times"
             for path, obligation, before, _ in MUTANTS if sources[path].count(before) != 1]
    if stale:
        raise ValueError("expected exactly one place for each mutation\n" + "\n".join(stale))
    for path, text in sources.items():
        baseline = compile_lean(path, text)
        if baseline.returncode:
            raise ValueError(f"{path} failed before mutation\n{baseline.stdout[:1000]}")
    def check_trial(row):
        path, obligation, before, after = row
        try:
            trial(path, sources[path], obligation, before, after)
        except (ValueError, subprocess.TimeoutExpired) as error:
            return f"{path} {obligation} {before!r}: {error}"
        return None

    # Each independent edit runs against the unmodified, checked source.
    # Report every failure, and not only the first one.
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        failures = [failure for failure in pool.map(check_trial, MUTANTS) if failure]
    if failures:
        raise ValueError(f"{len(failures)} mutations\n" + "\n".join(failures))
    print(f"Source, machine, ABI and resource guards rejected {len(MUTANTS)} mutations")


if __name__ == "__main__":
    main()
