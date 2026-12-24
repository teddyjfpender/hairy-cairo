-- | Hints: prover-supplied values attached to an instruction. Kept structured (name, named inputs,
-- named output cells) so a certificate can say which cells a hint writes and which assertions
-- constrain them (@docs/spec/04-certificates.md@ §4.4, forgery class F-HINT).
--
-- Both of upstream's renderings are reproduced so that the CASM artifact matches the oracle's
-- field for field: 'renderHintDebug' is Rust's @Debug@ of @Hint::Core(CoreHintBase::Core(..))@
-- (the artifact's @hints@), and 'renderHintPython' is @PythonicHint::get_pythonic_hint@
-- (@cairo-lang-casm-2.22.0/src/hints/mod.rs@), which prefixes the instruction's @text@.
module HairyCairo.Casm.Hint
  ( Hint (..)
  , hintOutputCells
  , renderHintDebug
  , renderHintPython
  , renderHintText
  ) where

import Data.List (intercalate)
import HairyCairo.Casm.Instruction (Register (..))
import HairyCairo.Casm.Operand

-- | A core hint, e.g. @TestLessThan { lhs, rhs } into { dst }@. For every hint this compiler
-- emits, upstream's field order is the inputs followed by the outputs.
data Hint = Hint
  { hintName :: !String
  , hintInputs :: ![(String, ResOperand)]
  , hintOutputs :: ![(String, CellRef)]
  }
  deriving stock (Eq, Show)

-- | The cells a hint writes.
hintOutputCells :: Hint -> [CellRef]
hintOutputCells = map snd . hintOutputs

-- | Rust's @Debug@ rendering, e.g.
-- @Core(Core(AllocSegment { dst: CellRef { register: AP, offset: 0 } }))@.
renderHintDebug :: Hint -> String
renderHintDebug h
  | hintName h == "AddTrace" = "External(" <> body <> ")"
  | hintName h `elem` starknetHints = "Starknet(" <> body <> ")"
  | otherwise = "Core(Core(" <> body <> "))"
  where
    body = hintName h <> " { " <> intercalate ", " fields <> " }"
    fields =
      [n <> ": " <> field n r | (n, r) <- hintInputs h]
        <> [n <> ": " <> cellDebug c | (n, c) <- hintOutputs h]
    field "selector" (ResImm v) = "BigIntAsHex { value: " <> show v <> " }"
    field _ r = resDebug r

-- | Hints of upstream's @StarknetHint@ (the rest are @CoreHint@s).
starknetHints :: [String]
starknetHints = ["SystemCall", "Cheatcode"]

cellDebug :: CellRef -> String
cellDebug (CellRef r k) =
  "CellRef { register: " <> (if r == Ap then "AP" else "FP") <> ", offset: " <> show k <> " }"

derefOrImmDebug :: DerefOrImm -> String
derefOrImmDebug = \case
  Deref c -> "Deref(" <> cellDebug c <> ")"
  Imm v -> "Immediate(BigIntAsHex { value: " <> show v <> " })"

resDebug :: ResOperand -> String
resDebug = \case
  ResDeref c -> derefOrImmDebug (Deref c)
  ResDoubleDeref c k -> "DoubleDeref(" <> cellDebug c <> ", " <> show k <> ")"
  ResImm v -> derefOrImmDebug (Imm v)
  ResBinOp op a b ->
    "BinOp(BinOpOperand { op: " <> (if op == OpAdd then "Add" else "Mul") <> ", a: " <> cellDebug a
      <> ", b: " <> derefOrImmDebug b <> " })"

-- | Upstream's Python rendering, or 'Nothing' for a hint this module does not know.
renderHintPython :: Hint -> Maybe String
renderHintPython h = case (hintName h, map snd (hintInputs h), map snd (hintOutputs h)) of
  ("AddTrace", [flag], []) -> Just ("AddTrace { flag: " <> int flag <> " }")
  ("DebugPrint", [start, end], []) -> Just . block $
    [ "curr = " <> address start, "end = " <> address end, "while curr != end:"
    , "    print(hex(memory[curr]))", "    curr += 1"
    ]
  ("EvalCircuit", [na, a, nm, m], []) -> Just . block $
    [ "from starkware.cairo.lang.builtins.modulo.mod_builtin_runner import ModBuiltinRunner"
    , "", "ModBuiltinRunner.fill_memory(", "        memory=memory,"
    , "        add_mod=(" <> address a <> ", builtin_runners[\"add_mod_builtin\"], " <> int na <> "),"
    , "        mul_mod=(" <> address m <> ", builtin_runners[\"mul_mod_builtin\"], " <> int nm <> "),"
    , ")"
    ]
  ("Cheatcode", [_, _, _], [_, _]) -> Just "raise NotImplementedError(\"Cheatcode\")"
  ("AllocSegment", [], [dst]) -> Just (memory dst <> " = segments.add()")
  ("TestLessThan", [lhs, rhs], [dst]) -> Just (memory dst <> " = " <> int lhs <> " < " <> int rhs)
  ("TestLessThanOrEqual", [lhs, rhs], [dst]) -> Just (memory dst <> " = " <> int lhs <> " <= " <> int rhs)
  ("TestLessThanOrEqualAddress", [lhs, rhs], [dst]) -> Just (memory dst <> " = " <> address lhs <> " <= " <> address rhs)
  ("WideMul128", [lhs, rhs], [high, low]) ->
    Just (pair high low <> " = divmod(" <> int lhs <> " * " <> int rhs <> ", 2**128)")
  ("DivMod", [lhs, rhs], [quotient, remainder]) ->
    Just (pair quotient remainder <> " = divmod(" <> int lhs <> ", " <> int rhs <> ")")
  ("Uint256DivMod", [d0, d1, v0, v1], [q0, q1, r0, r1]) ->
    Just . block $
      [ "dividend = " <> int d0 <> " + " <> int d1 <> " * 2**128"
      , "divisor = " <> int v0 <> " + " <> int v1 <> " * 2**128"
      , "quotient, remainder = divmod(dividend, divisor)"
      , memory q0 <> " = quotient & 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
      , memory q1 <> " = quotient >> 128"
      , memory r0 <> " = remainder & 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
      , memory r1 <> " = remainder >> 128"
      ]
  ("Uint512DivModByUint256", [d0, d1, d2, d3, v0, v1], [q0, q1, q2, q3, r0, r1]) ->
    Just . block $
      [ "dividend = " <> int d0 <> " + " <> int d1 <> " * 2**128 + " <> int d2 <> " * 2**256 + " <> int d3 <> " * 2**384"
      , "divisor = " <> int v0 <> " + " <> int v1 <> " * 2**128"
      , "quotient, remainder = divmod(dividend, divisor)"
      , memory q0 <> " = quotient & 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
      , memory q1 <> " = (quotient >> 128) & 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
      , memory q2 <> " = (quotient >> 256) & 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
      , memory q3 <> " = quotient >> 384"
      , memory r0 <> " = remainder & 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
      , memory r1 <> " = remainder >> 128"
      ]
  ("SquareRoot", [v], [dst]) -> Just (block ["import math", memory dst <> " = math.isqrt(" <> int v <> ")"])
  ("U256InvModN", [b0, b1, n0, n1], [g0, g1, s0, s1, t0, t1]) ->
    let write dst v = "    " <> memory dst <> " = " <> v
        split v lo hi = [write lo (v <> " & 0x" <> replicate 32 'f'), write hi (v <> " >> 128")]
        load lo hi = int lo <> " + (" <> int hi <> " << 128)"
     in Just . block $
          [ "from starkware.python.math_utils import igcdex", ""
          , "b = " <> load b0 b1, "n = " <> load n0 n1, ""
          , "(_, r, g) = igcdex(n, b)", "if n == 1:"
          , write g0 "1", write g1 "0", write s0 (int b0), write s1 (int b1)
          , write t0 "1", write t1 "0", "elif g != 1:", "    if g % 2 == 0:"
          , "        g = 2", "    s = b // g", "    t = n // g"
          ] <> split "g" g0 g1 <> split "s" s0 s1 <> split "t" t0 t1
          <> ["else:", "    r %= n", "    k = (r * b - 1) // n", write g0 "0"]
          <> split "r" s0 s1 <> split "k" t0 t1
  ("Uint256SquareRoot", [lo, hi], [s0, s1, rl, rh, ge]) ->
    Just . block $
      [ "import math;"
      , "value = " <> int lo <> " + " <> int hi <> " * 2**128"
      , "root = math.isqrt(value)"
      , "remainder = value - root ** 2"
      , memory s0 <> " = root & 0xFFFFFFFFFFFFFFFF"
      , memory s1 <> " = root >> 64"
      , memory rl <> " = remainder & 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF"
      , memory rh <> " = remainder >> 128"
      , memory ge <> " = root * 2 - remainder >= 2**128"
      ]
  ("SystemCall", [system], []) -> Just ("syscall_handler.syscall(syscall_ptr=" <> address system <> ")")
  ("FieldSqrt", [v], [dst]) -> Just . block $
    [ "from starkware.crypto.signature.signature import FIELD_PRIME"
    , "from starkware.python.math_utils import is_quad_residue, sqrt"
    , "", "val = " <> int v, "if is_quad_residue(val, FIELD_PRIME):"
    , "    " <> memory dst <> " = sqrt(val, FIELD_PRIME)"
    , "else:", "    " <> memory dst <> " = sqrt(val * 3, FIELD_PRIME)"
    ]
  ("RandomEcPoint", [], [x, y]) ->
    Just . block $
      [ "from starkware.crypto.signature.signature import ALPHA, BETA, FIELD_PRIME"
      , "from starkware.python.math_utils import random_ec_point"
      , pair x y <> " = random_ec_point(FIELD_PRIME, ALPHA, BETA)"
      ]
  ("AllocConstantSize", [size], [dst]) ->
    Just . block $
      [ "if '__boxed_segment' not in globals():"
      , "    __boxed_segment = segments.add()"
      , memory dst <> " = __boxed_segment"
      , "__boxed_segment += " <> int size
      ]
  ("AllocFelt252Dict", [ptr], []) ->
    let a = address ptr
     in Just . block $
          [ "if '__dict_manager' not in globals():"
          , "    from starkware.cairo.common.dict import DictManager"
          , "    __dict_manager = DictManager()"
          , ""
          , "if '__segment_index_to_arena_index' not in globals():"
          , "    # A map from the relocatable value segment index to the index in the"
          , "    # arena."
          , "    __segment_index_to_arena_index = {}"
          , ""
          , "# " <> a <> " is the address of the next SegmentArenaBuiltin."
          , "# memory[" <> a <> " - 2] is the number of allocated segments."
          , "index = memory[" <> a <> " - 2]"
          , ""
          , "segment_start = __dict_manager.new_default_dict("
          , "    segments, 0, temp_segment=index > 0"
          , ")"
          , ""
          , "# Update '__segment_index_to_arena_index'."
          , "__segment_index_to_arena_index[segment_start.segment_index] = index"
          , ""
          , "# Update 'SegmentInfo::start'."
          , "# memory[" <> a <> " - 3] is the address of the segment arena infos"
          , "# segment. index * 3 is added to get the address of the new SegmentInfo."
          , "memory[memory[" <> a <> " - 3] + index * 3] = segment_start"
          ]
  ("Felt252DictEntryInit", [ptr, key], []) ->
    Just . block $
      [ "dict_tracker = __dict_manager.get_tracker(" <> address ptr <> ")"
      , "dict_tracker.current_ptr += 3"
      , "memory[" <> address ptr <> " + 1] = dict_tracker.data[" <> int key <> "]"
      ]
  ("Felt252DictEntryUpdate", [ptr, v], []) ->
    Just . block $
      [ "dict_tracker = __dict_manager.get_tracker(" <> address ptr <> ")"
      , "dict_tracker.data[memory[" <> address ptr <> " - 3]] = " <> int v
      ]
  ("GetSegmentArenaIndex", [end], [idx]) ->
    Just . block $
      [ memory idx <> " = __segment_index_to_arena_index["
      , "    " <> address end <> ".segment_index"
      , "]"
      ]
  ("InitSquashData", [accesses, ptrDiff, n], [bigKeys, firstKey]) ->
    Just . block $
      [ "dict_access_size = 3"
      , "address = " <> address accesses
      , "assert " <> int ptrDiff <> " % dict_access_size == 0, 'Accesses array size must be divisible by DictAccess.SIZE'"
      , "n_accesses = " <> int n
      , "if '__squash_dict_max_size' in globals():"
      , "    assert n_accesses <= __squash_dict_max_size, f'squash_dict() can only be used with n_accesses<={__squash_dict_max_size}. ' f'Got: n_accesses={n_accesses}.'"
      , "# A map from key to the list of indices accessing it."
      , "access_indices = {}"
      , "for i in range(n_accesses):"
      , "    key = memory[address + dict_access_size * i]"
      , "    access_indices.setdefault(key, []).append(i)"
      , "# Descending list of keys."
      , "keys = sorted(access_indices.keys(), reverse=True)"
      , "# Are the keys used bigger than range_check bound."
      , memory bigKeys <> " = 1 if keys[0] >= range_check_builtin.bound else 0"
      , memory firstKey <> " = key = keys.pop()"
      ]
  ("GetCurrentAccessIndex", [rc], []) ->
    Just . block $
      [ "current_access_indices = sorted(access_indices[key])[::-1]"
      , "current_access_index = current_access_indices.pop()"
      , "memory[" <> address rc <> "] = current_access_index"
      ]
  ("ShouldSkipSquashLoop", [], [dst]) -> Just (memory dst <> " = 0 if current_access_indices else 1")
  ("GetCurrentAccessDelta", [], [dst]) ->
    Just . block $
      [ "new_access_index = current_access_indices.pop()"
      , memory dst <> " = new_access_index - current_access_index - 1"
      , "current_access_index = new_access_index"
      ]
  ("ShouldContinueSquashLoop", [], [dst]) -> Just (memory dst <> " = 1 if current_access_indices else 0")
  -- Upstream's @formatdoc!@ here starts without an empty line.
  ("GetNextDictKey", [], [dst]) ->
    Just ("assert len(keys) > 0, 'No keys left but remaining_accesses > 0.'\n" <> memory dst <> " = key = keys.pop()\n")
  ("AssertLeFindSmallArcs", [rc, a, b], []) ->
    let r = address rc
     in Just . block $
          [ "import itertools"
          , ""
          , "from starkware.cairo.common.math_utils import assert_integer"
          , "assert_integer(" <> int a <> ")"
          , "assert_integer(" <> int b <> ")"
          , "a = " <> int a <> " % PRIME"
          , "b = " <> int b <> " % PRIME"
          , "assert a <= b, f'a = {a} is not less than or equal to b = {b}.'"
          , ""
          , "# Find an arc less than PRIME / 3, and another less than PRIME / 2."
          , "lengths_and_indices = [(a, 0), (b - a, 1), (PRIME - 1 - b, 2)]"
          , "lengths_and_indices.sort()"
          , "assert lengths_and_indices[0][0] <= PRIME // 3 and lengths_and_indices[1][0] <= PRIME // 2"
          , "excluded = lengths_and_indices[2][1]"
          , ""
          , "memory[" <> r <> " + 1], memory[" <> r <> " + 0] = ("
          , "    divmod(lengths_and_indices[0][0], 3544607988759775765608368578435044694))"
          , "memory[" <> r <> " + 3], memory[" <> r <> " + 2] = ("
          , "    divmod(lengths_and_indices[1][0], 5316911983139663648412552867652567041))"
          ]
  ("AssertLeIsFirstArcExcluded", [], [dst]) -> Just (memory dst <> " = 1 if excluded != 0 else 0")
  ("AssertLeIsSecondArcExcluded", [], [dst]) -> Just (memory dst <> " = 1 if excluded != 1 else 0")
  ("LinearSplit", [v, sc, mx], [x, y]) ->
    Just . block $
      [ "(value, scalar) = (" <> int v <> ", " <> int sc <> ")"
      , "x = min(value // scalar, " <> int mx <> ")"
      , "y = value - x * scalar"
      , memory x <> " = x"
      , memory y <> " = y"
      ]
  _ -> Nothing
  where
    -- Upstream's @formatdoc!@ blocks start with an empty line and end with a newline.
    block ls = concatMap ("\n" <>) ls <> "\n"
    memory c = "memory" <> renderCellRef c
    pair a b = "(" <> memory a <> ", " <> memory b <> ")"
    value = \case
      Deref c -> memory c
      Imm v -> show v
    -- Upstream's @ResOperandAsAddressFormatter@.
    address = \case
      ResDeref c -> memory c
      ResDoubleDeref c k -> "memory[" <> memory c <> " + " <> show k <> "]"
      ResImm v -> show v
      ResBinOp op a b -> memory a <> (if op == OpAdd then " + " else " * ") <> value b
    -- Upstream's @ResOperandAsIntegerFormatter@.
    int = \case
      ResDeref c -> memory c
      ResDoubleDeref c k -> "memory[" <> memory c <> " + " <> show k <> "]"
      ResImm v -> show v
      ResBinOp op a b -> "(" <> memory a <> (if op == OpAdd then " + " else " * ") <> value b <> ") % PRIME"

-- | A hint as upstream's @Instruction@ @Display@ prints it before the instruction: a hint whose
-- Python starts with a newline is wrapped without the padding spaces.
renderHintText :: Hint -> Maybe String
renderHintText h = wrap <$> renderHintPython h
  where
    wrap p@('\n' : _) = "%{" <> p <> "%}\n"
    wrap p = "%{ " <> p <> " %}\n"
