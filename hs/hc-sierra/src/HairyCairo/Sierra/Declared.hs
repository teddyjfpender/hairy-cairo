-- | Which types exist, and the properties each must declare, as the @specialize@ functions of
-- @cairo-lang-sierra-2.22.0/src/extensions@ decide (cited, not copied).
-- @hc-conform descriptions@ compares both backends with upstream on generated declarations.
module HairyCairo.Sierra.Declared (declaredProperties) where

import Control.Monad (unless, zipWithM_)
import Data.List (genericDrop)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import HairyCairo.Sierra.Core (addressLimit, ecBeta, primeP)
import HairyCairo.Sierra.Program

type Check = Either String

-- | The properties of a type, given the ids of the user types @u256@ and @u512@ and every
-- declaration. The caller knows the generic id and the shape of its arguments.
declaredProperties :: (UserTypeId, UserTypeId) -> Map TypeId (LongId, TypeInfo) -> LongId -> Check TypeInfo
declaredProperties (u256, u512) types (LongId generic args) = case (generic, args) of
  ("BoundedInt", [ArgValue lo, ArgValue hi]) -> do
    unless (negate primeP < lo && lo <= hi && hi < primeP && hi - lo < primeP) (Left "invalid integer bounds")
    pure plain
  ("Coupon", _) -> pure (TypeInfo True True False True)
  ("GasReserve", _) -> pure (TypeInfo True True False False)
  ("Struct", _ : ts) -> every ts
  ("Enum", _ : ts) -> do
    shared <- every ts
    require (infoStorable shared)
    pure shared {infoZeroSized = False}
  ("Const", t : values) -> do
    (long, _) <- known t
    constant long values
    pure (TypeInfo False False False False)
  _ | generic `elem` ["CircuitInput", "Circuit"] -> pure gate
    | generic `elem` ["AddModGate", "SubModGate", "MulModGate", "InverseGate"] ->
        gate <$ mapM_ (is ["CircuitInput", "AddModGate", "SubModGate", "MulModGate", "InverseGate"]) args
    | generic `elem` ["CircuitInputAccumulator", "CircuitData", "CircuitPartialOutputs"] ->
        TypeInfo True True False False <$ mapM_ (is ["Circuit"]) args
    | generic `elem` ["CircuitOutputs", "CircuitDescriptor"] -> plain <$ mapM_ (is ["Circuit"]) args
    | generic `elem` once -> pure single
  (_, [ArgType t]) -> known (ArgType t) >>= uncurry wrapper
  _ -> pure plain
  where
    plain = TypeInfo True True True False
    -- Values that must be used exactly once.
    single = TypeInfo True False False False
    gate = TypeInfo False False False True
    once =
      [ "RangeCheck", "RangeCheck96", "Bitwise", "Pedersen", "Poseidon", "EcOp", "GasBuiltin", "SegmentArena"
      , "System", "AddMod", "MulMod", "U128MulGuarantee", "CircuitFailureGuarantee", "U96Guarantee"
      , "BoundedIntGuarantee", "U96LimbsLtGuarantee"
      ]
    require ok = unless ok (Left "unsupported type argument")

    known = \case
      ArgType t -> maybe (Left "unknown type argument") Right (Map.lookup t types)
      _ -> Left "expected a type argument"
    is names arg = known arg >>= \(long, _) -> require (longGeneric long `elem` names)
    every ts = foldr (both . snd) (TypeInfo True True True True) <$> traverse known ts
    both (TypeInfo a b c d) (TypeInfo a' b' c' d') = TypeInfo (a && a') (b && b') (c && c') (d && d')

    wrapper long inner = case generic of
      "Box" -> boxed
      "Nullable" -> boxed
      "NonZero" -> inner <$ require (infoStorable inner)
      "Uninitialized" -> TypeInfo False True False (infoZeroSized inner) <$ require (infoStorable inner)
      "Snapshot" ->
        TypeInfo True True True (infoZeroSized inner) <$ require (infoStorable inner && not (infoDuplicatable inner))
      "Array" -> list
      "SquashedFelt252Dict" -> list
      "IntRange" -> plain <$ require (longGeneric long `elem` integers && inner == plain)
      "Felt252Dict" -> dictionary
      "Felt252DictEntry" -> dictionary
      _ -> Left "unsupported type"
      where
        boxed = inner {infoZeroSized = False} <$ require (infoStorable inner)
        list = TypeInfo True (infoDroppable inner) False False <$ require (infoStorable inner && not (infoZeroSized inner))
        dictionary = single <$ require (hasDefault long && infoStorable inner && infoDroppable inner)

    integers = ["u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "i128", "BoundedInt"]
    -- Types whose default is the cell zero.
    hasDefault = \case
      LongId "Enum" [_, a, b] -> all (either (const False) unit . known) [a, b]
      LongId name _ -> name `elem` ["felt252", "u8", "u16", "u32", "u64", "u128", "Nullable"]
    unit (LongId name members, inner) = name == "Struct" && length members == 1 && infoZeroSized inner

    -- The type and the data of a declared constant.
    parts arg = known arg >>= \case
      (LongId "Const" (t : values), _) -> pure (t, values)
      _ -> Left "expected a constant"
    holds t arg = do
      (actual, _) <- parts arg
      unless (actual == t) mismatch
    mismatch = Left "const data does not match the declared const type"

    constant (LongId name params) values = case (name, params, values) of
      ("Struct", _ : ts, _) | length ts == length values -> zipWithM_ holds ts values
      ("Enum", _ : ts, [ArgValue i, value]) | i >= 0, t : _ <- genericDrop i ts -> holds t value
      ("NonZero", [t], [value]) -> do
        holds t value
        (long, _) <- known t
        (_, inner) <- parts value
        nonzero <- isNonzero long inner
        unless nonzero (Left (if longGeneric long == "felt252" then "invalid NonZero felt252 constant" else "zero or unsupported NonZero constant"))
      ("EcPoint", _, [ArgValue x, ArgValue y])
        | x == 0 && y == 0 -> pure ()
        | all (\v -> 0 <= v && v < primeP) [x, y] && (y * y - x * x * x - x - ecBeta) `mod` primeP == 0 -> pure ()
        | otherwise -> Left "invalid point constant"
      (_, _, [ArgValue v]) -> do
        (lo, end) <- maybe (Left "unsupported const type") Right (valueRange name params)
        unless (lo <= v && v < end) (Left (if name `elem` integers then "integer constant outside type range" else "constant outside type range"))
      _ -> mismatch
    valueRange name params = case (name, params) of
      ("felt252", _) -> Just (1 - primeP, primeP)
      ("bytes31", _) -> Just (0, 2 ^ (248 :: Int))
      ("ContractAddress", _) -> Just (0, addressLimit)
      ("ClassHash", _) -> Just (0, addressLimit)
      ("BoundedInt", [ArgValue lo, ArgValue hi]) -> Just (lo, hi + 1)
      ('u' : bits, []) -> (\n -> (0, 2 ^ n)) <$> width bits
      ('i' : bits, []) -> (\n -> (negate (2 ^ (n - 1)), 2 ^ (n - 1))) <$> width bits
      _ -> Nothing
    width bits = lookup bits [(show n, n) | n <- [8, 16, 32, 64, 128 :: Int]]

    isNonzero (LongId name params) values = case (name, values) of
      ("EcPoint", [_, ArgValue y]) -> pure (y /= 0)
      ("Struct", _)
        | (params, length values) `elem'` [(u256, 2), (u512, 4)] -> or <$> traverse limb values
        | otherwise -> pure False
      (_, [ArgValue v]) | name `notElem` ["ContractAddress", "ClassHash"] -> pure (v /= 0)
      _ -> pure False
    elem' (ArgUserType tag : _, n) = elem (tag, n)
    elem' _ = const False
    limb arg = parts arg >>= \case
      (t, [ArgValue v]) -> do
        (LongId name _, _) <- known t
        if name == "u128" then pure (v /= 0) else Left "expected u128 limbs"
      _ -> Left "expected u128 limbs"
