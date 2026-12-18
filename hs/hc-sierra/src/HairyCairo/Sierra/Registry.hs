-- | Type and libfunc specialisation for the supported Sierra subset: what each concrete type is,
-- how many cells it occupies, and each concrete libfunc's signature (parameter types, branch
-- outputs with their reference kinds, and Sierra ap change).
--
-- The signatures reproduce upstream @cairo-lang-sierra-2.19.6/src/extensions/modules/*.rs@ and
-- the sizes @cairo-lang-sierra-type-size-2.19.6/src/lib.rs@ (cited, not copied). A program that
-- uses a libfunc outside the subset is rejected with that libfunc's name: see 'Unsupported'.
module HairyCairo.Sierra.Registry
  ( Range (..)
  , rangeSize
  , isSmallRange
  , isFullFelt252Range
  , u128Bound
  , primeP
  , CoreType (..)
  , TypeEntry (..)
  , FeltOp (..)
  , UintWidth (..)
  , uintLimit
  , Kind (..)
  , DeferredKind (..)
  , RefInfo (..)
  , SierraApChange (..)
  , OutVar (..)
  , BranchSig (..)
  , Signature (..)
  , Libfunc (..)
  , Registry (..)
  , RegistryError (..)
  , supportedGenericLibfuncs
  , buildRegistry
  , lookupType
  , lookupLibfunc
  , typeSize
  , typeRange
  , constValues
  , variantSelector
  , DivRemAlgorithm (..)
  , divRemAlgorithm
  ) where

import Control.Monad (foldM, unless, when)
import Data.List (find)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Data.Set (Set)
import qualified Data.Set as Set
import HairyCairo.Sierra.Program

-- | A half-open integer range @[lower, upper)@.
data Range = Range
  { rangeLower :: !Integer
  , rangeUpper :: !Integer
  }
  deriving stock (Eq, Show)

-- | Number of values.
rangeSize :: Range -> Integer
rangeSize r = rangeUpper r - rangeLower r

-- | @2^128@.
u128Bound :: Integer
u128Bound = 2 ^ (128 :: Int)

-- | The STARK prime.
primeP :: Integer
primeP = 2 ^ (251 :: Int) + 17 * 2 ^ (192 :: Int) + 1

-- | Fits the range check builtin.
isSmallRange :: Range -> Bool
isSmallRange r = rangeSize r <= u128Bound

-- | Covers a whole field element.
isFullFelt252Range :: Range -> Bool
isFullFelt252Range r = rangeSize r >= primeP

-- | Unsigned widths.
data UintWidth = U8 | U16 | U32 | U64 | U128
  deriving stock (Eq, Ord, Show, Enum, Bounded)

-- | @2^bits@.
uintLimit :: UintWidth -> Integer
uintLimit = \case
  U8 -> 2 ^ (8 :: Int)
  U16 -> 2 ^ (16 :: Int)
  U32 -> 2 ^ (32 :: Int)
  U64 -> 2 ^ (64 :: Int)
  U128 -> 2 ^ (128 :: Int)

uintName :: UintWidth -> String
uintName = \case
  U8 -> "u8"
  U16 -> "u16"
  U32 -> "u32"
  U64 -> "u64"
  U128 -> "u128"

-- | What a concrete type is.
data CoreType
  = TyFelt252
  | TyUint !UintWidth
  | TySint !Int
  | TyBuiltin !String
  -- ^ RangeCheck, Bitwise, GasBuiltin, ... (one cell, a pointer).
  | TyNonZero !TypeId
  | TySnapshot !TypeId
  | TyUninitialized !TypeId
  | TyBox !TypeId
  | TyArray !TypeId
  | TyStruct ![TypeId]
  | TyEnum ![TypeId]
  | TyConst !TypeId ![GenericArg]
  | TyBoundedInt !Integer !Integer
  | TyU128MulGuarantee
  | TyBytes31
  | TyNullable !TypeId
  | TyEcPoint
  | TyEcState
  | TySha256StateHandle
  | TyFelt252Dict !TypeId
  | TyFelt252DictEntry !TypeId
  | TySquashedFelt252Dict !TypeId
  deriving stock (Eq, Show)

-- | A declared type.
data TypeEntry = TypeEntry
  { teCore :: !CoreType
  , teInfo :: !TypeInfo
  , teSize :: !(Maybe Int)
  -- ^ 'Nothing' for types that are not storable (consts, non-storable structs).
  }
  deriving stock (Eq, Show)

-- | felt252 binary operators.
data FeltOp = FAdd | FSub | FMul | FDiv
  deriving stock (Eq, Show)

-- | The concrete libfuncs of the subset, with what their compilation needs.
data Kind
  = KFeltBinOp !FeltOp
  | KFeltBinOpConst !FeltOp !Integer
  | KFeltConst !Integer
  | KFeltIsZero
  | KStoreTemp !TypeId
  | KRename
  | KDrop
  | KDup
  | KJump
  | KBranchAlign
  | KEnableApTracking
  | KDisableApTracking
  | KRevokeApTracking
  | KFunctionCall !Function
  | KConstAsImmediate !TypeId
  | KStructConstruct
  | KStructDeconstruct !TypeId
  | KEnumInit !Int !Int
  -- ^ Variant index, variant count.
  | KEnumMatch !TypeId
  | KUintConst !Integer
  | KUintOverflowingAdd !UintWidth
  | KUintOverflowingSub !UintWidth
  | KUintEq
  | KUintIsZero
  | KUintWideMul
  | KUintDivmod !UintWidth
  | KUintSqrt
  -- ^ @u{8,16,32,64,128}_sqrt@.
  | KU256Sqrt
  | KU256IsZero
  | -- | @uN_try_from_felt252@ (upstream @build_felt252_range_reduction@ onto @[0, limit)@).
    KUintTryFromFelt !Integer
  | KUintToFelt
  | KU128GuaranteeMul
  | KU128MulGuaranteeVerify
  | KUpcast
  | KDowncast !Range !Range !Bool !Bool
  -- ^ From range, to range (intersected), overflow above, overflow below.
  | KSnapshotTake
  | KUnwrapNonZero
  | KArrayNew
  | KArrayAppend !TypeId
  -- ^ Element type.
  | KWithdrawGas
  | KWithdrawGasAll
  | KRedepositGas
  | KGetBuiltinCosts
  | KAllocLocal !TypeId
  | KStoreLocal !TypeId
  | KFinalizeLocals
  | KBoundedIntOp !FeltOp
  -- ^ @bounded_int_{add,sub,mul}@ ('FAdd', 'FSub', 'FMul').
  | KBoundedIntTrim !Integer
  -- ^ The trimmed value.
  | KBoundedIntDivRem !Range !Range
  | KBoundedIntConstrain !Integer
  -- ^ The boundary.
  | KEnumFromBoundedInt !Int
  -- ^ Variant count.
  | KSintOverflowing !FeltOp !Integer !Integer
  -- ^ 'FAdd' or 'FSub', the type's minimum and maximum.
  | KSintDiff !Integer
  -- ^ The type's range size.
  | KBitwise
  | KPedersen
  | KHadesPermutation
  | KU256Divmod
  | KU512DivmodU256
  | KU128sFromFelt
  | KBoolNot
  | KArrayPopFront !TypeId
  -- ^ @array_pop_front@ and @array_snapshot_pop_front@, by element type.
  | KArrayPopBack !TypeId
  | KArrayGet !TypeId
  | KArrayLen !TypeId
  | KArraySlice !TypeId
  | KUnbox
  | KConstAsBox !Int !TypeId
  -- ^ Segment and const type.
  | KNull
  | KNullableFromBox
  | KMatchNullable
  | KBytes31TryFromFelt
  | KEcTryNew
  | KEcUnwrap
  | KEcStateInit
  | KEcStateAddMul
  | KEcStateFinalize
  | KSyscall !String ![Int] ![Int] !Int
  -- ^ Upstream @build_syscalls@: the selector, the input sizes and the success output sizes; and
  -- the @arg_size@ of its @syscall_cost@.
  | KArrayMultiPopFront !Int
  -- ^ The popped size.
  | KU128ByteReverse
  | KDictNew
  | KDictSquash
  | KDictEntryGet
  | KDictEntryFinalize
  deriving stock (Eq, Show)

-- | Upstream @DeferredOutputKind@.
data DeferredKind = DConst | DAddConst | DGeneric
  deriving stock (Eq, Show)

-- | Upstream @OutputVarReferenceInfo@.
data RefInfo
  = SameAsParam !Int
  | PartialParam !Int
  | NewTempVar !Int
  | NewLocalVar
  | Deferred !DeferredKind
  | SimpleDerefs
  | ZeroSized
  deriving stock (Eq, Show)

-- | Upstream @SierraApChange@.
data SierraApChange
  = SApUnknown
  | SApKnown !Bool
  -- ^ @new_vars_only@.
  | SApBranchAlign
  | SApFunctionCall !FunctionId
  deriving stock (Eq, Show)

-- | One output of a branch.
data OutVar = OutVar
  { ovType :: !TypeId
  , ovRef :: !RefInfo
  }
  deriving stock (Eq, Show)

-- | One branch of a signature.
data BranchSig = BranchSig
  { brVars :: ![OutVar]
  , brApChange :: !SierraApChange
  }
  deriving stock (Eq, Show)

-- | A concrete libfunc signature.
data Signature = Signature
  { sigParams :: ![TypeId]
  , sigBranches :: ![BranchSig]
  , sigFallthrough :: !(Maybe Int)
  }
  deriving stock (Eq, Show)

-- | A specialised libfunc.
data Libfunc = Libfunc
  { lfGeneric :: !String
  , lfKind :: !Kind
  , lfSig :: !Signature
  }
  deriving stock (Eq, Show)

-- | Every declared type and libfunc of a program, specialised.
data Registry = Registry
  { regTypes :: !(Map TypeId TypeEntry)
  , regTypeByLong :: !(Map LongId TypeId)
  , regLibfuncs :: !(Map LibfuncId Libfunc)
  , regFunctions :: !(Map FunctionId Function)
  }

-- | Why a program cannot be compiled.
data RegistryError
  = Unsupported !String !String
  -- ^ Generic libfunc id outside the subset, and the concrete libfunc's debug name.
  | UnsupportedType !String
  | SpecializationError !String !String
  -- ^ Concrete libfunc or type name, reason.
  | MissingDeclaration !String
  deriving stock (Eq, Show)

-- | The generic libfunc ids this compiler implements, in the form they appear in @libfuncs/@.
supportedGenericLibfuncs :: Set String
supportedGenericLibfuncs =
  Set.fromList $
    [ "felt252_add", "felt252_sub", "felt252_mul", "felt252_div"
    , "felt252_add_const", "felt252_sub_const", "felt252_mul_const", "felt252_div_const"
    , "felt252_const", "felt252_is_zero"
    , "store_temp", "rename"
    , "drop", "dup", "jump", "branch_align"
    , "enable_ap_tracking", "disable_ap_tracking", "revoke_ap_tracking"
    , "function_call", "const_as_immediate"
    , "struct_construct", "struct_deconstruct", "struct_snapshot_deconstruct"
    , "enum_init", "enum_match", "enum_snapshot_match"
    , "u128_guarantee_mul", "u128_mul_guarantee_verify"
    , "upcast", "downcast", "snapshot_take", "unwrap_non_zero"
    , "array_new", "array_append"
    , "withdraw_gas", "withdraw_gas_all", "redeposit_gas", "get_builtin_costs"
    , "alloc_local", "store_local", "finalize_locals"
    , "bounded_int_add", "bounded_int_sub", "bounded_int_mul", "bounded_int_trim_min"
    , "bounded_int_trim_max", "bounded_int_div_rem", "u512_safe_divmod_by_u256", "bounded_int_constrain", "enum_from_bounded_int"
    , "bitwise", "pedersen", "hades_permutation", "u256_safe_divmod", "u128s_from_felt252"
    , "bool_not_impl", "array_pop_front", "array_snapshot_pop_front", "array_snapshot_pop_back"
    , "array_get", "array_len", "array_slice", "unbox", "const_as_box", "null"
    , "nullable_from_box", "match_nullable", "bytes31_to_felt252", "bytes31_try_from_felt252"
    , "u256_sqrt", "ec_point_try_new_nz", "ec_point_unwrap", "ec_state_init", "ec_state_add_mul"
    , "ec_state_try_finalize_nz", "keccak_syscall", "u128_byte_reverse"
    , "sha256_process_block_syscall", "sha256_state_handle_init", "sha256_state_handle_digest"
    , "array_snapshot_multi_pop_front"
    , "felt252_dict_new", "felt252_dict_squash", "felt252_dict_entry_get"
    , "felt252_dict_entry_finalize", "u256_is_zero"
    ]
      <> concat
        [ [ w <> "_const", w <> "_overflowing_add", w <> "_overflowing_sub", w <> "_eq"
          , w <> "_is_zero", w <> "_safe_divmod", w <> "_to_felt252", w <> "_sqrt"
          ]
          <> [w <> "_wide_mul" | u /= U128]
          <> [w <> "_bitwise" | u /= U128]
          <> [w <> "_try_from_felt252" | u /= U128]
        | u <- [minBound .. maxBound]
        , let w = uintName u
        ]
      <> concat
        [ [ w <> "_const", w <> "_to_felt252", w <> "_eq", w <> "_diff", w <> "_overflowing_add_impl"
          , w <> "_overflowing_sub_impl"
          ]
          <> [w <> "_wide_mul" | bits /= 128]
        | bits <- sintWidths
        , let w = "i" <> show bits
        ]

sintWidths :: [Int]
sintWidths = [8, 16, 32, 64, 128]

builtinTypes :: [String]
builtinTypes =
  [ "RangeCheck", "RangeCheck96", "Bitwise", "Pedersen", "Poseidon", "EcOp", "GasBuiltin"
  , "BuiltinCosts", "SegmentArena", "System", "AddMod", "MulMod"
  ]

-- | Builds the registry, rejecting the first unsupported libfunc (in declaration order), then
-- the first unsupported type.
buildRegistry :: Program -> Either RegistryError Registry
buildRegistry p = do
  case find (\d -> longGeneric (ldLong d) `Set.notMember` supportedGenericLibfuncs) (progLibfuncs p) of
    Just d -> Left (Unsupported (longGeneric (ldLong d)) (libfuncName p (ldId d)))
    Nothing -> pure ()
  types <- foldM addType Map.empty (progTypes p)
  let byLong = Map.fromList [(tdLong d, tdId d) | d <- progTypes p]
      functions = Map.fromList [(fnId f, f) | f <- progFunctions p]
      partial = Registry types byLong Map.empty functions
  libfuncs <-
    Map.fromList
      <$> traverse (\d -> (ldId d,) <$> specialise partial (libfuncName p (ldId d)) (ldLong d)) (progLibfuncs p)
  pure partial {regLibfuncs = libfuncs}
  where
    addType acc d = do
      core <- coreType (typeName p (tdId d)) (tdLong d)
      info <- maybe (Left (SpecializationError (typeName p (tdId d)) "missing declared_type_info")) Right (tdInfo d)
      let size = sizeOf acc core info
      pure (Map.insert (tdId d) (TypeEntry core info size) acc)

coreType :: String -> LongId -> Either RegistryError CoreType
coreType name (LongId g args) = case (g, args) of
  ("felt252", []) -> pure TyFelt252
  ("u8", []) -> pure (TyUint U8)
  ("u16", []) -> pure (TyUint U16)
  ("u32", []) -> pure (TyUint U32)
  ("u64", []) -> pure (TyUint U64)
  ("u128", []) -> pure (TyUint U128)
  ("i8", []) -> pure (TySint 8)
  ("i16", []) -> pure (TySint 16)
  ("i32", []) -> pure (TySint 32)
  ("i64", []) -> pure (TySint 64)
  ("i128", []) -> pure (TySint 128)
  (b, []) | b `elem` builtinTypes -> pure (TyBuiltin b)
  ("NonZero", [ArgType t]) -> pure (TyNonZero t)
  ("Snapshot", [ArgType t]) -> pure (TySnapshot t)
  ("Uninitialized", [ArgType t]) -> pure (TyUninitialized t)
  ("Box", [ArgType t]) -> pure (TyBox t)
  ("Array", [ArgType t]) -> pure (TyArray t)
  ("Struct", ArgUserType _ : ms) -> TyStruct <$> traverse member ms
  ("Enum", ArgUserType _ : vs) -> TyEnum <$> traverse member vs
  ("Const", ArgType t : rest) -> pure (TyConst t rest)
  ("BoundedInt", [ArgValue lo, ArgValue hi]) -> pure (TyBoundedInt lo hi)
  ("U128MulGuarantee", []) -> pure TyU128MulGuarantee
  ("bytes31", []) -> pure TyBytes31
  ("Nullable", [ArgType t]) -> pure (TyNullable t)
  ("EcPoint", []) -> pure TyEcPoint
  ("EcState", []) -> pure TyEcState
  ("Sha256StateHandle", []) -> pure TySha256StateHandle
  ("Felt252Dict", [ArgType t]) -> pure (TyFelt252Dict t)
  ("Felt252DictEntry", [ArgType t]) -> pure (TyFelt252DictEntry t)
  ("SquashedFelt252Dict", [ArgType t]) -> pure (TySquashedFelt252Dict t)
  _ -> Left (UnsupportedType name)
  where
    member = \case
      ArgType t -> pure t
      _ -> Left (SpecializationError name "struct and enum members must be types")

sizeOf :: Map TypeId TypeEntry -> CoreType -> TypeInfo -> Maybe Int
sizeOf known core info = case core of
  TyFelt252 -> Just 1
  TyUint _ -> Just 1
  TySint _ -> Just 1
  TyBuiltin _ -> Just 1
  TyBox _ -> Just 1
  TyBoundedInt _ _ -> Just 1
  TyArray _ -> Just 2
  TyNonZero t -> dep t
  TySnapshot t -> dep t
  TyUninitialized t -> dep t
  TyU128MulGuarantee -> Just 4
  TyBytes31 -> Just 1
  TyNullable _ -> Just 1
  TyEcPoint -> Just 2
  TyEcState -> Just 3
  TySha256StateHandle -> Just 1
  TyFelt252Dict _ -> Just 1
  TyFelt252DictEntry _ -> Just 1
  TySquashedFelt252Dict _ -> Just 2
  TyEnum vs -> (+ 1) . maximum . (0 :) <$> traverse dep vs
  TyStruct ms
    | infoStorable info -> sum <$> traverse dep ms
    | otherwise -> Nothing
  TyConst _ _ -> Nothing
  where
    dep t = Map.lookup t known >>= teSize

-- | A declared type.
lookupType :: Registry -> TypeId -> Maybe TypeEntry
lookupType r t = Map.lookup t (regTypes r)

-- | A specialised libfunc.
lookupLibfunc :: Registry -> LibfuncId -> Maybe Libfunc
lookupLibfunc r l = Map.lookup l (regLibfuncs r)

-- | Cells a type occupies.
typeSize :: Registry -> TypeId -> Maybe Int
typeSize r t = lookupType r t >>= teSize

-- | The values a numeric type can take (upstream @Range::from_type_info@).
typeRange :: Registry -> TypeId -> Maybe Range
typeRange r t = lookupType r t >>= rangeOf . teCore

rangeOf :: CoreType -> Maybe Range
rangeOf = \case
  TyFelt252 -> Just (Range (1 - primeP) primeP)
  TyUint w -> Just (Range 0 (uintLimit w))
  TySint bits -> let h = 2 ^ (bits - 1) in Just (Range (negate h) h)
  TyBoundedInt lo hi -> Just (Range lo (hi + 1))
  TyBytes31 -> Just (Range 0 (2 ^ (248 :: Int)))
  _ -> Nothing

-- | Upstream @BoundedIntDivRemAlgorithm@.
data DivRemAlgorithm = KnownSmallRhs | KnownSmallQuotient !Integer | KnownSmallLhs !Integer
  deriving stock (Eq, Show)

-- | Upstream @BoundedIntDivRemAlgorithm::try_new@.
divRemAlgorithm :: Range -> Range -> Maybe DivRemAlgorithm
divRemAlgorithm lhs rhs = do
  let qMax = (rangeUpper lhs - 1) `div` max (rangeLower rhs) 1
  require (qMax < u128Bound)
  require (rangeUpper rhs <= u128Bound + 1)
  if rangeUpper rhs * u128Bound < primeP
    then Just KnownSmallRhs
    else do
      let qUpper = qMax + 1
      if qUpper * u128Bound < primeP
        then Just (KnownSmallQuotient qUpper)
        else do
          let r = isqrt (rangeUpper lhs)
              root = if r * r /= rangeUpper lhs then r + 1 else r
          require (root * u128Bound < primeP)
          require (root < u128Bound)
          Just (KnownSmallLhs root)
  where
    require c = if c then Just () else Nothing

-- | Integer square root (floor), as @BigInt::sqrt@.
isqrt :: Integer -> Integer
isqrt n
  | n < 2 = n
  | otherwise = go n
  where
    go x = let y = (x + n `div` x) `div` 2 in if y >= x then x else go y

-- | Upstream @get_variant_selector@.
variantSelector :: Int -> Int -> Int
variantSelector n i = if n <= 2 then i else (n - i) * 2 - 1

-- | The cells of a @Const<...>@ type, as upstream @extract_const_value@ lays them out.
constValues :: Registry -> TypeId -> Either String [Integer]
constValues r = go
  where
    go ty = do
      entry <- maybe (Left "unknown const type") Right (lookupType r ty)
      case teCore entry of
        TyConst inner args -> do
          innerEntry <- maybe (Left "unknown const inner type") Right (lookupType r inner)
          case (teCore innerEntry, args) of
            (TyStruct _, _) -> concat <$> traverse member args
            (TyEnum variants, [ArgValue idx, ArgType v]) -> do
              let i = fromInteger idx
              when (i < 0 || i >= length variants) (Left "const enum variant out of range")
              full <- maybe (Left "unsized enum") Right (teSize innerEntry)
              vsize <- maybe (Left "unsized variant") Right (typeSize r (variants !! i))
              rest <- go v
              pure (toInteger (variantSelector (length variants) i) : replicate (full - vsize - 1) 0 <> rest)
            (TyNonZero _, [ArgType t]) -> go t
            (_, [ArgValue v]) -> pure [v]
            _ -> Left "const data does not match the declared const type"
        _ -> Left "unsupported const type"
    member = \case
      ArgType t -> go t
      _ -> Left "const data does not match the declared const type"

-- Specialisation ------------------------------------------------------------------------------

type Spec = Either RegistryError

specialise :: Registry -> String -> LongId -> Spec Libfunc
specialise r name (LongId g args) = Libfunc g <$> kind <*> signature
  where
    bad :: String -> Spec a
    bad = Left . SpecializationError name
    concrete gid as = maybe (Left (MissingDeclaration (name <> ": " <> gid))) Right (Map.lookup (LongId gid as) (regTypeByLong r))
    felt = concrete "felt252" []
    rangeCheck = concrete "RangeCheck" []
    nonZero t = concrete "NonZero" [ArgType t]
    arrayOf t = concrete "Array" [ArgType t]
    entry t = maybe (bad "unknown type argument") Right (lookupType r t)
    info t = teInfo <$> entry t
    zero t = infoZeroSized <$> info t
    snapshotOf t = do
      i <- info t
      if infoDuplicatable i then pure t else concrete "Snapshot" [ArgType t]
    single = case args of
      [ArgType t] -> pure t
      _ -> bad "expected a single type argument"
    two = case args of
      [ArgType a, ArgType b] -> pure (a, b)
      _ -> bad "expected two type arguments"
    noArgs = unless (null args) (bad "expected no generic arguments")
    nonBranch ps outs ch = Signature ps [BranchSig outs ch] (Just 0)
    builtinOut t = OutVar t (Deferred DAddConst)
    uintOf w = concrete (uintName w) []
    uintWidth = find (\w -> any (\suffix -> g == uintName w <> suffix) uintSuffixes) [minBound .. maxBound]
    uintSuffixes = ["_const", "_overflowing_add", "_overflowing_sub", "_eq", "_is_zero", "_safe_divmod", "_to_felt252", "_wide_mul", "_bitwise", "_sqrt", "_try_from_felt252"]
    uintOp w = drop (length (uintName w)) g
    sintSuffixes = ["_const", "_to_felt252", "_eq", "_diff", "_overflowing_add_impl", "_overflowing_sub_impl", "_wide_mul"]
    sintWidth = find (\b -> any (\suffix -> g == "i" <> show b <> suffix) sintSuffixes) sintWidths
    sintOp b = drop (length ("i" <> show b)) g
    sintOf b = concrete ("i" <> show b) []
    sintRange b = let h = 2 ^ (b - 1) in (negate h, h - 1)
    u128Ty = uintOf U128
    u32Ty = uintOf U32
    boxOf t = concrete "Box" [ArgType t]
    nullableOf t = concrete "Nullable" [ArgType t]
    boundedInt lo hi = concrete "BoundedInt" [ArgValue lo, ArgValue hi]
    gasTy = concrete "GasBuiltin" []
    builtinCostsTy = concrete "BuiltinCosts" []
    unitTy = concrete "Struct" [ArgUserType tupleUserType]
    boolTy = unitTy >>= \u -> concrete "Enum" [ArgUserType boolUserType, ArgType u, ArgType u]
    u256Ty = u128Ty >>= \u -> concrete "Struct" [ArgUserType u256UserType, ArgType u, ArgType u]
    -- Upstream @Range::from_type@, looking through @NonZero@ when asked to.
    numericRange t = rangeOfType t
    nzInner t = entry t >>= \e -> case teCore e of
      TyNonZero inner -> pure (Just inner)
      _ -> pure Nothing
    boundedArgs = do
      (lhs, rhs) <- two
      (,,,) lhs rhs <$> numericRange lhs <*> numericRange rhs
    constInner c = entry c >>= \e -> case teCore e of
      TyConst inner _ -> pure inner
      _ -> bad "not a const type"
    divRemSig = do
      (lhs, rhs, lr, rr) <- boundedArgs
      when (rangeLower lr < 0 || rangeLower rr < 0) (bad "negative div_rem operand")
      when (divRemAlgorithm lr rr == Nothing) (bad "no div_rem algorithm")
      when (rangeUpper rr < 2) (bad "div_rem by a range below 2")
      let qMin = rangeLower lr `quot` (rangeUpper rr - 1)
          qMax = (rangeUpper lr - 1) `quot` max (rangeLower rr) 1
      rc <- rangeCheck
      nz <- nonZero rhs
      qTy <- boundedInt qMin qMax
      rTy <- boundedInt 0 (rangeUpper rr - 2)
      pure (nonBranch [rc, lhs, nz] [builtinOut rc, OutVar qTy SimpleDerefs, OutVar rTy SimpleDerefs] (SApKnown False))
    constrainArgs = case args of
      [ArgType t, ArgValue b] -> do
        inner <- nzInner t
        rng <- numericRange (maybe t id inner)
        unless (rangeLower rng < b && b < rangeUpper rng) (bad "boundary outside the range")
        pure (t, b, inner, rng)
      _ -> bad "expected a type and a boundary"
    trimArgs isMax = do
      t <- single
      rng <- rangeOfType t
      let (lo, hi, trimmed) =
            if isMax
              then (rangeLower rng, rangeUpper rng - 2, rangeUpper rng - 1)
              else (rangeLower rng + 1, rangeUpper rng - 1, rangeLower rng)
      pure (t, lo, hi, trimmed)
    feltOp = \case
      "add" -> Just FAdd
      "sub" -> Just FSub
      "mul" -> Just FMul
      "div" -> Just FDiv
      _ -> Nothing
    structMembers t = entry t >>= \e -> case teCore e of
      TyStruct ms -> pure ms
      _ -> bad "not a struct"
    enumVariants t = entry t >>= \e -> case teCore e of
      TyEnum vs -> pure vs
      _ -> bad "not an enum"
    rangeOfType t = maybe (bad "not a numeric type") pure (typeRange r t)
    function = case args of
      [ArgUserFunc f] -> maybe (bad "unknown function") pure (Map.lookup f (regFunctions r))
      _ -> bad "expected a user function"
    downcastRanges = do
      (from, to) <- two
      fromR <- rangeOfType from
      toR0 <- rangeOfType to
      let lo = max (rangeLower fromR) (rangeLower toR0)
          hi = min (rangeUpper fromR) (rangeUpper toR0)
      when (lo >= hi) (bad "empty downcast range")
      let toR = Range lo hi
      unless (isSmallRange toR) (bad "downcast target is not a small range")
      unless (isSmallRange fromR) (bad "downcast from a full felt252 range is outside the supported subset")
      let sameTy = from == to && rangeLower fromR == 0
          above = sameTy || rangeUpper toR < rangeUpper fromR
          below = not sameTy && rangeLower toR > rangeLower fromR
      pure (from, to, fromR, toR, above, below)

    kind :: Spec Kind
    kind = case g of
      _ | Just op <- stripFelt g "felt252_" "", Just o <- feltOp op -> noArgs >> pure (KFeltBinOp o)
      _ | Just op <- stripFelt g "felt252_" "_const", Just o <- feltOp op -> case args of
          [ArgValue c] -> do
            when (o == FDiv && c == 0) (bad "division by the zero constant")
            pure (KFeltBinOpConst o c)
          _ -> bad "expected a value argument"
      "felt252_const" -> case args of
        [ArgValue c] -> pure (KFeltConst c)
        _ -> bad "expected a value argument"
      "felt252_is_zero" -> noArgs >> pure KFeltIsZero
      "store_temp" -> KStoreTemp <$> single
      "rename" -> single >> pure KRename
      "drop" -> single >> pure KDrop
      "dup" -> single >> pure KDup
      "jump" -> noArgs >> pure KJump
      "branch_align" -> noArgs >> pure KBranchAlign
      "enable_ap_tracking" -> noArgs >> pure KEnableApTracking
      "disable_ap_tracking" -> noArgs >> pure KDisableApTracking
      "revoke_ap_tracking" -> noArgs >> pure KRevokeApTracking
      "function_call" -> KFunctionCall <$> function
      "const_as_immediate" -> KConstAsImmediate <$> single
      "struct_construct" -> single >> pure KStructConstruct
      "struct_deconstruct" -> KStructDeconstruct <$> single
      "struct_snapshot_deconstruct" -> KStructDeconstruct <$> single
      "enum_init" -> case args of
        [ArgType e, ArgValue i] -> do
          vs <- enumVariants e
          when (i < 0 || i >= toInteger (length vs)) (bad "enum index out of range")
          pure (KEnumInit (fromInteger i) (length vs))
        _ -> bad "expected an enum type and an index"
      "enum_match" -> KEnumMatch <$> single
      "enum_snapshot_match" -> KEnumMatch <$> single
      "u128_guarantee_mul" -> noArgs >> pure KU128GuaranteeMul
      "u128_mul_guarantee_verify" -> noArgs >> pure KU128MulGuaranteeVerify
      "upcast" -> do
        (from, to) <- two
        fr <- rangeOfType from
        tr <- rangeOfType to
        unless (rangeLower tr <= rangeLower fr && rangeUpper fr <= rangeUpper tr) (bad "not an upcast")
        pure KUpcast
      "downcast" -> (\(_, _, fr, tr, a, b) -> KDowncast fr tr a b) <$> downcastRanges
      "snapshot_take" -> single >> pure KSnapshotTake
      "unwrap_non_zero" -> single >> pure KUnwrapNonZero
      "array_new" -> single >> pure KArrayNew
      "array_append" -> KArrayAppend <$> single
      "withdraw_gas" -> noArgs >> pure KWithdrawGas
      "withdraw_gas_all" -> noArgs >> pure KWithdrawGasAll
      "redeposit_gas" -> noArgs >> pure KRedepositGas
      "get_builtin_costs" -> noArgs >> pure KGetBuiltinCosts
      "alloc_local" -> KAllocLocal <$> single
      "store_local" -> KStoreLocal <$> single
      "finalize_locals" -> noArgs >> pure KFinalizeLocals
      "bounded_int_add" -> boundedArgs >> pure (KBoundedIntOp FAdd)
      "bounded_int_sub" -> boundedArgs >> pure (KBoundedIntOp FSub)
      "bounded_int_mul" -> two >> pure (KBoundedIntOp FMul)
      "bounded_int_trim_min" -> (\(_, _, _, v) -> KBoundedIntTrim v) <$> trimArgs False
      "bounded_int_trim_max" -> (\(_, _, _, v) -> KBoundedIntTrim v) <$> trimArgs True
      "bounded_int_div_rem" -> do
        (_, _, lr, rr) <- boundedArgs
        pure (KBoundedIntDivRem lr rr)
      "bounded_int_constrain" -> (\(_, b, _, _) -> KBoundedIntConstrain b) <$> constrainArgs
      "enum_from_bounded_int" -> KEnumFromBoundedInt . length <$> (single >>= enumVariants)
      "bitwise" -> noArgs >> pure KBitwise
      "pedersen" -> noArgs >> pure KPedersen
      "hades_permutation" -> noArgs >> pure KHadesPermutation
      "u256_safe_divmod" -> noArgs >> pure KU256Divmod
      "u256_sqrt" -> noArgs >> pure KU256Sqrt
      "u256_is_zero" -> noArgs >> pure KU256IsZero
      "ec_point_try_new_nz" -> noArgs >> pure KEcTryNew
      "keccak_syscall" -> noArgs >> pure (KSyscall "Keccak" [2] [2] 2)
      "sha256_process_block_syscall" -> noArgs >> pure (KSyscall "Sha256ProcessBlock" [1, 1] [1] 2)
      -- @build_identity@, no cost, no ap change: the same as an integer's @to_felt252@.
      "sha256_state_handle_init" -> noArgs >> pure KUintToFelt
      "sha256_state_handle_digest" -> noArgs >> pure KUintToFelt
      "array_snapshot_multi_pop_front" -> do
        popped <- single
        _ <- fixedArrayElem popped
        maybe (bad "unsized popped type") (pure . KArrayMultiPopFront) (typeSize r popped)
      "u128_byte_reverse" -> noArgs >> pure KU128ByteReverse
      "felt252_dict_new" -> single >> pure KDictNew
      "felt252_dict_squash" -> single >> pure KDictSquash
      "felt252_dict_entry_get" -> single >> pure KDictEntryGet
      "felt252_dict_entry_finalize" -> single >> pure KDictEntryFinalize
      "ec_point_unwrap" -> noArgs >> pure KEcUnwrap
      "ec_state_init" -> noArgs >> pure KEcStateInit
      "ec_state_add_mul" -> noArgs >> pure KEcStateAddMul
      "ec_state_try_finalize_nz" -> noArgs >> pure KEcStateFinalize
      "u512_safe_divmod_by_u256" -> noArgs >> pure KU512DivmodU256
      "u128s_from_felt252" -> noArgs >> pure KU128sFromFelt
      "bool_not_impl" -> noArgs >> pure KBoolNot
      "array_pop_front" -> KArrayPopFront <$> single
      "array_snapshot_pop_front" -> KArrayPopFront <$> single
      "array_snapshot_pop_back" -> KArrayPopBack <$> single
      "array_get" -> KArrayGet <$> single
      "array_len" -> KArrayLen <$> single
      "array_slice" -> KArraySlice <$> single
      "unbox" -> single >> pure KUnbox
      "const_as_box" -> case args of
        [ArgType c, ArgValue seg] -> pure (KConstAsBox (fromInteger seg) c)
        _ -> bad "expected a const type and a segment"
      "null" -> single >> pure KNull
      "nullable_from_box" -> single >> pure KNullableFromBox
      "match_nullable" -> single >> pure KMatchNullable
      "bytes31_to_felt252" -> noArgs >> pure KUintToFelt
      "bytes31_try_from_felt252" -> noArgs >> pure KBytes31TryFromFelt
      _ | Just b <- sintWidth -> case sintOp b of
          "_const" -> case args of
            [ArgValue c] -> pure (KUintConst c)
            _ -> bad "expected a value argument"
          "_to_felt252" -> noArgs >> pure KUintToFelt
          "_eq" -> noArgs >> pure KUintEq
          "_wide_mul" | b /= 128 -> noArgs >> pure KUintWideMul
          "_diff" -> let (lo, hi) = sintRange b in noArgs >> pure (KSintDiff (hi - lo + 1))
          "_overflowing_add_impl" -> let (lo, hi) = sintRange b in noArgs >> pure (KSintOverflowing FAdd lo hi)
          "_overflowing_sub_impl" -> let (lo, hi) = sintRange b in noArgs >> pure (KSintOverflowing FSub lo hi)
          _ -> Left (Unsupported g name)
      _ | Just w <- uintWidth -> case uintOp w of
          "_const" -> case args of
            [ArgValue c] -> pure (KUintConst c)
            _ -> bad "expected a value argument"
          "_overflowing_add" -> noArgs >> pure (KUintOverflowingAdd w)
          "_overflowing_sub" -> noArgs >> pure (KUintOverflowingSub w)
          "_eq" -> noArgs >> pure KUintEq
          "_is_zero" -> noArgs >> pure KUintIsZero
          "_wide_mul" | w /= maxBound -> noArgs >> pure KUintWideMul
          "_safe_divmod" -> noArgs >> pure (KUintDivmod w)
          "_sqrt" -> noArgs >> pure KUintSqrt
          "_to_felt252" -> noArgs >> pure KUintToFelt
          "_bitwise" | w /= maxBound -> noArgs >> pure KBitwise
          "_try_from_felt252" | w /= maxBound -> noArgs >> pure (KUintTryFromFelt (uintLimit w))
          _ -> Left (Unsupported g name)
      _ -> Left (Unsupported g name)

    signature :: Spec Signature
    signature = case g of
      _ | Just op <- stripFelt g "felt252_" "", Just o <- feltOp op -> do
          f <- felt
          second <- if o == FDiv then nonZero f else pure f
          pure (nonBranch [f, second] [OutVar f (if o == FDiv then NewTempVar 0 else Deferred DGeneric)] (SApKnown True))
      _ | Just op <- stripFelt g "felt252_" "_const", Just o <- feltOp op -> do
          f <- felt
          pure (nonBranch [f] [OutVar f (if o == FDiv then NewTempVar 0 else Deferred DGeneric)] (SApKnown True))
      "felt252_const" -> felt >>= \f -> pure (nonBranch [] [OutVar f (Deferred DConst)] (SApKnown True))
      "felt252_is_zero" -> felt >>= isZeroSig
      "store_temp" -> do
        t <- single
        i <- info t
        unless (infoStorable i) (bad "type is not storable")
        pure (nonBranch [t] [OutVar t (if infoZeroSized i then ZeroSized else NewTempVar 0)] (SApKnown True))
      "rename" -> single >>= \t -> pure (castSig t t)
      "drop" -> do
        t <- single
        i <- info t
        unless (infoDroppable i) (bad "type is not droppable")
        pure (nonBranch [t] [] (SApKnown True))
      "dup" -> do
        t <- single
        i <- info t
        unless (infoDuplicatable i) (bad "type is not duplicatable")
        pure (nonBranch [t] [OutVar t (SameAsParam 0), OutVar t (SameAsParam 0)] (SApKnown True))
      "jump" -> pure (Signature [] [BranchSig [] (SApKnown True)] Nothing)
      "branch_align" -> pure (nonBranch [] [] SApBranchAlign)
      "enable_ap_tracking" -> pure (nonBranch [] [] (SApKnown True))
      "disable_ap_tracking" -> pure (nonBranch [] [] (SApKnown True))
      "revoke_ap_tracking" -> pure (nonBranch [] [] SApUnknown)
      "function_call" -> do
        f <- function
        outs <- returnVars (fnRetTypes f)
        pure (nonBranch (fnParamTypes f) outs (SApFunctionCall (fnId f)))
      "const_as_immediate" -> do
        c <- single
        e <- entry c
        case teCore e of
          TyConst inner _ -> pure (nonBranch [] [OutVar inner (Deferred DConst)] (SApKnown True))
          _ -> bad "not a const type"
      "struct_construct" -> do
        s <- single
        ms <- structMembers s
        sz <- zero s
        zs <- traverse zero ms
        let nonZeroIdx = [i | (i, False) <- zip [0 ..] zs]
            ref
              | sz = ZeroSized
              | [i] <- nonZeroIdx = SameAsParam i
              | otherwise = Deferred DGeneric
        pure (nonBranch ms [OutVar s ref] (SApKnown True))
      "struct_deconstruct" -> do
        s <- single
        ms <- structMembers s
        outs <- traverse (\m -> zero m >>= \z -> pure (OutVar m (if z then ZeroSized else PartialParam 0))) ms
        pure (nonBranch [s] outs (SApKnown True))
      "struct_snapshot_deconstruct" -> do
        s <- single
        ms <- structMembers s
        sn <- snapshotOf s
        outs <- traverse (\m -> zero m >>= \z -> snapshotOf m >>= \m' -> pure (OutVar m' (if z then ZeroSized else PartialParam 0))) ms
        pure (nonBranch [sn] outs (SApKnown True))
      "enum_init" -> case args of
        [ArgType e, ArgValue i] -> do
          vs <- enumVariants e
          pure (nonBranch [vs !! fromInteger i] [OutVar e (Deferred DGeneric)] (SApKnown True))
        _ -> bad "expected an enum type and an index"
      "enum_match" -> do
        e <- single
        vs <- enumVariants e
        bs <- traverse (\v -> zero v >>= \z -> pure (BranchSig [OutVar v (if z then ZeroSized else PartialParam 0)] (SApKnown True))) vs
        pure (Signature [e] bs (if null vs then Nothing else Just 0))
      "enum_snapshot_match" -> do
        e <- single
        vs <- enumVariants e
        se <- snapshotOf e
        bs <- traverse (\v -> zero v >>= \z -> snapshotOf v >>= \v' -> pure (BranchSig [OutVar v' (if z then ZeroSized else PartialParam 0)] (SApKnown True))) vs
        pure (Signature [se] bs (if null vs then Nothing else Just 0))
      "u128_guarantee_mul" -> do
        u <- uintOf U128
        gty <- concrete "U128MulGuarantee" []
        pure (nonBranch [u, u] [OutVar u (NewTempVar 0), OutVar u (NewTempVar 1), OutVar gty SimpleDerefs] (SApKnown True))
      "u128_mul_guarantee_verify" -> do
        rc <- rangeCheck
        gty <- concrete "U128MulGuarantee" []
        pure (nonBranch [rc, gty] [builtinOut rc] (SApKnown False))
      "upcast" -> (\(a, b) -> castSig a b) <$> two
      "downcast" -> do
        (from, to, _, _, _, _) <- downcastRanges
        rc <- rangeCheck
        pure
          ( Signature
              [rc, from]
              [ BranchSig [builtinOut rc, OutVar to (SameAsParam 1)] (SApKnown False)
              , BranchSig [builtinOut rc] (SApKnown False)
              ]
              (Just 0)
          )
      "snapshot_take" -> do
        t <- single
        s <- snapshotOf t
        pure (nonBranch [t] [OutVar t (SameAsParam 0), OutVar s (SameAsParam 0)] (SApKnown True))
      "unwrap_non_zero" -> do
        t <- single
        nz <- nonZero t
        pure (castSig nz t)
      "array_new" -> do
        t <- single
        a <- arrayOf t
        pure (nonBranch [] [OutVar a SimpleDerefs] (SApKnown False))
      "array_append" -> do
        t <- single
        a <- arrayOf t
        pure (nonBranch [a, t] [OutVar a (Deferred DAddConst)] (SApKnown True))
      "withdraw_gas" -> do
        rc <- rangeCheck
        gb <- gasTy
        pure (withdrawSig [rc, gb] rc gb)
      "withdraw_gas_all" -> do
        rc <- rangeCheck
        gb <- gasTy
        bc <- builtinCostsTy
        pure (withdrawSig [rc, gb, bc] rc gb)
      "redeposit_gas" -> gasTy >>= \gb -> pure (nonBranch [gb] [OutVar gb (Deferred DGeneric)] (SApKnown False))
      "get_builtin_costs" -> builtinCostsTy >>= \bc -> pure (nonBranch [] [OutVar bc (Deferred DGeneric)] (SApKnown False))
      "alloc_local" -> do
        t <- single
        z <- zero t
        u <- concrete "Uninitialized" [ArgType t]
        pure (nonBranch [] [OutVar u (if z then ZeroSized else NewLocalVar)] (SApKnown True))
      "store_local" -> do
        t <- single
        z <- zero t
        i <- info t
        unless (infoStorable i) (bad "type is not storable")
        u <- concrete "Uninitialized" [ArgType t]
        pure (nonBranch [u, t] [OutVar t (if z then ZeroSized else NewLocalVar)] (SApKnown True))
      "finalize_locals" -> pure (nonBranch [] [] (SApKnown False))
      "bounded_int_add" -> do
        (lhs, rhs, lr, rr) <- boundedArgs
        res <- boundedInt (rangeLower lr + rangeLower rr) ((rangeUpper lr - 1) + (rangeUpper rr - 1))
        pure (nonBranch [lhs, rhs] [OutVar res (Deferred DGeneric)] (SApKnown True))
      "bounded_int_sub" -> do
        (lhs, rhs, lr, rr) <- boundedArgs
        res <- boundedInt (rangeLower lr - (rangeUpper rr - 1)) ((rangeUpper lr - 1) - rangeLower rr)
        pure (nonBranch [lhs, rhs] [OutVar res (Deferred DGeneric)] (SApKnown True))
      "bounded_int_mul" -> do
        (lhs, rhs) <- two
        ln <- nzInner lhs
        rn <- nzInner rhs
        when ((ln == Nothing) /= (rn == Nothing)) (bad "mixed NonZero operands")
        lr <- numericRange (maybe lhs id ln)
        rr <- numericRange (maybe rhs id rn)
        let extremes =
              [ rangeLower lr * rangeLower rr
              , rangeLower lr * (rangeUpper rr - 1)
              , (rangeUpper lr - 1) * rangeLower rr
              , (rangeUpper lr - 1) * (rangeUpper rr - 1)
              ]
        res <- boundedInt (minimum extremes) (maximum extremes)
        out <- if ln == Nothing then pure res else nonZero res
        pure (nonBranch [lhs, rhs] [OutVar out (Deferred DGeneric)] (SApKnown True))
      "bounded_int_trim_min" -> trimSig False
      "bounded_int_trim_max" -> trimSig True
      "bounded_int_div_rem" -> divRemSig
      "bounded_int_constrain" -> do
        (t, b, inner, rng) <- constrainArgs
        rc <- rangeCheck
        let branch lo hi = do
              res0 <- boundedInt lo (hi - 1)
              res <- if inner == Nothing then pure res0 else nonZero res0
              pure (BranchSig [builtinOut rc, OutVar res (SameAsParam 1)] (SApKnown False))
        low <- branch (rangeLower rng) b
        high <- branch b (rangeUpper rng)
        pure (Signature [rc, t] [low, high] (Just 0))
      "enum_from_bounded_int" -> do
        e <- single
        vs <- enumVariants e
        input <- boundedInt 0 (toInteger (length vs) - 1)
        pure $
          if length vs <= 2
            then castSig input e
            else nonBranch [input] [OutVar e (Deferred DGeneric)] (SApKnown False)
      "bitwise" -> u128Ty >>= bitwiseSig
      "pedersen" -> do
        p <- concrete "Pedersen" []
        f <- felt
        pure (nonBranch [p, f, f] [builtinOut p, OutVar f (Deferred DGeneric)] (SApKnown True))
      "hades_permutation" -> do
        p <- concrete "Poseidon" []
        f <- felt
        let o = OutVar f (Deferred DGeneric)
        pure (nonBranch [p, f, f, f] [builtinOut p, o, o, o] (SApKnown True))
      "u256_safe_divmod" -> do
        rc <- rangeCheck
        u <- u256Ty
        nz <- nonZero u
        gty <- concrete "U128MulGuarantee" []
        pure (nonBranch [rc, u, nz] [builtinOut rc, OutVar u SimpleDerefs, OutVar u SimpleDerefs, OutVar gty SimpleDerefs] (SApKnown False))
      "sha256_process_block_syscall" -> do
        h <- concrete "Sha256StateHandle" []
        block <- u32FixedArrayBox 16
        syscallSig [h, block] [h]
      "sha256_state_handle_init" -> do
        h <- concrete "Sha256StateHandle" []
        st <- u32FixedArrayBox 8
        pure (nonBranch [st] [OutVar h (Deferred DGeneric)] (SApKnown False))
      "sha256_state_handle_digest" -> do
        h <- concrete "Sha256StateHandle" []
        st <- u32FixedArrayBox 8
        pure (nonBranch [h] [OutVar st (Deferred DGeneric)] (SApKnown False))
      "array_snapshot_multi_pop_front" -> do
        popped <- single
        t <- fixedArrayElem popped
        rc <- rangeCheck
        sa <- arrayOf t >>= snapshotOf
        bx <- boxOf popped >>= snapshotOf
        pure
          ( Signature
              [rc, sa]
              [ BranchSig [builtinOut rc, OutVar sa SimpleDerefs, OutVar bx (PartialParam 1)] (SApKnown False)
              , BranchSig [builtinOut rc, OutVar sa (SameAsParam 1)] (SApKnown False)
              ]
              (Just 0)
          )
      "keccak_syscall" -> do
        u64 <- uintOf U64
        spanTy <- arrayOf u64 >>= snapshotOf >>= \sa -> concrete "Struct" [ArgUserType spanU64UserType, ArgType sa]
        u256Ty >>= syscallSig [spanTy] . pure
      -- Upstream @extensions/modules/felt252_dict.rs@.
      "felt252_dict_new" -> do
        t <- single
        sa <- concrete "SegmentArena" []
        dict <- concrete "Felt252Dict" [ArgType t]
        pure (nonBranch [sa] [builtinOut sa, OutVar dict (Deferred DGeneric)] (SApKnown False))
      "felt252_dict_squash" -> do
        t <- single
        rc <- rangeCheck
        gb <- gasTy
        sa <- concrete "SegmentArena" []
        dict <- concrete "Felt252Dict" [ArgType t]
        squashed <- concrete "SquashedFelt252Dict" [ArgType t]
        pure
          ( nonBranch
              [rc, gb, sa, dict]
              [OutVar rc (NewTempVar 0), OutVar gb (NewTempVar 1), OutVar sa (NewTempVar 2), OutVar squashed (NewTempVar 3)]
              SApUnknown
          )
      "felt252_dict_entry_get" -> do
        t <- single
        f <- felt
        dict <- concrete "Felt252Dict" [ArgType t]
        entryTy <- concrete "Felt252DictEntry" [ArgType t]
        pure (nonBranch [dict, f] [OutVar entryTy (Deferred DAddConst), OutVar t (Deferred DGeneric)] (SApKnown True))
      "felt252_dict_entry_finalize" -> do
        t <- single
        dict <- concrete "Felt252Dict" [ArgType t]
        entryTy <- concrete "Felt252DictEntry" [ArgType t]
        pure (nonBranch [entryTy, t] [OutVar dict (SameAsParam 0)] (SApKnown True))
      "u128_byte_reverse" -> do
        bw <- concrete "Bitwise" []
        u <- u128Ty
        pure (nonBranch [bw, u] [builtinOut bw, OutVar u (Deferred DGeneric)] (SApKnown False))
      "ec_point_try_new_nz" -> do
        f <- felt
        nz <- concrete "EcPoint" [] >>= nonZero
        pure (Signature [f, f] [BranchSig [OutVar nz (Deferred DGeneric)] (SApKnown False), BranchSig [] (SApKnown False)] (Just 0))
      "ec_point_unwrap" -> do
        f <- felt
        nz <- concrete "EcPoint" [] >>= nonZero
        pure (nonBranch [nz] [OutVar f (PartialParam 0), OutVar f (PartialParam 0)] (SApKnown True))
      "ec_state_init" -> do
        st <- concrete "EcState" []
        pure (nonBranch [] [OutVar st (NewTempVar 0)] (SApKnown False))
      "ec_state_add_mul" -> do
        ec <- concrete "EcOp" []
        st <- concrete "EcState" []
        f <- felt
        nz <- concrete "EcPoint" [] >>= nonZero
        pure (nonBranch [ec, st, f, nz] [builtinOut ec, OutVar st (Deferred DGeneric)] (SApKnown True))
      "ec_state_try_finalize_nz" -> do
        st <- concrete "EcState" []
        nz <- concrete "EcPoint" [] >>= nonZero
        pure (Signature [st] [BranchSig [OutVar nz (NewTempVar 0)] (SApKnown False), BranchSig [] (SApKnown False)] (Just 0))
      "u256_is_zero" -> u256Ty >>= isZeroSig
      "u256_sqrt" -> do
        rc <- rangeCheck
        u <- u256Ty
        w <- u128Ty
        pure (nonBranch [rc, u] [builtinOut rc, OutVar w SimpleDerefs] (SApKnown False))
      "u512_safe_divmod_by_u256" -> do
        rc <- rangeCheck
        u <- u256Ty
        nz <- nonZero u
        u512 <- u128Ty >>= \w -> concrete "Struct" [ArgUserType u512UserType, ArgType w, ArgType w, ArgType w, ArgType w]
        gty <- concrete "U128MulGuarantee" []
        let gu = OutVar gty SimpleDerefs
        pure (nonBranch [rc, u512, nz] [builtinOut rc, OutVar u512 SimpleDerefs, OutVar u SimpleDerefs, gu, gu, gu, gu, gu] (SApKnown False))
      "u128s_from_felt252" -> do
        rc <- rangeCheck
        f <- felt
        u <- u128Ty
        pure
          ( Signature
              [rc, f]
              [ BranchSig [builtinOut rc, OutVar u (SameAsParam 1)] (SApKnown False)
              , BranchSig [builtinOut rc, OutVar u (NewTempVar 0), OutVar u (NewTempVar 1)] (SApKnown False)
              ]
              (Just 0)
          )
      "bool_not_impl" -> boolTy >>= \b -> pure (nonBranch [b] [OutVar b (Deferred DGeneric)] (SApKnown False))
      "array_pop_front" -> do
        t <- single
        a <- arrayOf t
        bx <- boxOf t
        pure (popSig a bx (PartialParam 0))
      "array_snapshot_pop_front" -> do
        t <- single
        sa <- arrayOf t >>= snapshotOf
        bx <- snapshotOf t >>= boxOf
        pure (popSig sa bx (PartialParam 0))
      "array_snapshot_pop_back" -> do
        t <- single
        sa <- arrayOf t >>= snapshotOf
        bx <- snapshotOf t >>= boxOf
        pure (popSig sa bx (Deferred DGeneric))
      "array_get" -> do
        t <- single
        rc <- rangeCheck
        sa <- arrayOf t >>= snapshotOf
        idx <- u32Ty
        bx <- snapshotOf t >>= boxOf
        pure
          ( Signature
              [rc, sa, idx]
              [BranchSig [builtinOut rc, OutVar bx (Deferred DGeneric)] (SApKnown False), BranchSig [builtinOut rc] (SApKnown False)]
              (Just 0)
          )
      "array_len" -> do
        t <- single
        sa <- arrayOf t >>= snapshotOf
        idx <- u32Ty
        pure (nonBranch [sa] [OutVar idx (Deferred DGeneric)] (SApKnown False))
      "array_slice" -> do
        t <- single
        rc <- rangeCheck
        sa <- arrayOf t >>= snapshotOf
        idx <- u32Ty
        pure
          ( Signature
              [rc, sa, idx, idx]
              [BranchSig [builtinOut rc, OutVar sa (Deferred DGeneric)] (SApKnown False), BranchSig [builtinOut rc] (SApKnown False)]
              (Just 0)
          )
      "unbox" -> do
        t <- single
        z <- zero t
        bx <- boxOf t
        pure (nonBranch [bx] [OutVar t (if z then ZeroSized else Deferred DGeneric)] (SApKnown True))
      "const_as_box" -> case args of
        [ArgType c, ArgValue _] -> do
          inner <- constInner c
          bx <- boxOf inner
          pure (nonBranch [] [OutVar bx (NewTempVar 0)] (SApKnown False))
        _ -> bad "expected a const type and a segment"
      "null" -> do
        t <- single
        n <- nullableOf t
        pure (nonBranch [] [OutVar n (Deferred DGeneric)] (SApKnown True))
      "nullable_from_box" -> do
        t <- single
        castSig <$> boxOf t <*> nullableOf t
      "match_nullable" -> do
        t <- single
        n <- nullableOf t
        bx <- boxOf t
        pure (Signature [n] [BranchSig [] (SApKnown True), BranchSig [OutVar bx (SameAsParam 0)] (SApKnown True)] (Just 0))
      "bytes31_to_felt252" -> castSig <$> concrete "bytes31" [] <*> felt
      "bytes31_try_from_felt252" -> do
        rc <- rangeCheck
        f <- felt
        b <- concrete "bytes31" []
        pure
          ( Signature
              [rc, f]
              [BranchSig [builtinOut rc, OutVar b (SameAsParam 1)] (SApKnown False), BranchSig [builtinOut rc] (SApKnown False)]
              (Just 0)
          )
      _ | Just b <- sintWidth -> do
          t <- sintOf b
          case sintOp b of
            "_const" -> pure (nonBranch [] [OutVar t (Deferred DConst)] (SApKnown True))
            "_to_felt252" -> castSig t <$> felt
            "_eq" -> pure (Signature [t, t] [BranchSig [] (SApKnown False), BranchSig [] (SApKnown False)] (Just 0))
            "_wide_mul" | b /= 128 -> do
              res <- sintOf (2 * b)
              pure (nonBranch [t, t] [OutVar res (Deferred DGeneric)] (SApKnown True))
            "_diff" -> do
              rc <- rangeCheck
              u <- uintOf (case b of 8 -> U8; 16 -> U16; 32 -> U32; 64 -> U64; _ -> U128)
              let wrapping = if b == 128 then NewTempVar 0 else Deferred DGeneric
              pure
                ( Signature
                    [rc, t, t]
                    [BranchSig [builtinOut rc, OutVar u (NewTempVar 0)] (SApKnown False), BranchSig [builtinOut rc, OutVar u wrapping] (SApKnown False)]
                    (Just 0)
                )
            op | op `elem` ["_overflowing_add_impl", "_overflowing_sub_impl"] -> do
              rc <- rangeCheck
              let wrapping = OutVar t (Deferred DGeneric)
              pure
                ( Signature
                    [rc, t, t]
                    [ BranchSig [builtinOut rc, OutVar t SimpleDerefs] (SApKnown False)
                    , BranchSig [builtinOut rc, wrapping] (SApKnown False)
                    , BranchSig [builtinOut rc, wrapping] (SApKnown False)
                    ]
                    (Just 0)
                )
            _ -> Left (Unsupported g name)
      _ | Just w <- uintWidth -> do
          t <- uintOf w
          case uintOp w of
            "_const" -> pure (nonBranch [] [OutVar t (Deferred DConst)] (SApKnown True))
            "_overflowing_add" -> overflowing t (NewTempVar 0)
            "_overflowing_sub" -> overflowing t (if w == U128 then NewTempVar 0 else Deferred DGeneric)
            "_eq" -> pure (Signature [t, t] [BranchSig [] (SApKnown False), BranchSig [] (SApKnown False)] (Just 0))
            "_is_zero" -> isZeroSig t
            "_wide_mul" | w /= maxBound -> do
              res <- uintOf (succ w)
              pure (nonBranch [t, t] [OutVar res (Deferred DGeneric)] (SApKnown True))
            "_safe_divmod" -> do
              rc <- rangeCheck
              nz <- nonZero t
              pure (nonBranch [rc, t, nz] [builtinOut rc, OutVar t (NewTempVar 0), OutVar t (NewTempVar 1)] (SApKnown False))
            "_to_felt252" -> castSig t <$> felt
            "_sqrt" -> do
              rc <- rangeCheck
              -- Upstream @SQUARE_ROOT_TYPE_ID@: u8 for u8 and u16, then half the width.
              root <- uintOf (if w == U8 then U8 else pred w)
              pure (nonBranch [rc, t] [builtinOut rc, OutVar root (NewTempVar 0)] (SApKnown False))
            "_bitwise" | w /= maxBound -> bitwiseSig t
            "_try_from_felt252" | w /= maxBound -> do
              rc <- rangeCheck
              f <- felt
              pure
                ( Signature
                    [rc, f]
                    [BranchSig [builtinOut rc, OutVar t (SameAsParam 1)] (SApKnown False), BranchSig [builtinOut rc] (SApKnown False)]
                    (Just 0)
                )
            _ -> Left (Unsupported g name)
      _ -> Left (Unsupported g name)

    -- Upstream @fixed_size_array_ty@ boxed: @Box<[u32; n]>@.
    u32FixedArrayBox n = do
      u <- u32Ty
      concrete "Struct" (ArgUserType tupleUserType : replicate n (ArgType u)) >>= boxOf
    -- Upstream @validate_tuple_and_fetch_ty@: a tuple of one repeated member type.
    fixedArrayElem t = entry t >>= \e -> case teCore e of
      TyStruct (m : ms) | all (== m) ms -> pure m
      _ -> bad "expected a tuple of a single repeated type"
    -- Upstream @SyscallGenericLibfunc@'s signature: gas and system, then the inputs; success
    -- returns the outputs, failure a revert reason.
    syscallSig ins outs = do
      gb <- gasTy
      sys <- concrete "System" []
      reason <- felt >>= arrayOf
      let gbOut = OutVar gb (Deferred DGeneric)
          generic t = OutVar t (Deferred DGeneric)
      pure
        ( Signature
            ([gb, sys] <> ins)
            [ BranchSig ([gbOut, builtinOut sys] <> map generic outs) (SApKnown False)
            , BranchSig [gbOut, builtinOut sys, generic reason] (SApKnown False)
            ]
            (Just 0)
        )
    withdrawSig params rc gb =
      Signature
        params
        [ BranchSig [builtinOut rc, OutVar gb (NewTempVar 0)] (SApKnown False)
        , BranchSig [builtinOut rc, OutVar gb (SameAsParam 1)] (SApKnown False)
        ]
        (Just 0)
    trimSig isMax = do
      (t, lo, hi, trimmed) <- trimArgs isMax
      res <- boundedInt lo hi
      let ch = SApKnown (trimmed == 0)
      pure (Signature [t] [BranchSig [] ch, BranchSig [OutVar res (SameAsParam 0)] ch] (Just 0))
    bitwiseSig t = do
      bw <- concrete "Bitwise" []
      let o = OutVar t (Deferred DGeneric)
      pure (nonBranch [bw, t, t] [builtinOut bw, o, o, o] (SApKnown True))
    popSig arr bx elemRef =
      Signature
        [arr]
        [ BranchSig [OutVar arr (Deferred DAddConst), OutVar bx elemRef] (SApKnown False)
        , BranchSig [OutVar arr (SameAsParam 0)] (SApKnown False)
        ]
        (Just 0)
    castSig from to = nonBranch [from] [OutVar to (SameAsParam 0)] (SApKnown True)
    isZeroSig t = do
      nz <- nonZero t
      pure (Signature [t] [BranchSig [] (SApKnown True), BranchSig [OutVar nz (SameAsParam 0)] (SApKnown True)] (Just 0))
    overflowing t wrapping = do
      rc <- rangeCheck
      pure
        ( Signature
            [rc, t, t]
            [ BranchSig [builtinOut rc, OutVar t (NewTempVar 0)] (SApKnown False)
            , BranchSig [builtinOut rc, OutVar t wrapping] (SApKnown False)
            ]
            (Just 0)
        )
    returnVars = go 0
      where
        go _ [] = pure []
        go k (t : ts) = do
          z <- zero t
          rest <- go (if z then k else k + 1) ts
          pure (OutVar t (if z then ZeroSized else NewTempVar k) : rest)
-- | Upstream @UserTypeId::from_string@ of the core types some signatures name, as the Sierra
-- JSON carries them (the 256-bit id, little-endian u32 digits folded into an integer).
boolUserType, tupleUserType, u256UserType, u512UserType, spanU64UserType :: UserTypeId
-- | @core::array::Span::<core::integer::u64>@.
spanU64UserType = userTypeFromDigits [3082017974, 2927166734, 1067241451, 3378371656, 3561475128, 1645978648, 3158719889, 66595236]
u512UserType = userTypeFromDigits [1158391078, 2692734378, 2558072099, 912487349, 3934671025, 2351117406, 1740169398, 43022999]
boolUserType = userTypeFromDigits [813480306, 3301943960, 3129481326, 2959812592, 2420049613, 1538456759, 1268401617, 52989273]
tupleUserType = userTypeFromDigits [1380714691, 777545161, 640624565, 3564344830, 2506258596, 2515665124, 462026948, 49159723]
u256UserType = userTypeFromDigits [1436093362, 3199161217, 137809529, 1090733744, 1992983881, 3635953396, 3091818690, 39726244]

userTypeFromDigits :: [Integer] -> UserTypeId
userTypeFromDigits = UserTypeId . foldr (\d acc -> acc * 2 ^ (32 :: Int) + d) 0

stripFelt :: String -> String -> String -> Maybe String
stripFelt s prefix suffix
  | take (length prefix) s == prefix
  , let rest = drop (length prefix) s
  , length rest >= length suffix
  , drop (length rest - length suffix) rest == suffix =
      let core = take (length rest - length suffix) rest
       in if '_' `elem` core then Nothing else Just core
  | otherwise = Nothing
