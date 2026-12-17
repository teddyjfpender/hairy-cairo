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
  | KUintToFelt
  | KU128GuaranteeMul
  | KU128MulGuaranteeVerify
  | KUpcast
  | KDowncast !Range !Range !Bool !Bool
  -- ^ From range, to range (intersected), overflow above, overflow below.
  | KSnapshotTake
  | KUnwrapNonZero
  | KArrayNew
  | KArrayAppend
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
    ]
      <> concat
        [ [ w <> "_const", w <> "_overflowing_add", w <> "_overflowing_sub", w <> "_eq"
          , w <> "_is_zero", w <> "_safe_divmod", w <> "_to_felt252"
          ]
          <> [w <> "_wide_mul" | u /= U128]
        | u <- [minBound .. maxBound]
        , let w = uintName u
        ]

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
  _ -> Nothing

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
    uintSuffixes = ["_const", "_overflowing_add", "_overflowing_sub", "_eq", "_is_zero", "_safe_divmod", "_to_felt252", "_wide_mul"]
    uintOp w = drop (length (uintName w)) g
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
      "array_append" -> single >> pure KArrayAppend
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
          "_to_felt252" -> noArgs >> pure KUintToFelt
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
            _ -> Left (Unsupported g name)
      _ -> Left (Unsupported g name)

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
stripFelt :: String -> String -> String -> Maybe String
stripFelt s prefix suffix
  | take (length prefix) s == prefix
  , let rest = drop (length prefix) s
  , length rest >= length suffix
  , drop (length rest - length suffix) rest == suffix =
      let core = take (length rest - length suffix) rest
       in if '_' `elem` core then Nothing else Just core
  | otherwise = Nothing
