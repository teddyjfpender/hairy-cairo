-- | Concrete types, their sizes, and the shape of a specialised libfunc.
--
-- The sizes reproduce upstream @cairo-lang-sierra-type-size-2.22.0/src/lib.rs@ (cited, not
-- copied). The libfuncs themselves are described in @libfuncs/operations.sierra-ops@.
module HairyCairo.Sierra.Core
  ( Range (..)
  , rangeSize
  , u128Bound
  , primeP
  , ecBeta
  , CoreType (..)
  , TypeEntry (..)
  , UintWidth (..)
  , DeferredKind (..)
  , RefInfo (..)
  , SierraApChange (..)
  , OutVar (..)
  , BranchSig (..)
  , Signature (..)
  , Libfunc (..)
  , Datum (..)
  , ApDelta (..)
  , Price (..)
  , Lowering (..)
  , Input (..)
  , Step (..)
  , Registry (..)
  , RegistryError (..)
  , coreType
  , sizeOf
  , lookupType
  , lookupLibfunc
  , typeSize
  , typeRange
  , integerConstant
  , addressLimit
  , constValues
  , variantSelector
  , enumMatchV2ApChanges
  ) where

import Control.Monad (when)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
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

-- | Upstream @EcPointType::BETA@.
ecBeta :: Integer
ecBeta = 0x6f21413efbe40de150e596d72f7a8c5609ad26c15c915c1f4cdfcb99cee9e89

-- | The STARK prime.
primeP :: Integer
primeP = 2 ^ (251 :: Int) + 17 * 2 ^ (192 :: Int) + 1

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
  | TyCoupon !FunctionId
  | TyIntRange !TypeId
  | TyStruct ![TypeId]
  | TyEnum ![TypeId]
  | TyConst !TypeId ![GenericArg]
  | TyBoundedInt !Integer !Integer
  | TyCircuit !(Maybe Int)
  | TyU32Guarantee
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
-- | A specialised libfunc: its description, evaluated at its generic arguments.
data Libfunc = Libfunc
  { lfGeneric :: !String
  , lfSig :: !Signature
  , lfAp :: ![ApDelta]
  -- ^ Per branch, as is 'lfPrice'.
  , lfPrice :: ![Price]
  , lfBody :: !Lowering
  , lfFact :: ![Datum]
  -- ^ What the operation says about values, for the facts walk. A name and its arguments.
  }
  deriving stock (Eq, Show)

-- | The value of a description's expression.
data Datum
  = VInt !Integer
  | VBool !Bool
  | VStr !String
  | VType !TypeId
  | VTag !UserTypeId
  | VFun !FunctionId
  | VRef !RefInfo
  | VList ![Datum]
  | VSlot !Int
  -- ^ A variable of the code template.
  | VCell !Int !Int
  -- ^ An argument's cell, unchanged.
  | VImm !Integer
  deriving stock (Eq, Show)

-- | A branch's declared @ap@ change: a number, or a rule named @\@rule@ with its arguments.
data ApDelta = ApKnown !Int | ApRule !String ![Datum]
  deriving stock (Eq, Show)

-- | A branch's price: resource counts by name, or a rule of the gas solver.
data Price = Price ![(String, Int)] | PriceRule !String ![Datum]
  deriving stock (Eq, Show)

-- | How the backend lowers the libfunc.
data Lowering
  = Reuse ![[[Datum]]]
  -- ^ The cells of every branch's outputs, without code.
  | Steps ![[(Input, Int)]] ![Step] ![(String, [[Int]])]
  -- ^ How to read each argument's cells and into which slots, the code, and each branch's
  -- label with the slots of its outputs.
  | Algorithm !String ![Datum]
  deriving stock (Eq, Show)

data Input = InDeref | InDerefOrImm | InBuffer !Int | InRaw
  deriving stock (Eq, Show)

-- | One step of an instantiated template, over numbered variables.
data Step
  = STemp !Int
  | SConst !Int !Integer
  | SCopy !Int !Int
  | SLet !Int !Char !Int !Int
  | SAt !Int !Int !Int
  -- ^ The cell at an offset from a pointer.
  | SMaybeTemp !Int !Int
  | SEqual !Int !Int
  | SAssert !Int !Char !Int !Int
  | SQmEqual !Int !Int
  | SPut !Int !Int
  | SGet !Int !Int
  | SJumpNz !Int !String
  | SJump !String
  | SLabel !String
  | SFail
  | SUnreachable
  | SAddAp !Int
  | SHint !String ![(String, Int)] ![(String, Int)]
  | SPad ![Step]
  -- ^ Allocates one cell if the steps leave @ap@ unchanged.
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
builtinTypes :: [String]
builtinTypes =
  [ "RangeCheck", "RangeCheck96", "Bitwise", "Pedersen", "Poseidon", "EcOp", "GasBuiltin", "GasReserve", "qm31"
  , "BuiltinCosts", "SegmentArena", "System", "AddMod", "MulMod"
  , "ContractAddress", "ClassHash", "StorageBaseAddress", "StorageAddress"
  , "Secp256k1Point", "Secp256r1Point", "Sha512StateHandle"
  ]
coreType :: String -> LongId -> Either RegistryError CoreType
coreType name (LongId g args) = case (g, args) of
  ("Coupon", [ArgUserFunc f]) -> pure (TyCoupon f)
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
  ("IntRange", [ArgType t]) -> pure (TyIntRange t)
  ("Struct", ArgUserType _ : ms) -> TyStruct <$> traverse member ms
  ("Enum", ArgUserType _ : vs) -> TyEnum <$> traverse member vs
  ("Const", ArgType t : rest) -> pure (TyConst t rest)
  ("BoundedInt", [ArgValue lo, ArgValue hi]) -> pure (TyBoundedInt lo hi)
  ("BoundedIntGuarantee", [ArgValue 0, ArgValue 4294967295]) -> pure TyU32Guarantee
  ("CircuitInput", [ArgValue k]) | k >= 0 -> pure (TyCircuit Nothing)
  ("Circuit", [ArgType _]) -> pure (TyCircuit Nothing)
  ("InverseGate", [ArgType _]) -> pure (TyCircuit Nothing)
  (op, [ArgType _, ArgType _]) | elem op ["AddModGate", "SubModGate", "MulModGate"] -> pure (TyCircuit Nothing)
  ("CircuitDescriptor", [ArgType _]) -> pure (TyCircuit (Just 4))
  ("CircuitModulus", []) -> pure (TyCircuit (Just 4))
  ("CircuitInputAccumulator", [ArgType _]) -> pure (TyCircuit (Just 2))
  ("CircuitData", [ArgType _]) -> pure (TyCircuit (Just 1))
  ("CircuitOutputs", [ArgType _]) -> pure (TyCircuit (Just 5))
  ("CircuitPartialOutputs", [ArgType _]) -> pure (TyCircuit (Just 6))
  ("CircuitFailureGuarantee", []) -> pure (TyCircuit (Just 8))
  ("U96Guarantee", []) -> pure (TyCircuit (Just 1))
  ("U96LimbsLtGuarantee", [ArgValue n]) | n >= 1 && n <= 4 -> pure (TyCircuit (Just (2 * fromInteger n)))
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
  TyCoupon _ -> Just 0
  TyIntRange _ -> Just 2
  TyNonZero t -> dep t
  TySnapshot t -> dep t
  TyUninitialized t -> dep t
  TyCircuit n -> n
  TyU32Guarantee -> Just 1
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

integerConstant :: CoreType -> [GenericArg] -> Either String Integer
integerConstant t args = case (rangeOf t, args) of
  (Just (Range lo hi), [ArgValue c]) | lo <= c && c < hi -> pure c
  _ -> Left "integer constant outside type range"

addressLimit :: Integer
addressLimit = 2 ^ (251 :: Int)
-- | Upstream @get_variant_selector@.
variantSelector :: Int -> Int -> Int
variantSelector n i = if n <= 2 then i else (n - i) * 2 - 1

-- | Cairo 2.22 allocates one AP cell per search level and one extra to
-- read a boxed selector. An odd range puts its smaller half first.
enumMatchV2ApChanges :: Bool -> Int -> [Int]
enumMatchV2ApChanges boxed n
  | n <= 2 = replicate n base
  | otherwise = descend n base
  where
    base = fromEnum (boxed && n >= 2)
    descend 1 depth = [depth]
    descend size depth =
      let first = size `div` 2
      in descend first (depth + 1) <> descend (size - first) (depth + 1)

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
            (TyNonZero expected, [ArgType t]) -> do
              case teCore <$> lookupType r t of
                Just (TyConst actual _) | actual == expected -> pure ()
                _ -> Left "mismatched NonZero constant type"
              cells <- go t
              when (all (\v -> v `mod` primeP == 0) cells) (Left "zero NonZero constant")
              pure cells
            (TyEcPoint, [ArgValue x, ArgValue y])
              | x == 0 && y == 0 -> pure [0, 0]
              | 0 <= x && x < primeP && 0 <= y && y < primeP
              , (y*y - x*x*x - x - ecBeta) `mod` primeP == 0 -> pure [x, y]
            (TyEcPoint, _) -> Left "invalid point constant"
            (TyNonZero _, _) -> Left "invalid NonZero constant"
            (_, [ArgValue v]) -> pure [v]
            _ -> Left "const data does not match the declared const type"
        _ -> Left "unsupported const type"
    member = \case
      ArgType t -> go t
      _ -> Left "const data does not match the declared const type"
