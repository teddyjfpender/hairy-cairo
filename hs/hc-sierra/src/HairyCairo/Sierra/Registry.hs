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
  , ecBeta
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
  , usesSierraExtensions
  , enumMatchV2ApChanges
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
import qualified HairyCairo.Sierra.Circuit as C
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
  | KEnumMatchV2 !Bool ![TypeId]
  -- ^ Boxed input and payload types, with any snapshots applied.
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
  | KStorageBase
  | KSintTryFromFelt !Range
  | KSplitU32
  | KVerifyU32
  | KIntoBox !TypeId
  | KLocalIntoBox
  | KSpanFromTuple !TypeId
  | KTupleFromSpan !TypeId
  | KCheatcode !Integer
  | KCircuit !C.CircuitOp
  | KU256Inv
  | KBoolAnd
  | KBoolXor
  | KBoolOr
  | KStructBoxed ![TypeId]
  | KArrayPopConsume !TypeId
  | KUnspentGas
  | KReserveGas
  | KUtilizeGas
  | KDebugPrint
  | KTrace !Integer
  | KUnsafePanic
  | KEnumBoxed ![TypeId]
  | KRangeNew
  | KRangePop
  | KEcZero
  | KEcIsZero
  | KEcNeg
  | KEcFromX
  | KEcAdd
  | KQmBinary !FeltOp
  | KQmPack
  | KQmUnpack
  | KBlake !Bool
  | KCouponBuy !Function
  | KCouponRefund !Function
  | KCouponCall !Function
  | KDummyCall !Function !Bool
  | KWideTryFromFelt !Int
  | KEcTryNew
  | KEcUnwrap
  | KEcStateInit
  | KEcStateAddMul
  | KEcStateFinalize
  | KSyscall !String ![Int] ![Int] !Int
  -- ^ Upstream @build_syscalls@: the selector, the input sizes and the success output sizes; and
  -- the @arg_size@ of its @syscall_cost@.
  | KArrayMultiPop !Int !Bool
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
    , "sha512_state_handle_init", "sha512_state_handle_digest"
    , "class_hash_to_felt252", "storage_address_to_felt252", "contract_address_to_felt252"
    , "class_hash_const", "storage_base_address_const", "contract_address_const"
    , "contract_address_try_from_felt252", "class_hash_try_from_felt252", "storage_address_try_from_felt252"
    , "storage_address_from_base", "storage_address_from_base_and_offset", "storage_base_address_from_felt252"
    , "bytes31_const"
    , "bounded_int_is_zero", "bounded_int_wrap_non_zero", "u128_to_u32_guarantees"
    , "bounded_int_guarantee_verify"
    , "into_box", "local_into_box", "box_forward_snapshot"
    , "nullable_forward_snapshot", "span_from_tuple", "tuple_from_span"
    , "cheatcode"
    , "u256_guarantee_inv_mod_n"
    , "init_circuit_data", "add_circuit_input", "get_circuit_descriptor", "eval_circuit"
    , "get_circuit_output", "try_into_circuit_modulus", "circuit_failure_guarantee_verify"
    , "into_u96_guarantee", "u96_guarantee_verify", "u96_limbs_less_than_guarantee_verify"
    , "u96_limbs_less_than_guarantee_verify_v2", "u96_single_limb_less_than_guarantee_verify"
    , "bool_and_impl", "bool_or_impl", "bool_xor_impl"
    , "bool_to_felt252", "squashed_felt252_dict_entries", "struct_boxed_deconstruct"
    , "array_pop_front_consume", "array_snapshot_multi_pop_back"
    , "get_available_gas", "get_unspent_gas", "gas_reserve_create"
    , "gas_reserve_utilize", "print", "trace"
    , "unsafe_panic"
    , "enum_boxed_match", "int_range_try_new", "int_range_pop_front"
    , "ec_point_zero", "ec_point_is_zero", "ec_neg"
    , "ec_neg_nz", "ec_point_from_x_nz", "ec_state_add"
    , "m31_add", "m31_sub", "m31_mul"
    , "m31_div", "qm31_add", "qm31_sub"
    , "qm31_mul", "qm31_div", "qm31_pack"
    , "qm31_unpack", "qm31_const", "qm31_is_zero"
    , "qm31_from_m31", "blake2s_compress", "blake2s_finalize"
    , "blake2s_compress_guarantees", "blake2s_finalize_guarantees"
    , "coupon_buy", "coupon_refund", "coupon_call"
    , "dummy_function_call"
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
        [ [ w <> "_const", w <> "_to_felt252", w <> "_try_from_felt252", w <> "_eq", w <> "_diff", w <> "_overflowing_add_impl"
          , w <> "_overflowing_sub_impl"
          ]
          <> [w <> "_wide_mul" | bits /= 128]
        | bits <- sintWidths
        , let w = "i" <> show bits
        ]

      <> [(key <> "_syscall") | (key, _, _, _) <- systemCalls]

-- Protocol selectors and the success branch ABI (Sierra 2.19.6, starknet/).
-- The gas and system arguments and the revert branch are common to every call.
data SystemType
  = Scalar String | FeltSpan | Boolean | U256Value | MaybePoint Bool
  | Execution Int | Sha512Block

systemCalls :: [(String, String, [SystemType], [SystemType])]
systemCalls =
  [ ("storage_read", "StorageRead", [domain, slot], [f])
  , ("storage_write", "StorageWrite", [domain, slot, f], [])
  , ("get_block_hash", "GetBlockHash", [Scalar "u64"], [f])
  , ("get_execution_info", "GetExecutionInfo", [], [Execution 1])
  , ("get_execution_info_v2", "GetExecutionInfo", [], [Execution 2])
  , ("get_execution_info_v3", "GetExecutionInfo", [], [Execution 3])
  , ("get_class_hash_at", "GetClassHashAt", [addr], [hash])
  , ("replace_class", "ReplaceClass", [hash], [])
  , ("call_contract", "CallContract", [addr, f, FeltSpan], [FeltSpan])
  , ("deploy", "Deploy", [hash, f, FeltSpan, Boolean], [addr, FeltSpan])
  , ("meta_tx_v0", "MetaTxV0", [addr, f, FeltSpan, FeltSpan], [FeltSpan])
  , ("library_call", "LibraryCall", [hash, f, FeltSpan], [FeltSpan])
  , ("emit_event", "EmitEvent", [FeltSpan, FeltSpan], [])
  , ("send_message_to_l1", "SendMessageToL1", [f, FeltSpan], [])
  , ("sha512_process_block", "Sha512ProcessBlock", [state, Sha512Block], [state])
  ]
  <> curve "secp256k1" "Secp256k1" False
  <> curve "secp256r1" "Secp256r1" True
  where
    domain = Scalar "u32"
    slot = Scalar "StorageAddress"
    addr = Scalar "ContractAddress"
    hash = Scalar "ClassHash"
    state = Scalar "Sha512StateHandle"
    f = Scalar "felt252"
    curve key selector r1 =
      let pt = Scalar (selector <> "Point")
          op suffix opName = (key <> suffix, selector <> opName,,)
       in [ op "_new" "New" [U256Value, U256Value] [MaybePoint r1]
          , op "_add" "Add" [pt, pt] [pt]
          , op "_mul" "Mul" [pt, U256Value] [pt]
          , op "_get_point_from_x" "GetPointFromX" [U256Value, Boolean] [MaybePoint r1]
          , op "_get_xy" "GetXy" [pt] [U256Value, U256Value]
          ]

sintWidths :: [Int]
sintWidths = [8, 16, 32, 64, 128]

builtinTypes :: [String]
builtinTypes =
  [ "RangeCheck", "RangeCheck96", "Bitwise", "Pedersen", "Poseidon", "EcOp", "GasBuiltin", "GasReserve", "qm31"
  , "BuiltinCosts", "SegmentArena", "System", "AddMod", "MulMod"
  , "ContractAddress", "ClassHash", "StorageBaseAddress", "StorageAddress"
  , "Secp256k1Point", "Secp256r1Point", "Sha512StateHandle"
  ]

-- Keep extensions introduced after the pinned 2.19.6 release out of its
-- libfunc inventory. They have their own compatibility tests and cannot
-- inherit existing certificate claims for similarly named operations.
sierraExtensions :: Set String
sierraExtensions = Set.singleton "enum_match_v2"

usesSierraExtensions :: Program -> Bool
usesSierraExtensions = any ((`Set.member` sierraExtensions) . longGeneric . ldLong) . progLibfuncs

-- | Builds the registry, rejecting the first unsupported libfunc (in declaration order), then
-- the first unsupported type.
buildRegistry :: Program -> Either RegistryError Registry
buildRegistry p = do
  case find (\d -> longGeneric (ldLong d) `Set.notMember` (supportedGenericLibfuncs <> sierraExtensions)) (progLibfuncs p) of
    Just d -> Left (Unsupported (longGeneric (ldLong d)) (libfuncName p (ldId d)))
    Nothing -> pure ()
  types <- foldM addType Map.empty (progTypes p)
  let byLong = Map.fromList [(tdLong d, tdId d) | d <- progTypes p]
      functions = Map.fromList [(fnId f, f) | f <- progFunctions p]
      partial = Registry types byLong Map.empty functions
  -- Check the original integer, before lowering any Const to field cells.
  mapM_ (checkConstant partial) (Map.toList types)
  layouts <- either (Left . SpecializationError "Circuit") Right (C.circuitLayouts tupleUserType p)
  libfuncs <-
    Map.fromList
      <$> traverse (\d -> (ldId d,) <$> specialise layouts partial (libfuncName p (ldId d)) (ldLong d)) (progLibfuncs p)
  pure partial {regLibfuncs = libfuncs}
  where
    checkConstant r (ty, entry) = case teCore entry of
      TyConst inner args -> case teCore <$> lookupType r inner of
        Just t@(TyUint _) -> checkInt t args
        Just t@(TySint _) -> checkInt t args
        Just TyBytes31 -> checkInt TyBytes31 args
        Just (TyBuiltin name) | name == "ClassHash" || name == "ContractAddress" ->
          case args of
            [ArgValue c] | 0 <= c && c < addressLimit -> pure ()
            _ -> reject "constant outside type range"
        Just (TyNonZero expected) | Just TyFelt252 <- teCore <$> lookupType r expected ->
          case args of
            [ArgType c] | Just (TyConst actual [ArgValue v]) <- teCore <$> lookupType r c
                        , actual == expected && v `mod` primeP /= 0 -> pure ()
            _ -> reject "invalid NonZero felt252 constant"
        _ -> pure ()
      _ -> pure ()
      where
        reject = Left . SpecializationError (typeName p ty)
        checkInt t args = either reject (const (pure ())) (integerConstant t args)
    addType acc d = do
      core <- coreType (typeName p (tdId d)) (tdLong d)
      info <- maybe (Left (SpecializationError (typeName p (tdId d)) "missing declared_type_info")) Right (tdInfo d)
      let size = sizeOf acc core info
      pure (Map.insert (tdId d) (TypeEntry core info size) acc)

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

-- Specialisation ------------------------------------------------------------------------------

type Spec = Either RegistryError

specialise :: Map TypeId C.Layout -> Registry -> String -> LongId -> Spec Libfunc
specialise layouts r name (LongId g args) =
  case find (\(key, _, _, _) -> key <> "_syscall" == g) systemCalls of
    Nothing -> Libfunc g <$> kind <*> signature
    Just (_, selector, ins, outs) -> do
      noArgs
      input <- traverse systemType ins
      output <- traverse systemType outs
      let sizes = traverse (\ty -> maybe (bad "unsized syscall argument") pure (typeSize r ty))
      inputCells <- sizes input
      outputCells <- sizes output
      let call = KSyscall selector inputCells outputCells (sum inputCells)
      Libfunc g call <$> syscallSig input output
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
    sintSuffixes = ["_try_from_felt252", "_const", "_to_felt252", "_eq", "_diff", "_overflowing_add_impl", "_overflowing_sub_impl", "_wide_mul"]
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
    record tag fields = concrete "Struct" (ArgUserType tag : map ArgType fields)
    spanOf tag elt = do
      contents <- arrayOf elt >>= snapshotOf
      record tag [contents]
    feltSpan = felt >>= spanOf feltSpanId
    systemType = \case
      Scalar ty -> concrete ty []
      FeltSpan -> feltSpan
      Boolean -> boolTy
      U256Value -> u256Ty
      Sha512Block -> fixedArrayBox U64 16
      MaybePoint r1 -> do
        p <- concrete (if r1 then "Secp256r1Point" else "Secp256k1Point") []
        unit <- unitTy
        concrete "Enum" [ArgUserType (if r1 then optionRId else optionKId), ArgType p, ArgType unit]
      Execution v -> do
        f <- felt
        addr <- concrete "ContractAddress" []
        wide <- u128Ty
        word <- uintOf U64
        felts <- feltSpan
        block <- record blockId [word, word, addr] >>= boxOf
        let common = [f, addr, wide, felts, f, f, f]
        (txTag, infoTag, extra) <- if v == 1 then pure (txId, infoId, []) else do
          resource <- record boundsId [f, word, wide] >>= spanOf boundsSpanId
          mode <- u32Ty
          let limits = [resource, wide, felts, mode, mode, felts]
          case v of
            2 -> pure (tx2Id, info2Id, limits)
            3 -> pure (tx3Id, info3Id, limits <> [felts])
            _ -> bad "unknown execution info version"
        tx <- record txTag (common <> extra) >>= boxOf
        record infoTag [block, tx, addr, addr, f] >>= boxOf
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
    qmOp = case g of
      'q' : 'm' : '3' : '1' : '_' : op -> feltOp op
      'm' : '3' : '1' : '_' : op -> feltOp op
      _ -> Nothing
    isBlake = g `elem` ["blake2s_compress", "blake2s_finalize", "blake2s_compress_guarantees", "blake2s_finalize_guarantees"]
    qmTy = concrete "qm31" []
    mTy = boundedInt 0 2147483646
    feltOp = \case
      "add" -> Just FAdd
      "sub" -> Just FSub
      "mul" -> Just FMul
      "div" -> Just FDiv
      _ -> Nothing
    boxedFields t = entry t >>= \e -> case teCore e of
      TySnapshot inner -> structMembers inner >>= traverse snapshotOf
      _ -> structMembers t
    structMembers t = entry t >>= \e -> case teCore e of
      TyStruct ms -> pure ms
      _ -> bad "not a struct"
    matchV2 = do
      t <- single
      entry t >>= \e -> case teCore e of
        TyBox inner -> (,) True <$> boxedVariants inner
        _ -> (,) False <$> boxedVariants t
    boxedVariants t = entry t >>= \e -> case teCore e of
      TySnapshot inner -> enumVariants inner >>= traverse snapshotOf
      _ -> enumVariants t
    enumVariants t = entry t >>= \e -> case teCore e of
      TyEnum vs -> pure vs
      _ -> bad "not an enum"
    rangeOfType t = maybe (bad "not a numeric type") pure (typeRange r t)
    functionById f = maybe (bad "unknown function") pure (Map.lookup f (regFunctions r))
    couponFunction = do
      t <- single
      entry t >>= \e -> case teCore e of
        TyCoupon f -> functionById f
        _ -> bad "expected a coupon for a declared function"
    -- Size estimates carry an explicit signature. Validate both lists and counts before use.
    dummyTypes (ArgValue n : rest)
      | n >= 0 && n <= toInteger (length rest) = do
          let (ts, remaining) = splitAt (fromInteger n) rest
          let getType (ArgType t) = entry t >> pure t
              getType _ = bad "expected a dummy signature type"
          types <- traverse getType ts
          pure (types, remaining)
    dummyTypes _ = bad "invalid dummy type count"
    dummyCall = case args of
      ArgUserFunc target : ArgValue ap : rest -> do
        f <- functionById target
        (ps, more) <- dummyTypes rest
        (rets, trailing) <- dummyTypes more
        unless (null trailing) (bad "trailing dummy signature arguments")
        pure (f, ap /= 0, ps, rets)
      _ -> bad "expected a dummy function target and ap change"
    function = case args of
      [ArgUserFunc f] -> functionById f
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
      -- A full-field input uses a two-limb proof of the complementary
      -- interval. Its strict bound is required by validateUnderLimit2.
      let fieldCast = isFullFelt252Range fromR && rangeSize toR < primeP `mod` (u128Bound - 1)
      unless (isSmallRange fromR || fieldCast) (bad "unsupported downcast interval")
      let sameTy = from == to && rangeLower fromR == 0
          above = sameTy || rangeUpper toR < rangeUpper fromR
          below = not sameTy && rangeLower toR > rangeLower fromR
      pure (from, to, fromR, toR, above, below)

    u32Bounds = [ArgValue 0, ArgValue 4294967295]
    u32Guarantee = concrete "BoundedIntGuarantee" u32Bounds
    circuit t = maybe (bad "not a declared circuit") pure (Map.lookup t layouts)
    wrapped tag t = concrete tag [ArgType t]
    rc96 = concrete "RangeCheck96" []
    mulMod = concrete "MulMod" []
    u96 = boundedInt 0 (2 ^ (96 :: Int) - 1)
    guarantee = concrete "U96Guarantee" []
    lt n = concrete "U96LimbsLtGuarantee" [ArgValue n]
    four tag t = concrete "Struct" (ArgUserType tag : replicate 4 (ArgType t))
    limbs = case args of
      [ArgValue n] | n >= 1 && n <= 4 -> pure n
      _ -> bad "expected 1 to 4 limbs"
    u384Id = userTypeFromDigits [3482695867, 3335550585, 335746935, 247416870, 4036788311, 2831610486, 1100625393, 56484342]
    boundedConst limit = case args of
      [ArgValue c] | c >= 0 && c < limit -> pure (KUintConst c)
      _ -> bad "constant outside type range"
    constSig ty = do
      t <- concrete ty []
      pure (nonBranch [] [OutVar t (Deferred DConst)] (SApKnown True))
    tryFeltSig b = do
      rc <- rangeCheck
      f <- felt
      pure (Signature [rc, f]
        [ BranchSig [builtinOut rc, OutVar b (SameAsParam 1)] (SApKnown False)
        , BranchSig [builtinOut rc] (SApKnown False)
        ] (Just 0))
    kind :: Spec Kind
    kind = case g of
      _ | Just op <- stripFelt g "felt252_" "", Just o <- feltOp op -> noArgs >> pure (KFeltBinOp o)
      _ | Just op <- stripFelt g "felt252_" "_const", Just o <- feltOp op -> case args of
          [ArgValue c] -> do
            when (o == FDiv && c `mod` primeP == 0) (bad "division by the zero constant")
            pure (KFeltBinOpConst o c)
          _ -> bad "expected a value argument"
      "sha512_state_handle_init" -> noArgs >> pure KUintToFelt
      "sha512_state_handle_digest" -> noArgs >> pure KUintToFelt
      "class_hash_const" -> boundedConst addressLimit
      "contract_address_const" -> boundedConst addressLimit
      "storage_base_address_const" -> boundedConst (addressLimit - 256)
      "bytes31_const" -> boundedConst (2 ^ (248 :: Int))
      "contract_address_to_felt252" -> noArgs >> pure KUintToFelt
      "storage_address_to_felt252" -> noArgs >> pure KUintToFelt
      "class_hash_to_felt252" -> noArgs >> pure KUintToFelt
      "storage_address_from_base" -> noArgs >> pure KUintToFelt
      "storage_address_from_base_and_offset" -> noArgs >> pure (KBoundedIntOp FAdd)
      "storage_base_address_from_felt252" -> noArgs >> pure KStorageBase
      "class_hash_try_from_felt252" -> noArgs >> pure (KWideTryFromFelt 251)
      "contract_address_try_from_felt252" -> noArgs >> pure (KWideTryFromFelt 251)
      "storage_address_try_from_felt252" -> noArgs >> pure (KWideTryFromFelt 251)
      "bounded_int_is_zero" -> do
        Range lo hi <- single >>= rangeOfType
        unless (lo <= 0 && hi > 0) (bad "range excludes zero")
        pure KUintIsZero
      "bounded_int_wrap_non_zero" -> do
        Range lo hi <- single >>= rangeOfType
        unless ((lo > 0 || hi <= 0) && lo > negate primeP && hi <= primeP) (bad "range may include zero")
        pure KUpcast
      "u128_to_u32_guarantees" -> noArgs >> pure KSplitU32
      "bounded_int_guarantee_verify" -> do
        unless (args == u32Bounds) (bad "expected u32 guarantee bounds")
        pure KVerifyU32
      "into_box" -> KIntoBox <$> single
      "local_into_box" -> single >> pure KLocalIntoBox
      "span_from_tuple" -> KSpanFromTuple <$> single
      "tuple_from_span" -> KTupleFromSpan <$> single
      "box_forward_snapshot" -> single >> pure KRename
      "nullable_forward_snapshot" -> single >> pure KRename
      "cheatcode" -> case args of
        [ArgValue sel] -> pure (KCheatcode sel)
        _ -> bad "expected a selector"
      "u256_guarantee_inv_mod_n" -> noArgs >> pure KU256Inv
      "try_into_circuit_modulus" -> noArgs >> pure (KCircuit C.Modulus)
      "init_circuit_data" -> do
        l <- single >>= circuit
        pure (KCircuit (C.Init (C.inputEnd l) (C.cellCount l)))
      "add_circuit_input" -> single >>= circuit >> pure (KCircuit C.Input)
      "get_circuit_descriptor" -> do
        t <- single
        l <- circuit t
        pure (KCircuit (C.Descriptor t (length (C.addGates l)) (length (C.mulGates l)) (C.descriptor l)))
      "eval_circuit" -> do
        l <- single >>= circuit
        pure (KCircuit (C.Eval (C.inputEnd l) (length (C.addGates l)) (length (C.mulGates l))))
      "get_circuit_output" -> do
        (t, gate) <- two
        l <- circuit t
        case Map.lookup gate (C.positions l) of
          Nothing -> bad "gate is not in the circuit"
          Just i -> pure (KCircuit (C.Output (i * 4)))
      "circuit_failure_guarantee_verify" -> noArgs >> pure (KCircuit C.VerifyFailure)
      "into_u96_guarantee" -> do
        Range lo hi <- single >>= rangeOfType
        unless (lo >= 0 && hi <= 2 ^ (96 :: Int)) (bad "u96 range exceeded")
        pure KRename
      "u96_guarantee_verify" -> noArgs >> pure (KCircuit C.VerifyU96)
      "u96_single_limb_less_than_guarantee_verify" -> noArgs >> pure (KCircuit (C.CompareLimbs 1))
      "u96_limbs_less_than_guarantee_verify" -> do
        n <- limbs
        unless (n > 1) (bad "expected multiple limbs")
        pure (KCircuit (C.CompareLimbs (fromInteger n)))
      "u96_limbs_less_than_guarantee_verify_v2" -> KCircuit . C.CompareAll . fromInteger <$> limbs
      "bool_and_impl" -> noArgs >> pure KBoolAnd
      "bool_or_impl" -> noArgs >> pure KBoolOr
      "bool_xor_impl" -> noArgs >> pure KBoolXor
      "bool_to_felt252" -> noArgs >> pure KUpcast
      "squashed_felt252_dict_entries" -> single >> pure KUpcast
      "struct_boxed_deconstruct" -> single >>= boxedFields >>= pure . KStructBoxed
      "array_pop_front_consume" -> KArrayPopConsume <$> single
      "get_available_gas" -> noArgs >> pure KDup
      "get_unspent_gas" -> noArgs >> pure KUnspentGas
      "gas_reserve_create" -> noArgs >> pure KReserveGas
      "gas_reserve_utilize" -> noArgs >> pure KUtilizeGas
      "print" -> noArgs >> pure KDebugPrint
      "unsafe_panic" -> noArgs >> pure KUnsafePanic
      "trace" -> case args of
        [ArgValue flag] -> pure (KTrace flag)
        _ -> bad "expected one trace flag"
      "enum_boxed_match" -> KEnumBoxed <$> (single >>= boxedVariants)
      op | op == "int_range_try_new" || op == "int_range_pop_front" -> do
        t <- single
        e <- entry t
        case teCore e of
          TyUint _ -> pure ()
          TySint _ -> pure ()
          TyBoundedInt _ _ -> pure ()
          _ -> bad "expected an integer range"
        width <- rangeSize <$> rangeOfType t
        if op == "int_range_pop_front" then pure KRangePop else
          if width <= u128Bound then pure KRangeNew else bad "integer range exceeds 128 bits"
      "ec_point_zero" -> noArgs >> pure KEcZero
      "ec_point_is_zero" -> noArgs >> pure KEcIsZero
      "ec_point_from_x_nz" -> noArgs >> pure KEcFromX
      "ec_state_add" -> noArgs >> pure KEcAdd
      "ec_neg" -> noArgs >> pure KEcNeg
      "ec_neg_nz" -> noArgs >> pure KEcNeg
      _ | isBlake -> noArgs >> pure (KBlake (g == "blake2s_finalize" || g == "blake2s_finalize_guarantees"))
      _ | Just op <- qmOp -> noArgs >> pure (KQmBinary op)
      "qm31_const" -> case args of
        [ArgValue a, ArgValue b, ArgValue c, ArgValue d]
          | all (\x -> x >= 0 && x < 2147483647) [a,b,c,d] ->
              pure (KFeltConst (foldr (\x acc -> x + 68719476736 * acc) 0 [a,b,c,d]))
        _ -> bad "expected four m31 digits"
      "qm31_pack" -> noArgs >> pure KQmPack
      "qm31_unpack" -> noArgs >> pure KQmUnpack
      "qm31_from_m31" -> noArgs >> pure KUpcast
      "qm31_is_zero" -> noArgs >> pure KFeltIsZero
      "coupon_buy" -> KCouponBuy <$> couponFunction
      "coupon_refund" -> KCouponRefund <$> couponFunction
      "coupon_call" -> KCouponCall <$> function
      "dummy_function_call" -> do
        (f, unknown, _, _) <- dummyCall
        pure (KDummyCall f unknown)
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
      "enum_match_v2" -> uncurry KEnumMatchV2 <$> matchV2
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
      n | n == "array_snapshot_multi_pop_front" || n == "array_snapshot_multi_pop_back" -> do
        popped <- single
        _ <- fixedArrayElem popped
        case typeSize r popped of
          Just count | count > 0 -> pure (KArrayMultiPop count (n == "array_snapshot_multi_pop_back"))
          _ -> bad "empty or unsized popped type"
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
      "bytes31_try_from_felt252" -> noArgs >> pure (KWideTryFromFelt 248)
      _ | Just b <- sintWidth -> case sintOp b of
          "_const" -> KUintConst <$> either bad pure (integerConstant (TySint b) args)
          "_to_felt252" -> noArgs >> pure KUintToFelt
          "_eq" -> noArgs >> pure KUintEq
          "_wide_mul" | b /= 128 -> noArgs >> pure KUintWideMul
          "_try_from_felt252" -> let (lo, hi) = sintRange b in noArgs >> pure (KSintTryFromFelt (Range lo (hi + 1)))
          "_diff" -> let (lo, hi) = sintRange b in noArgs >> pure (KSintDiff (hi - lo + 1))
          "_overflowing_add_impl" -> let (lo, hi) = sintRange b in noArgs >> pure (KSintOverflowing FAdd lo hi)
          "_overflowing_sub_impl" -> let (lo, hi) = sintRange b in noArgs >> pure (KSintOverflowing FSub lo hi)
          _ -> Left (Unsupported g name)
      _ | Just w <- uintWidth -> case uintOp w of
          "_const" -> KUintConst <$> either bad pure (integerConstant (TyUint w) args)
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

    normal vars = BranchSig vars (SApKnown False)
    simple t = OutVar t SimpleDerefs
    forwardSnapshot wrapper = do
      t <- single
      src <- wrapper t >>= snapshotOf
      dst <- snapshotOf t >>= wrapper
      pure (castSig src dst)
    signature :: Spec Signature
    signature = case g of
      "try_into_circuit_modulus" -> do
        values <- u96 >>= four tupleUserType
        modulus <- concrete "CircuitModulus" []
        pure (Signature [values] [normal [OutVar modulus (SameAsParam 0)], normal []] (Just 0))
      "init_circuit_data" -> do
        rc <- rc96
        acc <- single >>= wrapped "CircuitInputAccumulator"
        pure (nonBranch [rc] [builtinOut rc, OutVar acc (Deferred DGeneric)] (SApKnown True))
      "add_circuit_input" -> do
        t <- single
        acc <- wrapped "CircuitInputAccumulator" t
        completed <- wrapped "CircuitData" t
        values <- guarantee >>= four tupleUserType
        pure (Signature [acc, values] [normal [simple completed], normal [simple acc]] (Just 0))
      "get_circuit_descriptor" -> do
        desc <- single >>= wrapped "CircuitDescriptor"
        pure (nonBranch [] [OutVar desc (NewTempVar 0)] (SApKnown False))
      "eval_circuit" -> do
        t <- single
        add <- concrete "AddMod" []
        mul <- mulMod
        params <- sequence [wrapped "CircuitDescriptor" t, wrapped "CircuitData" t,
                            concrete "CircuitModulus" [], boundedInt 0 0, boundedInt 1 1]
        ok <- wrapped "CircuitOutputs" t
        partial <- wrapped "CircuitPartialOutputs" t
        proof <- concrete "CircuitFailureGuarantee" []
        let result extra = normal (builtinOut add : OutVar mul (Deferred DGeneric) : map simple extra)
        pure (Signature (add : mul : params) [result [ok], result [partial, proof]] (Just 0))
      "get_circuit_output" -> do
        outputs <- two >>= wrapped "CircuitOutputs" . fst
        value <- u96 >>= four u384Id
        proof <- lt 4
        pure (nonBranch [outputs] [simple value, simple proof] (SApKnown False))
      "circuit_failure_guarantee_verify" -> do
        rc <- rc96
        mul <- mulMod
        ps <- sequence [concrete "CircuitFailureGuarantee" [], boundedInt 0 0, boundedInt 1 1]
        proof <- lt 4
        pure (nonBranch (rc : mul : ps) [builtinOut rc, builtinOut mul, simple proof] (SApKnown False))
      "into_u96_guarantee" -> castSig <$> single <*> guarantee
      "u96_guarantee_verify" -> do
        rc <- rc96
        t <- guarantee
        pure (nonBranch [rc, t] [builtinOut rc] (SApKnown True))
      "u96_single_limb_less_than_guarantee_verify" -> do
        t <- lt 1
        q <- guarantee
        pure (nonBranch [t] [OutVar q (Deferred DGeneric)] (SApKnown True))
      "u96_limbs_less_than_guarantee_verify" -> do
        n <- limbs
        t <- lt n
        rest <- lt (n - 1)
        diff <- guarantee
        pure (Signature [t] [normal [OutVar rest (PartialParam 0)],
              BranchSig [OutVar diff (NewTempVar 0)] (SApKnown True)] (Just 0))
      "u96_limbs_less_than_guarantee_verify_v2" -> do
        rc <- rc96
        t <- limbs >>= lt
        pure (nonBranch [rc, t] [builtinOut rc] (SApKnown False))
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
      "coupon_buy" -> do
        t <- single
        pure (nonBranch [] [OutVar t ZeroSized] (SApKnown True))
      "coupon_refund" -> do
        t <- single
        pure (nonBranch [t] [] (SApKnown True))
      "coupon_call" -> do
        f <- function
        ticket <- concrete "Coupon" [ArgUserFunc (fnId f)]
        outs <- returnVars (fnRetTypes f)
        pure (nonBranch (fnParamTypes f ++ [ticket]) outs (SApFunctionCall (fnId f)))
      "dummy_function_call" -> do
        (_, unknown, ps, rets) <- dummyCall
        outs <- returnVars rets
        pure (nonBranch ps outs (if unknown then SApUnknown else SApKnown False))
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
      "enum_match_v2" -> do
        t <- single
        (boxed, fields) <- matchV2
        let newOnly = length fields < (if boxed then 2 else 3)
            branch ty = do
              out <- if boxed then builtinOut <$> boxOf ty else do
                z <- zero ty
                pure (OutVar ty (if z then ZeroSized else PartialParam 0))
              pure (BranchSig [out] (SApKnown newOnly))
        bs <- traverse branch fields
        pure (Signature [t] bs (if null bs then Nothing else Just 0))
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
      n | n == "array_snapshot_multi_pop_front" || n == "array_snapshot_multi_pop_back" -> do
        popped <- single
        t <- fixedArrayElem popped
        rc <- rangeCheck
        sa <- arrayOf t >>= snapshotOf
        bx <- boxOf popped >>= snapshotOf
        pure
          ( Signature
              [rc, sa]
              [ BranchSig [builtinOut rc, OutVar sa SimpleDerefs, OutVar bx (if n == "array_snapshot_multi_pop_back" then NewTempVar 0 else PartialParam 1)] (SApKnown False)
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
      "sha512_state_handle_init" -> sha512State True
      "sha512_state_handle_digest" -> sha512State False
      "class_hash_const" -> constSig "ClassHash"
      "contract_address_const" -> constSig "ContractAddress"
      "storage_base_address_const" -> constSig "StorageBaseAddress"
      "bytes31_const" -> constSig "bytes31"
      "contract_address_to_felt252" -> castSig <$> concrete "ContractAddress" [] <*> felt
      "storage_address_to_felt252" -> castSig <$> concrete "StorageAddress" [] <*> felt
      "class_hash_to_felt252" -> castSig <$> concrete "ClassHash" [] <*> felt
      "class_hash_try_from_felt252" -> concrete "ClassHash" [] >>= tryFeltSig
      "contract_address_try_from_felt252" -> concrete "ContractAddress" [] >>= tryFeltSig
      "storage_address_try_from_felt252" -> concrete "StorageAddress" [] >>= tryFeltSig
      "storage_address_from_base" -> castSig <$> concrete "StorageBaseAddress" [] <*> concrete "StorageAddress" []
      "storage_address_from_base_and_offset" -> do
        base <- concrete "StorageBaseAddress" []
        off <- uintOf U8
        slot <- concrete "StorageAddress" []
        pure (nonBranch [base, off] [OutVar slot (Deferred DGeneric)] (SApKnown True))
      "storage_base_address_from_felt252" -> do
        rc <- rangeCheck
        f <- felt
        base <- concrete "StorageBaseAddress" []
        pure (nonBranch [rc, f] [builtinOut rc, OutVar base (NewTempVar 0)] (SApKnown False))
      "bounded_int_is_zero" -> single >>= isZeroSig
      "bounded_int_wrap_non_zero" -> single >>= \t -> castSig t <$> nonZero t
      "u128_to_u32_guarantees" -> do
        t <- u128Ty
        q <- u32Guarantee
        pure (nonBranch [t] (replicate 4 (OutVar q SimpleDerefs)) (SApKnown False))
      "bounded_int_guarantee_verify" -> do
        rc <- rangeCheck
        q <- u32Guarantee
        pure (nonBranch [rc, q] [builtinOut rc] (SApKnown False))
      "into_box" -> do
        t <- single
        ptr <- boxOf t
        pure (nonBranch [t] [OutVar ptr (NewTempVar 0)] (SApKnown True))
      "local_into_box" -> do
        t <- single
        ptr <- boxOf t
        pure (nonBranch [t] [OutVar ptr (Deferred DAddConst)] (SApKnown False))
      "box_forward_snapshot" -> forwardSnapshot boxOf
      "nullable_forward_snapshot" -> forwardSnapshot nullableOf
      "span_from_tuple" -> do
        tuple <- single
        ptr <- snapshotOf tuple >>= boxOf
        arr <- fixedArrayElem tuple >>= arrayOf >>= snapshotOf
        pure (nonBranch [ptr] [OutVar arr (Deferred DAddConst)] (SApKnown True))
      "tuple_from_span" -> do
        tuple <- single
        arr <- fixedArrayElem tuple >>= arrayOf >>= snapshotOf
        ptr <- boxOf tuple >>= snapshotOf
        pure (Signature [arr] [BranchSig [OutVar ptr (PartialParam 0)] (SApKnown False), BranchSig [] (SApKnown False)] (Just 0))
      "cheatcode" -> do
        sp <- feltSpan
        pure (nonBranch [sp] [OutVar sp (NewTempVar 0)] (SApKnown True))
      "u256_guarantee_inv_mod_n" -> do
        rc <- rangeCheck
        u <- u256Ty
        n <- nonZero u
        token <- concrete "U128MulGuarantee" []
        let branch outputs k = BranchSig
              (builtinOut rc : outputs <> replicate k (OutVar token SimpleDerefs)) (SApKnown False)
        pure (Signature [rc, u, n] [branch [OutVar n SimpleDerefs] 8, branch [] 2] (Just 0))
      bop | bop == "bool_and_impl" || bop == "bool_or_impl" || bop == "bool_xor_impl" -> do
        b <- boolTy
        pure (nonBranch [b,b] [OutVar b (Deferred DGeneric)] (SApKnown (bop == "bool_and_impl")))
      "bool_to_felt252" -> castSig <$> boolTy <*> felt
      "squashed_felt252_dict_entries" -> do
        t <- single
        dict <- concrete "SquashedFelt252Dict" [ArgType t]
        f <- felt
        triple <- concrete "Struct" [ArgUserType tupleUserType, ArgType f, ArgType t, ArgType t]
        castSig dict <$> arrayOf triple
      "struct_boxed_deconstruct" -> do
        t <- single
        boxed <- boxOf t
        fields <- boxedFields t
        sizes <- traverse zero fields
        boxes <- traverse boxOf fields
        let field b atBase = OutVar b (if atBase then SameAsParam 0 else Deferred DAddConst)
        pure (nonBranch [boxed] (zipWith field boxes (scanl (&&) True sizes)) (SApKnown True))
      "array_pop_front_consume" -> do
        t <- single
        a <- arrayOf t
        bx <- boxOf t
        pure (Signature [a]
          [ BranchSig [OutVar a (Deferred DAddConst), OutVar bx (PartialParam 0)] (SApKnown False)
          , BranchSig [] (SApKnown False)
          ] (Just 0))
      query | query == "get_available_gas" || query == "get_unspent_gas" -> do
        counter <- gasTy
        u <- u128Ty
        let counterOnly = query == "get_available_gas"
        pure (nonBranch [counter] [OutVar counter (SameAsParam 0),
          OutVar u (if counterOnly then SameAsParam 0 else Deferred DGeneric)] (SApKnown counterOnly))
      "gas_reserve_create" -> do
        rc <- rangeCheck
        counter <- gasTy
        u <- u128Ty
        reserve <- concrete "GasReserve" []
        pure (Signature [rc,counter,u]
          [ BranchSig [builtinOut rc,OutVar counter (NewTempVar 0),OutVar reserve (SameAsParam 2)] (SApKnown False)
          , BranchSig [builtinOut rc,OutVar counter (SameAsParam 1)] (SApKnown False)
          ] (Just 0))
      "gas_reserve_utilize" -> do
        counter <- gasTy
        reserve <- concrete "GasReserve" []
        pure (nonBranch [counter,reserve] [OutVar counter (Deferred DGeneric)] (SApKnown True))
      "print" -> do
        a <- felt >>= arrayOf
        pure (nonBranch [a] [] (SApKnown True))
      "trace" -> pure (nonBranch [] [] (SApKnown False))
      "unsafe_panic" -> pure (Signature [] [] Nothing)
      "enum_boxed_match" -> do
        e <- single
        ptr <- boxOf e
        fields <- boxedVariants e >>= traverse boxOf
        let branch ty = BranchSig [OutVar ty (Deferred DAddConst)] (SApKnown (length fields <= 1))
        pure (Signature [ptr] (map branch fields) (if null fields then Nothing else Just 0))
      "int_range_try_new" -> do
        t <- single
        rc <- rangeCheck
        interval <- concrete "IntRange" [ArgType t]
        let branch = BranchSig [builtinOut rc,OutVar interval SimpleDerefs] (SApKnown False)
        pure (Signature [rc,t,t] [branch,branch] (Just 0))
      "int_range_pop_front" -> do
        t <- single
        interval <- concrete "IntRange" [ArgType t]
        pure (Signature [interval]
          [ BranchSig [] (SApKnown False)
          , BranchSig [OutVar interval (Deferred DAddConst), OutVar t (PartialParam 0)] (SApKnown False)
          ] (Just 0))
      "ec_point_zero" -> do
        point <- concrete "EcPoint" []
        pure (nonBranch [] [OutVar point (Deferred DConst)] (SApKnown True))
      "ec_point_is_zero" -> concrete "EcPoint" [] >>= isZeroSig
      neg | neg == "ec_neg" || neg == "ec_neg_nz" -> do
        point <- concrete "EcPoint" []
        t <- if neg == "ec_neg" then pure point else nonZero point
        pure (nonBranch [t] [OutVar t (Deferred DGeneric)] (SApKnown True))
      "ec_point_from_x_nz" -> do
        rc <- rangeCheck
        f <- felt
        point <- concrete "EcPoint" [] >>= nonZero
        pure (Signature [rc,f]
          [ BranchSig [builtinOut rc,OutVar point (Deferred DGeneric)] (SApKnown False)
          , BranchSig [builtinOut rc] (SApKnown False)
          ] (Just 0))
      "ec_state_add" -> do
        st <- concrete "EcState" []
        point <- concrete "EcPoint" [] >>= nonZero
        pure (nonBranch [st,point] [OutVar st (Deferred DGeneric)] (SApKnown False))
      _ | isBlake -> do
        st <- u32FixedArrayBox 8
        count <- u32Ty
        message <- if g == "blake2s_compress_guarantees" || g == "blake2s_finalize_guarantees"
          then do
            guar <- u32Guarantee
            concrete "Struct" (ArgUserType tupleUserType : replicate 16 (ArgType guar)) >>= boxOf
          else u32FixedArrayBox 16
        pure (nonBranch [st,count,message] [OutVar st (NewTempVar 0)] (SApKnown True))
      _ | Just op <- qmOp -> do
        t <- if take 1 g == "q" then qmTy else mTy
        rhs <- if op == FDiv then nonZero t else pure t
        pure (nonBranch [t,rhs] [OutVar t (NewTempVar 0)] (SApKnown True))
      "qm31_const" -> qmTy >>= \q -> pure (nonBranch [] [OutVar q (Deferred DConst)] (SApKnown True))
      "qm31_pack" -> do
        m <- mTy
        q <- qmTy
        pure (nonBranch (replicate 4 m) [OutVar q (Deferred DGeneric)] (SApKnown False))
      "qm31_unpack" -> do
        m <- mTy
        q <- qmTy
        rc <- rangeCheck
        pure (nonBranch [rc,q] (builtinOut rc : replicate 4 (OutVar m SimpleDerefs)) (SApKnown False))
      "qm31_is_zero" -> qmTy >>= isZeroSig
      "qm31_from_m31" -> castSig <$> mTy <*> qmTy
      "bytes31_to_felt252" -> castSig <$> concrete "bytes31" [] <*> felt
      "bytes31_try_from_felt252" -> concrete "bytes31" [] >>= tryFeltSig
      _ | Just b <- sintWidth -> do
          t <- sintOf b
          case sintOp b of
            "_const" -> pure (nonBranch [] [OutVar t (Deferred DConst)] (SApKnown True))
            "_to_felt252" -> castSig t <$> felt
            "_eq" -> pure (Signature [t, t] [BranchSig [] (SApKnown False), BranchSig [] (SApKnown False)] (Just 0))
            "_try_from_felt252" -> tryFeltSig t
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
    u32FixedArrayBox = fixedArrayBox U32
    fixedArrayBox width n = do
      u <- uintOf width
      concrete "Struct" (ArgUserType tupleUserType : replicate n (ArgType u)) >>= boxOf
    sha512State initialise = do
      state <- concrete "Sha512StateHandle" []
      words64 <- fixedArrayBox U64 8
      let (src, dst) = if initialise then (words64, state) else (state, words64)
      pure (nonBranch [src] [OutVar dst (Deferred DGeneric)] (SApKnown False))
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

-- Starknet ABI tags from the 2.19.6 UserTypeId of each core type.
-- core::array::Span::<core::felt252>
feltSpanId :: UserTypeId
feltSpanId = userTypeFromDigits [3300335458, 1649952866, 1586379173, 11667290, 4275777335, 629657412, 779741659, 29027239]

-- core::array::Span::<core::starknet::info::v2::ResourceBounds>
boundsSpanId :: UserTypeId
boundsSpanId = userTypeFromDigits [3275463916, 2204584633, 3817029685, 2573116663, 1266274150, 1911708002, 535737868, 22641539]

-- core::starknet::info::v2::ResourceBounds
boundsId :: UserTypeId
boundsId = userTypeFromDigits [2559948040, 1166861391, 768888690, 3115389235, 508463579, 2040238187, 4011242466, 53748760]

-- core::starknet::info::BlockInfo
blockId :: UserTypeId
blockId = userTypeFromDigits [1197262821, 1821436938, 1108156853, 1391242878, 3224343031, 11211190, 442307553, 58756208]

-- core::starknet::info::TxInfo
txId :: UserTypeId
txId = userTypeFromDigits [3630479719, 964469688, 589680080, 3527145114, 1504305525, 1017308646, 1362188423, 48649639]

-- core::starknet::info::ExecutionInfo
infoId :: UserTypeId
infoId = userTypeFromDigits [3026041946, 461980395, 1887956305, 253320665, 2598256096, 2661916397, 467591136, 26437443]

-- core::starknet::info::v2::TxInfo
tx2Id :: UserTypeId
tx2Id = userTypeFromDigits [854428473, 1497185685, 907707668, 3207810791, 3627694785, 1046603912, 2050539623, 55092779]

-- core::starknet::info::v2::ExecutionInfo
info2Id :: UserTypeId
info2Id = userTypeFromDigits [3896030695, 3626628252, 3666245939, 2540422105, 2479807331, 1532780980, 3924659496, 8211865]

-- core::starknet::info::v3::TxInfo
tx3Id :: UserTypeId
tx3Id = userTypeFromDigits [3657327691, 3194250027, 1281646504, 164214826, 2501518279, 3383499540, 2952684013, 47943398]

-- core::starknet::info::v3::ExecutionInfo
info3Id :: UserTypeId
info3Id = userTypeFromDigits [972165521, 489777624, 3148016842, 4114265399, 4232832184, 2281210391, 2198721004, 64857417]

-- core::option::Option::<core::starknet::secp256k1::Secp256k1Point>
optionKId :: UserTypeId
optionKId = userTypeFromDigits [3065603930, 3260731821, 3917394180, 1086947686, 33804014, 2972481793, 701603426, 51879544]

-- core::option::Option::<core::starknet::secp256r1::Secp256r1Point>
optionRId :: UserTypeId
optionRId = userTypeFromDigits [891635708, 3295418319, 3012862827, 3798331681, 2998134399, 63865628, 422176681, 13322033]
