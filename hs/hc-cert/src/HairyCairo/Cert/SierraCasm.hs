{-# LANGUAGE OverloadedStrings #-}

-- | Certificates for a compiled Sierra program.
--
-- * 'encodingCertificate': the M0 @casm-encoding@ envelope (@docs/spec/04-certificates.md@ §4.7)
--   over the words this compiler produced.
-- * 'v1Certificate': the @hc-cert/sierra-casm/v1@ certificate (§4.2) that @hc-check sierra-casm@
--   validates, stated from this compilation's own layout, branch ap changes and output
--   references. On every program both compile, its canonical encoding ('canonicalJson') is
--   byte-identical to the oracle's (@rs/hc-oracle/src/certificate/v1.rs@); @hc-conform
--   differential@ enforces that.
--
-- Which statements are claimed, under which name and citing which lemma, follows the documented
-- rules of @docs/spec/04-certificates.md@ §4.2.1, with upstream's type sizes ('typeSize', which
-- follows @cairo-lang-sierra-type-size@). Two claim tables ('Claims'):
--
-- * 'Baseline': the §4.2.1 table every producer shares (the oracle, this compiler and
--   @rs/hc-compile@); 'v1Certificate' uses it, and its bytes are what @hc-conform differential@
--   compares.
-- * 'RegistryClaims': every statement the checker's registry can certify (its @families@
--   table, §4.2.1), plus the entry table
--   (@functions[i].entry_pc@). Gas amounts are upstream's metadata (@hc-oracle gas-meta@),
--   which only the verifier gives the checker (@hc-check --meta@); the certificate never names
--   it (review 3 finding 2). A program all of whose statements the
--   registry covers gets a @complete@ certificate. The oracle's @--claims registry@ writes the
--   same bytes (@rs/hc-oracle/src/certificate/v1.rs@).
module HairyCairo.Cert.SierraCasm
  ( encodingCertificate
  , Claims (..)
  , v1Certificate
  , v1CertificateWith
  , v1Format
  , gasMeta
  , gasMetaFormat
  , canonicalJson
  ) where

import qualified Data.Aeson as Aeson
import Data.Aeson (Value (..), object, toJSON, (.=))
import qualified Data.Aeson.Encoding as Encoding
import qualified Data.Aeson.Key as Key
import qualified Data.Aeson.KeyMap as KeyMap
import qualified Data.ByteString.Lazy as LBS
import Data.List (sortOn)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import Data.Text (Text)
import qualified Data.Text as Text
import HairyCairo.Casm.Assembly (CasmInstr (..), instrWords, opSize)
import HairyCairo.Casm.Expression (ApChange (..), CellExpr (..), CellOperator (..))
import HairyCairo.Casm.Instruction (Register (..))
import HairyCairo.Casm.Operand (CellRef (..), DerefOrImm (..))
import HairyCairo.Cert (PlacedWord (..), casmEncodingCertificate)
import HairyCairo.Compile
import HairyCairo.Compile.ApChange (Metadata (..))
import HairyCairo.Compile.Gas (Token (TConst), gasValue, precostTokens)
import HairyCairo.Sierra.Program
import HairyCairo.Sierra.Registry (Registry, buildRegistry, typeSize)

-- | The M0 envelope over this compiler's own output words (not over an upstream artifact).
encodingCertificate :: Text -> Text -> CompiledProgram -> Either String Value
encodingCertificate inputSha outputSha compiled = do
  placed <- traverse place (cpInstructions compiled)
  pure (casmEncodingCertificate inputSha outputSha placed)
  where
    place i = instrWords i >>= \case
      (w : _) -> Right (PlacedWord w (opSize i))
      [] -> Left "an instruction assembled to no words"

-- | The format string.
v1Format :: Text
v1Format = "hc-cert/sierra-casm/v1"

-- | Canonical JSON (§4.1 principle 3): keys sorted, no insignificant whitespace. Keys are sorted
-- as 'Text', which is byte order on the ASCII keys certificates use.
canonicalJson :: Value -> LBS.ByteString
canonicalJson = Encoding.encodingToLazyByteString . go
  where
    go = \case
      Object o -> Encoding.pairs (foldMap (\(k, v) -> Encoding.pair k (go v)) (sortOn (Key.toText . fst) (KeyMap.toList o)))
      Array a -> Encoding.list go (foldr (:) [] a)
      v -> Aeson.toEncoding v

-- | Which statements a certificate claims.
data Claims
  = -- | The §4.2.1 table shared by every producer (the differential's contract).
    Baseline
  | -- | Every statement the checker's registry certifies, with the entry table and the gas
    -- metadata input.
    RegistryClaims
  deriving stock (Eq, Show)

-- | Fully qualified soundness lemma of each implementation (§4.2.1; the registry's
-- @Impl.lemmaName@ for the registry-only names).
lemmaOf :: Claims -> Text -> Maybe Text
lemmaOf claims name = ("HairyCairoSpec.Refine." <>) <$> lookup name (table <> extra)
  where
    extra = case claims of
      Baseline -> []
      RegistryClaims ->
        [ ("passthrough", "passthroughImpl_sound")
        , ("revoke_ap_tracking", "passthroughImpl_sound")
        , ("struct_construct", "structConstructImpl_sound")
        , ("struct_deconstruct", "structDeconstructImpl_sound")
        , ("alloc_local", "allocLocalImpl_sound")
        , ("store_local", "storeLocalImpl_sound")
        , ("finalize_locals", "finalizeLocalsImpl_sound")
        , ("redeposit_gas", "redepositGasImpl_sound")
        , ("withdraw_gas", "withdrawGasImpl_sound")
        , ("array_new", "arrayNewImpl_sound")
        , ("uint_safe_divmod", "uintSafeDivmodImpl_sound")
        , ("array_append", "arrayAppendImpl_sound")
        , ("felt252_div", "felt252DivImpl_sound")
        , ("uint_wide_mul", "uintWideMulImpl_sound")
        , ("downcast", "downcastImpl_sound")
        , ("bounded_int_trim", "trimImpl_sound")
        , ("enum_match_long", "enumMatchNImpl_sound")
        ]
    table =
      [ ("felt252_binop", "felt252BinOpImpl_sound")
      , ("const", "felt252ConstImpl_sound")
      , ("rename", "renameImpl_sound")
      , ("dup", "dupImpl_sound")
      , ("drop", "dropImpl_sound")
      , ("store_temp", "storeTempImpl_sound")
      , ("jump", "jumpImpl_sound")
      , ("branch_align", "branchAlignImpl_sound")
      , ("felt252_is_zero", "felt252IsZeroImpl_sound")
      , ("u128_overflowing_add", "u128OverflowingAddImpl_sound")
      , ("small_overflowing_add", "smallOverflowingAddImpl_sound")
      , ("overflowing_sub", "uintOverflowingSubImpl_sound")
      , ("uint_eq", "uintEqImpl_sound")
      , ("enum_init", "enumInitImpl_sound")
      , ("enum_match", "enumMatch2Impl_sound")
      ]

typeTable :: Program -> Map.Map TypeId LongId
typeTable prog = Map.fromList [(tdId d, tdLong d) | d <- progTypes prog]

-- | Generic libfuncs the registry implements without code (@build_identity@,
-- @build_update_ap_tracking@): outputs are the inputs.
passthroughs :: [String]
passthroughs =
  [ "upcast", "unwrap_non_zero", "bounded_int_wrap_non_zero", "u8_to_felt252", "u16_to_felt252"
  , "u32_to_felt252", "u64_to_felt252", "u128_to_felt252", "i8_to_felt252", "i16_to_felt252"
  , "i32_to_felt252", "i64_to_felt252", "i128_to_felt252", "bool_to_felt252", "bytes31_to_felt252"
  , "contract_address_to_felt252", "class_hash_to_felt252", "storage_address_to_felt252"
  , "storage_address_from_base", "into_u96_guarantee", "qm31_from_m31", "box_forward_snapshot"
  , "nullable_forward_snapshot", "nullable_from_box", "squashed_felt252_dict_entries"
  , "sha256_state_handle_init", "sha256_state_handle_digest", "sha512_state_handle_init"
  , "sha512_state_handle_digest", "disable_ap_tracking", "enable_ap_tracking"
  ]

-- | The registry entries beyond the §4.2.1 baseline (the checker's @families@). The gas
-- libfuncs are certified only in their constant-cost form, so 'costTable' (the statement reads
-- upstream's builtin cost table) excludes them.
registryOnly :: Registry -> Program -> Bool -> LongId -> Maybe Text
registryOnly registry prog costTable (LongId generic args) = case generic of
  _ | generic `elem` passthroughs -> Just "passthrough"
  "revoke_ap_tracking" -> Just "revoke_ap_tracking"
  _ | generic `elem` ["snapshot_take", "get_available_gas"] -> Just "dup"
  _ | generic `elem` ["u8_is_zero", "u16_is_zero", "u32_is_zero", "u64_is_zero", "u128_is_zero"] -> Just "felt252_is_zero"
  "struct_construct" -> Just "struct_construct"
  _
    | generic `elem` ["struct_deconstruct", "struct_snapshot_deconstruct"]
    , ArgType t : _ <- args
    , Just (LongId "Struct" (_ : members)) <- Map.lookup t (typeTable prog)
    , Just _ <- traverse memberSize members ->
        Just "struct_deconstruct"
  "alloc_local" | ArgType t : _ <- args, Just _ <- typeSize registry t -> Just "alloc_local"
  "store_local" -> Just "store_local"
  "finalize_locals" -> Just "finalize_locals"
  "redeposit_gas" | not costTable -> Just "redeposit_gas"
  "withdraw_gas" | not costTable -> Just "withdraw_gas"
  "array_new" -> Just "array_new"
  "array_append" -> Just "array_append"
  "felt252_div" -> Just "felt252_div"
  _ | generic `elem` ["u8_wide_mul", "u16_wide_mul", "u32_wide_mul", "u64_wide_mul"] -> Just "uint_wide_mul"
  -- @Const<NonZero<T>, Const<T, c>>@ of one cell (the checker's @Sierra.constValue@).
  "const_as_immediate"
    | ArgType c : _ <- args
    , Just (LongId "Const" [ArgType nz, ArgType inner]) <- Map.lookup c (typeTable prog)
    , Just (LongId "NonZero" _) <- Map.lookup nz (typeTable prog)
    , Just (LongId "Const" [ArgType _, ArgValue _]) <- Map.lookup inner (typeTable prog)
    , typeSize registry nz == Just 1 ->
        Just "const"
  _ | generic `elem` ["bounded_int_add", "bounded_int_sub", "bounded_int_mul"] -> Just "felt252_binop"
  -- More than two variants (@build_enum_match_long@, selector @2 (n - k) - 1@); the checker
  -- bounds the table at 127 variants.
  "enum_init"
    | ArgType t : ArgValue i : _ <- args
    , Just sizes <- variants t
    , length sizes > 2
    , length sizes <= 127
    , 0 <= i
    , i < fromIntegral (length sizes) ->
        Just "enum_init"
  "enum_match"
    | ArgType t : _ <- args
    , Just sizes <- variants t
    , length sizes > 2
    , length sizes <= 127 ->
        Just "enum_match_long"
  _
    | generic `elem` ["bounded_int_trim_min", "bounded_int_trim_max"]
    , [ArgType t] <- args
    , Just _ <- rangeOf t ->
        Just "bounded_int_trim"
  -- One upper-side check (@casts.rs@ @add_directional_downcast::<true>@): both ranges start
  -- at 0, @tu < fu@ or the same type, @fu <= 2^128@, @0 < tu < 2^128@.
  "downcast"
    | [ArgType src, ArgType dst] <- args
    , Just (fl, fu) <- rangeOf src
    , Just (tl, tu) <- rangeOf dst
    , fl == 0
    , tl == 0
    , 0 < tu
    , fu <= 2 ^ (128 :: Int)
    , tu < 2 ^ (128 :: Int)
    , tu < fu || src == dst ->
        Just "downcast"
  _ | generic `elem` ["u8_safe_divmod", "u16_safe_divmod", "u32_safe_divmod", "u64_safe_divmod"] -> Just "uint_safe_divmod"
  _ -> Nothing
  where
    memberSize = \case
      ArgType m -> typeSize registry m
      _ -> Nothing
    variants t = case Map.lookup t (typeTable prog) of
      Just (LongId "Enum" vargs) -> traverse (typeSize registry) [m | ArgType m <- drop 1 vargs]
      _ -> Nothing
    -- Upstream's @Range::from_type_info@, half-open, for @u8@ .. @u128@ and @BoundedInt@.
    rangeOf :: TypeId -> Maybe (Integer, Integer)
    rangeOf t = case Map.lookup t (typeTable prog) of
      Just (LongId "u8" []) -> Just (0, 2 ^ (8 :: Int))
      Just (LongId "u16" []) -> Just (0, 2 ^ (16 :: Int))
      Just (LongId "u32" []) -> Just (0, 2 ^ (32 :: Int))
      Just (LongId "u64" []) -> Just (0, 2 ^ (64 :: Int))
      Just (LongId "u128" []) -> Just (0, 2 ^ (128 :: Int))
      Just (LongId "BoundedInt" [ArgValue lo, ArgValue hi]) -> Just (lo, hi + 1)
      _ -> Nothing

-- | The implementation a certificate claims for a libfunc (§4.2.1), if any.
implementationOf :: Registry -> Program -> LongId -> Maybe Text
implementationOf registry prog (LongId generic args) = case generic of
  _ | generic `elem` ["felt252_add", "felt252_sub", "felt252_mul"] -> Just "felt252_binop"
  "felt252_const" | ArgValue _ : _ <- args -> Just "const"
  "const_as_immediate"
    | ArgType c : _ <- args
    , Just (LongId "Const" [ArgType inner, ArgValue _]) <- Map.lookup c types
    , typeSize registry inner == Just 1 ->
        Just "const"
  _ | generic `elem` sameName -> Just (Text.pack generic)
  _ | width `elem` small, suffix == "_overflowing_add" -> Just "small_overflowing_add"
  _ | width `elem` unsigned, suffix == "_overflowing_sub" -> Just "overflowing_sub"
  _ | width `elem` unsigned, suffix == "_eq" -> Just "uint_eq"
  "enum_init"
    | ArgType t : ArgValue i : _ <- args
    , Just sizes <- variants t
    , length sizes <= 2
    , 0 <= i
    , i < fromIntegral (length sizes) ->
        Just "enum_init"
  "enum_match" | ArgType t : _ <- args, Just [_, _] <- variants t -> Just "enum_match"
  "function_call" -> Just "function_call"
  _ -> Nothing
  where
    types = typeTable prog
    (width, suffix) = break (== '_') generic
    small = ["u8", "u16", "u32", "u64"]
    unsigned = small <> ["u128"]
    sameName =
      ["rename", "dup", "drop", "store_temp", "jump", "branch_align", "felt252_is_zero", "u128_overflowing_add"]
    variants t = case Map.lookup t types of
      Just (LongId "Enum" vargs) -> traverse (typeSize registry) [m | ArgType m <- drop 1 vargs]
      _ -> Nothing

-- | The v1 certificate of a compilation under the 'Baseline' claims.
v1Certificate :: Program -> CompiledProgram -> Either String Value
v1Certificate = v1CertificateWith Baseline

-- | The v1 certificate of a compilation. Parameter sizes are this compiler's own type sizes
-- ('buildRegistry'), which follow upstream's @type_sizes.rs@.
v1CertificateWith :: Claims -> Program -> CompiledProgram -> Either String Value
v1CertificateWith claims prog compiled = do
  registry <- either (Left . show) Right (buildRegistry prog)
  let sizeOf t = maybe (Left ("no size for parameter type " <> typeName prog t)) Right (typeSize registry t)
      function f = do
        sizes <- traverse (sizeOf . snd) (fnParams f)
        let starts = scanl (+) (negate (sum sizes) - 2) sizes
            param start size = [object ["deref" .= cellJson Fp off] | off <- [start .. start + size - 1]]
        entry <- case claims of
          Baseline -> Right []
          RegistryClaims -> case drop (fnEntry f) (cpStatements compiled) of
            s : _ -> Right ["entry_pc" .= siStart s]
            [] -> Left ("function " <> functionName prog (fnId f) <> ": no entry statement")
        pure (object (["params" .= zipWith param starts sizes] <> entry))
  functions <- traverse function (progFunctions prog)
  statements <- traverse (statement registry) (zip [0 :: Int ..] (cpStatements compiled))
  let complete = "uncertified" `notElem` map fst statements
  pure $
    object
      [ "format" .= v1Format
      , "upstream" .= ("cairo-lang-2.19.6" :: Text)
      , "scope" .= (if complete then "complete" else "partial" :: Text)
      , "code_size" .= case reverse (cpStatements compiled) of
          s : _ -> siEnd s
          [] -> 0
      , "inputs" .= object (["sierra" .= ("program.sierra.json" :: Text), "casm" .= ("program.casm.json" :: Text)])
      , "functions" .= functions
      , "statements" .= map snd statements
      ]
  where
    decls = Map.fromList [(ldId d, ldLong d) | d <- progLibfuncs prog]
    claim registry idx long = case claims of
      Baseline -> implementationOf registry prog long
      RegistryClaims ->
        maybe (registryOnly registry prog (costTable idx) long) Just (implementationOf registry prog long)
    -- The statement reads upstream's builtin cost table (a pre-cost token is charged).
    costTable idx = any (\t -> gasValue (mdGas (cpMetadata compiled)) idx t > 0) precostTokens
    instrs = cpInstructions compiled
    pcs = scanl (+) 0 (map opSize instrs)
    statement registry (idx, si) = do
      name <- case statementAt prog idx of
        Just (Return _) -> Right "return"
        Just (Invoke inv) -> case Map.lookup (invLibfunc inv) decls of
          Just long -> Right (fromMaybe "uncertified" (claim registry idx long))
          Nothing -> Left ("statement " <> show idx <> ": undeclared libfunc")
        Nothing -> Left ("statement " <> show idx <> ": missing")
      let branches = [branch b | name /= "return", b <- siBranches si]
          hinted = [pc | (pc, i) <- zip pcs instrs, siStart si <= pc, pc < siEnd si, not (null (instrHints i))]
          hints = case lemmaOf claims name of
            Nothing -> []
            Just lemma -> [object ["pc" .= pc, "constrained_by" .= object ["lemma" .= lemma]] | pc <- hinted]
          align = case (name, siBranches si) of
            ("branch_align", b : _) -> ["align" .= apChangeJson (boApChange b)]
            _ -> []
      pure
        ( name
        , object (["pc" .= siStart si, "impl" .= name, "branches" .= branches, "hints" .= hints] <> align)
        )
    branch b =
      object
        [ "ap_change" .= apChangeJson (boApChange b)
        , "refs_out" .= [map cellExprJson cells | (_, cells) <- boRefs b]
        ]

-- | The format of upstream's gas metadata (@hc-oracle gas-meta@).
gasMetaFormat :: Text
gasMetaFormat = "hc-meta/gas/v1"

-- | This compiler's own gas metadata in the shape of @hc-oracle gas-meta@: the constant amount of
-- every @withdraw_gas@ / @redeposit_gas@ statement. The checker trusts only upstream's; this one
-- exists so that the two can be compared (the Haskell gas solver against upstream's) and so that
-- tests run without the oracle. @sierraSha@ is the SHA-256 (hex) of the Sierra file, which the
-- checker recomputes and compares (OBL-META-BIND).
gasMeta :: Text -> Program -> CompiledProgram -> Value
gasMeta sierraSha prog compiled =
  object
    [ "format" .= gasMetaFormat
    , "upstream" .= ("cairo-lang-2.19.6" :: Text)
    , "sierra_sha256" .= sierraSha
    , "gas" .=
        [ object ["statement" .= idx, "amount" .= gasValue (mdGas (cpMetadata compiled)) idx TConst]
        | (idx, Invoke inv) <- zip [0 :: Int ..] (foldr (:) [] (progStatements prog))
        , Just (LongId g _) <- [Map.lookup (invLibfunc inv) decls]
        , g `elem` ["withdraw_gas", "redeposit_gas"]
        ]
    ]
  where
    decls = Map.fromList [(ldId d, ldLong d) | d <- progLibfuncs prog]

apChangeJson :: ApChange -> Value
apChangeJson = \case
  Known n -> toJSON n
  Unknown -> String "unknown"

cellJson :: Register -> Int -> Value
cellJson r off = object ["reg" .= (if r == Ap then "ap" else "fp" :: Text), "off" .= off]

cellRefJson :: CellRef -> Value
cellRefJson (CellRef r k) = cellJson r (fromIntegral k)

derefOrImmJson :: DerefOrImm -> Value
derefOrImmJson = \case
  Deref c -> object ["deref" .= cellRefJson c]
  Imm v -> object ["imm" .= show v]

cellExprJson :: CellExpr -> Value
cellExprJson = \case
  EDeref c -> object ["deref" .= cellRefJson c]
  EDoubleDeref c k -> object ["double_deref" .= [cellRefJson c, toJSON k]]
  EImm v -> object ["imm" .= show v]
  EBinOp op a b -> object ["binop" .= object ["op" .= operator op, "a" .= cellRefJson a, "b" .= derefOrImmJson b]]
  where
    operator :: CellOperator -> Text
    operator = \case
      CAdd -> "add"
      CSub -> "sub"
      CMul -> "mul"
      CDiv -> "div"
