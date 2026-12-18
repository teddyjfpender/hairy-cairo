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
  , v1CertificateFor
  , v1Format
  , gasMeta
  , gasMetaFor
  , gasMetaFormat
  , canonicalJson
  ) where

import Control.Monad (guard)
import qualified Data.Aeson as Aeson
import Data.Aeson (Value (..), object, toJSON, (.=))
import qualified Data.Aeson.Encoding as Encoding
import qualified Data.Aeson.Key as Key
import qualified Data.Aeson.KeyMap as KeyMap
import qualified Data.ByteString.Lazy as LBS
import qualified Data.IntMap.Strict as IntMap
import qualified Data.IntSet as IntSet
import Data.List (nub, sortOn)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe, isJust)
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
import HairyCairo.Sierra.Target (CairoTarget (..), defaultCairoTarget, targetMarker)
import HairyCairo.Sierra.Program
import HairyCairo.Sierra.Registry (Registry, buildRegistry, primeP, typeSize, usesSierraExtensions)
import qualified HairyCairo.Cert.ClaimTable as ClaimTable

-- | The M0 envelope over this compiler's own output words (not over an upstream artifact).
encodingCertificate :: Text -> Text -> CompiledProgram -> Either String Value
encodingCertificate inputSha outputSha compiled = do
  rejectExtensions (cpUsesSierraExtensions compiled)
  placed <- traverse place (cpInstructions compiled)
  pure (casmEncodingCertificate inputSha outputSha placed)
  where
    place i = instrWords i >>= \case
      (w : _) -> Right (PlacedWord w (opSize i))
      [] -> Left "an instruction assembled to no words"

rejectExtensions :: Bool -> Either String ()
rejectExtensions True = Left "M0 encoding certificates unavailable for Sierra extensions such as enum_match_v2"
rejectExtensions False = Right ()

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

-- | Fully qualified soundness lemma of each implementation: the registry's @Impl.lemmaName@, from
-- 'ClaimTable'. A 'Baseline' certificate claims only baseline implementations, so
-- one table serves both claim sets.
lemmaOf :: Claims -> Text -> Maybe Text
lemmaOf _ name = Map.lookup name lemmas

lemmas :: Map.Map Text Text
lemmas = Map.fromListWith (flip const)
  [(Text.pack impl, Text.pack lemma) | (impl, lemma) <- ClaimTable.lemmas]

families :: Map.Map String (String, String)
families = Map.fromListWith (flip const) [(g, (k, n)) | (g, k, n) <- ClaimTable.families]

typeTable :: Program -> Map.Map TypeId LongId
typeTable prog = Map.fromList [(tdId d, tdLong d) | d <- progTypes prog]

-- | The registry entries beyond the §4.2.1 baseline: the checker's @families@, from 'ClaimTable'
-- (generated from the one copy every producer shares, @rs/hc-core/src/claim_table.rs@). A
-- @fixed@ family is claimed outright, so a new registry entry of that kind is claimed as soon as
-- its row is added (and the module regenerated). The other kinds re-derive an amount from the declaration and are
-- claimed when this producer can derive it too; the baseline kinds are 'implementationOf''s. The
-- 'costTable' flag selects the gas implementation that reads the runtime price table.
registryOnly :: Registry -> Map.Map TypeId LongId -> Bool -> LongId -> Maybe Text
registryOnly registry types costTable (LongId generic args) = do
  (kind, name) <- Map.lookup generic families
  let claimIf ok = if ok then Just (Text.pack name) else Nothing
  case kind of
    "noArgs" -> claimIf (null args)
    "signedOverflow" -> claimIf (null args)
    "withdrawGasAll" -> claimIf (null args)
    "getBuiltinCosts" -> claimIf (null args)
    "fixed" -> claimIf True
    "feltConst" | ArgValue _ : _ <- args -> claimIf True
    "feltOpConst" | ArgValue _ : _ <- args -> claimIf True
    "circuit" | [ArgType _, ArgType _] <- args -> claimIf (name == "get_circuit_output")
    "circuit" | [ArgType _] <- args -> claimIf (name /= "get_circuit_output")
    "limbCount" | [ArgValue n] <- args ->
      claimIf ((if name == "u96_limbs_less_than_guarantee_verify_v2" then 1 else 2) <= n && n <= 4)
    "traceFlag" | [ArgValue _] <- args -> claimIf True
    "cheatcodeSelector" | [ArgValue _] <- args -> claimIf True
    "qmConst" -> claimIf True
    "structDeconstruct"
      | ArgType t : _ <- args
      , Just (LongId "Struct" (_ : members)) <- Map.lookup t types ->
          claimIf (isJust (traverse memberSize members))
    "allocLocal" | ArgType t : _ <- args -> claimIf (isJust (typeSize registry t))
    "localBox" | ArgType t : _ <- args -> claimIf (maybe False (> 0) (typeSize registry t))
    "positiveSize" | [ArgType t] <- args -> claimIf (maybe False (> 0) (typeSize registry t))
    -- @unbox@, the array pops: the element type's size (the checker's @elemSize@).
    "elemSize" | ArgType t : _ <- args -> claimIf (isJust (typeSize registry t))
    -- Dictionary values occupy a single cell.
    "unitElem" | ArgType t : _ <- args -> claimIf (typeSize registry t == Just 1)
    "finalizeLocals" -> claimIf True
    "redepositGas" -> if costTable then Just "priced_refund" else claimIf True
    "withdrawGas" -> if costTable then Just "withdraw_gas_priced" else claimIf True
    "unspentGas" -> if costTable then Just "priced_refund" else claimIf True
    -- A constant of one or more cells (the checker's @constCells@): @NonZero@ of one, a struct
    -- of them, or one cell. The plain one-cell form is the baseline's.
    k | k == "constAsImmediate" || k == "staticBox"
      , ArgType c : _ <- args -> claimIf (isJust (constCells (8 :: Int) c))
    -- More than two variants (@build_enum_match_long@, selector @2 (n - k) - 1@); the checker
    -- bounds the table at 127 variants. Up to two variants is the baseline's.
    "enumInit"
      | ArgType t : ArgValue i : _ <- args
      , Just sizes <- variants t ->
          claimIf (length sizes > 2 && length sizes <= 127 && 0 <= i && i < fromIntegral (length sizes))
    "enumMatchV2"
      | [ArgType t] <- args
      , Just sizes <- v2Variants t ->
          claimIf (length sizes < 2 ^ (30 :: Int))
    "boxedEnum"
      | ArgType t : _ <- args
      , Just sizes <- variants t ->
          claimIf (not (null sizes) && length sizes <= 127)
    "enumMatch"
      | generic == "enum_match"
      , [ArgType t] <- args
      , Just (LongId "Enum" [ArgUserType _]) <- Map.lookup t types ->
          Just "enum_match_empty"
    "enumMatch" | ArgType t : _ <- args, Just [_] <- variants t -> Just "enum_match_single"
    "enumMatch" | ArgType t : _ <- args, Just [_, _] <- variants t -> Just (Text.pack name)
    "enumMatch"
      | ArgType t : _ <- args
      , Just sizes <- variants t
      , length sizes > 2
      , length sizes <= 127 ->
          Just "enum_match_long"
    "indexEnum"
      | [ArgType t] <- args
      , Just sizes <- variants t ->
          claimIf (not (null sizes) && length sizes <= 127 && all (== 0) sizes)
    "constrainInt"
      | [ArgType t, ArgValue boundary] <- args
      , Just (lo, hi) <- rangeOf (unwrap "NonZero" t) ->
          claimIf (negate (2 ^ (128 :: Int)) <= lo && lo < boundary
            && boundary < hi && hi <= 2 ^ (128 :: Int))
    "verifyU32" | [ArgValue 0, ArgValue hi] <- args -> claimIf (hi == 2 ^ (32 :: Int) - 1)
    "boundedDiv"
      | [ArgType lhs, ArgType rhs] <- args
      , Just (lo, hi) <- rangeOf lhs
      , Just (l, u) <- rangeOf rhs
      , let first = max 1 l
      , let bound = 2 ^ (128 :: Int)
      , let limit = primeP `div` bound
      , 0 <= lo && lo < hi && hi <= primeP && 0 <= l && l < u && u <= bound + 1
      , hi <= first * bound ->
          if u <= limit then claimIf True
          else if hi <= first * limit || hi <= limit * limit
            then Just "bounded_div_rem_four"
            else Nothing
    "trim" | [ArgType t] <- args -> claimIf (isJust (rangeOf t))
    "downcast"
      | [ArgType src, ArgType dst] <- args
      , Just (LongId "felt252" []) <- Map.lookup src types
      , Just (tl, tu) <- rangeOf dst
      , tl < tu && tu - tl < primeP `mod` (2 ^ (128 :: Int) - 1) -> Just "downcast_field"
    "downcast"
      | [ArgType src, ArgType dst] <- args
      , Just (fl, fu) <- rangeOf src
      , Just (tl, tu) <- rangeOf dst
      , negate (2 ^ (128 :: Int)) <= fl && fl < tl && tl < tu
          && 0 < tu && tu < fu && fu <= 2 ^ (128 :: Int) -> Just "downcast_both"
    "downcast"
      | [ArgType src, ArgType dst] <- args
      , Just (fl, fu) <- rangeOf src
      , Just (tl, tu) <- rangeOf dst
      , negate (2 ^ (128 :: Int)) <= fl && fl < 0 && tl == 0 && 0 < fu
          && fu <= tu && tu <= 2 ^ (128 :: Int) -> Just "downcast_nonnegative"
    "downcast"
      | [ArgType src, ArgType dst] <- args
      , Just (fl, fu) <- rangeOf src
      , Just (tl, tu) <- rangeOf dst
      , 0 < fl && fl == tl && tl < tu && tu < fu && fu <= 2 ^ (128 :: Int) -> Just "downcast_positive"
    -- One upper-side check. A zero-based source fits any nonpositive lower bound.
    -- @tu < fu@ or the same type, @fu <= 2^128@, @0 < tu < 2^128@.
    "downcast"
      | [ArgType src, ArgType dst] <- args
      , Just (fl, fu) <- rangeOf src
      , Just (tl, tu) <- rangeOf dst ->
          claimIf
            ( fl == 0
                && tl <= 0
                && 0 < tu
                && fu <= 2 ^ (128 :: Int)
                && tu < 2 ^ (128 :: Int)
                && (tu < fu || src == dst)
            )
    _ -> Nothing
  where
    constCells fuel c
      | fuel <= 0 = Nothing
      | otherwise = do
          LongId "Const" (ArgType ty : rest) <- Map.lookup c types
          LongId tg _ <- Map.lookup ty types
          n <- case (tg, rest) of
            ("EcPoint", [ArgValue _, ArgValue _]) -> Just 2
            ("NonZero", [ArgType a]) -> constCells (fuel - 1) a
            ("NonZero", _) -> Nothing
            ("Enum", [ArgValue i, ArgType a]) -> do
              sizes <- variants ty
              payload <- constCells (fuel - 1) a
              case drop (fromInteger i) sizes of
                n : _ | i >= 0 && i < fromIntegral (length sizes) && length sizes <= 127 && n == payload ->
                  Just (1 + foldr max 0 sizes)
                _ -> Nothing
            ("Struct", members) -> sum <$> traverse (memberConst (fuel - 1)) members
            (_, [ArgValue _]) | typeSize registry ty == Just 1 -> Just 1
            _ -> Nothing
          if typeSize registry ty == Just n then Just n else Nothing
    memberConst fuel = \case
      ArgType m -> constCells fuel m
      _ -> Nothing
    memberSize = \case
      ArgType m -> typeSize registry m
      _ -> Nothing
    -- Exactly one optional box around one optional snapshot.
    unwrap wrapper t = case Map.lookup t types of
      Just (LongId g [ArgType inner]) | g == wrapper -> inner
      _ -> t
    v2Variants t = case Map.lookup (unwrap "Snapshot" (unwrap "Box" t)) types of
      Just (LongId "Enum" (ArgUserType _ : fields)) -> traverse memberSize fields
      _ -> Nothing
    variants t = case Map.lookup t types of
      Just (LongId "Enum" vargs) -> traverse (typeSize registry) [m | ArgType m <- drop 1 vargs]
      _ -> Nothing
    -- Upstream's @Range::from_type_info@, half-open, for signed and unsigned integers and @BoundedInt@.
    signed :: Int -> Maybe (Integer, Integer)
    signed n = Just (negate (2 ^ n), 2 ^ n)
    rangeOf :: TypeId -> Maybe (Integer, Integer)
    rangeOf t = case Map.lookup t types of
      Just (LongId "u8" []) -> Just (0, 2 ^ (8 :: Int))
      Just (LongId "u16" []) -> Just (0, 2 ^ (16 :: Int))
      Just (LongId "u32" []) -> Just (0, 2 ^ (32 :: Int))
      Just (LongId "u64" []) -> Just (0, 2 ^ (64 :: Int))
      Just (LongId "u128" []) -> Just (0, 2 ^ (128 :: Int))
      Just (LongId "i8" []) -> signed 7
      Just (LongId "i16" []) -> signed 15
      Just (LongId "i32" []) -> signed 31
      Just (LongId "i64" []) -> signed 63
      Just (LongId "i128" []) -> signed 127
      Just (LongId "BoundedInt" [ArgValue lo, ArgValue hi]) -> Just (lo, hi + 1)
      _ -> Nothing

-- | The implementation a certificate claims for a libfunc (§4.2.1), if any.
implementationOf :: Registry -> Map.Map TypeId LongId -> LongId -> Maybe Text
implementationOf registry types (LongId generic args) = case generic of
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
    (width, suffix) = break (== '_') generic
    small = ["u8", "u16", "u32", "u64"]
    unsigned = small <> ["u128"]
    sameName =
      ["rename", "dup", "drop", "store_temp", "jump", "branch_align", "felt252_is_zero", "u128_overflowing_add"]
    variants t = case Map.lookup t types of
      Just (LongId "Enum" vargs) -> traverse (typeSize registry) [m | ArgType m <- drop 1 vargs]
      _ -> Nothing

-- Mirror the interprocedural checks in SierraCasm.Messages. The claims
-- require an ordered tuple and a real recipient on every call path.
boxedWords :: Program -> Map.Map LibfuncId LongId -> [Int] -> Bool
boxedWords prog decls sites =
  all packed sites && all (\e -> any (calls e) rows) exports && all linked rows
  where
    rows = zip [0 :: Int ..] (foldr (:) [] (progStatements prog))
    functions = progFunctions prog
    owner i = maximum (0 : [fnEntry f | f <- functions, fnEntry f <= i])
    exports = map owner sites
    tracked i = owner i `elem` exports
    call inv = case Map.lookup (invLibfunc inv) decls of
      Just (LongId op (ArgUserFunc fid : _))
        | op `elem` ["function_call", "coupon_call", "dummy_function_call"]
        , [f] <- filter ((== fid) . fnId) functions -> Just (fnEntry f)
      _ -> Nothing
    calls e (_, Invoke inv) = call inv == Just e
    calls _ _ = False
    linked (_, Return _) = True
    linked (i, Invoke inv) = all edge (invBranches inv) && case call inv of
      Just entry | tracked entry -> case invBranches inv of
        [BranchInfo Fallthrough [token]] -> consumer token (i + 1) (i + 8)
        _ -> False
      _ -> True
      where
        edge branch = tracked i || not (tracked (target (biTarget branch)))
        target Fallthrough = i + 1
        target (ToStatement t) = t
    simple i = do
      Invoke inv <- statementAt prog i
      [BranchInfo Fallthrough outs] <- pure (invBranches inv)
      LongId op _ <- Map.lookup (invLibfunc inv) decls
      pure (op, invArgs inv, outs)
    packed i = case simple i of
      Just ("u128_to_u32_guarantees", _, xs) | length xs == 4 -> transfer xs (i + 1) (i + 7)
      _ -> False
    transfer xs i end = i <= end && case simple i of
      Just ("struct_construct", args, [a])
        | length args == 16
        , nub args == args
        , any (\k -> take 4 (drop k args) == xs) [0,4,8,12]
        , Just ("store_local", [_, a'], [b]) <- simple (i + 1)
        , Just ("local_into_box", [b'], [c]) <- simple (i + 2)
        , Just ("store_temp", [c'], [d]) <- simple (i + 3)
        , Just (Return [d']) <- statementAt prog (i + 4) ->
            a == a' && b == b' && c == c' && d == d'
      Just (op, args, outs)
        | op `elem` ["dup", "u128_to_u32_guarantees"]
        , all (`notElem` xs) (args ++ outs) -> transfer xs (i + 1) end
      _ -> False
    consumer token i end = i <= end && case simple i of
      Just (op, [_, _, msg], [_])
        | op `elem` ["blake2s_compress_guarantees", "blake2s_finalize_guarantees"] -> msg == token
      Just (op, args, outs)
        | op `elem` ["const_as_immediate", "const_as_box", "store_temp"]
        , token `notElem` (args ++ outs) -> consumer token (i + 1) end
      _ -> False

-- | The v1 certificate of a compilation under the 'Baseline' claims.
v1Certificate :: Program -> CompiledProgram -> Either String Value
v1Certificate = v1CertificateWith Baseline

-- | The v1 certificate of a compilation. Parameter sizes are this compiler's own type sizes
-- ('buildRegistry'), which follow upstream's @type_sizes.rs@.
v1CertificateWith :: Claims -> Program -> CompiledProgram -> Either String Value
v1CertificateWith claims prog compiled =
  v1CertificateFor (effectiveTarget defaultCairoTarget prog compiled) claims prog compiled

-- Tuple replay preserves the identity of each multiplication guarantee.
data Packet = Pointer | Products [Bool]

-- | Bind v1 to the selected compiler even when the declarations alone are ambiguous.
v1CertificateFor :: CairoTarget -> Claims -> Program -> CompiledProgram -> Either String Value
v1CertificateFor target claims prog compiled = do
  if (usesSierraExtensions prog || cpUsesSierraExtensions compiled)
      && (target /= Cairo222 || claims /= RegistryClaims)
    then Left "enum_match_v2 requires Cairo 2.22.0 registry claims"
    else pure ()
  registry <- either (Left . show) Right (buildRegistry prog)
  let sizeOf t = maybe (Left ("no size for parameter type " <> typeName prog t)) Right (typeSize registry t)
      function f = do
        sizes <- traverse (sizeOf . snd) (fnParams f)
        let starts = scanl (+) (negate (sum sizes) - 2) sizes
            param start size = [object ["deref" .= cellJson Fp off] | off <- [start .. start + size - 1]]
        entry <- case claims of
          Baseline -> Right []
          RegistryClaims -> case IntMap.lookup (fnEntry f) offsets of
            Just pc -> Right ["entry_pc" .= pc]
            Nothing -> Left ("function " <> functionName prog (fnId f) <> ": no entry statement")
        pure (object (["params" .= zipWith param starts sizes] <> entry))
  functions <- traverse function (progFunctions prog)
  let exports = [idx | (idx, Invoke inv) <- zip [0 :: Int ..] (foldr (:) [] (progStatements prog))
                     , Just (LongId "u128_to_u32_guarantees" []) <- [Map.lookup (invLibfunc inv) decls]
                     , not (paired registry idx "u128_to_u32_guarantees")]
      allow = claims == RegistryClaims && not (null exports) && boxedWords prog decls exports
      emit boxes = traverse (statement registry boxes) (zip [0 :: Int ..] (cpStatements compiled))
  first <- emit allow
  -- A partial certificate has no whole-program kernel to settle a returned box.
  statements <- if allow && "uncertified" `elem` map fst first then emit False else pure first
  let complete = "uncertified" `notElem` map fst statements
  pure $
    object
      [ "format" .= v1Format
      , "upstream" .= targetMarker target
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
    types = typeTable prog
    offsets = IntMap.fromDistinctAscList (zip [0 ..] (map siStart (cpStatements compiled)))
    -- Every pending token must survive until its prescribed consumer.
    adjacent i = case statementAt prog i of
      Just (Invoke inv) | [BranchInfo Fallthrough ws] <- invBranches inv ->
        Just (inv, ws)
      _ -> Nothing
    -- A typed parameter or a uniquely identified carrier arm must
    -- supply the uninhabited payload. Follow only disjoint statements.
    incoming i =
      [ (j, parent, k, xs)
      | (j, Invoke parent) <- zip [0 :: Int ..] (foldr (:) [] (progStatements prog))
      , (k, BranchInfo dest xs) <- zip [0 :: Int ..] (invBranches parent)
      , (case dest of Fallthrough -> j + 1; ToStatement t -> t) == i
      ]
    emptyArm idx ty
      | Just (Invoke child) <- statementAt prog idx
      , [x] <- invArgs child
      , null (invBranches child) = origin x False idx
      | otherwise = False
      where
        origin x aligned i = case (filter ((== i) . fnEntry) (progFunctions prog), incoming i) of
          ([f], []) -> i == idx && filter ((== x) . fst) (fnParams f) == [(x, ty)]
          ([], [(_, parent, k, [y])])
            | aligned
            , x == y && length (invArgs parent) == 1
            , Just (LongId name [ArgType carrier]) <- Map.lookup (invLibfunc parent) decls
            , name == "enum_match" || name == "enum_snapshot_match"
            , Just (LongId "Enum" (ArgUserType _ : fields)) <- Map.lookup carrier types
            , length fields == length (invBranches parent) && length fields <= 127
            , ArgType field : _ <- drop k fields -> field == ty
          ([], [(j, parent, 0, xs)])
            | not aligned && j + 1 == i
            , [BranchInfo Fallthrough _] <- invBranches parent
            , x `notElem` invArgs parent && x `notElem` xs
            , Just (LongId name args) <- Map.lookup (invLibfunc parent) decls ->
                if name == "branch_align"
                  then null (invArgs parent) && null xs && null args && origin x True j
                  else name `elem` ["disable_ap_tracking", "store_temp", "redeposit_gas",
                                    "const_as_immediate", "array_append"] && origin x False j
          _ -> False
    -- A linear argument is removed on read. A tuple flattens to an ordered
    -- list of labels for the two original products. Passing a tuple into a
    -- callee transfers just those bindings, with a shared instruction budget.
    tupleRun :: Registry -> Int -> Int -> Map.Map VarId Packet
             -> Maybe ([Packet], [Bool], Int)
    tupleRun registry budget i env
      | budget <= 0 = Nothing
      | Just (Return xs) <- statementAt prog i = do
          values <- arguments xs
          pure (values, [], budget - 1)
      | otherwise = do
          (inv, outs) <- adjacent i
          op <- Map.lookup (invLibfunc inv) decls
          let args = invArgs inv
          values <- arguments args
          (results, checks, remaining) <- case op of
            LongId "function_call" [ArgUserFunc fid] -> do
              [f] <- pure (filter ((== fid) . fnId) (progFunctions prog))
              entry <- bindPackets (map fst (fnParams f)) values
              tupleRun registry (budget - 1) (fnEntry f) entry
            _ -> do
              (results, labels) <- execute op values
              pure (results, labels, budget - 1)
          bindings <- bindPackets outs results
          let next = Map.union bindings (foldr Map.delete env args)
          (returns, later, left) <- tupleRun registry remaining (i + 1) next
          pure (returns, checks ++ later, left)
      where
        arguments xs = do
          guard (nub xs == xs)
          traverse (`Map.lookup` env) xs
        bindPackets ids values = do
          guard (nub ids == ids && length ids == length values)
          pure (Map.fromList (zip ids values))
        execute (LongId "store_temp" [ArgType _]) [packet] = Just ([packet], [])
        execute (LongId "struct_construct" [ArgType _]) packets = do
          labels <- traverse (\case Products ls -> Just ls; _ -> Nothing) packets
          pure ([Products (concat labels)], [])
        execute (LongId "struct_deconstruct" [ArgType ty]) [Products labels] = do
          LongId "Struct" (_ : fields) <- Map.lookup ty types
          widths <- traverse (\case ArgType t -> typeSize registry t; _ -> Nothing) fields
          packets <- unpack widths labels
          pure (packets, [])
        execute (LongId "drop" [ArgType _]) [Products []] = Just ([], [])
        execute (LongId "u128_mul_guarantee_verify" []) [Pointer, Products [label]] =
          Just ([Pointer], [label])
        execute _ _ = Nothing
        unpack [] [] = Just []
        unpack (0 : ns) ls = (Products [] :) <$> unpack ns ls
        unpack (4 : ns) (l : ls) = (Products [l] :) <$> unpack ns ls
        unpack _ _ = Nothing
    tupleAt registry i ts
      | [a,b] <- ts, a /= b
      , Just (pack, [g]) <- adjacent i, invArgs pack == ts
      , Just (LongId "struct_construct" [ArgType pair]) <- Map.lookup (invLibfunc pack) decls
      , Just (LongId "Struct" [_, ArgType first, ArgType second]) <- Map.lookup pair types
      , first == second, Map.lookup first types == Just (LongId "U128MulGuarantee" [])
      , Just (saveR, [r]) <- adjacent (i + 1), r /= g, invArgs saveR == [r]
      , Just (LongId "store_temp" [ArgType rc]) <- Map.lookup (invLibfunc saveR) decls
      , Map.lookup rc types == Just (LongId "RangeCheck" [])
      , Just (saveG, [saved]) <- adjacent (i + 2), saved == g, invArgs saveG == [g]
      , Map.lookup (invLibfunc saveG) decls == Just (LongId "store_temp" [ArgType pair])
      , Just (call, [_]) <- adjacent (i + 3), invArgs call == [r,g]
      , Just (LongId "function_call" [ArgUserFunc fid]) <- Map.lookup (invLibfunc call) decls
      , [f] <- filter ((== fid) . fnId) (progFunctions prog)
      , [(p, ty), (q, group)] <- fnParams f
      , p /= q, ty == rc, group == pair, fnRetTypes f == [rc]
      , let env = Map.fromList [(p, Pointer), (q, Products [False, True])]
      , Just ([Pointer], [x,y], _) <- tupleRun registry 64 (fnEntry f) env = x /= y
      | otherwise = False
    paired :: Registry -> Int -> String -> Bool
    paired registry idx generic = case generic of
      "u128_guarantee_mul" -> check 2 1 False productVerifier
      "u256_safe_divmod" -> check 3 1 True productVerifier
      "u512_safe_divmod_by_u256" -> check 3 5 True productVerifier
      "u256_guarantee_inv_mod_n" -> case statementAt prog idx of
        Just (Invoke inv)
          | [BranchInfo Fallthrough xs, BranchInfo (ToStatement j) ys] <- invBranches inv ->
              aligned (idx + 1) 2 8 xs && aligned j 1 2 ys
        _ -> False
      "u128_to_u32_guarantees" -> check 0 4 False
        (LongId "bounded_int_guarantee_verify" [ArgValue 0, ArgValue (2 ^ (32 :: Int) - 1)])
      _ -> True
      where
        productVerifier = LongId "u128_mul_guarantee_verify" []
        aligned i offset count xs = case adjacent i of
          Just (inv, [])
            | null (invArgs inv)
            , Map.lookup (invLibfunc inv) decls == Just (LongId "branch_align" [])
            , length xs == offset + count -> bothOrders (afterDrops (i + 1)) (drop offset xs)
          _ -> False
        bothOrders test ts = test ts || test (reverse ts)
        afterDrops i ts = case adjacent i of
          Just (inv, [])
            | [x] <- invArgs inv
            , Just (LongId "drop" _) <- Map.lookup (invLibfunc inv) decls
            , x `notElem` ts -> afterDrops (i + 1) ts
          Just (inv, [y])
            | [x] <- invArgs inv
            , Just op <- Map.lookup (invLibfunc inv) decls
            , disjointUnary op
            , x `notElem` ts && y `notElem` ts -> afterDrops (i + 1) ts
          _ -> verify productVerifier i ts || tupleAt registry i ts
        disjointUnary (LongId "store_temp" [ArgType _]) = True
        disjointUnary (LongId "redeposit_gas" []) = True
        disjointUnary _ = False
        check offset count division verifier = case adjacent idx of
          Just (_, xs) | length xs == offset + count ->
            let ts = drop offset xs
             in case (division, generic) of
                  (True, _) -> bothOrders (afterDrop (drop 1 (take offset xs))) ts
                  (_, "u128_guarantee_mul") -> afterDrop (take offset xs) ts
                  _ -> verify verifier (idx + 1) ts
          _ -> False
          where
            afterDrop ordinary ts = next (idx + 1) ordinary
              where
                next i remaining = case adjacent i of
                  Just (inv, [])
                    | [x] <- invArgs inv
                    , Just (LongId "drop" _) <- Map.lookup (invLibfunc inv) decls
                    , x `elem` remaining && x `notElem` ts -> next (i + 1) (filter (/= x) remaining)
                  _ -> verify verifier i ts
        saved i = case adjacent i of
          Just (inv, [y])
            | [x] <- invArgs inv
            , x == y
            , Just (LongId "store_temp" [ArgType _]) <- Map.lookup (invLibfunc inv) decls -> i + 1
          _ -> i
        productCall (LongId "function_call" [ArgUserFunc fid])
          | [f] <- filter ((== fid) . fnId) (progFunctions prog)
          , [(r, rc), (t, token)] <- fnParams f
          , r /= t && fnRetTypes f == [rc]
          , Map.lookup rc types == Just (LongId "RangeCheck" [])
          , Map.lookup token types == Just (LongId "U128MulGuarantee" [])
          , Just (op, [x]) <- adjacent (fnEntry f)
          , invArgs op == [r,t] && Map.lookup (invLibfunc op) decls == Just productVerifier
          , Just (save, [y]) <- adjacent (fnEntry f + 1)
          , invArgs save == [x] && Map.lookup (invLibfunc save) decls == Just (LongId "store_temp" [ArgType rc])
          , Just (Return [y]) == statementAt prog (fnEntry f + 2) = True
        productCall _ = False
        verify _ _ [] = True
        verify verifier i (t : rest) =
          let j = if verifier == productVerifier then saved (saved i) else i
           in case adjacent j of
                Just (inv, [w])
                  | [r, arg] <- invArgs inv
                  , arg == t && all (`notElem` rest) [r, t, w]
                  , Just op <- Map.lookup (invLibfunc inv) decls
                  , op == verifier || (verifier == productVerifier && productCall op) ->
                      verify verifier (j + 1) rest
                _ -> False
    encodedTypes ts = ArgValue (fromIntegral (length ts)) : map ArgType ts
    claim registry boxes idx long = case claims of
      Baseline -> implementationOf registry types long
      RegistryClaims
        | LongId "enum_match" [ArgType t] <- long
        , Just (LongId "Enum" [ArgUserType _]) <- Map.lookup t types
        , not (emptyArm idx t) -> Nothing
        | not (paired registry idx (longGeneric long))
        , not (boxes && longGeneric long == "u128_to_u32_guarantees") -> Nothing
        | LongId "coupon_call" [ArgUserFunc _] <- long -> Just "coupon_call"
        | LongId "dummy_function_call" (ArgUserFunc fid : ArgValue flag : sig) <- long
        , [f] <- filter ((== fid) . fnId) (progFunctions prog)
        , flag /= 0 || Map.lookup fid (mdFunctionApChange (cpMetadata compiled)) == Just 0
        , sig == concatMap encodedTypes [fnParamTypes f, fnRetTypes f] -> Just "dummy_function_call"
        | otherwise -> maybe (registryOnly registry types (costTable idx) long)
            Just (implementationOf registry types long)
    -- The statement reads upstream's builtin cost table (a pre-cost token is charged).
    costTable idx = any (\t -> gasValue (mdGas (cpMetadata compiled)) idx t > 0) precostTokens
    instrs = cpInstructions compiled
    -- Index each hinted instruction once. A certificate reports one entry
    -- per instruction, even when that instruction carries several hints.
    pcs = scanl (+) 0 (map opSize instrs)
    hintPcs = IntSet.fromDistinctAscList [pc | (pc, i) <- zip pcs instrs, not (null (instrHints i))]
    hintsWithin start end
      | start >= end = []
      | otherwise =
          let (beforeEnd, _) = IntSet.split end hintPcs
              (_, atStart, rest) = IntSet.splitMember start beforeEnd
          in [start | atStart] ++ IntSet.toAscList rest
    statement registry boxes (idx, si) = do
      name <- case statementAt prog idx of
        Just (Return _) -> Right "return"
        Just (Invoke inv) -> case Map.lookup (invLibfunc inv) decls of
          Just long -> Right (fromMaybe "uncertified" (claim registry boxes idx long))
          Nothing -> Left ("statement " <> show idx <> ": undeclared libfunc")
        Nothing -> Left ("statement " <> show idx <> ": missing")
      let branches = [branch b | name /= "return", b <- siBranches si]
          hinted = hintsWithin (siStart si) (siEnd si)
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
-- each withdrawal, redeposit or unspent gas query and its nonzero builtin counts.
-- The checker trusts only its verifier input. This file
-- exists so that the two can be compared (the Haskell gas solver against upstream's) and so that
-- tests run without the oracle. @sierraSha@ is the SHA-256 (hex) of the Sierra file, which the
-- checker recomputes and compares (OBL-META-BIND).
gasMeta :: Text -> Program -> CompiledProgram -> Value
gasMeta = gasMetaFor defaultCairoTarget

-- | Retain the minimum supported profile on extensions even if a caller
-- bypasses the CLI's target validation.
effectiveTarget :: CairoTarget -> Program -> CompiledProgram -> CairoTarget
effectiveTarget target prog compiled
  | cpUsesSierraExtensions compiled || usesSierraExtensions prog = Cairo222
  | otherwise = target

-- | Gas metadata for a selected compiler profile.
gasMetaFor :: CairoTarget -> Text -> Program -> CompiledProgram -> Value
gasMetaFor target sierraSha prog compiled =
  object $
    [ "format" .= gasMetaFormat
    , "upstream" .= targetMarker (effectiveTarget target prog compiled)
    , "sierra_sha256" .= sierraSha
    , "gas" .= [object ["statement" .= idx, "amount" .= usage idx TConst] | idx <- actions]
    ] ++ ["token_usages" .= priced | not (null priced)]
  where
    usage = gasValue (mdGas (cpMetadata compiled))
    actions =
      [ idx
      | (idx, Invoke inv) <- zip [0 :: Int ..] (foldr (:) [] (progStatements prog))
      , Just (LongId g _) <- [Map.lookup (invLibfunc inv) decls]
      , g `elem` ["withdraw_gas", "withdraw_gas_all", "redeposit_gas", "get_unspent_gas"]
      ]
    priced =
      [ object ["statement" .= idx, "usages" .= counts]
      | idx <- actions
      , let counts = map (usage idx) precostTokens
      , any (/= 0) counts
      ]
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
