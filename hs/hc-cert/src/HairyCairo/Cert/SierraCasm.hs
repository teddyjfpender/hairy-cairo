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
-- rules of @docs/spec/04-certificates.md@ §4.2.1, including its table of claimable sizes
-- ('claimableSize').
module HairyCairo.Cert.SierraCasm
  ( encodingCertificate
  , v1Certificate
  , v1Format
  , canonicalJson
  , claimableSize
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
import HairyCairo.Sierra.Program
import HairyCairo.Sierra.Registry (buildRegistry, typeSize)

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

-- | Fully qualified soundness lemma of each implementation (§4.2.1).
lemmaOf :: Text -> Maybe Text
lemmaOf name = ("HairyCairoSpec.Refine." <>) <$> lookup name table
  where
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

-- | The claimable size of a type (§4.2.1), or 'Nothing' where the table is silent.
claimableSize :: Program -> TypeId -> Maybe Int
claimableSize prog = go (64 :: Int)
  where
    types = typeTable prog
    go 0 _ = Nothing
    go fuel t = do
      LongId generic args <- Map.lookup t types
      let sizes = traverse (go (fuel - 1)) [m | ArgType m <- drop 1 args]
      case generic of
        g | g `elem` sizeOne -> Just 1
        g | g `elem` ["Array", "Span"] -> Just 2
        g | g `elem` ["NonZero", "Snapshot", "Uninitialized"] -> case args of
          ArgType inner : _ -> go (fuel - 1) inner
          _ -> Nothing
        "Struct" -> sum <$> sizes
        "Enum" -> (+ 1) . maximum . (0 :) <$> sizes
        _ -> Nothing
    sizeOne =
      [ "felt252", "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "i128"
      , "bytes31", "RangeCheck", "Bitwise", "Pedersen", "Poseidon", "GasBuiltin", "Box"
      , "Nullable", "BoundedInt", "EcOp", "SegmentArena", "System", "RangeCheck96", "AddMod"
      , "MulMod", "BuiltinCosts", "ContractAddress", "ClassHash", "StorageAddress"
      , "StorageBaseAddress"
      ]

typeTable :: Program -> Map.Map TypeId LongId
typeTable prog = Map.fromList [(tdId d, tdLong d) | d <- progTypes prog]

-- | The implementation a certificate claims for a libfunc (§4.2.1), if any.
implementationOf :: Program -> LongId -> Maybe Text
implementationOf prog (LongId generic args) = case generic of
  _ | generic `elem` ["felt252_add", "felt252_sub", "felt252_mul"] -> Just "felt252_binop"
  "felt252_const" | ArgValue _ : _ <- args -> Just "const"
  "const_as_immediate"
    | ArgType c : _ <- args
    , Just (LongId "Const" [ArgType inner, ArgValue _]) <- Map.lookup c types
    , claimableSize prog inner == Just 1 ->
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
      Just (LongId "Enum" vargs) -> traverse (claimableSize prog) [m | ArgType m <- drop 1 vargs]
      _ -> Nothing

-- | The v1 certificate of a compilation. Parameter sizes are this compiler's own type sizes
-- ('buildRegistry'), which follow upstream's @type_sizes.rs@.
v1Certificate :: Program -> CompiledProgram -> Either String Value
v1Certificate prog compiled = do
  registry <- either (Left . show) Right (buildRegistry prog)
  let sizeOf t = maybe (Left ("no size for parameter type " <> typeName prog t)) Right (typeSize registry t)
      function f = do
        sizes <- traverse (sizeOf . snd) (fnParams f)
        let starts = scanl (+) (negate (sum sizes) - 2) sizes
            param start size = [object ["deref" .= cellJson Fp off] | off <- [start .. start + size - 1]]
        pure (object ["params" .= zipWith param starts sizes])
  functions <- traverse function (progFunctions prog)
  statements <- traverse statement (zip [0 :: Int ..] (cpStatements compiled))
  let complete = "uncertified" `notElem` map fst statements
  pure $
    object
      [ "format" .= v1Format
      , "upstream" .= ("cairo-lang-2.19.6" :: Text)
      , "scope" .= (if complete then "complete" else "partial" :: Text)
      , "code_size" .= case reverse (cpStatements compiled) of
          s : _ -> siEnd s
          [] -> 0
      , "inputs" .= object ["sierra" .= ("program.sierra.json" :: Text), "casm" .= ("program.casm.json" :: Text)]
      , "functions" .= functions
      , "statements" .= map snd statements
      ]
  where
    decls = Map.fromList [(ldId d, ldLong d) | d <- progLibfuncs prog]
    instrs = cpInstructions compiled
    pcs = scanl (+) 0 (map opSize instrs)
    statement (idx, si) = do
      name <- case statementAt prog idx of
        Just (Return _) -> Right "return"
        Just (Invoke inv) -> case Map.lookup (invLibfunc inv) decls of
          Just long -> Right (fromMaybe "uncertified" (implementationOf prog long))
          Nothing -> Left ("statement " <> show idx <> ": undeclared libfunc")
        Nothing -> Left ("statement " <> show idx <> ": missing")
      let branches = [branch b | name /= "return", b <- siBranches si]
          hinted = [pc | (pc, i) <- zip pcs instrs, siStart si <= pc, pc < siEnd si, not (null (instrHints i))]
          hints = case lemmaOf name of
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
