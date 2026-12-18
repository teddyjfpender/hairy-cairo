{-# LANGUAGE OverloadedStrings #-}

-- | The @hc-o2@ command: @o2-casm/v0@ JSON in (upstream's CASM for O1's Sierra), O2 CASM JSON and
-- an UNCHECKED @hc-cert/casm-o2/v0@ certificate out, a JSON report on stdout.
--
-- > hc-o2 <in.casm.json> -o <out.casm.json> --cert <cert.json> [--sierra <program.sierra.json>]
-- >       [--no-rotate] [--no-copies] [--no-iv] [--no-const] [--no-exit-dup] [--no-bound] [--no-inline] [--no-loops] [--no-mid-copies] [--no-ptr] [--range | --no-range] [--no-dead-ret] [--skip <function>]... [--v1 <in-v1.json> <out-v1.json>]
--
-- O2-RANGE is off unless @--range@ is given: it assumes the entry's caller passes a value of the
-- declared type (review 4, finding 4); @--no-range@ is kept as a no-op for old command lines.
--
-- Exit 0 written; 2 usage or I/O error; 3 refused (nothing written).
module HairyCairo.Opt.O2.Driver
  ( main
  ) where

import Control.Monad (foldM, forM)
import Data.Aeson (Value (..), eitherDecodeStrict', encode, object, (.=))
import qualified Data.Aeson.Key as Key
import qualified Data.Aeson.KeyMap as KeyMap
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Scientific (toBoundedInteger)
import qualified Data.Text as T
import qualified Data.Vector as V
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy.Char8 as BL
import HairyCairo.Opt.O2.Casm (CasmDoc (..), decodeDoc, encodeDoc, instrSize)
import HairyCairo.Opt.O2.Certificate (o2CertificateJson, remapV1)
import HairyCairo.Opt.O2.Loop
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.IO (hPutStrLn, stderr)

data Args = Args
  { aIn :: Maybe FilePath
  , aOut :: Maybe FilePath
  , aCert :: Maybe FilePath
  , aSierra :: Maybe FilePath
  , aOpts :: O2Options
  , aV1 :: Maybe (FilePath, FilePath)
  }

parse :: [String] -> Args -> Either String Args
parse [] a = Right a
parse ("-o" : f : r) a = parse r a {aOut = Just f}
parse ("--cert" : f : r) a = parse r a {aCert = Just f}
parse ("--sierra" : f : r) a = parse r a {aSierra = Just f}
parse ("--v1" : i : o : r) a = parse r a {aV1 = Just (i, o)}
parse ("--no-rotate" : r) a = parse r a {aOpts = (aOpts a) {o2Rotate = False}}
parse ("--no-copies" : r) a = parse r a {aOpts = (aOpts a) {o2Copies = False}}
parse ("--no-iv" : r) a = parse r a {aOpts = (aOpts a) {o2InductionVar = False}}
parse ("--no-const" : r) a = parse r a {aOpts = (aOpts a) {o2ConstFold = False}}
parse ("--no-exit-dup" : r) a = parse r a {aOpts = (aOpts a) {o2ExitDup = False}}
parse ("--no-bound" : r) a = parse r a {aOpts = (aOpts a) {o2Bound = False}}
parse ("--no-inline" : r) a = parse r a {aOpts = (aOpts a) {o2Inline = False}}
parse ("--no-loops" : r) a = parse r a {aOpts = (aOpts a) {o2Loops = False}}
parse ("--no-mid-copies" : r) a = parse r a {aOpts = (aOpts a) {o2MidCopies = False}}
parse ("--no-ptr" : r) a = parse r a {aOpts = (aOpts a) {o2Ptr = False}}
parse ("--no-range" : r) a = parse r a {aOpts = (aOpts a) {o2Range = False}}
parse ("--range" : r) a = parse r a {aOpts = (aOpts a) {o2Range = True}}
parse ("--no-dead-ret" : r) a = parse r a {aOpts = (aOpts a) {o2DeadRet = False}}
parse ("--skip" : f : r) a = parse r a {aOpts = (aOpts a) {o2Skip = Set.insert f (o2Skip (aOpts a))}}
parse (f : r) a | Nothing <- aIn a, take 1 f /= "-" = parse r a {aIn = Just f}
parse (x : _) _ = Left ("unexpected argument " <> x)

-- | Each Sierra function's parameter types, as generic type ids (@u32@, @RangeCheck@, ...).
paramTypes :: Value -> Either String (Map.Map String [String])
paramTypes v = do
  decls <- arr "type_declarations" v
  tys <- fmap Map.fromList . mapM (\d -> (,) <$> (at ["id", "id"] d >>= num) <*> (at ["long_id", "generic_id"] d >>= str)) $ decls
  funcs <- arr "funcs" v
  fmap Map.fromList . forM funcs $ \fn -> do
    name <- at ["id", "debug_name"] fn >>= str
    ps <- arr "params" fn
    ids <- mapM (\x -> at ["ty", "id"] x >>= num) ps
    pure (name, [Map.findWithDefault "?" i tys | i <- ids])
  where
    at ks x = foldM (\o k -> case o of Object m -> maybe (Left ("missing " <> k)) Right (KeyMap.lookup (Key.fromString k) m); _ -> Left "object expected") x ks
    arr k x = at [k] x >>= \case Array a -> Right (V.toList a); _ -> Left (k <> " is not a list")
    str = \case String t -> Right (T.unpack t); _ -> Left "string expected"
    num = \case Number n -> maybe (Left "id expected") Right (toBoundedInteger n :: Maybe Int); _ -> Left "number expected"

die' :: Int -> String -> IO a
die' code msg = hPutStrLn stderr ("hc-o2: " <> msg) >> exitWith (ExitFailure code)

main :: IO ()
main = do
  argv <- getArgs
  args <- either (die' 2) pure (parse argv (Args Nothing Nothing Nothing Nothing defaultO2Options Nothing))
  (input, out, cert) <- case (aIn args, aOut args, aCert args) of
    (Just i, Just o, Just c) -> pure (i, o, c)
    _ -> die' 2 "usage: hc-o2 <in.casm.json> -o <out.casm.json> --cert <cert.json> [--sierra <f>] [--no-rotate] [--no-copies] [--no-iv] [--no-const] [--no-exit-dup] [--no-bound] [--no-inline] [--no-loops] [--no-mid-copies] [--no-ptr] [--range | --no-range] [--no-dead-ret] [--skip <function>]..."
  bytes <- BS.readFile input
  doc <- either (die' 2) pure (eitherDecodeStrict' bytes >>= decodeDoc)
  types <- case aSierra args of
    Nothing -> pure Map.empty
    Just f -> either (die' 2 . ("--sierra: " <>)) pure . (>>= paramTypes) . eitherDecodeStrict' =<< BS.readFile f
  case o2ProgramMap (aOpts args) {o2ParamTypes = types} doc of
    Left why -> die' 3 ("refused: " <> why)
    Right (doc', loops, pcMap, inlines) -> do
      BL.writeFile out (encode (encodeDoc "hc-o2 (hs/hc-opt) on upstream cairo-lang 2.19.6 CASM" doc') <> "\n")
      BL.writeFile cert (encode (o2CertificateJson input out (aSierra args) loops inlines pcMap) <> "\n")
      case aV1 args of
        Nothing -> pure ()
        Just (v1In, v1Out) -> do
          v1 <- either (die' 2) pure . eitherDecodeStrict' =<< BS.readFile v1In
          let size = sum . map instrSize . docInstrs
              rewritten = [lrFunction l | l@(LoopReport _ (Right _)) <- loops] <> map irCaller inlines
          v1' <- either (die' 3) pure (remapV1 v1 (docFunctions doc) rewritten pcMap (size doc) (size doc'))
          BL.writeFile v1Out (encode v1' <> "\n")
      BL.putStrLn
        ( encode
            ( object
                [ "loops" .= map loopReportJson loops
                , "inlined" .= map inlineReportJson inlines
                , "certificate" .= cert
                , "status" .= ("UNCHECKED" :: String)
                ]
            )
        )
