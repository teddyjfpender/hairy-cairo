{-# LANGUAGE OverloadedStrings #-}

-- | The @hc-opt@ command: Sierra JSON in, optimised Sierra JSON plus an UNCHECKED
-- @hc-cert/sierra-opt/v0@ certificate out, and a JSON report on stdout.
module HairyCairo.Opt.Driver
  ( Options (..)
  , LoopSetting (..)
  , defaultOptions
  , optimise
  , main
  ) where

import Control.Exception (bracket)
import Data.Aeson (Value, encode, object, (.=))
import qualified Data.ByteString.Lazy.Char8 as BL
import Data.Either (rights)
import HairyCairo.Compile (compileProgramWithGas, renderCompileError)
import HairyCairo.Core.Output (writeArtifacts)
import HairyCairo.Opt.Certificate
import HairyCairo.Opt.Loop
import HairyCairo.Opt.Range (RangeOutcome (..), rangePass)
import HairyCairo.Opt.Repr (ReprResult (..), reprCertificate, reprPass)
import HairyCairo.Opt.Repr.Analysis (Analysis (..))
import HairyCairo.Sierra.Json (decodeProgram, encodeProgram)
import qualified Data.ByteString as BS
import HairyCairo.Sierra.Program
import System.Directory (getTemporaryDirectory, removeFile)
import System.Environment (getArgs)
import System.Process (readProcessWithExitCode)
import System.Exit (exitWith, ExitCode (..))
import System.IO (hClose, hPutStrLn, openBinaryTempFile, stderr)

-- | Which loop rewrite to run.
data LoopSetting = LoopOff | LoopOn !EntryMode
  deriving stock (Eq, Show)

-- | Pass selection.
data Options = Options
  { optLoop :: !LoopSetting
  , optRange :: !Bool
  , optRepr :: !Bool
  -- ^ the representation pass (analysis, check strengthening, then O1-RANGE); implies the range rule
  , optAllowMetered :: !Bool
  -- ^ permit sufficient-budget metered execution
  , optNoGas :: !Bool
  -- ^ explicitly select AP-only validation even for implicit GasBuiltin parameters
  }
  deriving stock (Eq, Show)

-- | Both passes on, entry stores, unmetered programs only.
defaultOptions :: Options
defaultOptions = Options (LoopOn EntryStores) True False False False

declaresGeneric :: Program -> String -> Bool
declaresGeneric p g = any ((== g) . longGeneric . ldLong) (progLibfuncs p) || any ((== g) . longGeneric . tdLong) (progTypes p)

-- | Runs the selected passes (range first, so its facts see the original loop shape; then loops).
-- With @--repr on@ the result also carries the program after the representation pass and before
-- the loop rule, together with the pass result.
optimise :: Options -> FilePath -> FilePath -> Program -> Either String (Program, Certificate, Value, Maybe (Program, ReprResult))
optimise opts src out p0 = do
  -- Syscalls and dictionary operations can thread a GasBuiltin even
  -- when compiled without automatic withdrawals. A declaration alone
  -- cannot distinguish those two lowering modes. Remain conservative
  -- unless the caller selected the unmetered mode explicitly.
  let gasOps = filter (declaresGeneric p0)
        ["withdraw_gas", "withdraw_gas_all", "redeposit_gas", "get_builtin_costs"]
      metered = not (optNoGas opts) && (declaresGeneric p0 "GasBuiltin" || not (null gasOps))
      observers = filter (declaresGeneric p0) refusedGasObservers
  case observers of
    o : _ -> Left ("refused: the program observes gas (" <> o <> "), ADR 0009 decision 8")
    [] -> pure ()
  if optNoGas opts && optAllowMetered opts
    then Left "refused: --no-gas and --allow-metered are mutually exclusive"
    else pure ()
  case gasOps of
    g : _ | optNoGas opts -> Left ("refused: --no-gas with gas operation " <> g)
    _ -> pure ()
  if metered && not (optAllowMetered opts)
    then Left "refused: the program is gas-metered; pass --allow-metered to accept the gas relation recorded in the certificate"
    else pure ()
  (p1, ranges, repr) <-
    if optRepr opts
      then (\(p, r) -> (p, rrRanges r, Just (p, r))) <$> reprPass p0
      else (\(p, r) -> (p, r, Nothing)) <$> (if optRange opts then rangePass p0 else pure (p0, []))
  let validate q = case compileProgramWithGas metered q of
        Left err -> Left ("local lowering rejected the candidate: " <> renderCompileError err)
        Right _ -> Right ()
  (p2, loops) <- case optLoop opts of
    LoopOff -> validate p1 >> pure (p1, [])
    LoopOn mode -> validatedLoopPass validate mode p1
  let applied = rights (map loApplied loops)
      stores = sum [loEntryStores o | o <- loops, Right _ <- [loApplied o]]
      gas
        | not metered = Unmetered
        | optLoop opts == LoopOn EntryPeel || null applied = GasMonotone
        | otherwise = GasExcess stores
      assumptions =
        [ "Sierra semantics of function_call/return and every rewritten libfunc under the selected Cairo version"
        , "the selected Sierra-to-CASM compiler rechecks references, types and ap changes at every merge"
        ]
          <> [ "no gas observer anywhere in the transaction and sufficient gas (ADR 0009 decision 8); gas-monotone and gas-excess are not observation-equivalent, and under gas-excess a budget the source fits in may run out"
             | metered
             ]
      cert =
        Certificate
          { certSource = src
          , certOptimised = out
          , certGas = gas
          , certAssumptions = assumptions
          , certObligations = concatMap roObligations ranges <> applied
          }
      report =
        object
          [ "gas_relation" .= gasRelationName gas
          , "loops"
              .= [ object
                     [ "function" .= loFunction o
                     , "applied" .= either (const False) (const True) (loApplied o)
                     , "reason" .= either id (const "applied") (loApplied o)
                     ]
                 | o <- loops
                 ]
          , "ranges"
              .= [ object ["function" .= roFunction r, "rewrites" .= length (roObligations r), "notes" .= roNotes r]
                 | r <- ranges
                 ]
          , "repr"
              .= fmap
                ( \(_, r) ->
                    object
                      [ "strengthened" .= length (rrStrengthened r)
                      , "fact_statements" .= length (anEnv (rrAnalysis r))
                      , "analysis_rounds" .= anRounds (rrAnalysis r)
                      ]
                )
                repr
          , "obligations" .= length (certObligations cert)
          , "certificate_status" .= ("UNCHECKED" :: String)
          ]
  pure (p2, cert, report, repr)

usage :: String
usage =
  "usage: hc-opt <in.sierra.json> -o <out.sierra.json> --cert <cert.json> \
  \[--loop stores|peel|off] [--range on|off] [--repr on|off [--repr-cert <c> --repr-mid <m>]] \
  \[--allow-metered|--no-gas] [--lower-with <hc-oracle>]"

data Cli = Cli
  { cliIn :: Maybe FilePath
  , cliOut :: Maybe FilePath
  , cliCert :: Maybe FilePath
  , cliOpts :: Options
  , cliLower :: Maybe FilePath
  -- ^ @--lower-with <hc-oracle>@: refuse any output upstream's Sierra->CASM does not lower
  , cliReprCert :: Maybe FilePath
  -- ^ @--repr-cert <file>@: the @hc-cert/sierra-repr/v0@ certificate (needs @--repr-mid@)
  , cliReprMid :: Maybe FilePath
  -- ^ @--repr-mid <file>@: the program after the representation pass, before the loop rule
  }

parse :: [String] -> Cli -> Either String Cli
parse args c = case args of
  [] -> Right c
  "-o" : f : rest -> parse rest c {cliOut = Just f}
  "--cert" : f : rest -> parse rest c {cliCert = Just f}
  "--loop" : m : rest -> do
    setting <- case m of
      "stores" -> Right (LoopOn EntryStores)
      "peel" -> Right (LoopOn EntryPeel)
      "off" -> Right LoopOff
      _ -> Left usage
    parse rest c {cliOpts = (cliOpts c) {optLoop = setting}}
  "--range" : m : rest -> do
    on <- case m of
      "on" -> Right True
      "off" -> Right False
      _ -> Left usage
    parse rest c {cliOpts = (cliOpts c) {optRange = on}}
  "--repr" : m : rest -> do
    on <- case m of
      "on" -> Right True
      "off" -> Right False
      _ -> Left usage
    parse rest c {cliOpts = (cliOpts c) {optRepr = on}}
  "--repr-cert" : f : rest -> parse rest c {cliReprCert = Just f}
  "--repr-mid" : f : rest -> parse rest c {cliReprMid = Just f}
  "--allow-metered" : rest -> parse rest c {cliOpts = (cliOpts c) {optAllowMetered = True}}
  "--no-gas" : rest -> parse rest c {cliOpts = (cliOpts c) {optNoGas = True}}
  "--lower-with" : f : rest -> parse rest c {cliLower = Just f}
  f : rest | cliIn c == Nothing, take 1 f /= "-" -> parse rest c {cliIn = Just f}
  _ -> Left usage

-- | Entry point. Exit 0 on success, 3 when the program is refused (nothing written), 1 on errors.
--
-- All candidates must lower locally. With @--lower-with <hc-oracle>@
-- additionally check the emitted bytes through upstream before publication.
main :: IO ()
main = do
  args <- getArgs
  case parse args (Cli Nothing Nothing Nothing defaultOptions Nothing Nothing Nothing) of
    Right (Cli (Just input) (Just out) (Just certPath) opts lower reprCert reprMid) -> do
      bytes <- BS.readFile input
      case decodeProgram bytes of
        Left err -> die 1 ("cannot read " <> input <> ": " <> err)
        Right p -> case optimise opts input out p of
          Left why -> die 3 why
          Right (p', cert, report, repr) -> do
            let result = encodeProgram p'
            extras <- case (repr, reprCert, reprMid) of
              (Just (mid, r), Just rc, Just rm) ->
                pure [(rm, BL.fromStrict (encodeProgram mid)), (rc, encode (reprCertificate input rm r) <> "\n")]
              (_, Nothing, Nothing) -> pure []
              _ -> die 2 "--repr-cert and --repr-mid go together, with --repr on"
            lowered <- maybe (pure (Right ())) (lowerWith (optNoGas opts) result) lower
            case lowered of
              Left why -> die 3 ("refused: upstream's Sierra->CASM rejects the optimised program: " <> why)
              Right () -> do
                writeArtifacts [input] ([(out, BL.fromStrict result), (certPath, encode (certificateJson cert) <> "\n")] <> extras)
                BL.putStrLn (encode report)
    Right _ -> die 2 usage
    Left err -> die 2 err
  where
    die code msg = hPutStrLn stderr msg >> exitWith (if code == 0 then ExitSuccess else ExitFailure code)

-- | Use two private temporary files. A refusal preserves existing output,
-- including a sibling with the former scratch filename.
lowerWith :: Bool -> BS.ByteString -> FilePath -> IO (Either String ())
lowerWith noGas bytes oracle = do
  dir <- getTemporaryDirectory
  let scratch template = bracket (openBinaryTempFile dir template)
        (\(path, h) -> hClose h >> removeFile path)
  (code, _, err) <- scratch "hc-opt.sierra.json" $ \(sierra, hs) -> do
    BS.hPut hs bytes
    hClose hs
    scratch "hc-opt.casm.json" $ \(casm, hc) -> do
      hClose hc
      readProcessWithExitCode oracle (["casm", sierra, "-o", casm] <> ["--no-gas" | noGas]) ""
  pure $ case code of
    ExitSuccess -> Right ()
    ExitFailure _ -> Left (case lines err of
      l : _ -> l
      [] -> "exit " <> show code)
