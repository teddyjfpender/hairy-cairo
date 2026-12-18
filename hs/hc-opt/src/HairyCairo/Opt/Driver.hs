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

import Data.Aeson (Value, encode, object, (.=))
import qualified Data.ByteString.Lazy.Char8 as BL
import Data.Either (rights)
import HairyCairo.Opt.Certificate
import HairyCairo.Opt.Loop
import HairyCairo.Opt.Range (RangeOutcome (..), rangePass)
import HairyCairo.Opt.Repr (ReprResult (..), reprCertificate, reprPass)
import HairyCairo.Opt.Repr.Analysis (Analysis (..))
import HairyCairo.Opt.Sierra (userTypeNames, writeProgramFile)
import HairyCairo.Sierra.Json (decodeProgram)
import qualified Data.ByteString as BS
import Data.Aeson (eitherDecodeStrict')
import HairyCairo.Sierra.Program
import System.Directory (doesFileExist, removeFile)
import System.Environment (getArgs)
import System.Process (readProcessWithExitCode)
import System.Exit (exitWith, ExitCode (..))
import System.IO (hPutStrLn, stderr)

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
  -- ^ off by default: the pilot targets unmetered (off-chain executable) programs first
  }
  deriving stock (Eq, Show)

-- | Both passes on, entry stores, unmetered programs only.
defaultOptions :: Options
defaultOptions = Options (LoopOn EntryStores) True False False

declaresGeneric :: Program -> String -> Bool
declaresGeneric p g = any ((== g) . longGeneric . ldLong) (progLibfuncs p) || any ((== g) . longGeneric . tdLong) (progTypes p)

-- | Runs the selected passes (range first, so its facts see the original loop shape; then loops).
-- With @--repr on@ the result also carries the program after the representation pass and before
-- the loop rule (what @hc-check sierra-repr@ compares with the source) and the pass result.
optimise :: Options -> FilePath -> FilePath -> Program -> Either String (Program, Certificate, Value, Maybe (Program, ReprResult))
optimise opts src out p0 = do
  let metered = declaresGeneric p0 "GasBuiltin" || declaresGeneric p0 "withdraw_gas"
      observers = filter (declaresGeneric p0) refusedGasObservers
  case observers of
    o : _ -> Left ("refused: the program observes gas (" <> o <> "), ADR 0009 decision 8")
    [] -> pure ()
  if metered && not (optAllowMetered opts)
    then Left "refused: the program is gas-metered; pass --allow-metered to accept the gas relation recorded in the certificate"
    else pure ()
  (p1, ranges, repr) <-
    if optRepr opts
      then (\(p, r) -> (p, rrRanges r, Just (p, r))) <$> reprPass p0
      else (\(p, r) -> (p, r, Nothing)) <$> (if optRange opts then rangePass p0 else pure (p0, []))
  (p2, loops) <- case optLoop opts of
    LoopOff -> pure (p1, [])
    LoopOn mode -> loopPass mode p1
  let applied = rights (map loApplied loops)
      stores = sum [loEntryStores o | o <- loops, Right _ <- [loApplied o]]
      gas
        | not metered = Unmetered
        | optLoop opts == LoopOn EntryPeel || null applied = GasMonotone
        | otherwise = GasExcess stores
      assumptions =
        [ "Sierra semantics of function_call/return and of every rewritten libfunc as in cairo-lang 2.19.6 (NEEDS-VERIFICATION: no Lean statement yet)"
        , "the optimised Sierra is lowered by the upstream 2.19.6 Sierra->CASM compiler, which re-checks references, types and ap changes at every merge"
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
  \[--allow-metered] [--lower-with <hc-oracle>]"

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
  "--lower-with" : f : rest -> parse rest c {cliLower = Just f}
  f : rest | cliIn c == Nothing, take 1 f /= "-" -> parse rest c {cliIn = Just f}
  _ -> Left usage

-- | Entry point. Exit 0 on success, 3 when the program is refused (nothing written), 1 on errors.
--
-- With @--lower-with <hc-oracle>@ the optimised program is lowered by upstream's Sierra->CASM
-- (@hc-oracle casm@) before anything is reported: if upstream rejects it (an inconsistent
-- reference annotation or an unknown ap change at a merge the rewrite created), the output is
-- deleted, no certificate is written and the program is refused (exit 3). Without it, hc-opt
-- cannot know: it does not model references (review2 finding 7).
main :: IO ()
main = do
  args <- getArgs
  case parse args (Cli Nothing Nothing Nothing defaultOptions Nothing Nothing Nothing) of
    Right (Cli (Just input) (Just out) (Just certPath) opts lower reprCert reprMid) -> do
      bytes <- BS.readFile input
      case (,) <$> decodeProgram bytes <*> eitherDecodeStrict' bytes of
        Left err -> die 1 ("cannot read " <> input <> ": " <> err)
        Right (p, raw) -> case optimise opts input out p of
          Left why -> die 3 why
          Right (p', cert, report, repr) -> do
            writeProgramFile (userTypeNames raw) out p'
            case (repr, reprCert, reprMid) of
              (Just (mid, r), Just rc, Just rm) -> do
                writeProgramFile (userTypeNames raw) rm mid
                BL.writeFile rc (encode (reprCertificate input rm r) <> "\n")
              (_, Nothing, Nothing) -> pure ()
              _ -> die 2 "--repr-cert and --repr-mid go together, with --repr on"
            lowered <- maybe (pure (Right ())) (lowerWith out) lower
            case lowered of
              Left why -> do
                removeFile out
                die 3 ("refused: upstream's Sierra->CASM rejects the optimised program: " <> why)
              Right () -> do
                BL.writeFile certPath (encode (certificateJson cert) <> "\n")
                BL.putStrLn (encode report)
    Right _ -> die 2 usage
    Left err -> die 2 err
  where
    die code msg = hPutStrLn stderr msg >> exitWith (if code == 0 then ExitSuccess else ExitFailure code)

-- | Lowers @sierra@ with upstream (@<oracle> casm@) into a scratch file next to it; the first
-- line of upstream's error if it rejects the program.
lowerWith :: FilePath -> FilePath -> IO (Either String ())
lowerWith sierra oracle = do
  let casm = sierra <> ".lowered.casm.json"
  (code, _, err) <- readProcessWithExitCode oracle ["casm", sierra, "-o", casm] ""
  exists <- doesFileExist casm
  if exists then removeFile casm else pure ()
  pure $ case code of
    ExitSuccess -> Right ()
    ExitFailure _ -> Left (case lines err of
      l : _ -> l
      [] -> "exit " <> show code)
