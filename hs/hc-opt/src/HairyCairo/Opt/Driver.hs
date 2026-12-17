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
import HairyCairo.Opt.Sierra (userTypeNames, writeProgramFile)
import HairyCairo.Sierra.Json (decodeProgram)
import qualified Data.ByteString as BS
import Data.Aeson (eitherDecodeStrict')
import HairyCairo.Sierra.Program
import System.Environment (getArgs)
import System.Exit (exitWith, ExitCode (..))
import System.IO (hPutStrLn, stderr)

-- | Which loop rewrite to run.
data LoopSetting = LoopOff | LoopOn !EntryMode
  deriving stock (Eq, Show)

-- | Pass selection.
data Options = Options
  { optLoop :: !LoopSetting
  , optRange :: !Bool
  , optAllowMetered :: !Bool
  -- ^ off by default: the pilot targets unmetered (off-chain executable) programs first
  }
  deriving stock (Eq, Show)

-- | Both passes on, entry stores, unmetered programs only.
defaultOptions :: Options
defaultOptions = Options (LoopOn EntryStores) True False

declaresGeneric :: Program -> String -> Bool
declaresGeneric p g = any ((== g) . longGeneric . ldLong) (progLibfuncs p) || any ((== g) . longGeneric . tdLong) (progTypes p)

-- | Runs the selected passes (range first, so its facts see the original loop shape; then loops).
optimise :: Options -> FilePath -> FilePath -> Program -> Either String (Program, Certificate, Value)
optimise opts src out p0 = do
  let metered = declaresGeneric p0 "GasBuiltin" || declaresGeneric p0 "withdraw_gas"
      observers = filter (declaresGeneric p0) refusedGasObservers
  case observers of
    o : _ -> Left ("refused: the program observes gas (" <> o <> "), ADR 0009 decision 8")
    [] -> pure ()
  if metered && not (optAllowMetered opts)
    then Left "refused: the program is gas-metered; pass --allow-metered to accept the gas relation recorded in the certificate"
    else pure ()
  (p1, ranges) <- if optRange opts then rangePass p0 else pure (p0, [])
  (p2, loops) <- case optLoop opts of
    LoopOff -> pure (p1, [])
    LoopOn mode -> loopPass mode p1
  let applied = rights (map loApplied loops)
      stores = sum [loEntryStores o | o <- loops, Right _ <- [loApplied o]]
      gas
        | not metered = Unmetered
        | optLoop opts == LoopOn EntryPeel || null applied = GasMonotone
        | otherwise = GasBoundedExcess stores
      assumptions =
        [ "Sierra semantics of function_call/return and of every rewritten libfunc as in cairo-lang 2.19.6 (NEEDS-VERIFICATION: no Lean statement yet)"
        , "the optimised Sierra is lowered by the upstream 2.19.6 Sierra->CASM compiler, which re-checks references, types and ap changes at every merge"
        ]
          <> [ "no gas observer anywhere in the transaction and sufficient gas (ADR 0009 decision 8); gas-monotone and bounded-excess are not observation-equivalent"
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
          , "obligations" .= length (certObligations cert)
          , "certificate_status" .= ("UNCHECKED" :: String)
          ]
  pure (p2, cert, report)

usage :: String
usage =
  "usage: hc-opt <in.sierra.json> -o <out.sierra.json> --cert <cert.json> \
  \[--loop stores|peel|off] [--range on|off] [--allow-metered]"

data Cli = Cli {cliIn :: Maybe FilePath, cliOut :: Maybe FilePath, cliCert :: Maybe FilePath, cliOpts :: Options}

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
  "--allow-metered" : rest -> parse rest c {cliOpts = (cliOpts c) {optAllowMetered = True}}
  f : rest | cliIn c == Nothing, take 1 f /= "-" -> parse rest c {cliIn = Just f}
  _ -> Left usage

-- | Entry point. Exit 0 on success, 3 when the program is refused (nothing written), 1 on errors.
main :: IO ()
main = do
  args <- getArgs
  case parse args (Cli Nothing Nothing Nothing defaultOptions) of
    Right (Cli (Just input) (Just out) (Just certPath) opts) -> do
      bytes <- BS.readFile input
      case (,) <$> decodeProgram bytes <*> eitherDecodeStrict' bytes of
        Left err -> die 1 ("cannot read " <> input <> ": " <> err)
        Right (p, raw) -> case optimise opts input out p of
          Left why -> die 3 why
          Right (p', cert, report) -> do
            writeProgramFile (userTypeNames raw) out p'
            BL.writeFile certPath (encode (certificateJson cert) <> "\n")
            BL.putStrLn (encode report)
    Right _ -> die 2 usage
    Left err -> die 2 err
  where
    die code msg = hPutStrLn stderr msg >> exitWith (if code == 0 then ExitSuccess else ExitFailure code)
