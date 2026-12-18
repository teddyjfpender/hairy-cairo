{-# LANGUAGE OverloadedStrings #-}

-- | Every accepted proposal is checked against the original input. The
-- driver publishes both outputs only after replaying the final bytes.
module HairyCairo.Superopt.Driver
  ( main
  , superopt
  , SoResult (..)
  ) where

import Data.Aeson (Value (..), eitherDecodeStrict', encode, object, (.=))
import qualified Data.Aeson.KeyMap as KM
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy.Char8 as BL
import Data.Digest.Pure.SHA (bytestringDigest, sha256)
import Data.List (nub)
import HairyCairo.Opt.O2.Rewrite (sizeOf)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import HairyCairo.Opt.O2.Casm (CasmDoc (..), Func (..), decodeDoc, encodeDoc)
import Control.Monad (unless, when)
import HairyCairo.Core.Output (writeArtifacts)
import HairyCairo.Opt.O2.Checked (verdict, withScratch)
import HairyCairo.Superopt.Code
import HairyCairo.Superopt.Compact (compact, meteredCompact)
import HairyCairo.Superopt.Flow (Flow (..), analyse)
import HairyCairo.Superopt.Rewrite
import System.Directory (getTemporaryDirectory)
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.IO (hPutStrLn, stderr)
import System.Process (readProcessWithExitCode)

data Args = Args
  { aIn :: Maybe FilePath
  , aOut :: Maybe FilePath
  , aCert :: Maybe FilePath
  , aCheck :: Maybe FilePath
  , aGrowth :: Bool
  , aMetered :: Bool
  , aOpts :: Opts
  }

parse :: [String] -> Args -> Either String Args
parse [] a = Right a
parse ("-o" : f : r) a = parse r a {aOut = Just f}
parse ("--cert" : f : r) a = parse r a {aCert = Just f}
parse ("--check" : f : r) a = parse r a {aCheck = Just f}
parse ("--checker" : f : r) a = parse r a {aCheck = Just f}
parse ("--allow-growth" : r) a = parse r a {aGrowth = True}
parse ("--preserve-gas" : r) a = parse r a {aMetered = True}
parse ("--no-thread" : r) a = parse r a {aOpts = (aOpts a) {oThread = False}}
parse ("--no-fold" : r) a = parse r a {aOpts = (aOpts a) {oFold = False}}
parse ("--no-tail" : r) a = parse r a {aOpts = (aOpts a) {oTail = False}}
parse ("--no-remat" : r) a = parse r a {aOpts = (aOpts a) {oRemat = False}}
parse ("--no-dead" : r) a = parse r a {aOpts = (aOpts a) {oDead = False}}
parse ("--tail-max" : n : r) a = case reads n of
  [(k, "")] | k >= 0 && k <= 64 -> parse r a {aOpts = (aOpts a) {oTailMax = k}}
  _ -> Left ("--tail-max: " <> n)
parse (f : r) a | Nothing <- aIn a, take 1 f /= "-" = parse r a {aIn = Just f}
parse (x : _) _ = Left ("unexpected argument " <> x)

die' :: Int -> String -> IO a
die' code msg = hPutStrLn stderr ("hc-superopt: " <> msg) >> exitWith (ExitFailure code)

-- | The outcome of a run.
data SoResult = SoResult
  { srDoc :: !CasmDoc
  , srPcMap :: ![(Int, Int)]
  , srApplied :: ![(String, String, String)]
  , srRefused :: ![(String, String, String, String)]
  , srCuts :: ![(String, Int)]
  -- ^ every loop function of the input and its cut label (= old pc)
  }

-- | Bound both successful and refused attempts. The callback validates
-- the whole accumulated change against the original document.
superopt :: Monad m => Opts -> (CasmDoc -> Value -> m (Either String ())) -> CasmDoc -> m (Either String SoResult)
superopt opts accept doc0 = case fromDoc doc0 of
  Left e -> pure (Left e)
  Right p0 -> do
    let cuts = [ (fName (fcFunc fc), l)
               | fc <- pgFns p0
               , Right fl <- [analyse p0 fc]
               , Just it <- [Map.lookup (flCut fl) (flItems fl)]
               , l : _ <- [itLabels it] ]
    go cuts (24 :: Int) p0 [] [] Set.empty
  where
    go cuts fuel p applied refused seen
      | fuel <= 0 || length refused >= 24 = finish cuts p applied refused
      | otherwise = tryAll cuts fuel p applied refused seen (candidates opts p)
    tryAll cuts _ p applied refused _ [] = finish cuts p applied refused
    tryAll cuts _ p applied refused _ _ | length refused >= 24 = finish cuts p applied refused
    tryAll cuts fuel p applied refused seen (c : cs) =
      case assemble (prune (cFunction c) (cProgram c)) of
        Left e -> tryAll cuts fuel p applied ((cRule c, cFunction c, cWhat c, e) : refused) seen cs
        Right (d, pcMap) -> do
          -- Only the search retains this digest. Replay checks the full code.
          let key = BL.toStrict (bytestringDigest (sha256 (encode (encodeDoc "" d))))
          if Set.member key seen
            then tryAll cuts fuel p applied refused seen cs
            else do
              let cert = certificate cuts (applied <> [(cRule c, cFunction c, cWhat c)]) pcMap []
              decision <- accept d cert
              case decision of
                Right () -> go cuts (fuel - 1) (prune (cFunction c) (cProgram c)) (applied <> [(cRule c, cFunction c, cWhat c)]) refused (Set.insert key seen)
                Left why -> tryAll cuts fuel p applied ((cRule c, cFunction c, cWhat c, why) : refused) (Set.insert key seen) cs
    finish cuts p applied refused = pure $ do
      (d, pcMap) <- assemble p
      pure (SoResult d pcMap applied (reverse refused) cuts)

-- | Store only the structural evidence consumed by the checker.
certificate :: [(String, Int)] -> [(String, String, String)] -> [(Int, Int)] -> [String] -> Value
certificate cuts applied pcMap packed =
  object
    [ "format" .= ("hc-cert/casm-superopt/v1" :: String)
    , "compact" .= packed
    , "functions" .=
        [ object ["function" .= f, "cut_old" .= l, "cut_new" .= n]
        | (f, l) <- cuts
        , f `elem` changed
        , Just n <- [lookup l pcMap]
        ]
    ]
  where
    changed = nub [f | (_, f, _) <- applied]

main :: IO ()
main = do
  (sierra, argv) <- getArgs >>= \case
    s : rest -> pure (s, rest)
    [] -> die' 2 "expected Sierra and CASM"
  args <- either (die' 2) pure (parse argv (Args Nothing Nothing Nothing Nothing False False defaultOpts))
  (input, out, certF, checker) <- case (aIn args, aOut args, aCert args, aCheck args) of
    (Just i, Just o, Just c, Just v) -> pure (i, o, c, v)
    _ -> die' 2 "usage: hc-superopt <sierra.json> <in.casm.json> -o <out.casm.json> --cert <cert.json> --checker <hc-check> [--allow-growth | --preserve-gas]"
  let metered = aMetered args
  when (metered && aGrowth args) (die' 2 "gas-preserving compaction never permits growth")
  bytes <- BS.readFile input
  raw <- either (die' 2) pure (eitherDecodeStrict' bytes)
  doc@(CasmDoc _ before) <- either (die' 2) pure (decodeDoc raw)
  let gas = case raw of
        Object o -> KM.lookup "gas" o
        _ -> Nothing
  unless (if metered then gas == Just (Bool True) else maybe True (== Bool False) gas)
    (die' 3 "CASM gas flag and --preserve-gas must agree")
  dir <- getTemporaryDirectory
  let constants = case raw of
        Object o -> KM.lookup "constant_words" o
        _ -> Nothing
  tailSize <- case constants of
    Nothing -> pure 0
    Just (Array ws) | metered && not (null ws) -> pure (length ws)
    _ -> die' 3 "invalid metered constant segment"
  let mark (Object o) | metered =
        let tags = KM.insert "gas" (Bool True) o
        in Object (maybe tags (\ws -> KM.insert "constant_words" ws tags) constants)
      mark v = v
      output d = encode (mark (encodeDoc "hc-superopt 1" d)) <> "\n"
      proof w = encode w <> "\n"
      accept d@(CasmDoc _ body) cert
        | not (aGrowth args) && sizeOf body > sizeOf before = pure (Left "bytecode growth")
        | otherwise = withScratch dir (output d) $ \code -> withScratch dir (proof cert) $ \claim -> do
            (rc, msg, err) <- readProcessWithExitCode checker ["casm-superopt", sierra, input, code, claim] ""
            case verdict claim "casm-superopt" rc msg err of
              (True, _) -> pure (Right ())
              (False, reason) | rc == ExitFailure 1 -> pure (Left (take 256 reason))
              _ -> die' 2 "missing casm-superopt checker verdict"
  -- Metered inputs go straight to the two local stack rules. In
  -- particular, the search never proposes moving a gas observation.
  r <- if metered
    then pure (SoResult doc [] [] [] [])
    else superopt (aOpts args) accept doc >>= either (die' 3 . ("refused: " <>)) pure
  let changed = [f | (_,f,_) <- srApplied r]
  (result, addresses, packed) <- either (die' 3) pure $
    if metered then meteredCompact tailSize doc else compact changed (srDoc r)
  let relocation = Map.fromList addresses
      moved = [(old, final) | (old, middle) <- srPcMap r, Just final <- [Map.lookup middle relocation]]
      cert
        | metered = object
            [ "format" .= (if tailSize == 0 then "hc-cert/casm-metered-pack/v4"
                           else "hc-cert/casm-metered-pack/v5" :: String)
            , "compact" .= packed
            , "functions" .= ([] :: [Value])
            ]
        | otherwise = certificate (srCuts r) (srApplied r) moved packed
  when ((null packed && null changed) || result == doc) (die' 3 "no checked improvement")
  final <- accept result cert
  either (die' 3) pure final
  current <- BS.readFile input
  unless (current == bytes) (die' 2 "input changed during verification")
  writeArtifacts [sierra, input, checker] [(out, output result), (certF, proof cert)]
  BL.putStrLn . encode $ object
    [ "checked" .= True
    , "compact" .= packed
    , "applied" .= [object ["rule" .= a, "function" .= b, "what" .= c] | (a, b, c) <- srApplied r]
    , "refused" .= length (srRefused r)
    ]
