{-# LANGUAGE OverloadedStrings #-}

-- | Run an untrusted CASM pass and require the separate verifier to accept
-- the exact bytes we emit. Refusal leaves both output files untouched.
module HairyCairo.Opt.O2.Checked (runChecked, runPlanned, runLocalPlan, withScratch, verdict) where

import Control.Exception (bracket, evaluate)
import Control.Monad (unless)
import Data.Aeson (Value, eitherDecodeStrict', encode, object, (.=))
import qualified Data.ByteString.Lazy.Char8 as BL
import qualified Data.ByteString as BS
import Data.Digest.Pure.SHA (sha256, showDigest)
import System.Timeout (timeout)
import Data.List (isPrefixOf, stripPrefix)
import qualified Data.Text as T
import Data.Text.Encoding (encodeUtf8)
import HairyCairo.Core.Output (writeArtifacts)
import HairyCairo.Opt.O2.Casm (CasmDoc, decodeDoc, encodeDoc)
import HairyCairo.Sierra.Program (Program)
import HairyCairo.Sierra.Json (decodeProgram)
import HairyCairo.Sierra.Target (parseTarget)
import System.Directory (getTemporaryDirectory, removeFile)
import System.Environment (getArgs, lookupEnv)
import System.Exit (ExitCode (..), exitWith)
import System.IO (hClose, hPutStrLn, openBinaryTempFile, stderr)
import System.Process (readProcessWithExitCode)

abort :: Int -> String -> IO a
abort code msg = hPutStrLn stderr msg >> exitWith (ExitFailure code)

-- | Reserve a private file, close it for the checker and remove it on every exit.
withScratch :: FilePath -> BL.ByteString -> (FilePath -> IO a) -> IO a
withScratch dir bytes act =
  bracket
    (openBinaryTempFile dir "hc-rewrite.json")
    (\(path, h) -> hClose h >> removeFile path)
    (\(path, h) -> BL.hPut h bytes >> hClose h >> act path)

-- | The verifier stage must return its own positive verdict.
runChecked :: String -> (Program -> CasmDoc -> Either String (CasmDoc, Value)) -> IO ()
runChecked name pass = runPass name $ \_ _ _ prog doc -> pure (pass prog doc)

-- | Extract a plan from the Sierra source. Neither the plan nor the
-- resulting CASM is accepted until a fresh comparison against both inputs.
runPlanned :: String -> (Value -> CasmDoc -> Either String CasmDoc) -> IO ()
runPlanned = runWithPlan False

-- | Plan a local rewrite that also needs the original instruction stream.
runLocalPlan :: String -> (Value -> CasmDoc -> Either String CasmDoc) -> IO ()
runLocalPlan = runWithPlan True

runWithPlan :: Bool -> String -> (Value -> CasmDoc -> Either String CasmDoc) -> IO ()
runWithPlan local name pass = runPass name $ \checker sierra input _ doc -> do
  let args = ["plan-" <> name, sierra] <> [input | local]
  (code, msg, err) <- readProcessWithExitCode checker args ""
  unless (code == ExitSuccess) (abort (if code == ExitFailure 3 then 3 else 2) err)
  pure $ do
    w <- eitherDecodeStrict' (encodeUtf8 (T.pack msg))
    new <- pass w doc
    pure (new, w)

-- | Require the verdict on the actual claim, including stage and path.
verdict :: FilePath -> String -> ExitCode -> String -> String -> (Bool, String)
verdict path stage code msg err =
  case stripPrefix (path <> ": ") msg of
    Just v | code == ExitSuccess && ("accepted: " <> stage <> ",") `isPrefixOf` v -> (True, v)
    _ -> (False, msg <> err)

runPass :: String -> (FilePath -> FilePath -> FilePath -> Program -> CasmDoc -> IO (Either String (CasmDoc, Value))) -> IO ()
runPass name pass = do
  let tool = "hc-" <> name
      stage = "casm-" <> name
      usage = tool <> " <program.sierra.json> <in.casm.json> -o <out.casm.json> --cert <proof.json> [--checker <hc-check>]"
  rawArgs <- getArgs
  let (args, flags) = case reverse rawArgs of
        t : "--target-cairo" : rest | name == "power", Just _ <- parseTarget t ->
          (reverse rest, ["--target-cairo",t])
        _ -> (rawArgs,[])
  (sierra, input, out, cert, checker) <- case args of
    s : i : "-o" : o : "--cert" : c : rest -> do
      exe <- case rest of
        ["--checker", f] -> pure f
        [] -> lookupEnv "HC_CHECK" >>= maybe (abort 2 usage) pure
        _ -> abort 2 usage
      pure (s, i, o, c, exe)
    _ -> abort 2 usage
  sourceBytes <- BS.readFile sierra
  inputBytes <- BS.readFile input
  prog <- either (abort 2) pure (decodeProgram sourceBytes)
  doc <- either (abort 2) pure (eitherDecodeStrict' inputBytes)
  inputDoc <- either (abort 2) pure (decodeDoc doc)
  let propose = pass checker sierra input prog inputDoc >>= evaluate
  proposal <- if name == "power"
    then timeout 30000000 propose >>= maybe (abort 3 "cyclic: search timed out") pure
    else propose
  (result, witness) <- either (abort 3) pure proposal
  let output = encode (encodeDoc (tool <> " 1") result) <> "\n"
      digest = showDigest . sha256
      envelope = case flags of
        [_,target] -> object
          [ "format" .= ("hc-cert/algebra/v1" :: String), "target" .= target
          , "field" .= ("felt252" :: String), "gas" .= False
          , "source" .= digest (BL.fromStrict sourceBytes), "old" .= digest (BL.fromStrict inputBytes)
          , "new" .= digest output, "witness" .= witness ]
        _ -> witness
      proof = encode envelope <> "\n"
  dir <- getTemporaryDirectory
  withScratch dir output $ \candidate -> withScratch dir proof $ \claim -> do
    let replay = readProcessWithExitCode checker ([stage, sierra, input, candidate, claim] ++ flags) ""
    (code, msg, err) <- if name == "power"
      then timeout 30000000 replay >>= maybe (abort 3 "power replay timed out") pure
      else replay
    let (ok, detail) = verdict claim stage code msg err
    unless ok (abort 3 ("refused: " <> detail))
  currentS <- BS.readFile sierra
  currentI <- BS.readFile input
  unless (currentS == sourceBytes && currentI == inputBytes) (abort 3 "rewrite input changed")
  writeArtifacts [sierra, input, checker] [(out, output), (cert, proof)]
  let report :: Value
      report = object ["checked" .= True, "gas" .= False, "certificate" .= envelope]
  BL.putStrLn (encode report)
