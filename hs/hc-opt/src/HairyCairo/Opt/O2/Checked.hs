{-# LANGUAGE OverloadedStrings #-}

-- | Run an untrusted CASM pass and require the separate verifier to accept
-- the exact bytes we emit. Refusal leaves both output files untouched.
module HairyCairo.Opt.O2.Checked (runChecked) where

import Control.Exception (bracket)
import Control.Monad (unless)
import Data.Aeson (Value, eitherDecodeFileStrict, encode, object, (.=))
import qualified Data.ByteString.Lazy.Char8 as BL
import Data.List (isInfixOf, nub)
import HairyCairo.Opt.O2.Casm (CasmDoc, decodeDoc, encodeDoc)
import HairyCairo.Sierra.Program (Program)
import HairyCairo.Sierra.Json (readProgramFile)
import System.Directory (canonicalizePath, getTemporaryDirectory, removeFile)
import System.Environment (getArgs, lookupEnv)
import System.Exit (ExitCode (..), exitWith)
import System.IO (hClose, hPutStrLn, openBinaryTempFile, stderr)
import System.Process (readProcessWithExitCode)

abort :: Int -> String -> IO a
abort code msg = hPutStrLn stderr msg >> exitWith (ExitFailure code)

scratch :: BL.ByteString -> (FilePath -> IO a) -> IO a
scratch bytes act = do
  dir <- getTemporaryDirectory
  bracket
    (openBinaryTempFile dir "hc-rewrite.json")
    (\(path, h) -> hClose h >> removeFile path)
    (\(path, h) -> BL.hPut h bytes >> hClose h >> act path)

-- | The verifier stage must return its own positive verdict.
runChecked :: String -> (Program -> CasmDoc -> Either String (CasmDoc, Value)) -> IO ()
runChecked name pass = do
  let tool = "hc-" <> name
      stage = "casm-" <> name
      usage = tool <> " <program.sierra.json> <in.casm.json> -o <out.casm.json> --cert <proof.json> [--checker <hc-check>]"
  args <- getArgs
  (sierra, input, out, cert, checker) <- case args of
    s : i : "-o" : o : "--cert" : c : rest -> do
      exe <- case rest of
        ["--checker", f] -> pure f
        [] -> lookupEnv "HC_CHECK" >>= maybe (abort 2 usage) pure
        _ -> abort 2 usage
      pure (s, i, o, c, exe)
    _ -> abort 2 usage
  paths <- mapM canonicalizePath [sierra, input, out, cert]
  unless (length (nub paths) == 4) (abort 2 "input and output files must be distinct")
  prog <- readProgramFile sierra >>= either (abort 2) pure
  doc <- eitherDecodeFileStrict input >>= either (abort 2) pure
  (result, witness) <- either (abort 3) pure (decodeDoc doc >>= pass prog)
  let output = encode (encodeDoc (tool <> " 1") result) <> "\n"
      proof = encode witness <> "\n"
  scratch output $ \candidate -> scratch proof $ \claim -> do
    (code, msg, err) <- readProcessWithExitCode checker [stage, sierra, input, candidate, claim] ""
    unless (code == ExitSuccess && ("accepted: " <> stage <> ",") `isInfixOf` msg) (abort 3 ("refused: " <> msg <> err))
  BL.writeFile out output
  BL.writeFile cert proof
  let report :: Value
      report = object ["checked" .= True, "gas" .= False, "certificate" .= witness]
  BL.putStrLn (encode report)
