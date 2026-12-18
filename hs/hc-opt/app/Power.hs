{-# LANGUAGE OverloadedStrings #-}

-- | Emit a binary powering candidate only if the separate Lean checker
-- accepts the exact CASM bytes and witness. Refusal leaves outputs alone.
module Main (main) where

import Control.Exception (bracket)
import Control.Monad (unless)
import Data.Aeson (Value, eitherDecodeFileStrict, encode, object, (.=))
import qualified Data.ByteString.Lazy.Char8 as BL
import Data.List (isInfixOf, nub)
import HairyCairo.Opt.O2.Casm (decodeDoc, encodeDoc)
import HairyCairo.Opt.O2.Power (powerProgram)
import HairyCairo.Sierra.Json (readProgramFile)
import System.Directory (canonicalizePath, getTemporaryDirectory, removeFile)
import System.Environment (getArgs, lookupEnv)
import System.Exit (ExitCode (..), exitWith)
import System.IO (hClose, hPutStrLn, openBinaryTempFile, stderr)
import System.Process (readProcessWithExitCode)

abort :: Int -> String -> IO a
abort code msg = hPutStrLn stderr ("hc-power: " <> msg) >> exitWith (ExitFailure code)

scratch :: BL.ByteString -> (FilePath -> IO a) -> IO a
scratch bytes act = do
  dir <- getTemporaryDirectory
  bracket
    (openBinaryTempFile dir "hc-power.json")
    (\(path, h) -> hClose h >> removeFile path)
    (\(path, h) -> BL.hPut h bytes >> hClose h >> act path)

usage :: String
usage = "hc-power <program.sierra.json> <in.casm.json> -o <out.casm.json> --cert <proof.json> [--checker <hc-check>]"

main :: IO ()
main = do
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
  (result, witness) <- either (abort 3) pure (decodeDoc doc >>= powerProgram prog)
  let output = encode (encodeDoc "hc-power 1" result) <> "\n"
      proof = encode witness <> "\n"
  scratch output $ \candidate -> scratch proof $ \claim -> do
    (code, msg, err) <- readProcessWithExitCode checker ["casm-power", sierra, input, candidate, claim] ""
    unless (code == ExitSuccess && "accepted: casm-power," `isInfixOf` msg) (abort 3 ("refused: " <> msg <> err))
  BL.writeFile out output
  BL.writeFile cert proof
  let report :: Value
      report = object ["checked" .= True, "gas" .= False, "certificate" .= witness]
  BL.putStrLn (encode report)
