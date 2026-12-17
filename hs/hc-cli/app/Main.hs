module Main (main) where

import HairyCairo.Cli (Failure (..), parseCommand, runCommand, usage)
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.IO (hPutStr, hPutStrLn, stderr)

main :: IO ()
main = do
  args <- getArgs
  case parseCommand args of
    Nothing -> hPutStr stderr usage >> exitWith (ExitFailure 2)
    Just command -> runCommand command >>= either failed pure
  where
    -- Exit 1: an error. Exit 3: the program lies outside the implemented subset.
    failed = \case
      Failure e -> hPutStrLn stderr e >> exitWith (ExitFailure 1)
      Unsupported e -> hPutStrLn stderr e >> exitWith (ExitFailure 3)
