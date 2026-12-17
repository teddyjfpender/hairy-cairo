module Main (main) where

import HairyCairo.Cli (parseCommand, runCommand, usage)
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.IO (hPutStr, hPutStrLn, stderr)

main :: IO ()
main = do
  args <- getArgs
  case parseCommand args of
    Nothing -> hPutStr stderr usage >> exitWith (ExitFailure 2)
    Just command -> runCommand command >>= either (\e -> hPutStrLn stderr e >> exitWith (ExitFailure 1)) pure
