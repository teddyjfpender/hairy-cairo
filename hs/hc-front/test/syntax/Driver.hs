-- | Syntax driver for local inspection and the pinned differential checker.
-- Batch records are one canonical dump per input or "!" on a parse error.
module Main (main) where

import Control.Monad (forM_, unless)
import Data.ByteString qualified as BS
import Data.List (partition)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (decodeUtf8', encodeUtf8)
import Data.Text.Foreign (lengthWord8)
import HairyCairo.Front.Expand (expand)
import HairyCairo.Front.Lexer (lexCairo)
import HairyCairo.Front.Parser (SyntaxError (..), parseCairo)
import HairyCairo.Front.Pretty (pretty)
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Crate
import HairyCairo.Front.Syntax.Dump (dump, validateSpans)
import System.Environment (getArgs)
import System.Exit (die)
import System.IO.Error (tryIOError)

usage :: String
usage = unlines
  [ "Usage: hc-syntax [MODE] FILE ...         (- reads UTF-8 from stdin)"
  , "  --dump       canonical syntax tree (default)"
  , "  --pretty     canonical Cairo source"
  , "  --tokens     token kinds, spellings and UTF-8 byte spans"
  , "  --check      check spans and pretty-print roundtrip"
  , "  --batch      check invariants, print dumps or ! on parse errors"
  , "  --expand     print the root module after macro expansion"
  , "  --crate      list the source files loaded through mod declarations"
  ]

main :: IO ()
main = do
  args <- getArgs
  let (flags, files) = partition (\x -> take 2 x == "--") args
      modes = ["--dump", "--pretty", "--tokens", "--check", "--batch", "--expand", "--crate"]
  case flags of
    ["--help"] -> putStr usage
    [] | not (null files) -> mapM_ (run "--dump") files
    [mode] | mode `elem` modes && not (null files) -> mapM_ (run mode) files
    _ -> die usage

run :: String -> FilePath -> IO ()
run "--crate" path = do
  crate <- loadCrate path >>= either (diagnose path) pure
  putStrLn (crateRoot crate)
  forM_ (Map.elems (crateModules crate)) (putStrLn . fst)
run mode path = do
  bytes <- tryIOError (if path == "-" then BS.getContents else BS.readFile path)
    >>= either (die . ("[FE-SYN-6] " <>) . show) pure
  source <- either (const (die ("[FE-SYN-6] " <> path <> ": invalid UTF-8"))) pure (decodeUtf8' bytes)
  if mode == "--tokens"
    then either (diagnose path) (mapM_ print) (lexCairo source)
    else case parseCairo source of
      Left _ | mode == "--batch" -> putStrLn "!"
      Left err -> diagnose path err
      Right file -> case mode of
        "--pretty" -> output (pretty file)
        "--expand" -> either (diagnose path) (output . pretty . crateFile) (expand (sourceCrate path source file))
        "--check" -> check path source file
        "--batch" -> check path source file >> output (dump file)
        _ -> output (dump file)

output :: Text -> IO ()
output text = BS.putStr (encodeUtf8 (text <> "\n"))

check :: FilePath -> Text -> SyntaxFile Span -> IO ()
check path source file = do
  either (diagnose path) pure (validateSpans (lengthWord8 source) file)
  case parseCairo (pretty file) of
    Left e -> diagnose path e {errId = "INV-SYN-2", errMessage = "reparse failed: " <> errMessage e}
    Right again -> unless ((() <$ file) == (() <$ again)) $
      die ("[INV-SYN-2] " <> path <> ": printing changed the syntax tree")

diagnose :: FilePath -> SyntaxError -> IO a
diagnose path (SyntaxError code (Span start end) message) = die $
  "[" <> T.unpack code <> "] " <> path <> " (bytes " <> show start <> "-" <> show end <> "): " <> T.unpack message
