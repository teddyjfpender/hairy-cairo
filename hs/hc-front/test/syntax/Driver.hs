-- | Syntax driver for local inspection and the pinned differential checker.
-- Batch records are one canonical dump per input or "!" on a parse error.
module Main (main) where

import Control.Monad (forM_, unless)
import Data.Aeson (Value, encode, object, (.=))
import Data.ByteString qualified as BS
import Data.ByteString.Lazy qualified as LBS
import Data.List (partition)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (decodeUtf8', encodeUtf8)
import Data.Text.Foreign (lengthWord8)
import HairyCairo.Front.Expand (expand, expandWithReport)
import HairyCairo.Front.Expand.Starknet qualified as Starknet
import HairyCairo.Front.Lexer (lexCairo)
import HairyCairo.Front.Parser (SyntaxError (..), parseCairoFor)
import HairyCairo.Front.Pretty (pretty)
import HairyCairo.Front.Resolve.Project (loadProjectFor)
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Crate
import HairyCairo.Front.Syntax.Dump (dump, validateSpans)
import HairyCairo.Front.Types (nameText)
import HairyCairo.Sierra.Target (CairoTarget, defaultCairoTarget, parseTarget)
import Surface (printSurface)
import System.Environment (getArgs)
import System.Exit (die)
import System.IO.Error (tryIOError)

usage :: String
usage = unlines
  [ "Usage: hc-syntax [--target-cairo VERSION] [MODE] FILE ...         (- reads UTF-8 from stdin)"
  , "  --target-cairo 2.22.0|2.19.6   select the grammar for all source and macro input"
  , "  --dump       canonical syntax tree (default)"
  , "  --pretty     canonical Cairo source"
  , "  --tokens     token kinds, spellings and UTF-8 byte spans"
  , "  --check      check spans and pretty-print roundtrip"
  , "  --batch      check invariants, print dumps or ! on parse errors"
  , "  --expand     print the root module after macro expansion"
  , "  --crate      list the source files loaded through mod declarations"
  , "  --starknet   inspect contract and component declarations in a project as JSON"
  , "  --corelib-api [--no-gas]   indexed declarations from HC_CORELIB (no FILE)"
  ]

options :: Maybe CairoTarget -> [String] -> Maybe (CairoTarget, [String])
options selected [] = Just (maybe defaultCairoTarget id selected, [])
options Nothing ("--target-cairo":version:more) = parseTarget version >>= \target -> options (Just target) more
options _ ("--target-cairo":_) = Nothing
options selected (arg:more) = do
  (target, rest) <- options selected more
  pure (target, arg:rest)

main :: IO ()
main = do
  (target,args) <- getArgs >>= maybe (die usage) pure . options Nothing
  let (flags, files) = partition (\x -> take 2 x == "--") args
      modes = ["--dump", "--pretty", "--tokens", "--check", "--batch", "--expand", "--crate", "--starknet"]
  case flags of
    ["--help"] -> putStr usage
    ["--corelib-api"] | null files -> printSurface target True
    ["--corelib-api","--no-gas"] | null files -> printSurface target False
    [] | not (null files) -> mapM_ (run target "--dump") files
    [mode] | mode `elem` modes && not (null files) -> mapM_ (run target mode) files
    _ -> die usage

run :: CairoTarget -> String -> FilePath -> IO ()
run target "--starknet" path = do
  loaded <- loadProjectFor target True path
  (report,_) <- either (diagnose path) pure (loaded >>= expandWithReport True)
  LBS.putStr (encode (inventory report) <> "\n")
run target "--crate" path = do
  crate <- loadCrateFor target (const True) path >>= either (diagnose path) pure
  putStrLn (crateRoot crate)
  forM_ (Map.elems (crateModules crate)) (putStrLn . fst)
run target mode path = do
  bytes <- tryIOError (if path == "-" then BS.getContents else BS.readFile path)
    >>= either (die . ("[FE-SYN-6] " <>) . show) pure
  source <- either (const (die ("[FE-SYN-6] " <> path <> ": invalid UTF-8"))) pure (decodeUtf8' bytes)
  if mode == "--tokens"
    then either (diagnose path) (mapM_ print) (lexCairo source)
    else case parseCairoFor target source of
      Left _ | mode == "--batch" -> putStrLn "!"
      Left err -> diagnose path err
      Right file -> case mode of
        "--pretty" -> output (pretty file)
        "--expand" -> either (diagnose path) (output . pretty . crateFile)
          (expand (sourceCrate path source file) {crateTarget = target})
        "--check" -> check target path source file
        "--batch" -> check target path source file >> output (dump file)
        _ -> output (dump file)

output :: Text -> IO ()
output text = BS.putStr (encodeUtf8 (text <> "\n"))

inventory :: Starknet.Report -> Value
inventory report = object
  [ "stage" .= ("source-expansion" :: Text)
  , "contracts" .= map unit (filter Starknet.unitContract (Starknet.units report))
  , "components" .= map unit (filter (not . Starknet.unitContract) (Starknet.units report))
  , "interfaces" .= map iface (Starknet.interfaces report)
  ]
  where
    unit value = object
      [ "name" .= nameText (Starknet.unitName value)
      , "dependency" .= Starknet.unitDependency value
      , "storage" .= Starknet.unitStorage value
      , "events" .= Starknet.unitEvents value
      , "bindings" .= map binding (Starknet.unitBindings value)
      , "entries" .= map entry (Starknet.unitEntries value)
      ]
    iface value = object
      [ "name" .= nameText (Starknet.interfaceName value)
      , "entries" .= map entry (Starknet.interfaceEntries value)
      ]
    entry value = object
      [ "name" .= Starknet.entryName value
      , "kind" .= Starknet.entryKind value
      , "origin" .= nameText (Starknet.entryOrigin value)
      , "wrapper" .= fmap nameText (Starknet.entryWrapper value)
      , "selector" .= show (Starknet.entrySelector value)
      , "view" .= Starknet.entryReadOnly value
      , "inputs" .= Starknet.entryInputs value
      ]
    binding value = object
      [ "target" .= nameText (Starknet.bindingTarget value)
      , "storage" .= Starknet.bindingSlot value
      , "event" .= Starknet.bindingEvent value
      , "impl" .= Starknet.bindingImpl value
      ]

check :: CairoTarget -> FilePath -> Text -> SyntaxFile Span -> IO ()
check target path source file = do
  either (diagnose path) pure (validateSpans (lengthWord8 source) file)
  case parseCairoFor target (pretty file) of
    Left e -> diagnose path e {errId = "INV-SYN-2", errMessage = "reparse failed: " <> errMessage e}
    Right again -> unless ((() <$ file) == (() <$ again)) $
      die ("[INV-SYN-2] " <> path <> ": printing changed the syntax tree")

diagnose :: FilePath -> SyntaxError -> IO a
diagnose path (SyntaxError code (Span start end) message) = die $
  "[" <> T.unpack code <> "] " <> path <> " (bytes " <> show start <> "-" <> show end <> "): " <> T.unpack message
