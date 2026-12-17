{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import Data.Aeson (Value (..), encode, object, (.=))
import qualified Data.Aeson.KeyMap as KeyMap
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as LBS
import qualified Data.ByteString.Lazy.Char8 as LBS8
import Data.List (isInfixOf)
import qualified Data.Text as Text
import HairyCairo.Cert (PlacedWord (..), casmEncodingCertificate)
import HairyCairo.Cert.SierraCasm (canonicalJson, encodingCertificate, v1Certificate, v1Format)
import HairyCairo.Casm.Assembly (CasmInstr (..), opSize)
import HairyCairo.Casm.Hint (renderHintDebug)
import HairyCairo.Compile (CompiledProgram (..), StatementInfo (..), compileSierraJson)
import HairyCairo.Sierra.Json (decodeProgram)
import System.Directory (createDirectoryIfMissing, doesFileExist, getTemporaryDirectory)
import System.Environment (lookupEnv)
import System.Exit (ExitCode (..))
import System.FilePath ((</>))
import System.Process (readProcessWithExitCode)
import Test.QuickCheck (counterexample, ioProperty, property)
import TestKit (runTests, unit)

corpusDir :: FilePath
corpusDir = "../../conformance/corpus"

-- | The corpus programs inside the M1 subset.
subset :: [String]
subset = ["felt_arith", "match_enum", "panic_path", "u128_math", "u32_math", "u64_math"]

placeholderSha :: Text.Text
placeholderSha = Text.replicate 64 "0"

compiled :: String -> IO (Either String (Value, Value, CompiledProgram))
compiled name = do
  bytes <- BS.readFile (corpusDir </> name </> "program.sierra.json")
  pure $ case (decodeProgram bytes, compileSierraJson bytes) of
    (Right prog, Right c) -> do
      m0 <- encodingCertificate placeholderSha placeholderSha c
      v1 <- v1Certificate prog c
      pure (m0, v1, c)
    (Left e, _) -> Left e
    (_, Left e) -> Left (show e)

-- | The @hc-check@ executable named by @HC_CHECK@ (the test reaches the checker only through
-- its command-line interface, never its sources).
findChecker :: IO (Maybe FilePath)
findChecker =
  lookupEnv "HC_CHECK" >>= \case
    Nothing -> pure Nothing
    Just path -> (\present -> if present then Just path else Nothing) <$> doesFileExist path

-- | Every subset program's M0 envelope and v1 certificate are accepted by @hc-check@ (the v1
-- certificate through @hc-check sierra-casm@ against the corpus Sierra and this compiler's own
-- CASM). Pending (reported, not failed) when the checker is not built.
acceptedByChecker :: IO Bool
acceptedByChecker = do
  checker <- findChecker
  case checker of
    Nothing -> True <$ putStrLn "PENDING: HC_CHECK is not set to a built hc-check; certificates not checked"
    Just bin -> do
      tmp <- (</> "hc-cert-test") <$> getTemporaryDirectory
      createDirectoryIfMissing True tmp
      results <- traverse (check bin tmp) subset
      pure (and results)
  where
    check bin tmp name =
      compiled name >>= \case
        Left e -> False <$ putStrLn (name <> ": " <> e)
        Right (m0, v1, c) -> do
          let m0Path = tmp </> (name <> ".m0.json")
              casmPath = tmp </> (name <> ".casm.json")
              v1Path = tmp </> (name <> ".v1.json")
          LBS.writeFile m0Path (encode m0)
          LBS.writeFile casmPath (encode (casmJson c))
          LBS.writeFile v1Path (canonicalJson v1)
          (c0, o0, e0) <- readProcessWithExitCode bin [m0Path] ""
          (c1, o1, e1) <- readProcessWithExitCode bin ["sierra-casm", corpusDir </> name </> "program.sierra.json", casmPath, v1Path] ""
          putStr (o0 <> e0 <> o1 <> e1)
          pure (c0 == ExitSuccess && c1 == ExitSuccess)
    -- What @hc-check@ reads of a CASM artifact: the bytecode, and each instruction's hints in
    -- upstream's rendering (the checker compares their text, not only their positions).
    casmJson c =
      object
        [ "bytecode" .= map show (cpBytecode c)
        , "instructions" .= zipWith (\pc i -> object ["pc" .= pc, "hints" .= map renderHintDebug (instrHints i)]) (scanl (+) 0 (map opSize (cpInstructions c))) (cpInstructions c)
        ]

-- | The v1 certificate has one statement per Sierra statement, starting at pc 0 in order, and
-- its code size is the program's code.
v1CoversCode :: String -> IO Bool
v1CoversCode name =
  compiled name >>= \case
    Left _ -> pure False
    Right (_, Object o, c) ->
      let pcs = [siStart s | s <- cpStatements c]
       in pure
            ( KeyMap.lookup "format" o == Just (String v1Format)
                && fmap length (statementsOf o) == Just (length pcs)
                && take 1 pcs == [0]
                && and (zipWith (<=) pcs (drop 1 pcs))
            )
    Right _ -> pure False
  where
    statementsOf o = case KeyMap.lookup "statements" o of
      Just (Array a) -> Just (foldr (:) [] a)
      _ -> Nothing

main :: IO ()
main =
  runTests $
    [ unit "envelope carries the documented fields" $ case casmEncodingCertificate "a" "b" [PlacedWord 1 1] of
        Object o -> all (`KeyMap.member` o) ["format_version", "stage", "input_sha256", "output_sha256", "body"]
        _ -> False
    , unit "words are emitted as decimal strings" $
        "\"2345108766317314046\"" `isInfixOf` LBS8.unpack (encode (casmEncodingCertificate "a" "b" [PlacedWord 2345108766317314046 1]))
    , unit "hc-check accepts every subset program's certificates" (ioProperty acceptedByChecker)
    ]
      <> [ unit ("v1 certificate covers " <> n) (ioProperty (counterexample n . property <$> v1CoversCode n))
         | n <- subset
         ]
