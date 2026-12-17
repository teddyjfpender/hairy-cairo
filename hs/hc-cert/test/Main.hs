{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import Data.Aeson (Value (..), encode)
import qualified Data.Aeson.KeyMap as KeyMap
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as LBS
import qualified Data.ByteString.Lazy.Char8 as LBS8
import Data.List (isInfixOf)
import qualified Data.Text as Text
import HairyCairo.Cert (PlacedWord (..), casmEncodingCertificate)
import HairyCairo.Cert.SierraCasm (draftCertificate, draftFormat, encodingCertificate)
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
      pure (m0, draftCertificate prog c, c)
    (Left e, _) -> Left e
    (_, Left e) -> Left (show e)

-- | The @hc-check@ executable named by @HC_CHECK@ (the test reaches the checker only through
-- its command-line interface, never its sources).
findChecker :: IO (Maybe FilePath)
findChecker =
  lookupEnv "HC_CHECK" >>= \case
    Nothing -> pure Nothing
    Just path -> (\present -> if present then Just path else Nothing) <$> doesFileExist path

-- | Every subset program's M0 certificate is accepted by @hc-check@. Pending (reported, not
-- failed) when the checker is not built.
acceptedByChecker :: IO Bool
acceptedByChecker = do
  checker <- findChecker
  case checker of
    Nothing -> True <$ putStrLn "PENDING: HC_CHECK is not set to a built hc-check; certificates not checked"
    Just bin -> do
      tmp <- (</> "hc-cert-test") <$> getTemporaryDirectory
      createDirectoryIfMissing True tmp
      paths <- traverse (write tmp) subset
      (code, out, err) <- readProcessWithExitCode bin (concat paths) ""
      putStr out >> putStr err
      pure (code == ExitSuccess && length paths == length subset && all (not . null) paths)
  where
    write tmp name =
      compiled name >>= \case
        Left _ -> pure []
        Right (m0, _, _) -> do
          let path = tmp </> (name <> ".cert.json")
          LBS.writeFile path (encode m0)
          pure [path]

-- | The draft certificate covers the code exactly: statement ranges are contiguous from 0.
draftCoversCode :: String -> IO Bool
draftCoversCode name =
  compiled name >>= \case
    Left _ -> pure False
    Right (_, Object o, c) ->
      let ranges = [(siStart s, siEnd s) | s <- cpStatements c]
          contiguous = and (zipWith (\(_, e) (s, _) -> e == s) ranges (drop 1 ranges))
          total = sum [opSizeOf r | r <- ranges]
          opSizeOf (s, e) = e - s
       in pure
            ( KeyMap.lookup "format" o == Just (String draftFormat)
                && map fst (take 1 ranges) == [0]
                && contiguous
                && total == length (cpBytecode c)
            )
    Right _ -> pure False

main :: IO ()
main =
  runTests $
    [ unit "envelope carries the documented fields" $ case casmEncodingCertificate "a" "b" [PlacedWord 1 1] of
        Object o -> all (`KeyMap.member` o) ["format_version", "stage", "input_sha256", "output_sha256", "body"]
        _ -> False
    , unit "words are emitted as decimal strings" $
        "\"2345108766317314046\"" `isInfixOf` LBS8.unpack (encode (casmEncodingCertificate "a" "b" [PlacedWord 2345108766317314046 1]))
    , unit "hc-check accepts every subset program's certificate" (ioProperty acceptedByChecker)
    ]
      <> [ unit ("draft certificate covers " <> n) (ioProperty (counterexample n . property <$> draftCoversCode n))
         | n <- subset
         ]
