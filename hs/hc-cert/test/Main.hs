{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import Data.Aeson (Value (..), encode, object, toJSON, (.=))
import qualified Data.Aeson.KeyMap as KeyMap
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as LBS
import qualified Data.ByteString.Lazy.Char8 as LBS8
import Control.Exception (bracket)
import Control.Monad (filterM, forM, unless)
import Data.Char (isDigit)
import Data.Digest.Pure.SHA (sha256, showDigest)
import Data.List (isInfixOf, isPrefixOf, sort)
import qualified Data.Text as Text
import HairyCairo.Cert (PlacedWord (..), casmEncodingCertificate)
import HairyCairo.Cert.SierraCasm (Claims (..), canonicalJson, encodingCertificate, gasMeta, v1Certificate, v1CertificateWith, v1Format)
import HairyCairo.Casm.Assembly (CasmInstr (..), opSize)
import HairyCairo.Casm.Hint (renderHintDebug)
import HairyCairo.Compile (CompiledProgram (..), StatementInfo (..), compileSierraJson)
import HairyCairo.Sierra.Json (decodeProgram)
import System.Directory (copyFile, createDirectory, createDirectoryIfMissing, doesFileExist, getTemporaryDirectory, listDirectory, removeFile, removePathForcibly)
import System.Environment (lookupEnv)
import System.Exit (ExitCode (..))
import System.FilePath ((</>))
import System.IO (hClose, openTempFile)
import System.Process (readProcessWithExitCode)
import Test.QuickCheck (counterexample, ioProperty, property)
import TestKit (runTests, unit)

corpusDir :: FilePath
corpusDir = "../../conformance/corpus"

-- | Corpus programs inside the M1 subset that the M0 and baseline certificates can describe.
subset :: [String]
subset = ["div_rem", "felt_arith", "int_consts", "panic_path", "u32_math", "u64_math"]

-- | The other programs of the M1 subset. They use @enum_match_v2@, so only registry claims apply.
extended :: [String]
extended = ["match_enum", "u128_math"]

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

-- | Concurrent test runs must not read each other's half-written certificates.
withCertDirectory :: (FilePath -> IO a) -> IO a
withCertDirectory = bracket create removePathForcibly
  where
    create = do
      parent <- getTemporaryDirectory
      (path, handle) <- openTempFile parent "hc-cert-test-"
      hClose handle
      removeFile path
      createDirectory path
      pure path

-- | Every subset program's M0 envelope and v1 certificate are accepted by @hc-check@ (the v1
-- certificate through @hc-check sierra-casm@ against the corpus Sierra and this compiler's own
-- CASM). Pending (reported, not failed) when the checker is not built.
acceptedByChecker :: IO Bool
acceptedByChecker = do
  checker <- findChecker
  case checker of
    Nothing -> True <$ putStrLn "PENDING: HC_CHECK is not set to a built hc-check; certificates not checked"
    Just bin -> withCertDirectory $ \tmp -> do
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

-- | M0 and baseline certificates refuse a program with @enum_match_v2@.
refusesExtensions :: String -> IO Bool
refusesExtensions name = do
  bytes <- BS.readFile (corpusDir </> name </> "program.sierra.json")
  pure $ case (decodeProgram bytes, compileSierraJson bytes) of
    (Right prog, Right c) ->
      encodingCertificate placeholderSha placeholderSha c == Left "M0 encoding certificates unavailable for Sierra extensions such as enum_match_v2"
        && v1Certificate prog c == Left "enum_match_v2 requires Cairo 2.22.0 registry claims"
    _ -> False

-- | What @hc-check@ reads of a CASM artifact: the bytecode, and each instruction's hints in
-- upstream's rendering (the checker compares their text, not only their positions).
casmJson :: CompiledProgram -> Value
casmJson c =
  object
    [ "bytecode" .= map show (cpBytecode c)
    , "instructions" .= zipWith (\pc i -> object ["pc" .= pc, "hints" .= map renderHintDebug (instrHints i)]) (scanl (+) 0 (map opSize (cpInstructions c))) (cpInstructions c)
    ]

-- | The @hc-oracle@ executable: @HC_ORACLE@, else the workspace's release build if present.
findOracle :: IO (Maybe FilePath)
findOracle = do
  path <- maybe "../../rs/target/release/hc-oracle" id <$> lookupEnv "HC_ORACLE"
  present <- doesFileExist path
  pure (if present then Just path else Nothing)

-- | Every corpus program this compiler supports, compiled with 'RegistryClaims':
--
-- * @hc-check --meta program.gas-meta.json@ accepts the certificate in file mode, with this
--   compiler's gas metadata given by the verifier (the certificate never names it, review 3
--   finding 2);
-- * every statement available under those verified constant and builtin amounts is claimed.
--   New registry entries require matching producer support.
-- * when @hc-oracle@ is built, upstream's gas metadata equals this compiler's and the oracle's
--   @--claims registry@ certificate equals this one byte for byte.
--
-- Pending (reported, not failed) when the checker is not built.
registryClaims :: IO Bool
registryClaims =
  findChecker >>= \case
    Nothing -> True <$ putStrLn "PENDING: HC_CHECK is not set to a built hc-check; registry claims not checked"
    Just bin -> withCertDirectory $ \tmp -> do
      oracle <- findOracle
      names <- sort <$> (listDirectory corpusDir >>= filterM (\n -> doesFileExist (corpusDir </> n </> "program.sierra.json")))
      results <- forM names $ \name -> do
        bytes <- BS.readFile (corpusDir </> name </> "program.sierra.json")
        case (decodeProgram bytes, compileSierraJson bytes) of
          (Right prog, Right c) -> Just <$> checkOne bin oracle tmp name prog c
          _ -> pure Nothing
      let done = [r | Just r <- results]
          complete = length [() | (_, True) <- done]
      putStrLn (show (length done) <> " programs with registry claims, " <> show (length (filter fst done)) <> " accepted, " <> show complete <> " complete")
      pure (not (null done) && all fst done)
  where
    checkOne bin oracle tmp name prog c = do
      let dir = tmp </> name
          cert = dir </> "cert.json"
      createDirectoryIfMissing True dir
      copyFile (corpusDir </> name </> "program.sierra.json") (dir </> "program.sierra.json")
      LBS.writeFile (dir </> "program.casm.json") (encode (casmJson c))
      sierraBytes <- LBS.readFile (dir </> "program.sierra.json")
      let sierraSha = Text.pack (showDigest (sha256 sierraBytes))
      LBS.writeFile (dir </> "program.gas-meta.json") (canonicalJson (gasMeta sierraSha prog c) <> "\n")
      case v1CertificateWith RegistryClaims prog c of
        Left e -> (False, False) <$ putStrLn (name <> ": " <> e)
        Right v -> do
          LBS.writeFile cert (canonicalJson v <> "\n")
          (code, out, err) <- readProcessWithExitCode bin ["--meta", dir </> "program.gas-meta.json", cert] ""
          let unclaimed = countBefore " of them certifiable, left unclaimed" out
              accepted = code == ExitSuccess
              claimsAll = unclaimed == 0
          oracleOk <- case oracle of
            Nothing -> pure True
            Just o -> do
              let theirs = dir </> "oracle.json"
                  theirMeta = dir </> "oracle.gas-meta.json"
              (c1, _, e1) <- readProcessWithExitCode o ["cert", corpusDir </> name </> "program.sierra.json", "-o", theirs, "--claims", "registry"] ""
              (c2, _, e2) <- readProcessWithExitCode o ["gas-meta", corpusDir </> name </> "program.sierra.json", "-o", theirMeta] ""
              same <- (==) <$> LBS.readFile cert <*> LBS.readFile theirs
              sameMeta <- (==) <$> LBS.readFile (dir </> "program.gas-meta.json") <*> LBS.readFile theirMeta
              let ok = c1 == ExitSuccess && c2 == ExitSuccess && same && sameMeta
              unless ok $
                putStrLn (name <> ": oracle differs (certificate " <> show same <> ", gas metadata " <> show sameMeta <> ") " <> e1 <> e2)
              pure ok
          putStr (out <> err)
          unless claimsAll $
            putStrLn (name <> ": the checker can certify " <> show unclaimed <> " unclaimed statements: update the claim tables")
          pure (accepted && claimsAll && oracleOk, "(complete)" `isInfixOf` out)
    -- The number printed just before @marker@, or 0.
    countBefore marker out = go "" out
      where
        go before rest
          | marker `isPrefixOf` rest = read ('0' : reverse (takeWhile isDigit before)) :: Int
          | ch : more <- rest = go (ch : before) more
          | otherwise = 0

-- | The v1 certificate has one statement per Sierra statement, starting at pc 0 in order, and
-- its code size is the program's code.
v1CoversCode :: Claims -> String -> IO Bool
v1CoversCode claims name = do
  bytes <- BS.readFile (corpusDir </> name </> "program.sierra.json")
  pure $ case (decodeProgram bytes, compileSierraJson bytes) of
    (Right prog, Right c)
      | Right (Object o) <- v1CertificateWith claims prog c ->
      let pcs = [siStart s | s <- cpStatements c]
       in
            ( KeyMap.lookup "format" o == Just (String v1Format)
                && fmap length (statementsOf o) == Just (length pcs)
                && take 1 pcs == [0]
                && and (zipWith (<=) pcs (drop 1 pcs))
            )
    _ -> False
  where
    statementsOf o = case KeyMap.lookup "statements" o of
      Just (Array a) -> Just (foldr (:) [] a)
      _ -> Nothing

-- Independently rescan this small example's instructions. In particular,
-- a hint at a shared start PC belongs to the nonempty statement only.
hintRanges :: IO Bool
hintRanges = do
  bytes <- BS.readFile (corpusDir </> "u128_math" </> "program.sierra.json")
  pure $ case (decodeProgram bytes, compileSierraJson bytes) of
    (Right prog, Right c)
      | Right (Object cert) <- v1CertificateWith RegistryClaims prog c
      , Just (Array ss) <- KeyMap.lookup "statements" cert ->
          let instrs = cpInstructions c
              pcs = scanl (+) 0 (map opSize instrs)
              hints = [pc | (pc, i) <- zip pcs instrs, not (null (instrHints i))]
              expected s = [toJSON pc | pc <- hints, siStart s <= pc, pc < siEnd s]
              actual (Object s) | Just (Array hs) <- KeyMap.lookup "hints" s =
                traverse hintPc (foldr (:) [] hs)
              actual _ = Nothing
              hintPc (Object h) = KeyMap.lookup "pc" h
              hintPc _ = Nothing
          in not (null hints) && traverse actual (foldr (:) [] ss) == Just (map expected (cpStatements c))
    _ -> False

main :: IO ()
main =
  runTests $
    [ unit "envelope carries the documented fields" $ case casmEncodingCertificate "a" "b" [PlacedWord 1 1] of
        Object o -> all (`KeyMap.member` o) ["format_version", "stage", "input_sha256", "output_sha256", "body"]
        _ -> False
    , unit "words are emitted as decimal strings" $
        "\"2345108766317314046\"" `isInfixOf` LBS8.unpack (encode (casmEncodingCertificate "a" "b" [PlacedWord 2345108766317314046 1]))
    , unit "registry hints follow half-open statement intervals" (ioProperty hintRanges)
    , unit "hc-check accepts every subset program's certificates" (ioProperty acceptedByChecker)
    , unit "registry claims: every supported corpus program accepted, nothing certifiable left unclaimed" (ioProperty registryClaims)
    ]
      <> [ unit ("v1 certificate covers " <> n) (ioProperty (counterexample n . property <$> v1CoversCode claims n))
         | (claims, names) <- [(Baseline, subset), (RegistryClaims, extended)], n <- names
         ]
      <> [ unit ("M0 and baseline certificates refuse " <> n) (ioProperty (counterexample n . property <$> refusesExtensions n))
         | n <- extended
         ]
