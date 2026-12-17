{-# LANGUAGE OverloadedStrings #-}

-- | Commands of the @hc-hs@ executable.
module HairyCairo.Cli
  ( Command (..)
  , Failure (..)
  , parseCommand
  , runCommand
  , usage
  ) where

import Data.Aeson (FromJSON (..), Value, eitherDecodeFileStrict, encode, object, withObject, (.:), (.=))
import qualified Data.ByteString.Lazy as LBS
import qualified Data.ByteString.Lazy.Char8 as LBS8
import Data.Digest.Pure.SHA (sha256, showDigest)
import qualified Data.Text as Text
import HairyCairo.Casm.Encoding (decode, encode)
import HairyCairo.Casm.Instruction (instructionSize)
import HairyCairo.Cert (PlacedWord (..), casmEncodingCertificate)
import HairyCairo.Cert.SierraCasm (canonicalJson, encodingCertificate, v1Certificate)
import HairyCairo.Casm.Assembly (CasmInstr (..), opSize, renderInstr)
import HairyCairo.Casm.Hint (renderHintDebug, renderHintPython)
import HairyCairo.Compile (CompileError (..), CompiledProgram (..), compileSierraJson, renderCompileError)
import HairyCairo.Sierra.Json (decodeProgram)
import qualified HairyCairo.Sierra.Registry as Registry
import qualified Data.ByteString as BS
import HairyCairo.Sierra.Sections (Sections (..))
import HairyCairo.Sierra.Text (parseSections)

-- | A parsed command line.
data Command
  = Compile FilePath FilePath (Maybe FilePath) (Maybe FilePath)
  -- ^ Sierra JSON input, CASM output, optional M0 certificate, optional v1 certificate.
  | CertCasm FilePath FilePath FilePath
  -- ^ Sierra JSON input, CASM artifact, certificate output.
  | SierraSections FilePath
  | Version
  deriving stock (Eq, Show)

-- | Usage text.
usage :: String
usage =
  unlines
    [ "usage: hc-hs compile <sierra.json> -o <casm.json> [--cert <m0.json>] [--cert-v1 <cert.json>]"
    , "       hc-hs cert-casm <sierra.json> <casm.json> -o <certificate.json>"
    , "       hc-hs sierra-sections <program.sierra>"
    , "       hc-hs version"
    ]

-- | Parses arguments.
parseCommand :: [String] -> Maybe Command
parseCommand = \case
  ("compile" : sierra : "-o" : out : rest) -> compileOptions (Compile sierra out Nothing Nothing) rest
  ["cert-casm", sierra, casm, "-o", out] -> Just (CertCasm sierra casm out)
  ["sierra-sections", path] -> Just (SierraSections path)
  ["version"] -> Just Version
  _ -> Nothing

compileOptions :: Command -> [String] -> Maybe Command
compileOptions cmd = \case
  [] -> Just cmd
  ("--cert" : path : rest) | Compile s o Nothing d <- cmd -> compileOptions (Compile s o (Just path) d) rest
  ("--cert-v1" : path : rest) | Compile s o c Nothing <- cmd -> compileOptions (Compile s o c (Just path)) rest
  _ -> Nothing

data Placed = Placed Int Int

instance FromJSON Placed where
  parseJSON = withObject "PlacedInstruction" $ \o -> Placed <$> o .: "pc" <*> o .: "size"

data Artifact = Artifact [String] [Placed]

instance FromJSON Artifact where
  parseJSON = withObject "CasmArtifact" $ \o -> Artifact <$> o .: "bytecode" <*> o .: "instructions"

digest :: FilePath -> IO Text.Text
digest path = Text.pack . showDigest . sha256 <$> LBS.readFile path

-- | Why a command failed. 'Unsupported' (exit 3) means the program lies outside the subset this
-- compiler implements; conformance runners report it separately from a failure (exit 1).
data Failure = Unsupported String | Failure String
  deriving stock (Eq, Show)

-- | Runs a command.
runCommand :: Command -> IO (Either Failure ())
runCommand = \case
  Version -> Right () <$ putStrLn "hc-hs 0.0.0 (reference Sierra->CASM compiler, M1 subset, upstream cairo-lang 2.19.6)"
  Compile sierra out cert v1 -> do
    bytes <- BS.readFile sierra
    case (decodeProgram bytes, compileSierraJson bytes) of
      (_, Left err@(RegistryFailure (Registry.Unsupported _ _))) -> pure (Left (Unsupported (renderCompileError err)))
      (_, Left err@(RegistryFailure (Registry.UnsupportedType _))) -> pure (Left (Unsupported (renderCompileError err)))
      (_, Left err) -> pure (Left (Failure (renderCompileError err)))
      (Left err, _) -> pure (Left (Failure err))
      (Right prog, Right compiled) -> either (pure . Left . Failure) id $ do
        artifact <- casmArtifact compiled
        certificate <- traverse (const (v1Certificate prog compiled)) v1
        pure $ do
          LBS.writeFile out (Data.Aeson.encode artifact <> "\n")
          inputSha <- digest sierra
          outputSha <- digest out
          written <- case cert of
            Nothing -> pure (Right ())
            Just path -> case encodingCertificate inputSha outputSha compiled of
              Left err -> pure (Left (Failure err))
              Right v -> Right () <$ LBS.writeFile path (Data.Aeson.encode v <> "\n")
          case (v1, certificate) of
            (Just path, Just c) -> (written <$) (LBS.writeFile path (canonicalJson c <> "\n"))
            _ -> pure written
  SierraSections path -> do
    parsed <- parseSections <$> readFile path
    case parsed of
      Left err -> pure (Left (Failure (show err)))
      Right p ->
        Right () <$ LBS8.putStrLn
          (Data.Aeson.encode (object
            [ "types" .= length (sectionTypes p)
            , "libfuncs" .= length (sectionLibfuncs p)
            , "statements" .= length (sectionStatements p)
            , "functions" .= length (sectionFunctions p)
            ]))
  CertCasm sierra casm out -> do
    parsed <- eitherDecodeFileStrict casm
    case parsed of
      Left err -> pure (Left (Failure err))
      Right (Artifact bytecode placed) -> do
        -- Re-derive each size from the decoded word, so a wrong upstream size is caught by the
        -- checker rather than copied into the certificate.
        let word (Placed pc _) = read (bytecode !! pc) :: Integer
            size p = either (const 0) instructionSize (decode (word p))
            canonical p = either (const False) ((== word p) . HairyCairo.Casm.Encoding.encode) (decode (word p))
        if not (all canonical placed)
          then pure (Left (Failure "casm artifact contains a non-canonical instruction word"))
          else do
            inputSha <- digest sierra
            outputSha <- digest casm
            let cert = casmEncodingCertificate inputSha outputSha [PlacedWord (word p) (size p) | p <- placed]
            Right () <$ LBS.writeFile out (Data.Aeson.encode cert <> "\n")

-- | The compiled program in the oracle's @casm.json@ shape: every field but @producer@ equals
-- upstream's (@rs/hc-oracle/src/casm.rs@), hint renderings included.
casmArtifact :: CompiledProgram -> Either String Value
casmArtifact compiled = do
  placed <- sequence (zipWith place (scanl (+) 0 (map opSize instrs)) instrs)
  pure $
    object
      [ "producer" .= ("hc-hs 0.0.0" :: Text.Text)
      , "bytecode" .= map show (cpBytecode compiled)
      , "instructions" .= placed
      ]
  where
    instrs = cpInstructions compiled
    place pc i = do
      python <- traverse (\h -> maybe (Left ("no Python rendering for hint " <> renderHintDebug h)) Right (renderHintPython h)) (instrHints i)
      pure $
        object
          [ "pc" .= pc
          , "size" .= opSize i
          , "text" .= (concatMap (\p -> "%{ " <> p <> " %}\n") python <> renderInstr i)
          , "hints" .= map renderHintDebug (instrHints i)
          ]
