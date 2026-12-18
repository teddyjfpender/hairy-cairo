{-# LANGUAGE OverloadedStrings #-}

-- | Commands of the @hc-hs@ executable.
module HairyCairo.Cli
  ( Command (..)
  , CompileOutputs (..)
  , Claims (..)
  , Failure (..)
  , parseCommand
  , runCommand
  , usage
  ) where

import Data.Aeson (FromJSON (..), Value, eitherDecodeFileStrict, encode, object, withObject, (.:), (.=))
import qualified Data.ByteString.Lazy as LBS
import Data.Foldable (traverse_)
import qualified Data.ByteString.Lazy.Char8 as LBS8
import Data.Digest.Pure.SHA (sha256, showDigest)
import qualified Data.Text as Text
import HairyCairo.Casm.Encoding (decode, encode)
import HairyCairo.Casm.Instruction (instructionSize)
import HairyCairo.Cert (PlacedWord (..), casmEncodingCertificate)
import HairyCairo.Cert.SierraCasm (Claims (..), canonicalJson, encodingCertificate, gasMeta, v1CertificateWith)
import HairyCairo.Casm.Assembly (CasmInstr (..), opSize, renderInstr)
import HairyCairo.Casm.Hint (renderHintDebug, renderHintText)
import HairyCairo.Compile (CompileError (..), CompiledProgram (..), compileProgram, renderCompileError)
import HairyCairo.Sierra.Assembly (readSierra)
import HairyCairo.Sierra.Render (renderProgram)
import qualified HairyCairo.Sierra.Registry as Registry
import qualified Data.ByteString as BS
import HairyCairo.Sierra.Sections (Sections (..))
import HairyCairo.Sierra.Text (parseSections)

-- | A parsed command line.
data Command
  = Compile FilePath FilePath CompileOutputs
  -- ^ Sierra JSON input, CASM output, the optional outputs.
  | CertCasm FilePath FilePath FilePath
  -- ^ Sierra JSON input, CASM artifact, certificate output.
  | SierraText FilePath
  | SierraSections FilePath
  | Version
  deriving stock (Eq, Show)

-- | What @compile@ writes besides the CASM.
data CompileOutputs = CompileOutputs
  { coM0 :: Maybe FilePath
  -- ^ The M0 envelope.
  , coV1 :: Maybe FilePath
  -- ^ The v1 certificate.
  , coClaims :: Claims
  -- ^ Which statements the v1 certificate claims (@--claims baseline|registry@).
  , coGasMeta :: Maybe FilePath
  -- ^ This compiler's gas metadata, in the shape of @hc-oracle gas-meta@.
  }
  deriving stock (Eq, Show)

-- | Usage text.
usage :: String
usage =
  unlines
    [ "usage: hc-hs compile-sierra <program.sierra|program.sierra.json> -o <casm.json> [--cert <m0.json>] [--cert-v1 <cert.json>]"
    , "         [--claims baseline|registry] [--gas-meta <gas-meta.json>]"
    , "       hc-hs cert-casm <sierra.json> <casm.json> -o <certificate.json>"
    , "       hc-hs sierra-text <program.sierra|program.sierra.json>"
    , "       hc-hs sierra-sections <program.sierra>"
    , "       hc-hs version"
    ]

-- | Parses arguments.
parseCommand :: [String] -> Maybe Command
parseCommand = \case
  ("compile-sierra" : args) -> parseCommand ("compile" : args)
  ["sierra-text", path] -> Just (SierraText path)
  ("compile" : sierra : "-o" : out : rest) ->
    Compile sierra out <$> compileOptions (CompileOutputs Nothing Nothing Baseline Nothing) rest
  ["cert-casm", sierra, casm, "-o", out] -> Just (CertCasm sierra casm out)
  ["sierra-sections", path] -> Just (SierraSections path)
  ["version"] -> Just Version
  _ -> Nothing

compileOptions :: CompileOutputs -> [String] -> Maybe CompileOutputs
compileOptions outs = \case
  [] -> Just outs
  ("--cert" : path : rest) | Nothing <- coM0 outs -> compileOptions outs {coM0 = Just path} rest
  ("--cert-v1" : path : rest) | Nothing <- coV1 outs -> compileOptions outs {coV1 = Just path} rest
  ("--claims" : "baseline" : rest) -> compileOptions outs {coClaims = Baseline} rest
  ("--claims" : "registry" : rest) -> compileOptions outs {coClaims = RegistryClaims} rest
  ("--gas-meta" : path : rest) | Nothing <- coGasMeta outs -> compileOptions outs {coGasMeta = Just path} rest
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
  Version -> Right () <$ putStrLn "hc-hs 0.0.0 (reference Sierra->CASM compiler, Sierra v1, upstream cairo-lang 2.19.6)"
  Compile sierra out (CompileOutputs cert v1 claims metaOut) -> do
    bytes <- BS.readFile sierra
    let compile p = case compileProgram p of
          Left err@(RegistryFailure (Registry.Unsupported _ _)) -> Left (Unsupported (renderCompileError err))
          Left err@(RegistryFailure (Registry.UnsupportedType _)) -> Left (Unsupported (renderCompileError err))
          Left err -> Left (Failure (renderCompileError err))
          Right c -> Right (p, c)
    case either (Left . Failure) compile (readSierra bytes) of
      Left err -> pure (Left err)
      Right (prog, compiled) -> either (pure . Left . Failure) id $ do
        artifact <- casmArtifact compiled
        certificate <- traverse (const (v1CertificateWith claims prog compiled)) v1
        pure $ do
          LBS.writeFile out (Data.Aeson.encode artifact <> "\n")
          inputSha <- digest sierra
          outputSha <- digest out
          written <- case cert of
            Nothing -> pure (Right ())
            Just path -> case encodingCertificate inputSha outputSha compiled of
              Left err -> pure (Left (Failure err))
              Right v -> Right () <$ LBS.writeFile path (Data.Aeson.encode v <> "\n")
          traverse_ (\path -> do sha <- digest sierra; LBS.writeFile path (canonicalJson (gasMeta sha prog compiled) <> "\n")) metaOut
          case (v1, certificate) of
            (Just path, Just c) -> (written <$) (LBS.writeFile path (canonicalJson c <> "\n"))
            _ -> pure written
  SierraText path -> do
    parsed <- readSierra <$> BS.readFile path
    case parsed of
      Left err -> pure (Left (Failure err))
      Right p -> Right () <$ putStr (renderProgram p)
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
      python <- traverse (\h -> maybe (Left ("no Python rendering for hint " <> renderHintDebug h)) Right (renderHintText h)) (instrHints i)
      pure $
        object
          [ "pc" .= pc
          , "size" .= opSize i
          , "text" .= (concat python <> renderInstr i)
          , "hints" .= map renderHintDebug (instrHints i)
          ]
