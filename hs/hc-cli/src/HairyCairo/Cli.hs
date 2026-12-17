{-# LANGUAGE OverloadedStrings #-}

-- | Commands of the @hc-hs@ executable.
module HairyCairo.Cli
  ( Command (..)
  , parseCommand
  , runCommand
  , usage
  ) where

import Data.Aeson (FromJSON (..), eitherDecodeFileStrict, encode, object, withObject, (.:), (.=))
import qualified Data.ByteString.Lazy as LBS
import qualified Data.ByteString.Lazy.Char8 as LBS8
import Data.Digest.Pure.SHA (sha256, showDigest)
import qualified Data.Text as Text
import HairyCairo.Casm.Encoding (decode, encode)
import HairyCairo.Casm.Instruction (instructionSize)
import HairyCairo.Cert (PlacedWord (..), casmEncodingCertificate)
import HairyCairo.Sierra.Sections (Sections (..))
import HairyCairo.Sierra.Text (parseSections)

-- | A parsed command line.
data Command
  = CertCasm FilePath FilePath FilePath
  -- ^ Sierra JSON input, CASM artifact, certificate output.
  | SierraSections FilePath
  | Version
  deriving stock (Eq, Show)

-- | Usage text.
usage :: String
usage =
  unlines
    [ "usage: hc-hs cert-casm <sierra.json> <casm.json> -o <certificate.json>"
    , "       hc-hs sierra-sections <program.sierra>"
    , "       hc-hs version"
    ]

-- | Parses arguments.
parseCommand :: [String] -> Maybe Command
parseCommand = \case
  ["cert-casm", sierra, casm, "-o", out] -> Just (CertCasm sierra casm out)
  ["sierra-sections", path] -> Just (SierraSections path)
  ["version"] -> Just Version
  _ -> Nothing

data Placed = Placed Int Int

instance FromJSON Placed where
  parseJSON = withObject "PlacedInstruction" $ \o -> Placed <$> o .: "pc" <*> o .: "size"

data Artifact = Artifact [String] [Placed]

instance FromJSON Artifact where
  parseJSON = withObject "CasmArtifact" $ \o -> Artifact <$> o .: "bytecode" <*> o .: "instructions"

digest :: FilePath -> IO Text.Text
digest path = Text.pack . showDigest . sha256 <$> LBS.readFile path

-- | Runs a command; @Left@ carries a message for stderr.
runCommand :: Command -> IO (Either String ())
runCommand = \case
  Version -> Right () <$ putStrLn "hc-hs 0.0.0 (reference; Sierra->CASM skeleton)"
  SierraSections path -> do
    parsed <- parseSections <$> readFile path
    case parsed of
      Left err -> pure (Left (show err))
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
      Left err -> pure (Left err)
      Right (Artifact bytecode placed) -> do
        -- Re-derive each size from the decoded word, so a wrong upstream size is caught by the
        -- checker rather than copied into the certificate.
        let word (Placed pc _) = read (bytecode !! pc) :: Integer
            size p = either (const 0) instructionSize (decode (word p))
            canonical p = either (const False) ((== word p) . HairyCairo.Casm.Encoding.encode) (decode (word p))
        if not (all canonical placed)
          then pure (Left "casm artifact contains a non-canonical instruction word")
          else do
            inputSha <- digest sierra
            outputSha <- digest casm
            let cert = casmEncodingCertificate inputSha outputSha [PlacedWord (word p) (size p) | p <- placed]
            Right () <$ LBS.writeFile out (Data.Aeson.encode cert <> "\n")
