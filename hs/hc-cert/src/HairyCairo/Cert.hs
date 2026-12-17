{-# LANGUAGE OverloadedStrings #-}

-- | Certificate emission. Producers only emit the documented JSON
-- (@docs/spec/04-certificates.md@); validation is the Lean checker's job (@checker/@, @hc-check@).
module HairyCairo.Cert
  ( formatVersion
  , PlacedWord (..)
  , casmEncodingCertificate
  ) where

import Data.Aeson (Value, object, (.=))
import Data.Text (Text)

-- | The envelope format version.
formatVersion :: Int
formatVersion = 0

-- | An instruction word and the number of words its instruction occupies.
data PlacedWord = PlacedWord
  { placedWord :: !Integer
  , placedSize :: !Int
  }
  deriving stock (Eq, Show)

-- | A @sierra-to-casm@ certificate with a @casm-encoding@ body.
casmEncodingCertificate :: Text -> Text -> [PlacedWord] -> Value
casmEncodingCertificate inputSha outputSha placed =
  object
    [ "format_version" .= formatVersion
    , "stage" .= ("sierra-to-casm" :: Text)
    , "input_sha256" .= inputSha
    , "output_sha256" .= outputSha
    , "body"
        .= object
          [ "kind" .= ("casm-encoding" :: Text)
          , "instructions" .= [object ["word" .= show w, "size" .= s] | PlacedWord w s <- placed]
          ]
    ]
