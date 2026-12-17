{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import Data.Aeson (Value (..), encode)
import qualified Data.Aeson.KeyMap as KeyMap
import qualified Data.ByteString.Lazy.Char8 as LBS8
import Data.List (isInfixOf)
import HairyCairo.Cert (PlacedWord (..), casmEncodingCertificate)
import TestKit (runTests, unit)

main :: IO ()
main =
  runTests
    [ unit "envelope carries the documented fields" $ case casmEncodingCertificate "a" "b" [PlacedWord 1 1] of
        Object o -> all (`KeyMap.member` o) ["format_version", "stage", "input_sha256", "output_sha256", "body"]
        _ -> False
    , unit "words are emitted as decimal strings" $
        "\"2345108766317314046\"" `isInfixOf` LBS8.unpack (encode (casmEncodingCertificate "a" "b" [PlacedWord 2345108766317314046 1]))
    ]
