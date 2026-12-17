module Main (main) where

import HairyCairo.Cli (Command (..), parseCommand)
import TestKit (runTests, unit)

main :: IO ()
main =
  runTests
    [ unit "parses cert-casm" (parseCommand ["cert-casm", "a.sierra.json", "a.casm.json", "-o", "c.json"] == Just (CertCasm "a.sierra.json" "a.casm.json" "c.json"))
    , unit "rejects unknown commands" (parseCommand ["frobnicate"] == Nothing)
    ]
