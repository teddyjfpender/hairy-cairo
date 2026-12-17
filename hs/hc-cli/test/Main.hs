module Main (main) where

import HairyCairo.Cli (Command (..), parseCommand)
import TestKit (runTests, unit)

main :: IO ()
main =
  runTests
    [ unit "parses cert-casm" (parseCommand ["cert-casm", "a.sierra.json", "a.casm.json", "-o", "c.json"] == Just (CertCasm "a.sierra.json" "a.casm.json" "c.json"))
    , unit "parses compile" (parseCommand ["compile", "p.sierra.json", "-o", "p.casm.json"] == Just (Compile "p.sierra.json" "p.casm.json" Nothing Nothing))
    , unit "parses compile with both certificates" $
        parseCommand ["compile", "p.sierra.json", "-o", "p.casm.json", "--cert", "c.json", "--cert-v1-draft", "d.json"]
          == Just (Compile "p.sierra.json" "p.casm.json" (Just "c.json") (Just "d.json"))
    , unit "rejects a repeated certificate flag" (parseCommand ["compile", "p", "-o", "o", "--cert", "a", "--cert", "b"] == Nothing)
    , unit "rejects unknown commands" (parseCommand ["frobnicate"] == Nothing)
    ]
