module Main (main) where

import HairyCairo.Cli (Claims (..), Command (..), CompileOutputs (..), parseCommand)
import TestKit (runTests, unit)

none :: CompileOutputs
none = CompileOutputs Nothing Nothing Baseline Nothing

main :: IO ()
main =
  runTests
    [ unit "parses cert-casm" (parseCommand ["cert-casm", "a.sierra.json", "a.casm.json", "-o", "c.json"] == Just (CertCasm "a.sierra.json" "a.casm.json" "c.json"))
    , unit "parses compile" (parseCommand ["compile", "p.sierra.json", "-o", "p.casm.json"] == Just (Compile "p.sierra.json" "p.casm.json" none))
    , unit "parses compile with both certificates" $
        parseCommand ["compile", "p.sierra.json", "-o", "p.casm.json", "--cert", "c.json", "--cert-v1", "d.json"]
          == Just (Compile "p.sierra.json" "p.casm.json" none {coM0 = Just "c.json", coV1 = Just "d.json"})
    , unit "parses registry claims and gas metadata" $
        parseCommand ["compile", "p", "-o", "o", "--cert-v1", "d", "--claims", "registry", "--gas-meta", "m"]
          == Just (Compile "p" "o" none {coV1 = Just "d", coClaims = RegistryClaims, coGasMeta = Just "m"})
    , unit "rejects an unknown claim table" (parseCommand ["compile", "p", "-o", "o", "--claims", "all"] == Nothing)
    , unit "rejects a repeated certificate flag" (parseCommand ["compile", "p", "-o", "o", "--cert", "a", "--cert", "b"] == Nothing)
    , unit "rejects unknown commands" (parseCommand ["frobnicate"] == Nothing)
    ]
