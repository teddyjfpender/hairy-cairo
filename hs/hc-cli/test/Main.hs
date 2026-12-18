module Main (main) where

import HairyCairo.Cli (CairoOptions (..), Frontend (..), Claims (..), Command (..), CompileOutputs (..), parseCommand)
import TestKit (runTests, unit)

none :: CompileOutputs
none = CompileOutputs Nothing Nothing Baseline Nothing True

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
    , unit "native Cairo is the default" $
        parseCommand ["compile-cairo", "p", "-o", "o"] ==
          Just (CompileCairo "p" "o" (CairoOptions Native True Nothing Nothing Nothing Nothing))
    , unit "Sierra JSON to stdout" $
        parseCommand ["compile-cairo", "p", "-o", "-", "--no-gas"] ==
          Just (CompileCairo "p" "-" (CairoOptions Native False Nothing Nothing Nothing Nothing))
    , unit "explicit upstream with outputs" $
        parseCommand ["compile-cairo", "p", "-o", "o", "--frontend", "upstream", "--casm", "c", "--text", "t", "--cert-v1", "v", "--gas-meta", "g"] ==
          Just (CompileCairo "p" "o" (CairoOptions Upstream True (Just "t") (Just "c") (Just "v") (Just "g")))
    , unit "unmetered Sierra" $
        parseCommand ["compile-sierra", "p", "-o", "o", "--no-gas"] == Just (Compile "p" "o" none {coMetered = False})
    , unit "unmetered Cairo" $
        parseCommand ["compile-cairo", "p", "-o", "o", "--no-gas"] ==
          Just (CompileCairo "p" "o" (CairoOptions Native False Nothing Nothing Nothing Nothing))
    , unit "rejects conflicting Cairo outputs and options" $
        all (\args -> parseCommand (["compile-cairo", "p", "-o", "o"] <> args) == Nothing)
          [ ["--frontend", "other"], ["--frontend", "native", "--frontend", "upstream"]
          , ["--cert-v1", "x"], ["--gas-meta", "g"], ["--casm", "p"], ["--text", "o"]
          , ["--casm", "c", "--no-gas", "--gas-meta", "g"], ["--no-gas", "--no-gas"]
          ]
    , unit "rejects unmetered gas metadata" $
        parseCommand ["compile-sierra", "p", "-o", "o", "--gas-meta", "g", "--no-gas"] == Nothing
    , unit "rejects unknown commands" (parseCommand ["frobnicate"] == Nothing)
    ]
