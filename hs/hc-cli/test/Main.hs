{-# LANGUAGE CPP #-}

module Main (main) where

import Control.Exception (bracket)
import Data.List (isInfixOf)
import Data.String (fromString)
import System.Directory (createDirectory, getTemporaryDirectory, listDirectory, removeFile, removePathForcibly)
import System.FilePath ((</>))
import System.IO (hClose, openTempFile, readFile')
#ifndef mingw32_HOST_OS
import System.Posix.Files (createLink, createSymbolicLink)
#endif
import Test.QuickCheck (ioProperty)
import HairyCairo.Front (passNames)
import HairyCairo.Cli (Failure (..), runCommand, CairoOptions (..), Frontend (..), CairoTarget (..), Claims (..), Command (..), CompileOutputs (..), parseCommand)
import TestKit (runTests, unit)

none :: CompileOutputs
none = CompileOutputs Nothing Nothing Baseline Nothing True Nothing Nothing Nothing

main :: IO ()
main =
  runTests
    [ unit "parses cert-casm" (parseCommand ["cert-casm", "a.sierra.json", "a.casm.json", "-o", "c.json"] == Just (CertCasm "a.sierra.json" "a.casm.json" "c.json" Nothing))
    , unit "parses compile" (parseCommand ["compile", "p.sierra.json", "-o", "p.casm.json"] == Just (Compile "p.sierra.json" "p.casm.json" none))
    , unit "selects explicit compiler releases across frontend and backend" $
        let check version target =
              let flags = ["--target-cairo",version]
                  opts = CairoOptions Native True Nothing Nothing Nothing Nothing Nothing False (Just target) Nothing Nothing [] Nothing Nothing False Nothing
              in parseCommand (["compile-cairo","p","-o","-"] <> flags) == Just (CompileCairo "p" "-" opts)
              && parseCommand (["cert-casm","p","c","-o","v"] <> flags) == Just (CertCasm "p" "c" "v" (Just target))
              && all (\cmd -> parseCommand ([cmd,"p","-o","out"] <> flags) == Just (Compile "p" "out" none {coTarget = Just target}))
                     ["compile","compile-sierra"]
        in check "2.22.0" Cairo222
    , unit "rejects unknown, incomplete and duplicate Cairo targets" $
        let bad cmd flags = parseCommand ([cmd,"p","-o","out","--target-cairo"] <> flags) == Nothing
        in all (\cmd -> all (bad cmd) [[], ["2.22"], ["2.19.6"], ["2.20.0"], ["2.22.0","--target-cairo","2.22.0"]])
               ["compile","compile-sierra","compile-cairo"]
    , unit "parses compile with both certificates" $
        parseCommand ["compile", "p.sierra.json", "-o", "p.casm.json", "--cert", "c.json", "--cert-v1", "d.json"]
          == Just (Compile "p.sierra.json" "p.casm.json" none {coM0 = Just "c.json", coV1 = Just "d.json"})
    , unit "parses registry claims and gas metadata" $
        parseCommand ["compile", "p", "-o", "o", "--cert-v1", "d", "--claims", "registry", "--gas-meta", "m"]
          == Just (Compile "p" "o" none {coV1 = Just "d", coClaims = RegistryClaims, coGasMeta = Just "m"})
    , unit "parses constrained entry costs with gas metadata" $
        parseCommand ["compile-sierra", "p", "-o", "o", "--entry-costs", "e", "--gas-meta", "m"]
          == Just (Compile "p" "o" none {coEntryCosts = Just "e", coGasMeta = Just "m"})
    , unit "metered constrained v1 requires the registry and gas metadata in either order" $
        let expected = Just (Compile "p" "o" none
              {coEntryCosts = Just "e", coV1 = Just "v", coClaims = RegistryClaims, coGasMeta = Just "m"})
            options = ["--entry-costs","e","--gas-meta","m"]
            cert = ["--cert-v1","v","--claims","registry"]
            parse flags = parseCommand (["compile-sierra","p","-o","o"] <> flags)
        in parse (options <> cert) == expected && parse (cert <> options) == expected
    , unit "entry costs conflict with no-gas, incomplete v1 requests and output aliases" $
        let base = ["compile","p","-o","o"]
            costs = ["--entry-costs","e"]
            rejected opts = parseCommand (base <> opts <> costs) == Nothing &&
                            parseCommand (base <> costs <> opts) == Nothing
        in all rejected [["--no-gas"], ["--cert-v1","v"], ["--claims","baseline"], ["--claims","registry"],
                         ["--entry-costs","e2"], ["--gas-meta","e"], ["--cert","e"], ["--o2-ir","e"],
                         ["--cert-v1","v","--gas-meta","m"], ["--claims","registry","--cert-v1","v"],
                         ["--claims","registry","--gas-meta","m"], ["--claims","baseline","--gas-meta","m","--cert-v1","v"]]
           && all (\x -> parseCommand (base <> ["--entry-costs",x]) == Nothing) ["p","o"]
           && parseCommand (["compile-cairo","p","-o","o"] <> costs) == Nothing
    , unit "constrained registry claims publish the matching redeposit metadata" $ ioProperty $ sandbox $ \dir -> do
        let src = dir </> "gas.sierra"
            costs = dir </> "entries.json"
            casm = dir </> "out.json"
            proof = dir </> "proof.json"
            gas = dir </> "gas.json"
            flags = ["compile-sierra",src,"-o",casm,"--entry-costs",costs,"--claims","registry",
                     "--cert-v1",proof,"--gas-meta",gas]
        writeFile src (unlines
          [ "type GasBuiltin = GasBuiltin [storable: true, drop: false, dup: false, zero_sized: false];"
          , "libfunc change = redeposit_gas;"
          , "libfunc keep = store_temp<GasBuiltin>;"
          , "start:"
          , "change(gas) -> (next);"
          , "keep(next) -> (result);"
          , "return(result);"
          , "charge@start(gas: GasBuiltin) -> (GasBuiltin);"
          ])
        writeFile costs "{\"0\":10000}"
        built <- run flags
        case built of
          Left _ -> pure False
          Right () -> do
            meta <- readFile gas
            cert <- readFile proof
            let valid = "\"amount\":9900" `isInfixOf` meta && "\"entry_pc\":0" `isInfixOf` cert
            writeFile costs "{\"0\":0}"
            denied <- run flags
            after <- readFile gas
            pure (valid && failed denied && after == meta)
    , unit "parses structural CASM output" $
        parseCommand ["compile-sierra", "p", "-o", "o", "--o2-ir", "ir"]
          == Just (Compile "p" "o" none {coIR = Just "ir"})
    , unit "structural output cannot replace input or CASM" $
        all (\x -> parseCommand ["compile-sierra", "p", "-o", "o", "--o2-ir", x] == Nothing) ["p","o"]
    , unit "rejects an unknown claim table" (parseCommand ["compile", "p", "-o", "o", "--claims", "all"] == Nothing)
    , unit "rejects a repeated certificate flag" (parseCommand ["compile", "p", "-o", "o", "--cert", "a", "--cert", "b"] == Nothing)
    , unit "native Cairo is the default" $
        parseCommand ["compile-cairo", "p", "-o", "o"] ==
          Just (CompileCairo "p" "o" (CairoOptions Native True Nothing Nothing Nothing Nothing Nothing False Nothing Nothing Nothing [] Nothing Nothing False Nothing))
    , unit "Sierra JSON to stdout" $
        parseCommand ["compile-cairo", "p", "-o", "-", "--no-gas"] ==
          Just (CompileCairo "p" "-" (CairoOptions Native False Nothing Nothing Nothing Nothing Nothing False Nothing Nothing Nothing [] Nothing Nothing False Nothing))
    , unit "source list accompanies only native Sierra stdout" $
        parseCommand ["compile-cairo", "p", "-o", "-", "--with-sources"] ==
          Just (CompileCairo "p" "-" (CairoOptions Native True Nothing Nothing Nothing Nothing Nothing True Nothing Nothing Nothing [] Nothing Nothing False Nothing))
        && all (\args -> parseCommand (["compile-cairo","p","-o"] <> args) == Nothing)
            [["out","--with-sources"],["-","--frontend","upstream","--with-sources"],["-","--with-sources","--with-sources"]]
    , unit "explicit upstream with outputs" $
        parseCommand ["compile-cairo", "p", "-o", "o", "--frontend", "upstream", "--casm", "c", "--text", "t", "--cert-v1", "v", "--gas-meta", "g"] ==
          Just (CompileCairo "p" "o" (CairoOptions Upstream True (Just "t") (Just "c") (Just "v") (Just "g") Nothing False Nothing Nothing Nothing [] Nothing Nothing False Nothing))
    , unit "unmetered Sierra" $
        parseCommand ["compile-sierra", "p", "-o", "o", "--no-gas"] == Just (Compile "p" "o" none {coMetered = False})
    , unit "unmetered Cairo" $
        parseCommand ["compile-cairo", "p", "-o", "o", "--no-gas"] ==
          Just (CompileCairo "p" "o" (CairoOptions Native False Nothing Nothing Nothing Nothing Nothing False Nothing Nothing Nothing [] Nothing Nothing False Nothing))
    , unit "native LIR and certificate are a paired output" $
        parseCommand ["compile-cairo","p","-o","-","--with-sources","--lir-cert","c","--lir","l"] ==
          Just (CompileCairo "p" "-" (CairoOptions Native True Nothing Nothing Nothing Nothing Nothing True Nothing (Just "l") (Just "c") [] Nothing Nothing False Nothing))
        && all (\args -> parseCommand (["compile-cairo","p","-o","o"] <> args) == Nothing)
          [ ["--lir","l"], ["--lir-cert","c"], ["--lir","l","--lir-cert","l"]
          , ["--lir","l","--lir-cert","c","--frontend","upstream"], ["--lir","o","--lir-cert","c"]
          , ["--lir","l","--lir-cert","p"], ["--lir","-","--lir-cert","c"]
          , ["--lir","l","--lir-cert","c","--lir","l2"], ["--lir","l","--lir-cert","c","--lir-cert","c2"] ]
    , unit "optional passes and facts need the native frontend, passes also gas" $
        parseCommand ["compile-cairo","p","-o","o","--passes","params,cse","--facts","f"] ==
          Just (CompileCairo "p" "o" (CairoOptions Native True Nothing Nothing Nothing Nothing Nothing False Nothing Nothing Nothing
            [pass | name <- ["params","cse"], Just pass <- [lookup name passNames]] (Just "f") Nothing False Nothing))
        && all (\args -> parseCommand (["compile-cairo","p","-o","o"] <> args) == Nothing)
          [ ["--passes",""], ["--passes","cse,cse"], ["--passes","fold"], ["--passes","cse","--passes","dedup"]
          , ["--passes","cse","--no-gas"], ["--passes","cse","--frontend","upstream"]
          , ["--facts","f","--frontend","upstream"], ["--facts","o"], ["--facts","p"], ["--facts","-"]
          , ["--inline-below","9","--frontend","upstream"], ["--inline-below","-1"], ["--inline-below","x"]
          , ["--inline-below","9","--inline-below","9"] ]
    , unit "warnings are refused by default, and only the native frontend takes an edition" $
        parseCommand ["compile-cairo","p","-o","o","--allow-warnings","--edition","2025_12"] ==
          Just (CompileCairo "p" "o" (CairoOptions Native True Nothing Nothing Nothing Nothing Nothing False Nothing Nothing Nothing [] Nothing Nothing True (Just (fromString "2025_12"))))
        && parseCommand ["compile-cairo","p","-o","o","--allow-warnings","--frontend","upstream"] /= Nothing
        && all (\args -> parseCommand (["compile-cairo","p","-o","o"] <> args) == Nothing)
          [ ["--edition"], ["--edition","2025_12","--edition","2025_12"], ["--allow-warnings","--allow-warnings"]
          , ["--edition","2025_12","--frontend","upstream"] ]
    , unit "passes shrink a program, facts bind to its exact bytes" $ ioProperty $ sandbox $ \dir -> do
        let src = dir </> "main.cairo"
            file = (dir </>)
            build out opts = run (["compile-cairo",src,"-o",file out,"--facts",file (out <> ".facts")] <> opts)
        writeFile src ("#[inline(never)] fn f(a:u128,b:u128)->felt252 { let x:felt252 = a.into(); let y:felt252 = b.into(); "
          <> "let s = x*y + 1; let t = x*y + 1; s*t } fn main(a:u128,b:u128)->felt252 { f(a,b) }")
        built <- sequence [build "plain" [], build "again" [], build "small" ["--passes","cse"]]
        [plain,again,small] <- traverse (readFile' . file) ["plain","again","small"]
        kept <- traverse (\n -> run ["check-facts",file n,file (n <> ".facts")]) ["plain","small"]
        moved <- run ["check-facts",file "small",file "plain.facts"]
        pure (built == [Right (),Right (),Right ()] && plain == again && length small < length plain
              && kept == [Right (),Right ()] && moved /= Right ())
    , unit "rejects conflicting Cairo outputs and options" $
        all (\args -> parseCommand (["compile-cairo", "p", "-o", "o"] <> args) == Nothing)
          [ ["--frontend", "other"], ["--frontend", "native", "--frontend", "upstream"]
          , ["--cert-v1", "x"], ["--gas-meta", "g"], ["--casm", "p"], ["--text", "o"]
          , ["--o2-ir", "x"], ["--casm", "c", "--o2-ir", "c"], ["--casm", "c", "--o2-ir", "p"]
          , ["--casm", "c", "--no-gas", "--gas-meta", "g"], ["--no-gas", "--no-gas"]
          ]
    , unit "rejects unmetered gas metadata" $
        parseCommand ["compile-sierra", "p", "-o", "o", "--gas-meta", "g", "--no-gas"] == Nothing
    , unit "rejects unknown commands" (parseCommand ["frobnicate"] == Nothing)
    , unit "target identity is retained even without release-specific operations" $ ioProperty $ sandbox $ \dir -> do
        let src = dir </> "plain.cairo"
            check version = do
              let prefix = dir </> version
                  metadata = prefix <> ".meta"
                  proof = prefix <> ".cert"
                  expected = "\"upstream\":\"cairo-lang-" <> version <> "\""
              result <- run ["compile-cairo",src,"-o",prefix <> ".json","--target-cairo",version,
                             "--casm",prefix <> ".casm","--cert-v1",proof,"--gas-meta",metadata]
              case result of
                Left _ -> pure False
                Right () -> all (isInfixOf expected) <$> traverse readFile [metadata,proof]
        writeFile src "fn main(a:felt252)->felt252 { a + 3 }"
        check "2.22.0"
    , unit "a snapshot match is emitted as a v2 enum" $ ioProperty $ sandbox $ \dir -> do
        let src = dir </> "view.cairo"
            ir = dir </> "view.json"
            listing = dir </> "view.sierra"
        writeFile src ("#[derive(Drop)] enum E { A:Array<u8>, B } "
          <> "fn main(x:@E)->bool { match x { E::A(_) => true, E::B => false } }")
        native <- run ["compile-cairo",src,"-o",ir,"--target-cairo","2.22.0","--text",listing]
        case native of
          Right () -> isInfixOf "enum_match_v2<Snapshot<" <$> readFile listing
          _ -> pure False
    , unit "Sierra 1.10 enum certificates require v1 registry claims" $ ioProperty $ sandbox $ \dir -> do
        let src = dir </> "owned.cairo"
            ir = dir </> "owned.json"
            asm = dir </> "owned.casm"
            proof = dir </> "owned.cert"
            metadata = dir </> "owned.meta"
            compile opts = run (["compile-sierra",ir,"-o",asm,"--target-cairo","2.22.0"] <> opts)
        writeFile src ("#[derive(Drop)] enum E { A:felt252, B } "
          <> "fn main(x:E)->felt252 { match x { E::A(a) => a, E::B => 0 } }")
        _ <- run ["compile-cairo",src,"-o",ir,"--target-cairo","2.22.0"]
        writeFile proof "previous"
        baseline <- compile ["--cert-v1",proof,"--claims","baseline"]
        m0 <- compile ["--cert",proof]
        prior <- readFile' proof
        valid <- compile ["--cert-v1",proof,"--claims","registry","--gas-meta",metadata]
        m0Only <- run ["cert-casm",ir,asm,"-o",proof,"--target-cairo","2.22.0"]
        case valid of
          Right () -> do
            content <- readFile proof
            pure (all refused [baseline,m0,m0Only] && prior == "previous"
               && "\"upstream\":\"cairo-lang-2.22.0\"" `isInfixOf` content)
          _ -> pure False
    , unit "constant bounded division folds before range-check inference" $ ioProperty $ sandbox $ \dir -> do
        let src = dir </> "main.cairo"
            dst = dir </> "main.json"
            listing = dir </> "main.sierra"
        writeFile src (unlines
          [ "#[feature(\"bounded-int-utils\")]"
          , "use core::internal::bounded_int::{BoundedInt, DivRemHelper, div_rem, upcast};"
          , "impl Divide of DivRemHelper<u16, BoundedInt<19,19>> {"
          , "    type DivT = BoundedInt<0,3449>; type RemT = BoundedInt<0,18>;"
          , "}"
          , "fn main() -> (u16,u8) {"
          , "    let rhs: NonZero<BoundedInt<19,19>> = 19;"
          , "    let (q,r) = div_rem(65535_u16, rhs);"
          , "    (upcast(q), upcast(r))"
          , "}"
          ])
        outcome <- run ["compile-cairo",src,"-o",dst,"--text",listing,"--casm",dir </> "asm"]
        case outcome of
          Left _ -> pure False
          Right () -> do
            text <- readFile listing
            let present op = isInfixOf op text
            pure (all present ["Const<u16, 3449>", "Const<u8, 4>"]
                  && not (any present ["bounded_int_div_rem", "BoundedInt", "RangeCheck"]))
    , unit "native loop specialization retains the general recursive body" $ ioProperty $ sandbox $ \dir -> do
        let src = dir </> "main.cairo"
            dst = dir </> "main.json"
            listing = dir </> "main.sierra"
        writeFile src ("fn main(n: u32) -> u32 { let mut x: u32 = 3; "
          <> "for _ in 0..n { x = (x * 29 + 5) % 701; }; x }")
        outcome <- run ["compile-cairo",src,"-o",dst,"--text",listing]
        case outcome of
          Left _ -> pure False
          Right () -> do
            text <- readFile listing
            let count op = length (filter (isInfixOf op) (lines text))
            pure (count "int_range_pop_front<u32>(" == 2 && count "u32_safe_divmod(" == 1)
    , unit "invalid placed instruction is diagnosed before publishing a certificate" $ ioProperty $ sandbox $ \dir -> do
        let src = dir </> "input.json"
            asm = dir </> "program.casm"
            dst = dir </> "cert.json"
        writeFile src "{}"
        writeFile asm "{\"bytecode\":[],\"instructions\":[{\"pc\":3,\"size\":1}]}"
        outcome <- run ["cert-casm",src,asm,"-o",dst]
        names <- listDirectory dir
        pure (failed outcome && length names == 2)
    , unit "staging preserves old outputs when a later write fails" $ ioProperty $ sandbox $ \dir -> do
        let src = dir </> "main.cairo"
            dst = dir </> "main.json"
        writeFile src simple
        writeFile dst "existing"
        outcome <- run ["compile-cairo",src,"-o",dst,"--text",dir </> "absent" </> "main.sierra"]
        retained <- readFile dst
        names <- listDirectory dir
        pure (failed outcome && retained == "existing" && length names == 2)
    , unit "an unrepresentable optimizer IR leaves every destination untouched" $ ioProperty $ sandbox $ \dir -> do
        let src = dir </> "main.cairo"
            dst = dir </> "main.json"
        writeFile src "use core::qm31::qm31; fn main(x: qm31) -> qm31 { x * x }"
        writeFile dst "existing"
        outcome <- run ["compile-cairo",src,"-o",dst,"--text",dir </> "text","--casm",dir </> "asm","--o2-ir",dir </> "ir"]
        retained <- readFile dst
        names <- listDirectory dir
        pure (refused outcome && retained == "existing" && length names == 2)
    , unit "a package output cannot replace a loaded child source" $ ioProperty $ sandbox $ \dir -> do
        let src = dir </> "lib.cairo"
            child = dir </> "sub.cairo"
            contents = "pub fn f() -> felt252 { 13 }"
        writeFile src "mod sub; fn main() -> felt252 { sub::f() }"
        writeFile child contents
        works <- run ["compile-cairo",dir,"-o",dir </> "ok.json"]
        outcome <- run ["compile-cairo",dir,"-o",child]
        retained <- readFile child
        pure (works == Right () && failed outcome && retained == contents)
    , unit "complete output set can replace existing artifacts" $ ioProperty $ sandbox $ \dir -> do
        let src = dir </> "main.cairo"
            outs = map (dir </>) ["sierra","text","casm","cert","meta","ir"]
        writeFile src simple
        mapM_ (\dst -> writeFile dst "old") outs
        outcome <- run (["compile-cairo",src] <> concat (zipWith (\k v -> [k,v]) ["-o","--text","--casm","--cert-v1","--gas-meta","--o2-ir"] outs))
        contents <- mapM readFile outs
        names <- listDirectory dir
        pure (outcome == Right () && all ((> 3) . length) contents && length names == 7)
#ifndef mingw32_HOST_OS
    , unit "hard links and symbolic links cannot overwrite an input" $ ioProperty $ sandbox $ \dir -> do
        let src = dir </> "main.cairo"
            hard = dir </> "hard.json"
            sym = dir </> "sym.json"
        writeFile src simple
        createLink src hard
        createSymbolicLink src sym
        outcomes <- traverse (\dst -> run ["compile-cairo",src,"-o",dst]) [hard,sym]
        contents <- traverse readFile [src,hard,sym]
        pure (all failed outcomes && all (== simple) contents)
    , unit "aliased output paths reject without writing" $ ioProperty $ sandbox $ \dir -> do
        let src = dir </> "main.cairo"
            a = dir </> "a.json"
            b = dir </> "b.json"
        writeFile src simple
        writeFile a "unchanged"
        createLink a b
        outcome <- run ["compile-cairo",src,"-o",a,"--casm",b]
        contents <- traverse readFile [a,b]
        pure (failed outcome && all (== "unchanged") contents)
#endif
    ]

simple :: String
simple = "fn main(x: felt252) -> felt252 { x + 7 }"

failed, refused :: Either Failure () -> Bool
failed (Left (Failure _)) = True
failed _ = False
refused (Left (Unsupported _)) = True
refused _ = False

run :: [String] -> IO (Either Failure ())
run args = case parseCommand args of
  Just command -> runCommand command
  Nothing -> fail "test command did not parse"

sandbox :: (FilePath -> IO a) -> IO a
sandbox = bracket create removePathForcibly
  where
    create = do
      root <- getTemporaryDirectory
      (path,h) <- openTempFile root "hc-cli-"
      hClose h
      removeFile path
      createDirectory path
      pure path
