{-# LANGUAGE LambdaCase #-}

-- | Replays the fixed-seed corpus of the O1/O2 differential fuzzer (test/fuzz/o2fuzz.py, which
-- generates it with upstream cairo-lang 2.19.6). Each case holds upstream's CASM for a generated
-- program (@base.casm.json@) and for O1's Sierra of it (@o1.casm.json@). For every case:
--
-- * hc-o2 runs on the O1 CASM (it may refuse a loop, never the program);
-- * upstream's CASM, the O1 CASM and the O2 CASM return the same cells for every n in 0..40 in
--   the test interpreter (an interpreter failure must happen on all three alike), except that
--   O1-RANGE may use fewer range checks than upstream: the returned range-check pointer of O1
--   is at most upstream's, and O2's equals O1's;
-- * if @HC_CHECK@ is set, @hc-check casm-o2@ accepts the O2 output, or, when hc-o2 inlined a
--   call (O2-INLINE, which the checker has no rule for), the O2 output with O2-INLINE off (a
--   rejection fails the test so that a checker regression is noticed).
--
-- A case whose @expected.json@ says @"class": "MISCOMPILE-O2"@ pins an open hc-o2 bug the fuzzer
-- found: there O2's output must differ from O1's for some n and the checker must reject it.
-- When hc-o2 is fixed the test fails, and the case moves back to the ordinary class.
--
-- The longer run (`make fuzz-o2`) generates new programs and compares upstream's own VM.
module Fuzz
  ( fuzzTests
  ) where

import CasmVm (Outcome (..), runMain)
import Control.Monad (forM)
import Data.Aeson (eitherDecodeStrict', encode)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as BL
import Data.List (isInfixOf, isSuffixOf, sort)
import HairyCairo.Opt.O2.Casm
import HairyCairo.Opt.O2.Certificate (o2CertificateJson)
import HairyCairo.Opt.O2.Loop (LoopReport (..), O2Options (..), defaultO2Options, o2ProgramMap)
import O2Check (runChecker, runO1Checker, tmpDir)
import System.Directory (doesDirectoryExist, listDirectory)
import System.Environment (lookupEnv)
import TestKit (Test, unit)

corpus :: FilePath
corpus = "test/fuzz/corpus"

loadDoc :: FilePath -> IO CasmDoc
loadDoc f = either error id . (\b -> eitherDecodeStrict' b >>= decodeDoc) <$> BS.readFile f

fuzzTests :: IO [Test]
fuzzTests = do
  present <- doesDirectoryExist corpus
  cases <- if present then sort <$> listDirectory corpus else pure []
  chk <- lookupEnv "HC_CHECK"
  dir <- tmpDir
  tests <- forM cases $ \c -> do
    let path = corpus <> "/" <> c
    expected <- readFile (path <> "/expected.json")
    let knownBug = "\"MISCOMPILE-O2\"" `isInfixOf` expected
    base <- loadDoc (path <> "/base.casm.json")
    o1 <- loadDoc (path <> "/o1.casm.json")
    let mainFn = case [f | f <- docFunctions base, "::main" `isSuffixOf` fName f] of
          f : _ -> f
          [] -> error (c <> ": no main")
        args n = [2 ^ (120 :: Int) | fParams mainFn == 2] <> [toInteger n]
        run d n = fmap oReturn (runMain d (fName mainFn) (args n))
    case o2ProgramMap defaultO2Options o1 of
      Left why -> pure [unit (c <> ": hc-o2 refuses the whole program: " <> why) False]
      Right (o2, loops, pcMap, inlines) -> do
        let rc = fParams mainFn == 2
            agree a b = case (a, b) of
              (Left _, Left _) -> True
              (Right x, Right y) -> x == y
              _ -> False
            -- upstream against O1: equal values; O1's range-check pointer at most upstream's
            agreeRange a b = case (a, b) of
              (Left _, Left _) -> True
              (Right (p : x), Right (q : y)) | rc -> x == y && q <= p
              (Right x, Right y) -> x == y
              _ -> False
            ns = [0 .. 40 :: Int]
            okO1 = and [agreeRange (run base n) (run o1 n) | n <- ns]
            okO2 = and [agree (run o1 n) (run o2 n) | n <- ns]
            ran = length [() | n <- ns, Right _ <- [run base n]]
            applied = length [() | LoopReport _ (Right _) <- loops]
        checked <- case chk of
          Nothing -> pure []
          Just exe -> do
            let casm = dir <> "/" <> c <> ".o2.casm.json"
                cert = dir <> "/" <> c <> ".o2.cert.json"
            BL.writeFile casm (encode (encodeDoc "hc-opt-test" o2))
            BL.writeFile cert (encode (o2CertificateJson (path <> "/o1.casm.json") casm Nothing loops inlines pcMap))
            (okAll, outAll) <- runChecker exe (path <> "/o1.casm.json") casm cert
            -- O2-INLINE has no checker rule (calls are opaque events to casm-o2): when the full
            -- output is rejected, the output with INLINE off must be accepted.
            (ok, out, inlineOff) <-
              if okAll || knownBug || null inlines
                then pure (okAll, outAll, False)
                else case o2ProgramMap defaultO2Options {o2Inline = False} o1 of
                  Left why -> pure (False, outAll <> "\nINLINE off: hc-o2 refuses: " <> why, True)
                  Right (o2', loops', pcMap', inlines') -> do
                    let casm' = dir <> "/" <> c <> ".noinline.o2.casm.json"
                        cert' = dir <> "/" <> c <> ".noinline.o2.cert.json"
                    BL.writeFile casm' (encode (encodeDoc "hc-opt-test" o2'))
                    BL.writeFile cert' (encode (o2CertificateJson (path <> "/o1.casm.json") casm' Nothing loops' inlines' pcMap'))
                    (ok', out') <- runChecker exe (path <> "/o1.casm.json") casm' cert'
                    pure (ok', outAll <> "\nINLINE off: " <> out', True)
            putStrLn ("  fuzz " <> c <> ": casm-o2 " <> (if okAll then "accepted" else "rejected") <> " the full O2 output" <> (if inlineOff then "; with O2-INLINE off " <> (if ok then "accepted" else "rejected") else ""))
            -- O1-LOOP: accepted wherever O1-RANGE has nothing to remove (no u32 in the program)
            src <- readFile (path <> "/program.cairo")
            (o1ok, o1out) <- runO1Checker exe (path <> "/base.casm.json") (path <> "/o1.casm.json")
            putStrLn ("  fuzz " <> c <> ": o1-loop " <> (if o1ok then "accepted" else "rejected") <> (if "u32" `isInfixOf` src then " (program uses u32)" else ""))
            let o1test = [unit ("fuzz " <> c <> ": hc-check o1-loop accepts O1 (no u32: O1-RANGE removes nothing)") (o1ok || error o1out) | not ("u32" `isInfixOf` src)]
            pure $ o1test <>
              [ if knownBug
                  then unit ("fuzz " <> c <> ": hc-check casm-o2 rejects the miscompiled O2 output (open hc-o2 bug)") (not ok && "does not simulate" `isInfixOf` out)
                  else unit ("fuzz " <> c <> ": hc-check casm-o2 accepts the O2 output" <> (if inlineOff then " with O2-INLINE off (INLINE is unchecked)" else "")) (ok || error out)
              ]
        putStrLn ("  fuzz " <> c <> ": " <> show applied <> " loop(s) rewritten, " <> show ran <> "/41 runs completed in the interpreter")
        let vm
              | knownBug = unit ("fuzz " <> c <> ": upstream and O1 agree, O2 differs for some n in 0..40 (open hc-o2 bug)") (okO1 && not okO2 && ran > 0)
              | otherwise = unit ("fuzz " <> c <> ": upstream, O1 and O2 CASM agree for n = 0..40") (okO1 && okO2 && ran > 0)
        pure (vm : checked)
  pure (unit "the fuzz corpus is present" (not (null cases)) : concat tests)
