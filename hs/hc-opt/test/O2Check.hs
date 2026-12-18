{-# LANGUAGE LambdaCase #-}

-- | The O2 checker rule (@hc-check casm-o2@, the Lean checker's Opt modules) against hc-o2's output.
--
-- * Every fixture's O2 output, under every option set, must be accepted.
-- * Review 3's counterexamples, as the pre-fix hc-o2 (80d880a) rewrote them, must be rejected
--   (test/fixtures/review3-prefix/).
-- * Mutation: every single-instruction mutant of a rewritten loop function (a cell offset moved
--   by one, an immediate changed, @+@ and @*@ swapped) is either rejected by the checker or
--   returns what upstream's CASM returns for every n in 0..30 in the test interpreter. An
--   accepted mutant that differs would be a soundness bug in the checker.
--
-- The checker is reached only through the executable named by @HC_CHECK@ (as in hc-cert's
-- tests); without it these tests are PENDING.
module O2Check
  ( o2CheckTests
  , o1CheckTests
  , runChecker
  , runO1Checker
  , tmpDir
  ) where

import CasmVm (Outcome (..), runMain)
import Control.Monad (forM)
import Data.Aeson (eitherDecodeStrict', encode)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as BL
import HairyCairo.Opt.O2.Casm
import HairyCairo.Opt.O2.Certificate (o2CertificateJson)
import HairyCairo.Opt.O2.Loop (InlineReport, LoopReport (..), O2Options (..), defaultO2Options, o2ProgramMap)
import System.Directory (createDirectoryIfMissing, getTemporaryDirectory)
import System.Environment (lookupEnv)
import System.Exit (ExitCode (..))
import System.Process (readProcessWithExitCode)
import TestKit (Test, unit)

-- | A scratch directory for the files the checker reads.
tmpDir :: IO FilePath
tmpDir = do
  t <- getTemporaryDirectory
  let d = t <> "/hc-opt-test-o2check"
  createDirectoryIfMissing True d
  pure d

-- | Runs @hc-check casm-o2 old new cert@ on files; @(accepted, output)@.
runChecker :: FilePath -> FilePath -> FilePath -> FilePath -> IO (Bool, String)
runChecker chk old new cert = do
  (code, out, err) <- readProcessWithExitCode chk ["casm-o2", old, new, cert] ""
  pure (code == ExitSuccess, out <> err)

-- | Runs @hc-check o1-loop base o1@; @(accepted, output)@.
runO1Checker :: FilePath -> FilePath -> FilePath -> IO (Bool, String)
runO1Checker chk base o1 = do
  (code, out, err) <- readProcessWithExitCode chk ["o1-loop", base, o1] ""
  pure (code == ExitSuccess, out <> err)

loadDoc :: FilePath -> IO CasmDoc
loadDoc f = either error id . (\b -> eitherDecodeStrict' b >>= decodeDoc) <$> BS.readFile f

-- | Writes an O2 run's CASM and certificate; returns their paths.
writeRun :: FilePath -> String -> FilePath -> CasmDoc -> [LoopReport] -> [InlineReport] -> [(Int, Int)] -> IO (FilePath, FilePath)
writeRun dir tag oldPath new loops inlines pcMap = do
  let casm = dir <> "/" <> tag <> ".o2.casm.json"
      cert = dir <> "/" <> tag <> ".o2.cert.json"
  BL.writeFile casm (encode (encodeDoc "hc-opt-test" new))
  BL.writeFile cert (encode (o2CertificateJson oldPath casm Nothing loops inlines pcMap))
  pure (casm, cert)

fixtures :: [(String, String, Bool)]
fixtures =
  [ ("felt_loop", "felt_loop::felt_loop::main", False)
  , ("fib", "fib::fib::main", True)
  , ("recurrence", "recurrence::recurrence::main", True)
  , ("u128_checked", "u128_checked::u128_checked::main", True)
  , ("div12289", "div12289::div12289::main", True)
  , ("two_acc", "two_acc::two_acc::main", False)
  , ("acc_mul2", "acc_mul2::acc_mul2::main", False)
  ]

-- | The fixtures where hc-o2 inlines a loop callee (O2-INLINE). casm-o2 has no rule for it (the
-- call is an opaque event in the old loop and absent from the new one), so there the full output
-- is rejected and the option sets are checked with INLINE off. When the checker learns INLINE,
-- the "rejects" test below fails and this list should empty.
inlineUnchecked :: [String]
inlineUnchecked = ["u128_checked", "div12289"]

-- | Every option set has O2-INLINE off (see 'inlineUnchecked'); "all" is every other rewrite.
optionSets :: [(String, O2Options)]
optionSets =
  [ ("all", noInline)
  , ("no-iv", noInline {o2InductionVar = False})
  , ("no-const", noInline {o2ConstFold = False})
  , ("no-copies", noInline {o2Copies = False})
  , ("no-rotate", noInline {o2Rotate = False})
  ]
  where
    noInline = defaultO2Options {o2Inline = False}

o2CheckTests :: IO [Test]
o2CheckTests =
  lookupEnv "HC_CHECK" >>= \case
    Nothing -> [unit "PENDING: HC_CHECK is not set; the casm-o2 checker rule is not run" True] <$ putStrLn "PENDING: HC_CHECK unset"
    Just chk -> do
      dir <- tmpDir
      accepts <- fmap concat . forM fixtures $ \(w, _, _) -> do
        let oldPath = "test/fixtures/" <> w <> ".o1.casm.json"
        old <- loadDoc oldPath
        forM optionSets $ \(label, opts) -> do
          let (new, loops, pcMap, inlines) = either error id (o2ProgramMap opts old)
          (casm, cert) <- writeRun dir (w <> "." <> label) oldPath new loops inlines pcMap
          (ok, out) <- runChecker chk oldPath casm cert
          pure (unit ("hc-check casm-o2 accepts O2 (" <> label <> ") on " <> w) (ok || error out))
      full <- forM fixtures $ \(w, _, _) -> do
        let oldPath = "test/fixtures/" <> w <> ".o1.casm.json"
        old <- loadDoc oldPath
        let (new, loops, pcMap, inlines) = either error id (o2ProgramMap defaultO2Options old)
        (casm, cert) <- writeRun dir (w <> ".full") oldPath new loops inlines pcMap
        (ok, out) <- runChecker chk oldPath casm cert
        pure $
          if w `elem` inlineUnchecked
            then unit ("hc-check casm-o2 rejects O2 with O2-INLINE on " <> w <> " (INLINE unchecked)") (not ok && not (null inlines) && "does not simulate" `isIn` out)
            else unit ("hc-check casm-o2 accepts the full O2 (every rewrite) on " <> w) (ok || error out)
      rejects <- forM ["two_acc", "acc_mul2"] $ \w -> do
        let pre = "test/fixtures/review3-prefix/" <> w
        (ok, out) <- runChecker chk ("test/fixtures/" <> w <> ".o1.casm.json") (pre <> ".o2.casm.json") (pre <> ".o2.cert.json")
        pure (unit ("hc-check casm-o2 rejects the pre-fix affine miscompile of " <> w <> " (review 3)") (not ok && "does not simulate" `isIn` out))
      mutants <- forM fixtures $ \(w, mainName, rc) -> mutationTest chk dir w mainName rc
      pure (accepts <> full <> rejects <> mutants)

isIn :: String -> String -> Bool
isIn needle hay = any (\k -> take (length needle) (drop k hay) == needle) [0 .. length hay - length needle]

-- | Single-instruction mutants of the rewritten function(s).
mutations :: Instr -> [Instr]
mutations i = [i {iBody = b} | b <- bodyMuts (iBody i), b /= iBody i]
  where
    cellM (Cell r o) = [Cell r (o - 1), Cell r (o + 1)]
    doiM = \case DCell c -> map DCell (cellM c); DImm v -> [DImm (v + 1)]
    resM = \case
      RCell c -> map RCell (cellM c)
      RDD c k -> [RDD c' k | c' <- cellM c]
      RImm v -> [RImm (v + 1)]
      RBin op a b -> [RBin op a' b | a' <- cellM a] <> [RBin op a b' | b' <- doiM b] <> [RBin (flipOp op) a b]
    flipOp OAdd = OMul
    flipOp OMul = OAdd
    bodyMuts = \case
      BAssert a r -> [BAssert a' r | a' <- cellM a] <> [BAssert a r' | r' <- resM r]
      BJnz t c -> [BJnz t c' | c' <- cellM c]
      b -> [b]

mutationTest :: FilePath -> FilePath -> String -> String -> Bool -> IO Test
mutationTest chk dir w mainName rc = do
  let oldPath = "test/fixtures/" <> w <> ".o1.casm.json"
  old <- loadDoc oldPath
  let (new, loops, pcMap, inlines) = either error id (o2ProgramMap defaultO2Options {o2Inline = False} old)
      rewritten = [lrFunction l | l@(LoopReport _ (Right _)) <- loops]
      pcs = scanl (+) 0 (map instrSize (docInstrs new))
      ranges = [(fEntry f, end) | f <- docFunctions new, fName f `elem` rewritten, let end = minimum (last pcs : [fEntry g | g <- docFunctions new, fEntry g > fEntry f])]
      inRange pc = any (\(a, b) -> pc >= a && pc < b) ranges
      targets = [(k, i) | (k, (pc, i)) <- zip [0 :: Int ..] (zip pcs (docInstrs new)), inRange pc]
      args n = [2 ^ (120 :: Int) | rc] <> [toInteger n]
      ref n = fmap oReturn (runMain old mainName (args n))
  results <- fmap concat . forM targets $ \(k, i) -> forM (zip [0 :: Int ..] (mutations i)) $ \(m, i') -> do
    let mutant = new {docInstrs = take k (docInstrs new) <> [i'] <> drop (k + 1) (docInstrs new)}
    (casm, cert) <- writeRun dir (w <> ".mut") oldPath mutant loops inlines pcMap
    (ok, _) <- runChecker chk oldPath casm cert
    let agrees = and [fmap oReturn (runMain mutant mainName (args n)) == ref n | n <- [0 .. 30 :: Int]]
    pure (k, m, ok, agrees)
  let accepted = [r | r@(_, _, True, _) <- results]
      unsound = [(k, m) | (k, m, True, False) <- accepted]
  putStrLn ("  " <> w <> ": " <> show (length results) <> " mutants, " <> show (length accepted) <> " accepted (all equivalent on n = 0..30: " <> show (null unsound) <> ")")
  pure (unit ("no accepted mutant of O2 " <> w <> " changes a result (checker soundness)") (null unsound && not (null results)))

-- | O1-LOOP through upstream's lowering (@hc-check o1-loop@, test/fixtures/o1loop: upstream's
-- CASM for the original Sierra and for O1's Sierra with @--range off@ and @--range on@):
--
-- * with @--range off@, every workload's loop is accepted against its tail-recursive original;
-- * with @--range on@, felt_loop and fib (no range check removed) are accepted, recurrence and
--   u128_checked are rejected: O1-RANGE is not checked (its removed checks change the events);
-- * mutation: no accepted single-instruction mutant of the O1 loop function changes a result.
o1CheckTests :: IO [Test]
o1CheckTests =
  lookupEnv "HC_CHECK" >>= \case
    Nothing -> pure [unit "PENDING: HC_CHECK is not set; the o1-loop checker rule is not run" True]
    Just chk -> do
      dir <- tmpDir
      let ws = [("felt_loop", "felt_loop::felt_loop::main", False, True), ("fib", "fib::fib::main", True, True), ("recurrence", "recurrence::recurrence::main", True, False), ("u128_checked", "u128_checked::u128_checked::main", True, False)]
          fx w v = "test/fixtures/o1loop/" <> w <> "." <> v <> ".casm.json"
      verdicts <- fmap concat . forM ws $ \(w, _, _, onOk) -> do
        (offOk, offOut) <- runO1Checker chk (fx w "base") (fx w "o1off")
        (onAcc, onOut) <- runO1Checker chk (fx w "base") (fx w "o1on")
        pure
          [ unit ("hc-check o1-loop accepts O1 (--range off) on " <> w) (offOk || error offOut)
          , unit ("hc-check o1-loop " <> (if onOk then "accepts" else "rejects (O1-RANGE unchecked)") <> " O1 (--range on) on " <> w) (onAcc == onOk || error onOut)
          ]
      muts <- forM ws $ \(w, mainName, rc, _) -> do
        base <- loadDoc (fx w "base")
        o1 <- loadDoc (fx w "o1off")
        let pcs = scanl (+) 0 (map instrSize (docInstrs o1))
            loopFns = [f | f <- docFunctions o1, '[' `elem` fName f]
            ranges = [(fEntry f, minimum (last pcs : [fEntry g | g <- docFunctions o1, fEntry g > fEntry f])) | f <- loopFns]
            inRange pc = any (\(a, b) -> pc >= a && pc < b) ranges
            targets = [(k, i) | (k, (pc, i)) <- zip [0 :: Int ..] (zip pcs (docInstrs o1)), inRange pc]
            args n = [2 ^ (120 :: Int) | rc] <> [toInteger n]
            -- O1-RANGE is off, so even the range-check pointer must agree
            ref n = fmap oReturn (runMain base mainName (args n))
        results <- fmap concat . forM targets $ \(k, i) -> forM (mutations i) $ \i' -> do
          let mutant = o1 {docInstrs = take k (docInstrs o1) <> [i'] <> drop (k + 1) (docInstrs o1)}
              path = dir <> "/" <> w <> ".o1mut.casm.json"
          BL.writeFile path (encode (encodeDoc "hc-opt-test" mutant))
          (ok, _) <- runO1Checker chk (fx w "base") path
          pure (ok, and [fmap oReturn (runMain mutant mainName (args n)) == ref n | n <- [0 .. 30 :: Int]])
        let accepted = [a | (True, a) <- results]
        putStrLn ("  o1-loop " <> w <> ": " <> show (length results) <> " mutants, " <> show (length accepted) <> " accepted (all equivalent on n = 0..30: " <> show (and accepted) <> ")")
        pure (unit ("no accepted mutant of O1 " <> w <> " changes a result (o1-loop soundness)") (and accepted && not (null results)))
      pure (verdicts <> muts)
