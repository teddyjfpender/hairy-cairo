{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Certified-or-refuse (hc-o2's gate, 'gatedO2'), against the real checker (@HC_CHECK@).
--
-- * Forced reject: every candidate whose code differs from upstream's gets one immediate of the
--   loop function changed (a miscompile the gate has never seen). The checker rejects it under
--   every option set, so the gate must emit upstream's CASM word for word and list the function
--   as rejected.
-- * Fallback: on u128_checked and div12289 the full rewrite (with O2-INLINE, which casm-o2 has no
--   rule for) is rejected; the gate must keep the loop rewrite under the weaker "local" option
--   set, and the emitted program must be accepted when checked again from the written files.
-- * Refusal: a checker that rejects everything (even upstream's own CASM) makes the gate refuse.
-- * Every fixture's emitted output is accepted by the checker and keeps CasmVm's results.
module Gate
  ( gateTests
  ) where

import CasmVm (Outcome (..), runMain)
import Control.Monad (forM)
import Data.Aeson (Value (..), eitherDecodeStrict', encode)
import qualified Data.Aeson.KeyMap as KeyMap
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as BL
import HairyCairo.Opt.O2.Casm
import HairyCairo.Opt.O2.Driver (GateResult (..), gatedO2, hcCheckFn)
import HairyCairo.Opt.O2.Loop (defaultO2Options)
import O2Check (tmpDir)
import System.Environment (lookupEnv)
import TestKit (Test, unit)

loadDoc :: FilePath -> IO CasmDoc
loadDoc f = either error id . (\b -> eitherDecodeStrict' b >>= decodeDoc) <$> BS.readFile f

-- | Changes the first immediate operand inside the named function by one (only in a candidate
-- that differs from @orig@, so upstream's own code is never corrupted).
corrupt :: CasmDoc -> String -> CasmDoc -> CasmDoc
corrupt orig name d
  | d == orig = d
  | otherwise = case [f | f <- docFunctions d, fName f == name] of
      [] -> d
      f : _ ->
        let pcs = scanl (+) 0 (map instrSize (docInstrs d))
            later = [fEntry g | g <- docFunctions d, fEntry g > fEntry f]
            hi = if null later then last pcs else minimum later
            inside pc = fEntry f <= pc && pc < hi
            go _ [] = []
            go done ((pc, i) : rest)
              | not done, inside pc, Just i' <- bump i = i' : go True rest
              | otherwise = i : go done rest
         in d {docInstrs = go False (zip pcs (docInstrs d))}
  where
    bump i = case iBody i of
      BAssert c (RBin op a (DImm k)) -> Just i {iBody = BAssert c (RBin op a (DImm (k + 1)))}
      BAssert c (RImm k) -> Just i {iBody = BAssert c (RImm (k + 1))}
      _ -> Nothing

gateTests :: IO [Test]
gateTests =
  lookupEnv "HC_CHECK" >>= \case
    Nothing -> [unit "PENDING: HC_CHECK is not set; the hc-o2 gate is not run" True] <$ putStrLn "PENDING: HC_CHECK unset"
    Just chk -> do
      dir <- (<> "/gate") <$> tmpDir
      let check = hcCheckFn chk
          fixture w = "test/fixtures/" <> w <> ".o1.casm.json"
      -- forced reject
      let w0 = "felt_loop"
          fn0 = "felt_loop::felt_loop::main[91-159]"
      old0 <- loadDoc (fixture w0)
      r0 <- gatedO2 check (dir <> "/forced") (fixture w0) (dir <> "/forced.casm.json") Nothing (corrupt old0 fn0) defaultO2Options old0
      let forced = case r0 of
            Left why -> error ("gate refused instead of falling back: " <> why)
            Right g -> grDoc g == old0 && null (grAccepted g) && map fst (grRejected g) == [fn0]
      -- refusal
      r1 <- gatedO2 (\_ _ _ -> pure (False, "rejected: test checker")) (dir <> "/refuse") (fixture w0) (dir <> "/refuse.casm.json") Nothing id defaultO2Options old0
      let refused = either (const True) (const False) r1
      -- fallback and every fixture accepted
      rows <- forM [("felt_loop", "felt_loop::felt_loop::main", False), ("fib", "fib::fib::main", True), ("recurrence", "recurrence::recurrence::main", True), ("u128_checked", "u128_checked::u128_checked::main", True), ("div12289", "div12289::div12289::main", True), ("two_acc", "two_acc::two_acc::main", False), ("acc_mul2", "acc_mul2::acc_mul2::main", False)] $ \(w, mainName, rc) -> do
        old <- loadDoc (fixture w)
        r <- gatedO2 check (dir <> "/" <> w) (fixture w) (dir <> "/" <> w <> ".casm.json") Nothing id defaultO2Options old
        case r of
          Left why -> pure [unit ("gate on " <> w <> " emits an accepted program") (error why :: Bool)]
          Right g -> do
            let casm = dir <> "/" <> w <> ".casm.json"
                cert = dir <> "/" <> w <> ".cert.json"
            BL.writeFile casm (encode (encodeDoc "hc-opt-test gate" (grDoc g)))
            BL.writeFile cert (encode (grCert g))
            (ok, msg) <- check (fixture w) casm cert
            let options = case grCert g of
                  Object m | Just (Object gt) <- KeyMap.lookup "gate" m, Just (Array a) <- KeyMap.lookup "accepted" gt -> show a
                  _ -> ""
                out d n = fmap oReturn (runMain d mainName ([2 ^ (120 :: Int) | rc] <> [n]))
                agree = and [out (grDoc g) n == out old n && either (const False) (const True) (out old n) | n <- [0 .. 30]]
            pure $
              [ unit ("gate on " <> w <> ": the written output is accepted by hc-check casm-o2") (ok || error msg)
              , unit ("gate on " <> w <> ": every loop function rewritten (none dropped)") (not (null (grAccepted g)) && null (grRejected g) || error (show (grRejected g)))
              , unit ("gate on " <> w <> ": CasmVm results kept for n in 0..30") agree
              ]
                <> [ unit ("gate on " <> w <> ": full rewrite rejected, the local option set kept") (("\"local\"" :: String) `isIn` options || error options)
                   | w `elem` ["u128_checked", "div12289"]
                   ]
      pure $
        [ unit "gate: a forced miscompile is rejected and the function stays upstream's word for word" forced
        , unit "gate: a checker that rejects everything makes hc-o2 refuse (nothing emitted)" refused
        ]
          <> concat rows
  where
    isIn needle hay = any (\k -> take (length needle) (drop k hay) == needle) [0 .. length hay]
