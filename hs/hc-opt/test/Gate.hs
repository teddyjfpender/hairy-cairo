{-# LANGUAGE LambdaCase #-}

-- | Every set of rewrites that the rule @o2@ offers, against the real checker (@HC_CHECK@).
--
-- For each fixture the engine takes the first set that the checker accepts. That output has to keep
-- the results of upstream's CASM in the test interpreter. On u128_checked and div12289 the full set
-- uses inlining, for which @casm-o2@ has no rule, so it is refused and the next one is taken.
-- @tools/check_engine.py@ tests the search itself with a wrong rule and with a checker that refuses.
module Gate
  ( gateTests
  ) where

import CasmVm (Outcome (..), runMain)
import Control.Monad (forM)
import Data.Aeson (eitherDecodeStrict', encode)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as BL
import qualified Data.Map.Strict as Map
import HairyCairo.Opt.O2.Casm
import HairyCairo.Opt.Rules
import HairyCairo.Opt.Source (Gas (..))
import HairyCairo.Sierra.Program (Names (..), Program (..))
import O2Check (runChecker, tmpDir)
import System.Environment (lookupEnv)
import TestKit (Test, unit)

-- | The variants up to the first accepted one, which is last.
firstAccepted :: (String -> IO (Maybe a)) -> [String] -> IO (Maybe (String, a))
firstAccepted try = \case
  [] -> pure Nothing
  v : vs -> try v >>= maybe (firstAccepted try vs) (pure . Just . (,) v)

gateTests :: IO [Test]
gateTests =
  lookupEnv "HC_CHECK" >>= \case
    Nothing -> [unit "PENDING: HC_CHECK is not set; the variants of o2 are not checked" True] <$ putStrLn "PENDING: HC_CHECK unset"
    Just chk -> do
      dir <- tmpDir
      rows <- forM [("felt_loop", False), ("fib", True), ("recurrence", True), ("u128_checked", True), ("div12289", True), ("two_acc", False), ("acc_mul2", False)] $ \(w, rc) -> do
        let source = "test/fixtures/" <> w <> ".o1.casm.json"
            (casm, cert) = (dir <> "/gate-" <> w <> ".casm.json", dir <> "/gate-" <> w <> ".cert.json")
            mainName = w <> "::" <> w <> "::main"
        raw <- either error id . eitherDecodeStrict' <$> BS.readFile source
        old <- either error pure (decodeDoc raw)
        o2 <- maybe (error "no rule o2") pure (find "o2")
        -- The fixtures have no Sierra. It only tells o2 the types of parameters.
        let input = Input (Program [] [] mempty [] (Names mempty mempty mempty mempty mempty)) (Just (raw, old)) Nothing Unmeasured Nothing False
            sites = either error id (ruleOffer o2 input Map.empty)
            try s v = case ruleMake o2 input (Map.singleton (siteName s) v) of
              Left _ -> pure Nothing
              Right made -> do
                BL.writeFile casm (encode (madeProgram made))
                BL.writeFile cert (encode (madeWitness made))
                (ok, _) <- runChecker chk source casm cert
                pure (if ok then Just (madeProgram made) else Nothing)
        results <- forM sites $ \s -> firstAccepted (try s) (siteVariants s)
        let out d n = fmap oReturn (runMain d mainName ([2 ^ (120 :: Int) | rc] <> [n]))
            agree new = and [out d n == out old n && either (const False) (const True) (out old n) | Right d <- [decodeDoc new], n <- [0 .. 30]]
        pure $
          [ unit ("o2 on " <> w <> " offers a site") (not (null sites))
          , unit ("o2 on " <> w <> ": the checker accepts a variant for every site") (all (maybe False (const True)) results)
          , unit ("o2 on " <> w <> ": the test interpreter gives the same results for n in 0..30") (and [agree d | Just (_, d) <- results])
          ]
            <> [ unit ("o2 on " <> w <> ": the full set is refused and the next one accepted") (or [v /= "" | Just (v, _) <- results])
               | w `elem` ["u128_checked", "div12289"]
               ]
      pure (concat rows)
