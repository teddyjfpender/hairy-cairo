{-# LANGUAGE OverloadedStrings #-}

-- | The @hc-superopt@ command: CASM in (@o2-casm/v0@, in practice @hc-o2@'s output), CASM and an
-- @hc-cert/casm-superopt/v0@ certificate out, a JSON report on stdout.
--
-- > hc-superopt <in.casm.json> -o <out.casm.json> --cert <cert.json> [--check <hc-check>]
-- >             [--work <dir>] [--no-thread] [--no-fold] [--no-tail] [--no-remat] [--no-dead]
-- >             [--tail-max <n>]
--
-- With @--check@, every rewrite is applied only if @hc-check casm-so <in> <candidate> <cert>@
-- accepts the candidate (certified-or-refuse); the certificate then says @CHECKED@. Without it,
-- every candidate is applied and the certificate says @UNCHECKED@.
--
-- Exit 0 written; 2 usage or I/O error; 3 refused (nothing written).
module HairyCairo.Superopt.Driver
  ( main
  , superopt
  , SoResult (..)
  ) where

import Data.Aeson (Value (..), eitherDecodeStrict', encode, object, (.=))
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy.Char8 as BL
import Data.List (nub)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import HairyCairo.Opt.O2.Casm (CasmDoc (..), Func (..), decodeDoc, encodeDoc)
import HairyCairo.Superopt.Bound (kernelReport)
import HairyCairo.Superopt.Code
import HairyCairo.Superopt.Flow (Flow (..), analyse)
import HairyCairo.Superopt.Rewrite
import System.Directory (createDirectoryIfMissing)
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.FilePath (takeDirectory, (</>))
import System.IO (hPutStrLn, stderr)
import System.Process (readProcessWithExitCode)

data Args = Args
  { aIn :: Maybe FilePath
  , aOut :: Maybe FilePath
  , aCert :: Maybe FilePath
  , aCheck :: Maybe FilePath
  , aWork :: Maybe FilePath
  , aOpts :: Opts
  }

parse :: [String] -> Args -> Either String Args
parse [] a = Right a
parse ("-o" : f : r) a = parse r a {aOut = Just f}
parse ("--cert" : f : r) a = parse r a {aCert = Just f}
parse ("--check" : f : r) a = parse r a {aCheck = Just f}
parse ("--work" : f : r) a = parse r a {aWork = Just f}
parse ("--no-thread" : r) a = parse r a {aOpts = (aOpts a) {oThread = False}}
parse ("--no-fold" : r) a = parse r a {aOpts = (aOpts a) {oFold = False}}
parse ("--no-tail" : r) a = parse r a {aOpts = (aOpts a) {oTail = False}}
parse ("--no-remat" : r) a = parse r a {aOpts = (aOpts a) {oRemat = False}}
parse ("--no-dead" : r) a = parse r a {aOpts = (aOpts a) {oDead = False}}
parse ("--tail-max" : n : r) a = case reads n of
  [(k, "")] -> parse r a {aOpts = (aOpts a) {oTailMax = k}}
  _ -> Left ("--tail-max: " <> n)
parse (f : r) a | Nothing <- aIn a, take 1 f /= "-" = parse r a {aIn = Just f}
parse (x : _) _ = Left ("unexpected argument " <> x)

die' :: Int -> String -> IO a
die' code msg = hPutStrLn stderr ("hc-superopt: " <> msg) >> exitWith (ExitFailure code)

-- | The outcome of a run.
data SoResult = SoResult
  { srDoc :: !CasmDoc
  , srPcMap :: ![(Int, Int)]
  , srApplied :: ![(String, String, String)]
  , srRefused :: ![(String, String, String, String)]
  , srCuts :: ![(String, Int)]
  -- ^ every loop function of the input and its cut label (= old pc)
  }

-- | Rewrites until no candidate is accepted. @accept@ decides each candidate (the checker, or
-- always yes); it is given the assembled candidate and the certificate that would go with it.
superopt :: Monad m => Opts -> (CasmDoc -> Value -> m (Either String ())) -> CasmDoc -> m (Either String SoResult)
superopt opts accept doc0 = case fromDoc doc0 of
  Left e -> pure (Left e)
  Right p0 -> do
    let cuts = [ (fName (fcFunc fc), l)
               | fc <- pgFns p0
               , Right fl <- [analyse p0 fc]
               , Just it <- [Map.lookup (flCut fl) (flItems fl)]
               , l : _ <- [itLabels it] ]
    go cuts (500 :: Int) p0 [] [] Set.empty
  where
    go cuts fuel p applied refused seen
      | fuel <= 0 = finish cuts p applied refused
      | otherwise = tryAll cuts fuel p applied refused seen (candidates opts p)
    tryAll cuts _ p applied refused _ [] = finish cuts p applied refused
    tryAll cuts fuel p applied refused seen (c : cs) =
      case assemble (prune (cFunction c) (cProgram c)) of
        Left e -> tryAll cuts fuel p applied ((cRule c, cFunction c, cWhat c, e) : refused) seen cs
        Right (d, pcMap) -> do
          let key = show d
          if Set.member key seen
            then tryAll cuts fuel p applied refused seen cs
            else do
              let cert = certificate "<in>" "<out>" cuts (applied <> [(cRule c, cFunction c, cWhat c)]) pcMap False
              verdict <- accept d cert
              case verdict of
                Right () -> go cuts (fuel - 1) (prune (cFunction c) (cProgram c)) (applied <> [(cRule c, cFunction c, cWhat c)]) refused (Set.insert key seen)
                Left why -> tryAll cuts fuel p applied ((cRule c, cFunction c, cWhat c, why) : refused) (Set.insert key seen) cs
    finish cuts p applied refused = pure $ do
      (d, pcMap) <- assemble p
      pure (SoResult d pcMap applied (reverse refused) cuts)

-- | The certificate for a result: every function whose code changed, with its cut before and
-- after.
certificate :: FilePath -> FilePath -> [(String, Int)] -> [(String, String, String)] -> [(Int, Int)] -> Bool -> Value
certificate inF outF cuts applied pcMap checked =
  object
    [ "format" .= ("hc-cert/casm-superopt/v0" :: String)
    , "status" .= (if checked then "CHECKED: hc-check casm-so accepted every rewrite" else "UNCHECKED" :: String)
    , "target" .= ("off-chain (ADR 0010 path C)" :: String)
    , "inputs" .= object ["old" .= inF, "new" .= outF]
    , "assumptions" .=
        [ "the lift of Opt/Exec.lean is faithful (LIFT-1..7, 04 O2 addendum O2C.5)" :: String
        , "callers of a loop function do not rely on its ap change (it already depends on the trip count)"
        ]
    , "functions" .=
        [ object ["function" .= f, "cut_old" .= l, "cut_new" .= n, "rules" .= nub [r | (r, g, _) <- applied, g == f]]
        | (f, l) <- cuts
        , f `elem` changed
        , Just n <- [lookup l pcMap]
        ]
    , "rewrites" .= [object ["rule" .= r, "function" .= f, "what" .= w] | (r, f, w) <- applied]
    , "pc_map" .= [[a, b] | (a, b) <- pcMap]
    ]
  where
    changed = nub [f | (_, f, _) <- applied]

main :: IO ()
main = do
  argv <- getArgs
  args <- either (die' 2) pure (parse argv (Args Nothing Nothing Nothing Nothing Nothing defaultOpts))
  (input, out, certF) <- case (aIn args, aOut args, aCert args) of
    (Just i, Just o, Just c) -> pure (i, o, c)
    _ -> die' 2 "usage: hc-superopt <in.casm.json> -o <out.casm.json> --cert <cert.json> [--check <hc-check>] [--work <dir>] [--no-thread] [--no-fold] [--no-tail] [--no-remat] [--no-dead] [--tail-max <n>]"
  bytes <- BS.readFile input
  doc <- either (die' 2) pure (eitherDecodeStrict' bytes >>= decodeDoc)
  let work = maybe (takeDirectory out </> ".hc-superopt") id (aWork args)
  createDirectoryIfMissing True work
  let accept d cert = case aCheck args of
        Nothing -> pure (Right ())
        Just hc -> do
          let candF = work </> "candidate.casm.json"
              candC = work </> "candidate.cert.json"
          BL.writeFile candF (encode (encodeDoc "hc-superopt candidate" d) <> "\n")
          BL.writeFile candC (encode cert <> "\n")
          (code, _, err) <- readProcessWithExitCode hc ["casm-so", input, candF, candC] ""
          pure $ case code of
            ExitSuccess -> Right ()
            _ -> Left (takeWhile (/= '\n') (drop 0 err))
  r <- superopt (aOpts args) accept doc >>= either (die' 3 . ("refused: " <>)) pure
  let checked = maybe False (const True) (aCheck args)
      cert = certificate input out (srCuts r) (srApplied r) (srPcMap r) checked
  BL.writeFile out (encode (encodeDoc "hc-superopt (hs/hc-superopt) on hc-o2 CASM" (srDoc r)) <> "\n")
  BL.writeFile certF (encode cert <> "\n")
  -- the final output, checked once more as written
  final <- case aCheck args of
    Nothing -> pure ("not checked" :: String)
    Just hc -> do
      (code, so, err) <- readProcessWithExitCode hc ["casm-so", input, out, certF] ""
      case code of
        ExitSuccess -> pure (takeWhile (/= '\n') so)
        _ -> die' 3 ("the final output was rejected: " <> err)
  BL.putStrLn . encode $
    object
      [ "applied" .= [object ["rule" .= a, "function" .= b, "what" .= c] | (a, b, c) <- srApplied r]
      , "refused" .= length (srRefused r)
      , "refusals" .= [object ["rule" .= a, "function" .= b, "what" .= c, "reason" .= e] | (a, b, c, e) <- take 40 (srRefused r)]
      , "checker" .= final
      , "kernels_before" .= kernelReport doc
      , "kernels_after" .= kernelReport (srDoc r)
      , "certificate" .= certF
      ]
