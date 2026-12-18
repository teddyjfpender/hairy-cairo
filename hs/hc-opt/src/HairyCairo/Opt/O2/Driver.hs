{-# LANGUAGE OverloadedStrings #-}

-- | The @hc-o2@ command: @o2-casm/v0@ JSON in (upstream's CASM for O1's Sierra), O2 CASM JSON and
-- an @hc-cert/casm-o2/v0@ certificate out, a JSON report on stdout.
--
-- > hc-o2 <in.casm.json> -o <out.casm.json> --cert <cert.json> [--sierra <program.sierra.json>]
-- >       (--checker <hc-check> | --unchecked)
-- >       [--no-rotate] [--no-copies] [--no-iv] [--no-const] [--no-exit-dup] [--no-bound] [--no-inline] [--no-loops] [--no-mid-copies] [--no-ptr] [--range | --no-range] [--no-dead-ret] [--skip <function>]... [--v1 <in-v1.json> <out-v1.json>]
--
-- __Certified or refused__ (Hairy lesson L6). With a checker (@--checker@, else the @HC_CHECK@
-- environment variable) hc-o2 emits only output @hc-check casm-o2@ accepts: it checks the whole
-- rewrite; if that is rejected it checks every touched function alone (every other function kept
-- word for word); a function rejected alone is retried under weaker option sets ('fallbacks':
-- program-level rewrites off first, then the loop rewrites one group at a time) and keeps the
-- strongest one the checker accepts. The functions kept are checked together, and functions
-- are dropped (last first) until the checker accepts. A function no option set gets accepted
-- stays word for word upstream's. The program with no function rewritten is upstream's CASM itself;
-- if even that is rejected nothing is written (exit 3). Without a checker hc-o2 refuses to run
-- unless @--unchecked@ asks for the raw rewrite (ablations, tests), and then the report and the
-- certificate say UNCHECKED.
--
-- O2-RANGE is off unless @--range@ is given: it assumes the entry's caller passes a value of the
-- declared type (review 4, finding 4); @--no-range@ is kept as a no-op for old command lines.
--
-- Exit 0 written; 2 usage or I/O error; 3 refused (nothing written).
module HairyCairo.Opt.O2.Driver
  ( main
  , CheckFn
  , GateResult (..)
  , gatedO2
  , hcCheckFn
  , touchedFunctions
  ) where

import Control.Monad (foldM, forM, unless)
import Data.Aeson (Value (..), eitherDecodeStrict', encode, object, (.=))
import qualified Data.Aeson.Key as Key
import qualified Data.Aeson.KeyMap as KeyMap
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy.Char8 as BL
import Data.List (nub)
import qualified Data.Map.Strict as Map
import Data.Maybe (isJust, maybeToList)
import Data.Scientific (toBoundedInteger)
import qualified Data.Set as Set
import qualified Data.Text as T
import qualified Data.Vector as V
import HairyCairo.Core.Output (writeArtifacts)
import HairyCairo.Opt.O2.Checked (verdict, withScratch)
import HairyCairo.Opt.O2.Casm (CasmDoc (..), decodeDoc, encodeDoc, instrSize)
import HairyCairo.Opt.O2.Certificate (o2CertificateJson, remapV1)
import HairyCairo.Opt.O2.Loop
import System.Directory (createDirectoryIfMissing, getTemporaryDirectory)
import System.Environment (getArgs, lookupEnv)
import System.Exit (ExitCode (..), exitWith)
import System.IO (hPutStrLn, stderr)
import System.Process (readProcessWithExitCode)

data Args = Args
  { aIn :: Maybe FilePath
  , aOut :: Maybe FilePath
  , aCert :: Maybe FilePath
  , aSierra :: Maybe FilePath
  , aOpts :: O2Options
  , aV1 :: Maybe (FilePath, FilePath)
  , aChecker :: Maybe FilePath
  , aUnchecked :: Bool
  }

parse :: [String] -> Args -> Either String Args
parse [] a = Right a
parse ("-o" : f : r) a = parse r a {aOut = Just f}
parse ("--cert" : f : r) a = parse r a {aCert = Just f}
parse ("--sierra" : f : r) a = parse r a {aSierra = Just f}
parse ("--v1" : i : o : r) a = parse r a {aV1 = Just (i, o)}
parse ("--checker" : f : r) a = parse r a {aChecker = Just f}
parse ("--unchecked" : r) a = parse r a {aUnchecked = True}
parse ("--no-rotate" : r) a = parse r a {aOpts = (aOpts a) {o2Rotate = False}}
parse ("--no-copies" : r) a = parse r a {aOpts = (aOpts a) {o2Copies = False}}
parse ("--no-iv" : r) a = parse r a {aOpts = (aOpts a) {o2InductionVar = False}}
parse ("--no-const" : r) a = parse r a {aOpts = (aOpts a) {o2ConstFold = False}}
parse ("--no-exit-dup" : r) a = parse r a {aOpts = (aOpts a) {o2ExitDup = False}}
parse ("--no-bound" : r) a = parse r a {aOpts = (aOpts a) {o2Bound = False}}
parse ("--no-inline" : r) a = parse r a {aOpts = (aOpts a) {o2Inline = False}}
parse ("--no-loops" : r) a = parse r a {aOpts = (aOpts a) {o2Loops = False}}
parse ("--no-mid-copies" : r) a = parse r a {aOpts = (aOpts a) {o2MidCopies = False}}
parse ("--no-ptr" : r) a = parse r a {aOpts = (aOpts a) {o2Ptr = False}}
parse ("--no-range" : r) a = parse r a {aOpts = (aOpts a) {o2Range = False}}
parse ("--range" : r) a = parse r a {aOpts = (aOpts a) {o2Range = True}}
parse ("--no-dead-ret" : r) a = parse r a {aOpts = (aOpts a) {o2DeadRet = False}}
parse ("--skip" : f : r) a = parse r a {aOpts = (aOpts a) {o2Skip = Set.insert f (o2Skip (aOpts a))}}
parse (f : r) a | Nothing <- aIn a, take 1 f /= "-" = parse r a {aIn = Just f}
parse (x : _) _ = Left ("unexpected argument " <> x)

-- | Each Sierra function's parameter types, as generic type ids (@u32@, @RangeCheck@, ...).
paramTypes :: Value -> Either String (Map.Map String [String])
paramTypes v = do
  decls <- arr "type_declarations" v
  tys <- fmap Map.fromList . mapM (\d -> (,) <$> (at ["id", "id"] d >>= num) <*> (at ["long_id", "generic_id"] d >>= str)) $ decls
  funcs <- arr "funcs" v
  fmap Map.fromList . forM funcs $ \fn -> do
    name <- at ["id", "debug_name"] fn >>= str
    ps <- arr "params" fn
    ids <- mapM (\x -> at ["ty", "id"] x >>= num) ps
    pure (name, [Map.findWithDefault "?" i tys | i <- ids])
  where
    at ks x = foldM (\o k -> case o of Object m -> maybe (Left ("missing " <> k)) Right (KeyMap.lookup (Key.fromString k) m); _ -> Left "object expected") x ks
    arr k x = at [k] x >>= \case Array a -> Right (V.toList a); _ -> Left (k <> " is not a list")
    str = \case String t -> Right (T.unpack t); _ -> Left "string expected"
    num = \case Number n -> maybe (Left "id expected") Right (toBoundedInteger n :: Maybe Int); _ -> Left "number expected"

die' :: Int -> String -> IO a
die' code msg = hPutStrLn stderr ("hc-o2: " <> msg) >> exitWith (ExitFailure code)

-- * The gate

-- | A checker: @old casm, new casm, certificate -> (accepted, output)@.
type CheckFn = FilePath -> FilePath -> FilePath -> IO (Bool, String)

-- | @hc-check casm-o2 old new cert@ through the executable at the given path.
hcCheckFn :: FilePath -> CheckFn
hcCheckFn chk old new cert = do
  (code, out, err) <- readProcessWithExitCode chk ["casm-o2", old, new, cert] ""
  pure (verdict cert "casm-o2" code out err)

-- | Every function a rewrite changed: loop functions rewritten, callers of an inlined or
-- range-dropped site, and both ends of a dropped return.
touchedFunctions :: [LoopReport] -> [InlineReport] -> [String]
touchedFunctions loops inlines =
  nub ([lrFunction l | l@(LoopReport _ (Right _)) <- loops] <> concatMap ends inlines)
  where
    ends r = irCaller r : [irCallee r | irKind r == "dead-return"]

-- | What the gate emits: only output the checker accepted.
data GateResult = GateResult
  { grDoc :: !CasmDoc
  , grLoops :: ![LoopReport]
  , grPcMap :: ![(Int, Int)]
  , grInlines :: ![InlineReport]
  , grCert :: !Value
  -- ^ the certificate of the emitted program, with the gate's record
  , grAccepted :: ![String]
  -- ^ functions whose rewrite is in the output (accepted by the checker)
  , grRejected :: ![(String, String)]
  -- ^ functions whose rewrite the checker rejected (kept upstream's), with the checker's reason
  , grVerdict :: !String
  -- ^ the checker's output on the emitted program
  }

type Candidate = (CasmDoc, [LoopReport], [(Int, Int)], [InlineReport])

-- | Runs O2 under the checker. @work@ holds the candidates the checker reads; @input@ is the path
-- of @doc@ (the certificate names it); @out@ the path the result will be written to; @mutate@
-- is applied to every candidate before it is checked and emitted (the identity in hc-o2; the
-- forced-reject test corrupts a function with it). @Left@: nothing may be written.
gatedO2 ::
  CheckFn -> FilePath -> FilePath -> FilePath -> Maybe FilePath -> (CasmDoc -> CasmDoc) -> O2Options -> CasmDoc -> IO (Either String GateResult)
gatedO2 check work input out sierra mutate opts doc = do
  createDirectoryIfMissing True work
  case o2ProgramMap opts doc of
    Left why -> pure (Left ("refused: " <> why))
    Right full@(_, loops0, _, inlines0) -> do
      let cands = touchedFunctions loops0 inlines0
      first <- candidate full
      case first of
        Right ok -> pure (Right (finish ok [(f, "full" :: String) | f <- cands] []))
        Left _ -> do
          -- each touched function alone, every other one skipped
          alone <- forM cands $ \f -> (,) f <$> ladder cands f (("full", opts) : fallbacks opts) []
          combine
            cands
            (Map.fromList [(f, lo) | (f, Right lo) <- alone])
            [f | (f, Right _) <- alone]
            [(f, why) | (f, Left why) <- alone]
  where
    candidate :: Candidate -> IO (Either String (Candidate, String))
    candidate (d, loops, pcMap, inlines) = do
      let d' = mutate d
          body = encode (encodeDoc "hc-o2 candidate" d') <> "\n"
          proof casm = encode (o2CertificateJson input casm sierra loops inlines pcMap) <> "\n"
      withScratch work body $ \casm -> withScratch work (proof casm) $ \cert -> do
        (ok, msg) <- check input casm cert
        pure $ if ok then Right ((d', loops, pcMap, inlines), msg) else Left (lastLine msg)
    -- the first option set under which the checker accepts function f alone
    ladder _ _ [] whys = pure (Left (unwords (reverse whys)))
    ladder cands f ((label, o) : rest) whys =
      case o2ProgramMap opts {o2Skip = Set.fromList (filter (/= f) cands) <> o2Skip opts, o2Override = Map.singleton f o} doc of
        Left why -> ladder cands f rest (("[" <> label <> "] refused: " <> why) : whys)
        Right r@(_, loops, _, inlines)
          -- an option set that leaves f untouched is not an accepted rewrite of f
          | f `notElem` touchedFunctions loops inlines -> ladder cands f rest (("[" <> label <> "] nothing rewritten") : whys)
          | otherwise -> do
              v <- candidate r
              case v of
                Right _ -> pure (Right (label, o))
                Left why -> ladder cands f rest (("[" <> label <> "] " <> why) : whys)
    -- keeps the accepted set if the checker accepts it together; else drops functions, last first
    combine cands over accepted rejected = go accepted []
      where
        skipOf keep = Set.fromList (filter (`notElem` keep) cands) <> o2Skip opts
        go keep dropped = do
          v <- case o2ProgramMap opts {o2Skip = skipOf keep, o2Override = Map.map snd (Map.filterWithKey (\k _ -> k `elem` keep) over)} doc of
            Left why -> pure (Left why)
            Right r -> candidate r
          case v of
            Right ok -> pure (Right (finish ok [(f, maybe "full" fst (Map.lookup f over)) | f <- keep] (rejected <> dropped)))
            Left why
              | null keep -> pure (Left ("refused: the checker rejects even the unrewritten program: " <> why))
              | otherwise -> go (init keep) (dropped <> [(last keep, "rejected in combination: " <> why)])
    finish ((d, loops, pcMap, inlines), msg) keep rejected =
      let gate =
            object
              [ "mode" .= ("certified-or-refuse" :: String)
              , "checker" .= ("hc-check casm-o2" :: String)
              , "verdict" .= ("accepted" :: String)
              , "checker_output" .= msg
              , "accepted" .= [object ["function" .= f, "options" .= l] | (f, l) <- keep]
              , "rejected" .= [object ["function" .= f, "reason" .= why] | (f, why) <- rejected]
              ]
       in GateResult d loops pcMap inlines (withGate gate (o2CertificateJson input out sierra loops inlines pcMap)) (map fst keep) rejected msg
    lastLine m = case reverse (lines m) of l : _ -> l; [] -> m

-- | Weaker option sets, strongest first, for a function whose full rewrite the checker rejects:
-- the program-level rewrites (O2-INLINE, O2-RANGE, O2-DEADRET; casm-o2 has no rule for them)
-- off, then the loop rewrites in groups.
fallbacks :: O2Options -> [(String, O2Options)]
fallbacks o =
  [ ("local", o1)
  , ("no-ptr-mid", o2)
  , ("no-bound-exitdup", o3)
  , ("no-iv-const", o4)
  , ("no-copies", o5)
  ]
  where
    o1 = o {o2Inline = False, o2Range = False, o2DeadRet = False}
    o2 = o1 {o2Ptr = False, o2MidCopies = False}
    o3 = o2 {o2Bound = False, o2ExitDup = False}
    o4 = o3 {o2InductionVar = False, o2ConstFold = False}
    o5 = o4 {o2Copies = False}

-- | Records the gate's verdict in a certificate (its status and a @gate@ object).
withGate :: Value -> Value -> Value
withGate gate = \case
  Object m ->
    Object
      ( KeyMap.insert "gate" gate
          (KeyMap.insert "status" (String "ACCEPTED by hc-check casm-o2 (the lift is trusted, LIFT-1..7)") m)
      )
  v -> v

main :: IO ()
main = do
  argv <- getArgs
  args <- either (die' 2) pure (parse argv (Args Nothing Nothing Nothing Nothing defaultO2Options Nothing Nothing False))
  (input, out, cert) <- case (aIn args, aOut args, aCert args) of
    (Just i, Just o, Just c) -> pure (i, o, c)
    _ -> die' 2 "usage: hc-o2 <in.casm.json> -o <out.casm.json> --cert <cert.json> (--checker <hc-check> | --unchecked) [--sierra <f>] [--no-rotate] [--no-copies] [--no-iv] [--no-const] [--no-exit-dup] [--no-bound] [--no-inline] [--no-loops] [--no-mid-copies] [--no-ptr] [--range | --no-range] [--no-dead-ret] [--skip <function>]... [--v1 <in> <out>]"
  envChecker <- lookupEnv "HC_CHECK"
  let checker
        | aUnchecked args = Nothing
        | otherwise = maybe envChecker Just (aChecker args)
  unless (aUnchecked args || isJust checker) $
    die' 2 "no checker: pass --checker <hc-check> (or set HC_CHECK) so only accepted output is emitted, or --unchecked for the raw rewrite"
  bytes <- BS.readFile input
  doc <- either (die' 2) pure (eitherDecodeStrict' bytes >>= decodeDoc)
  types <- case aSierra args of
    Nothing -> pure Map.empty
    Just f -> either (die' 2 . ("--sierra: " <>)) pure . (>>= paramTypes) . eitherDecodeStrict' =<< BS.readFile f
  let opts = (aOpts args) {o2ParamTypes = types}
  result <- case checker of
    Just chk -> do
      work <- getTemporaryDirectory
      gatedO2 (hcCheckFn chk) work input out (aSierra args) id opts doc
    Nothing -> pure $ case o2ProgramMap opts doc of
      Left why -> Left ("refused: " <> why)
      Right (d, loops, pcMap, inlines) ->
        Right (GateResult d loops pcMap inlines (o2CertificateJson input out (aSierra args) loops inlines pcMap) (touchedFunctions loops inlines) [] "UNCHECKED (--unchecked)")
  r <- either (die' 3) pure result
  let doc' = grDoc r
  let body = encode (encodeDoc "hc-o2 (hs/hc-opt) on upstream cairo-lang 2.19.6 CASM" doc') <> "\n"
      proof = encode (grCert r) <> "\n"
      sources = input : maybeToList (aSierra args) <> maybeToList checker
  (ins, extra) <- case aV1 args of
    Nothing -> pure ([], [])
    Just (v1In, v1Out) -> do
      v1 <- either (die' 2) pure . eitherDecodeStrict' =<< BS.readFile v1In
      let size = sum . map instrSize . docInstrs
          rewritten = [lrFunction l | l@(LoopReport _ (Right _)) <- grLoops r] <> map irCaller (grInlines r)
      v1' <- either (die' 3) pure (remapV1 v1 (docFunctions doc) rewritten (grPcMap r) (size doc) (size doc'))
      pure ([v1In], [(v1Out, encode v1' <> "\n")])
  writeArtifacts (sources <> ins) ([(out, body), (cert, proof)] <> extra)
  BL.putStrLn
    ( encode
        ( object
            [ "loops" .= map loopReportJson (grLoops r)
            , "inlined" .= map inlineReportJson (grInlines r)
            , "certificate" .= cert
            , "status" .= (if isJust checker then "ACCEPTED" else "UNCHECKED" :: String)
            , "accepted" .= grAccepted r
            , "rejected" .= [object ["function" .= f, "reason" .= why] | (f, why) <- grRejected r]
            , "checker_output" .= grVerdict r
            ]
        )
    )
