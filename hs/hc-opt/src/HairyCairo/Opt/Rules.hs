{-# LANGUAGE OverloadedStrings #-}

-- | The library of off-chain rewrite rules, each a pure function. A rule says where it applies
-- ('ruleOffer') and rewrites the chosen sites ('ruleMake'). Nothing here searches, runs a checker,
-- measures time or decides what to keep: the engine in @hc optimize@ does that, and it trusts no
-- answer from this module. Rules for contracts rewrite Sierra and live in the engine.
--
-- > hc-opt rules
-- > hc-opt offer RULE <sierra> [<casm>] [options]
-- > hc-opt make  RULE <sierra> [<casm>] [--sites <json>] [options]
-- > hc-opt known-calls <sierra> -o <sierra>
-- > hc-opt unfold <sierra> --signatures <file> --costs <file> -o <sierra> [--only <json list of functions>]
--
-- Options: @--plan <json file>@ (the plan of @hc-check plan-fold@ or @plan-product@),
-- @--no-gas@ or @--allow-metered@ (Sierra rules), @--v1 <certificate>@ (o2 only: carries a
-- @sierra-casm/v1@ certificate over), @--allow-growth@ (superopt only). Exit 0 with one JSON object on stdout, 2 for a usage or input
-- error, 3 when the rule declines.
module HairyCairo.Opt.Rules
  ( Rule (..)
  , Input (..)
  , Site (..)
  , Choice
  , Made (..)
  , rules
  , find
  , main
  ) where

import Control.Monad (unless, when)
import Data.Aeson (Value (..), eitherDecodeStrict', encode, object, (.=))
import qualified Data.Aeson.Key as Key
import qualified Data.Aeson.KeyMap as KM
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy.Char8 as BL
import Data.List (nub)
import qualified Data.Map.Strict as Map
import Data.Maybe (isNothing)
import qualified Data.Set as Set
import qualified Data.Text as T
import Data.Text.Encoding (encodeUtf8)
import HairyCairo.Opt.Certificate (certificateJson)
import HairyCairo.Opt.Known (Folded (..), knownCalls)
import HairyCairo.Opt.Loop (EntryMode (..), LoopOutcome (..))
import HairyCairo.Opt.O2.Casm
import HairyCairo.Opt.O2.Certificate (o2CertificateJson, remapV1)
import HairyCairo.Opt.O2.Fold (foldProgram)
import HairyCairo.Opt.O2.Loop
import HairyCairo.Opt.O2.Power (powerProgram)
import HairyCairo.Opt.O2.Product (productProgram)
import HairyCairo.Opt.O2.Rewrite (Rewritten, sizeOf)
import HairyCairo.Opt.O2.Unroll (unrollProgram)
import HairyCairo.Opt.Repr (reprCertificate)
import HairyCairo.Opt.Source
import HairyCairo.Opt.Unfold (Unfolded (..), decodePrices, decodeSignatures, unfold)
import HairyCairo.Sierra.Json (decodeProgram, encodeProgram)
import HairyCairo.Sierra.Program
import HairyCairo.Superopt.Code (assemble, fromDoc)
import HairyCairo.Superopt.Compact (compact, meteredCompact)
import HairyCairo.Superopt.Rewrite (Candidate (..), prune)
import qualified HairyCairo.Superopt.Sequence as Sequence
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.IO (hPutStrLn, stderr)

-- | What a rule may read.
data Input = Input
  { inProgram :: !Program
  , inCasm :: !(Maybe (Value, CasmDoc))
  -- ^ the code to rewrite, raw and decoded
  , inPlan :: !(Maybe Value)
  , inGas :: !Gas
  , inV1 :: !(Maybe Value)
  , inGrowth :: !Bool
  -- ^ let @superopt@ lengthen the code, for tests of its checker
  }

-- | One place where a rule applies, and the ways to rewrite it, the best first.
data Site = Site {siteName :: !String, siteVariants :: ![String]}
  deriving stock (Eq, Show)

-- | The variant for each chosen site. The site @*@ stands for all the others.
type Choice = Map.Map String String

-- | A candidate: the new program, its witness for the checker and a report for people.
data Made = Made {madeProgram :: !Value, madeWitness :: !Value, madeReport :: !Value}

-- | One rule.
data Rule = Rule
  { ruleName :: !String
  , ruleAbout :: !String
  , ruleOffer :: Input -> Choice -> Either String [Site]
  -- ^ the open sites after those already chosen
  , ruleMake :: Input -> Choice -> Either String Made
  }

-- | Every rule, in the order in which the engine tries them.
rules :: [Rule]
rules =
  [ Rule "fold" "replace a whole loop by its closed form or a shorter one" (planned foldProgram) (withPlan foldProgram)
  , Rule "product" "check a wide product with fewer cells" (planned productProgram) (withPlan productProgram)
  , Rule "range" "drop range checks that the type of a loop bound implies" (sierraSites rangeOnly) (sierraMake rangeOnly)
  , Rule "repr" "strengthen checks from a value analysis" (sierraSites reprOnly) (sierraMake reprOnly)
  , Rule "loop" "keep the state of a tail-recursive function on the stack" loopSites loopMake
  , Rule "o2" "rotate loops, drop copies and constants" o2Sites o2Make
  , Rule "power" "compute affine loops by repeated squaring, and algebra blocks by fewer steps" (blocks powerProgram) (chosen powerProgram)
  , Rule "unroll" "copy the body of a pointer loop four times" (blocks unrollProgram) (chosen unrollProgram)
  , Rule "superopt" "thread jumps, fold constants, merge tails" superSites superMake
  , Rule "compact" "join a push with the next instruction" (whole compactMake) compactMake
  ]
  where
    whole make i kept
      | null kept = [Site "program" [""]] <$ make i (Map.singleton "program" "")
      | otherwise = Right []
    planned pass = whole (withPlan pass)

find :: String -> Maybe Rule
find name = case filter ((== name) . ruleName) rules of
  [r] -> Just r
  _ -> Nothing

code :: Input -> Either String (Value, CasmDoc)
code = maybe (Left "this rule needs CASM") Right . inCasm

unmetered :: Input -> Either String CasmDoc
unmetered i = do
  (raw, doc) <- code i
  when (field "gas" raw == Just (Bool True)) (Left "metered CASM")
  pure doc

field :: Key.Key -> Value -> Maybe Value
field k = \case Object o -> KM.lookup k o; _ -> Nothing

casm :: String -> CasmDoc -> Value
casm rule = encodeDoc ("hc-opt " <> rule)

-- * Rules with a plan from the checker

withPlan :: (Value -> CasmDoc -> Either String CasmDoc) -> Input -> Choice -> Either String Made
withPlan pass i _ = do
  doc <- unmetered i
  plan <- maybe (Left "this rule needs --plan") Right (inPlan i)
  new <- pass plan doc
  pure (Made (casm "plan" new) plan Null)

-- * Rules on Sierra

sierraSites :: Options -> Input -> Choice -> Either String [Site]
sierraSites opts i kept
  | not (null kept) = Right []
  | otherwise = do
      made <- optimise opts {optGas = inGas i} (inProgram i)
      pure [Site "program" [""] | oProgram made /= inProgram i]

sierraMake :: Options -> Input -> Choice -> Either String Made
sierraMake opts i _ = madeSierra <$> optimise opts {optGas = inGas i} (inProgram i)

rangeOnly, reprOnly :: Options
rangeOnly = Options Nothing True False Unmeasured
reprOnly = Options Nothing True True Unmeasured

madeSierra :: Outcome -> Made
madeSierra o = Made (sierraValue (oProgram o)) (certificateJson (oCertificate o)) report
  where
    report = case (oReport o, oRepr o) of
      (Object r, Just (_, res)) -> Object (KM.insert "analysis" (reprCertificate "source" "program" res) r)
      (r, _) -> r

sierraValue :: Program -> Value
sierraValue = either error id . eitherDecodeStrict' . encodeProgram

entry :: String -> Either String EntryMode
entry = \case
  "stores" -> Right EntryStores
  "peel" -> Right EntryPeel
  v -> Left ("unknown variant " <> v)

loopSites :: Input -> Choice -> Either String [Site]
loopSites i kept
  | not (null kept) = Right []
  | otherwise = do
      -- The search finds out which of them fit together.
      made <- candidate (Options (Just (const (Just EntryStores))) False False (inGas i)) (inProgram i)
      pure [Site (loFunction o) ["stores"] | o <- oLoops made, Right _ <- [loApplied o]]

loopMake :: Input -> Choice -> Either String Made
loopMake i sites = do
  modes <- traverse entry sites
  let pick name = maybe (Map.lookup "*" modes) Just (Map.lookup name modes)
  made <- optimise (Options (Just pick) False False (inGas i)) (inProgram i)
  when (null [() | o <- oLoops made, Right _ <- [loApplied o]]) (Left "no loop rewritten")
  pure (madeSierra made)

-- * Rewrites of CASM loops

-- | The named parts of 'O2Options' that a variant can switch off. @range@ is off unless a variant
-- asks for it: it assumes that the caller of an entry passes a value of the declared type.
o2Parts :: [(String, Bool -> O2Options -> O2Options)]
o2Parts =
  [ ("rotate", \b o -> o {o2Rotate = b})
  , ("copies", \b o -> o {o2Copies = b})
  , ("iv", \b o -> o {o2InductionVar = b})
  , ("const", \b o -> o {o2ConstFold = b})
  , ("exit-dup", \b o -> o {o2ExitDup = b})
  , ("bound", \b o -> o {o2Bound = b})
  , ("inline", \b o -> o {o2Inline = b})
  , ("loops", \b o -> o {o2Loops = b})
  , ("mid-copies", \b o -> o {o2MidCopies = b})
  , ("ptr", \b o -> o {o2Ptr = b})
  , ("range", \b o -> o {o2Range = b})
  , ("dead-ret", \b o -> o {o2DeadRet = b})
  ]

-- | @no-x,no-y,z@ over the defaults. The empty text is the default set.
o2Variant :: String -> Either String O2Options
o2Variant = go defaultO2Options . words . map (\c -> if c == ',' then ' ' else c)
  where
    go o [] = Right o
    go o (w : ws) = case w of
      'n' : 'o' : '-' : name | Just set <- lookup name o2Parts -> go (set False o) ws
      name | Just set <- lookup name o2Parts -> go (set True o) ws
      _ -> Left ("unknown variant " <> w)

-- | Weaker sets of rewrites, the strongest first. The checker has no rule for inlining or dead
-- returns, so the second one leaves those out. The later ones drop loop rewrites in groups.
ladder :: [String]
ladder =
  scanl1
    (\a b -> a <> "," <> b)
    ["no-inline,no-dead-ret", "no-ptr,no-mid-copies", "no-bound,no-exit-dup", "no-iv,no-const", "no-copies"]

o2Run :: Input -> Choice -> Either String (CasmDoc, O2Options, (CasmDoc, [LoopReport], [(Int, Int)], [InlineReport]))
o2Run i sites = do
  -- Benchmarks also try metered code. The engine never asks for that, since nothing checks the gas.
  doc <- if inGas i == Spend then snd <$> code i else unmetered i
  sets <- traverse o2Variant (Map.filter (/= "skip") sites)
  let names = map fName (docFunctions doc)
      base = Map.findWithDefault defaultO2Options "*" sets
      skip = Set.fromList [n | n <- names, not (kept n)]
      kept n = case Map.lookup n sites of
        Just v -> v /= "skip"
        Nothing -> Map.member "*" sites
      opts = base {o2ParamTypes = paramTypes (inProgram i), o2Skip = skip, o2Override = Map.map types (Map.delete "*" sets)}
      types o = o {o2ParamTypes = paramTypes (inProgram i)}
  r <- o2ProgramMap opts doc
  pure (doc, opts, r)

-- | The generic type of each parameter, by function.
paramTypes :: Program -> Map.Map String [String]
paramTypes p =
  Map.fromList [(functionName p (fnId f), [Map.findWithDefault "?" t names | t <- fnParamTypes f]) | f <- progFunctions p]
  where
    names = Map.fromList [(tdId t, longGeneric (tdLong t)) | t <- progTypes p]

-- | Every function that a rewrite changed: rewritten loops, callers of an inlined or shortened
-- call, and both ends of a dropped return.
touched :: [LoopReport] -> [InlineReport] -> [String]
touched loops inlines = nub ([lrFunction l | l@(LoopReport _ (Right _)) <- loops] <> concatMap ends inlines)
  where
    ends r = irCaller r : [irCallee r | irKind r == "dead-return"]

o2Sites :: Input -> Choice -> Either String [Site]
o2Sites i kept
  | not (null kept) = Right []
  | otherwise = do
      (_, _, (_, loops, _, inlines)) <- o2Run i (Map.singleton "*" "")
      pure [Site f ("" : ladder) | f <- touched loops inlines]

o2Make :: Input -> Choice -> Either String Made
o2Make i sites = do
  (doc, _, (new, loops, pcMap, inlines)) <- o2Run i sites
  let done = touched loops inlines
      size = sizeOf . docInstrs
  -- A variant that leaves its function alone is not a rewrite of it.
  unless (all (`elem` done) [n | (n, v) <- Map.toList sites, n /= "*", v /= "skip"]) (Left "nothing rewritten")
  v1 <- case inV1 i of
    Nothing -> pure []
    Just cert -> do
      let rewritten = [lrFunction l | l@(LoopReport _ (Right _)) <- loops] <> map irCaller inlines
      moved <- remapV1 cert (docFunctions doc) rewritten pcMap (size doc) (size new)
      pure ["v1" .= moved]
  pure $
    Made (casm "o2" new) (o2CertificateJson "old" "new" Nothing loops inlines pcMap) $
      object (["loops" .= map loopReportJson loops, "inlined" .= map inlineReportJson inlines, "functions" .= done] <> v1)

-- * Rewrites of a whole function

type BlockRule = (String -> Bool) -> Program -> CasmDoc -> Either String Rewritten

blocks :: BlockRule -> Input -> Choice -> Either String [Site]
blocks pass i kept
  | not (null kept) = Right []
  | otherwise = do
      doc <- unmetered i
      (_, _, names) <- pass (const True) (inProgram i) doc
      pure [Site n [""] | n <- names]

chosen :: BlockRule -> Input -> Choice -> Either String Made
chosen pass i sites = do
  doc <- unmetered i
  (new, witness, _) <- pass (\n -> Map.member n sites || Map.member "*" sites) (inProgram i) doc
  pure (Made (casm "block" new) witness Null)

-- * A sequence of small rewrites

-- | Site @k@ is step @k@ of the sequence, and its variants are the candidates after the steps before.
superSites :: Input -> Choice -> Either String [Site]
superSites i kept = do
  doc <- unmetered i
  (start, done) <- superSteps doc kept
  let k = Map.size kept
  pure [Site (Sequence.step k) (map show [0 .. n - 1]) | let n = length (Sequence.open start done), n > 0]

superSteps :: CasmDoc -> Choice -> Either String (Sequence.Start, [Candidate])
superSteps doc sites = do
  start <- Sequence.start <$> fromDoc doc
  picks <- traverse number [v | (_, v) <- Map.toAscList sites]
  unless (Map.keys sites == map Sequence.step [0 .. Map.size sites - 1]) (Left "expected consecutive steps")
  done <- Sequence.replay start picks
  pure (start, done)
  where
    number v = case reads v of [(n, "")] | n >= 0 -> Right n; _ -> Left ("unknown variant " <> v)

superMake :: Input -> Choice -> Either String Made
superMake i sites = do
  doc <- unmetered i
  (start, done) <- superSteps doc sites
  final <- case reverse done of
    c : _ -> Right (prune (cFunction c) (cProgram c))
    [] -> Left "no step"
  (new, pcMap) <- assemble final
  when (not (inGrowth i) && sizeOf (docInstrs new) > sizeOf (docInstrs doc)) (Left "bytecode growth")
  pure (Made (casm "superopt" new) (superWitness (Sequence.cuts start) (nub (map cFunction done)) pcMap [])
    (object ["applied" .= [object ["rule" .= cRule c, "function" .= cFunction c, "what" .= cWhat c] | c <- done]]))

-- | The structural evidence that the checker reads.
superWitness :: [(String, Int)] -> [String] -> [(Int, Int)] -> [String] -> Value
superWitness cuts changed pcMap packed =
  object
    [ "format" .= ("hc-cert/casm-superopt/v1" :: String)
    , "compact" .= packed
    , "functions" .= [object ["function" .= f, "cut_old" .= l, "cut_new" .= n] | (f, l) <- cuts, f `elem` changed, Just n <- [lookup l pcMap]]
    ]

compactMake :: Input -> Choice -> Either String Made
compactMake i _ = do
  (raw, doc) <- code i
  if field "gas" raw == Just (Bool True) then metered raw doc else do
    unless (maybe True (== Bool False) (field "gas" raw)) (Left "invalid gas flag")
    unless (isNothing (field "constant_words" raw)) (Left "constant segment")
    (new, _, packed) <- compact [] doc
    when (null packed || new == doc) (Left "no smaller layout")
    pure (Made (casm "compact" new) (superWitness [] [] [] packed) (object ["compact" .= packed]))
  where
    metered raw doc = do
      size <- case field "constant_words" raw of
        Nothing -> Right 0
        Just (Array ws) | not (null ws) -> Right (length ws)
        _ -> Left "invalid metered constant segment"
      (new, _, packed) <- meteredCompact size doc
      when (null packed || new == doc) (Left "no smaller layout")
      let tags = KM.fromList (("gas", Bool True) : [("constant_words", ws) | Just ws <- [field "constant_words" raw]])
          marked = case casm "compact" new of Object o -> Object (KM.union tags o); v -> v
          version = if size == 0 then "v4" else "v5" :: String
      pure (Made marked (object ["format" .= ("hc-cert/casm-metered-pack/" <> version), "compact" .= packed, "functions" .= ([] :: [Value])])
        (object ["compact" .= packed]))

-- * The command

main :: IO ()
main = getArgs >>= \case
  ["rules"] -> say (object [Key.fromString (ruleName r) .= ruleAbout r | r <- rules])
  ["known-calls", sierra, "-o", out] -> do
    program <- BS.readFile sierra >>= either (stop 2) pure . decodeProgram
    (new, folds) <- either (stop 2) pure (knownCalls program)
    BS.writeFile out (encodeProgram new)
    let shown (Folded i (FunctionId f) (FunctionId g)) = object ["statement" .= i, "caller" .= f, "callee" .= g]
    say (object ["format" .= String "hc-known-calls/v1", "calls" .= map shown folds])
  "unfold" : sierra : "--signatures" : table : "--costs" : costs : "-o" : out : more | Just ids <- choice more -> do
    program <- BS.readFile sierra >>= either (stop 2) pure . decodeProgram
    sigs <- BS.readFile table >>= either (stop 2) pure . decodeSignatures
    prices <- BS.readFile costs >>= either (stop 2) pure . decodePrices
    (new, done, left) <- either (stop 2) pure (unfold sigs prices ids 6000 program)
    BS.writeFile out (encodeProgram new)
    let shown (Unfolded (FunctionId f) a b) = object ["function" .= f, "statements" .= [a, b]]
        kept (FunctionId f, why) = object ["function" .= f, "reason" .= why]
    say (object ["format" .= String "hc-unfold/v1", "unfolded" .= map shown done, "kept" .= map kept left])
  verb : name : rest | verb `elem` ["offer", "make"], Just r <- find name -> do
    (files, flags) <- either (stop 2) pure (split rest)
    let known = ["--sites", "--plan", "--v1", "--no-gas", "--allow-metered", "--allow-growth"]
    unless (all ((`elem` known) . fst) flags) (stop 2 usage)
    (sierra, old) <- case files of
      [s] -> pure (s, Nothing)
      [s, c] -> pure (s, Just c)
      _ -> stop 2 usage
    program <- BS.readFile sierra >>= either (stop 2) pure . decodeProgram
    doc <- traverse json old >>= traverse (\v -> either (stop 2) (pure . (,) v) (decodeDoc v))
    plan <- traverse json (lookup "--plan" flags)
    v1 <- traverse json (lookup "--v1" flags)
    sites <- maybe (pure Map.empty) (either (stop 2) pure . eitherDecodeStrict' . encodeUtf8 . T.pack) (lookup "--sites" flags)
    gas <- case (lookup "--no-gas" flags, lookup "--allow-metered" flags) of
      (Just _, Nothing) -> pure Unmeasured
      (Nothing, Just _) -> pure Spend
      (Nothing, Nothing) -> pure Refuse
      _ -> stop 2 "--no-gas and --allow-metered exclude each other"
    let input = Input program doc plan gas v1 (any ((== "--allow-growth") . fst) flags)
    if verb == "offer"
      then either (stop 3) (\ss -> say (object ["sites" .= [object ["site" .= siteName s, "variants" .= siteVariants s] | s <- ss]])) (ruleOffer r input sites)
      else either (stop 3) (\m -> say (object ["program" .= madeProgram m, "witness" .= madeWitness m, "report" .= madeReport m])) (ruleMake r input sites)
  _ -> stop 2 usage
  where
    choice = \case
      [] -> Just Nothing
      ["--only", ids] -> Just . Set.fromList . map FunctionId <$> either (const Nothing) Just (eitherDecodeStrict' (encodeUtf8 (T.pack ids)))
      _ -> Nothing
    json f = BS.readFile f >>= either (stop 2 . ((f <> ": ") <>)) pure . eitherDecodeStrict'
    say = BL.putStrLn . encode
    split args = go args [] []
    go [] fs os = Right (reverse fs, os)
    go (o : v : rest) fs os | o `elem` ["--sites", "--plan", "--v1"] = go rest fs ((o, v) : os)
    go (o : rest) fs os
      | take 1 o == "-" = go rest fs ((o, "") : os)
      | otherwise = go rest (o : fs) os

usage :: String
usage = "usage: hc-opt rules | hc-opt known-calls <sierra> -o <sierra> | hc-opt unfold <sierra> --signatures <file> --costs <file> -o <sierra> [--only <json>] | hc-opt (offer|make) RULE <sierra> [<casm>] [--sites <json>] [--plan <file>] [--no-gas|--allow-metered] [--v1 <file>] [--allow-growth]"

stop :: Int -> String -> IO a
stop n msg = hPutStrLn stderr ("hc-opt: " <> msg) >> exitWith (ExitFailure n)
