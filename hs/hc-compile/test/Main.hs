{-# LANGUAGE OverloadedStrings #-}

-- | Golden tests against the pinned upstream corpus (@conformance/corpus/@, produced by
-- cairo-lang 2.22.0). Check every instruction, hint and bytecode word on the entire corpus.
module Main (main) where

import Control.Monad (filterM)
import Data.Aeson (FromJSON (..), Value (Object), eitherDecodeFileStrict, toJSON, withObject, (.:))
import qualified Data.Aeson.KeyMap as KeyMap
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as BS8
import Data.Either (isLeft)
import Data.List (find, isInfixOf, sort)
import qualified Data.Map.Strict as Map
import HairyCairo.Casm.Assembly (CasmInstr (..), opSize, renderInstr)
import HairyCairo.Casm.Hint (renderHintDebug, renderHintText)
import HairyCairo.Compile
import HairyCairo.Compile.Gas (GasInfo (..), Token (..), entryWallet, branchWallets)
import HairyCairo.Compile.IR (o2Document)
import HairyCairo.Sierra.Program (Function (..), FunctionId (..), progFunctions)
import HairyCairo.Sierra.Assembly (readSierra)
import HairyCairo.Sierra.Registry (Libfunc (..), Registry (..), RegistryError (..), buildRegistry)
import System.Directory (doesDirectoryExist, doesFileExist, listDirectory)
import System.FilePath ((</>))
import Test.QuickCheck (Property, counterexample, ioProperty, (.&&.))
import TestKit (Test, runTests, unit)

corpusDir :: FilePath
corpusDir = "../../conformance/corpus"

-- | An upstream instruction: pc, size, text (hint lines included) and hints (Rust @Debug@).
data Placed = Placed Int Int String [String]

instance FromJSON Placed where
  parseJSON = withObject "PlacedInstruction" $ \o -> Placed <$> o .: "pc" <*> o .: "size" <*> o .: "text" <*> o .: "hints"

data Artifact = Artifact [String] [Placed]

instance FromJSON Artifact where
  parseJSON = withObject "CasmArtifact" $ \o -> Artifact <$> o .: "bytecode" <*> o .: "instructions"

programDirs :: IO [String]
programDirs = do
  present <- doesDirectoryExist corpusDir
  if not present
    then pure []
    else sort <$> (listDirectory corpusDir >>= filterM (\d -> doesFileExist (corpusDir </> d </> "program.sierra.json")))

-- | Any new pinned program must also match upstream.
golden :: String -> Test
golden name = unit ("corpus " <> name) $ ioProperty $ do
  sierra <- BS.readFile (corpusDir </> name </> "program.sierra.json")
  case compileSierraJson sierra of
    Left e -> pure (counterexample (renderCompileError e) False)
    Right compiled -> compare' compiled <$> eitherDecodeFileStrict (corpusDir </> name </> "program.casm.json")
  where
    compare' :: CompiledProgram -> Either String Artifact -> Property
    compare' _ (Left err) = counterexample err False
    compare' compiled (Right (Artifact bytecode placed)) =
      let instrs = cpInstructions compiled
          pcs = scanl (+) 0 (map opSize instrs)
          ours = zipWith (\pc i -> (pc, opSize i, text i, map renderHintDebug (instrHints i))) pcs instrs
          text i = concat [p | Just p <- map renderHintText (instrHints i)] <> renderInstr i
          theirs = [(pc, size, t, hs) | Placed pc size t hs <- placed]
          firstDiff = take 1 [(k, x, y) | (k, x, y) <- zip3 [0 :: Int ..] ours theirs, x /= y]
          oursWords = cpBytecode compiled
          theirWords = map read bytecode :: [Integer]
       in counterexample ("first instruction difference: " <> show firstDiff <> " (" <> show (length ours) <> " vs " <> show (length theirs) <> ")") (ours == theirs)
            .&&. counterexample ("bytecode differs (" <> show (length oursWords) <> " vs " <> show (length theirWords) <> " words)") (oursWords == theirWords)

-- | The rejection message names the generic libfunc and its first concrete declaration.
rejectionMessage :: Test
rejectionMessage = unit "rejections name the first unsupported libfunc" $ ioProperty $ do
  sierra <- BS.readFile (corpusDir </> "circuit_modmul" </> "program.sierra.json")
  let original = "\"generic_id\": \"try_into_circuit_modulus\""
      (prefix, rest) = BS.breakSubstring original sierra
      changed = prefix <> "\"generic_id\": \"unknown_test_operation\"" <> BS.drop (BS.length original) rest
  pure $ case compileSierraJson changed of
    Left e@(RegistryFailure (Unsupported generic concrete)) ->
      counterexample (renderCompileError e) (generic == "unknown_test_operation" && concrete == "try_into_circuit_modulus")
    Left e -> counterexample (renderCompileError e) False
    Right _ -> counterexample "compiled" False

-- | A stored selector must move relative to AP on every tree level.
-- These signed words come from cairo-lang-sierra-to-casm 2.22.0.
enumMatchV2 :: Test
enumMatchV2 = unit "enum_match_v2 checks each leaf and adjusts the AP-backed payload" $
  case readSierra input of
    Left err -> counterexample err False
    Right program -> case compileProgram program of
      Left err -> counterexample (renderCompileError err) False
      Right compiled ->
        counterexample "later extension lost its certificate exclusion" (cpUsesSierraExtensions compiled)
          .&&. counterexample "enum selector or relocation mismatch" (cpBytecode compiled == expected)
  where
    input = BS8.unlines
      [ "type felt252 = felt252 [storable: true, drop: true, dup: true, zero_sized: false];"
      , "type E = Enum<ut@Choice, felt252, felt252, felt252> [storable: true, drop: true, dup: true, zero_sized: false];"
      , "libfunc choose = enum_match_v2<E>;"
      , "libfunc align = branch_align;"
      , "libfunc keep = store_temp<E>;"
      , "libfunc take = store_temp<felt252>;"
      , "start:"
      , "keep(x) -> (tmp);"
      , "choose(tmp) { fallthrough(a) second(b) third(c) };"
      , "align() -> ();"
      , "take(a) -> (ya);"
      , "return(ya);"
      , "second:"
      , "align() -> ();"
      , "take(b) -> (yb);"
      , "return(yb);"
      , "third:"
      , "align() -> ();"
      , "take(c) -> (yc);"
      , "return(yc);"
      , "main@start(x: E) -> (felt252);"
      ]
    expected =
      [ 5191102242953854976, 5191102247248822272
      , 722405534170316800, 12, 722405534170316800, 6
      , 4613515612218425340, 1, 74168662805676031, 14
      , 4613515612218425340, 3, 74168662805676031, 8
      , 4613515612218425341, 5, 290341444919459839, 1
      ] <> concat (replicate 3 [5193354047062507520, 2345108766317314046])

-- Only segment one is invoked. Both declarations in segment zero must
-- remain in order, even though the second follows a different segment.
constantSegments :: Test
constantSegments = unit "metered IR preserves signed, interleaved constant segments" $
  case readSierra input of
    Left err -> counterexample err False
    Right p -> case compileProgram p of
      Left err -> counterexample (renderCompileError err) False
      Right c -> case o2Document p c True of
        Left err -> counterexample err False
        Right (Object doc) ->
          let prefix = take 5 (cpBytecode c)
              changed suffix = isLeft (o2Document p (c {cpBytecode = prefix <> suffix}) True)
           in counterexample "wrong code size" (KeyMap.lookup "code_size" doc == Just (toJSON (5 :: Int)))
                .&&. counterexample "data mismatch" (KeyMap.lookup "constant_words" doc == Just (toJSON (map show expected)))
                .&&. counterexample "accepted unmetered data" (isLeft (o2Document p c False))
                .&&. counterexample "accepted modified data" (all changed
                       [ [], init expected, expected <> [0], [ret, 8, -17, ret, 0], [ret, -17, 8, 2, 0] ])
                .&&. counterexample "accepted truncated code" (isLeft (o2Document p (c {cpBytecode = init prefix}) True))
        Right _ -> counterexample "expected an IR object" False
  where
    ret = 2345108766317314046
    expected = [ret, -17, 8, ret, 0]
    input = BS8.unlines
      [ "type F = felt252 [storable: true, drop: true, dup: true, zero_sized: false];"
      , "type B = Box<F> [storable: true, drop: true, dup: true, zero_sized: false];"
      , "type N = Const<F, -17> [storable: false, drop: false, dup: false, zero_sized: false];"
      , "type Z = Const<F, 0> [storable: false, drop: false, dup: false, zero_sized: false];"
      , "type P = Const<F, 8> [storable: false, drop: false, dup: false, zero_sized: false];"
      , "libfunc first = const_as_box<N, 0>;"
      , "libfunc second = const_as_box<Z, 1>;"
      , "libfunc third = const_as_box<P, 0>;"
      , "start:"
      , "second() -> (x);"
      , "return(x);"
      , "main@start() -> (B);"
      ]

-- A forged statement variable must not underfund either side of a
-- branch, even if the other side is affordable. The comparisons below
-- also exercise sparse balance equality at joins.
walletTests :: [Test]
walletTests =
  [ check "a single missing gas unit rejects a charged instruction" $
      rejected (charge [(TConst,99)] "jump" [] 0)
  , check "a missing builtin token rejects its use" $
      rejected (charge [(TConst,200)] "pedersen" [] 0)
  , check "a spent token is absent at a merge" $
      charge [(TConst,200),(TPedersen,1)] "pedersen" [] 0 == expected [[]]
  , check "withdrawal credits only the successful branch" $
      charge [(TConst,770)] "withdraw_gas_all" [(TPedersen,1)] 0 == expected [[(TConst,200),(TPedersen,1)],[]]
  , check "withdrawal cannot fund its own failure branch" $
      rejected (charge [(TConst,469)] "withdraw_gas" [(TConst,500)] 0)
  , check "unspent-gas queries observe a balance without consuming it" $
      charge [(TConst,600)] "get_unspent_gas" [(TConst,600)] 0 == expected [[(TConst,600)]]
  , check "alignment debits padding and the solved surplus" $
      charge [(TConst,320)] "branch_align" [(TConst,100)] 2 == charge [(TConst,200)] "jump" [] 0
      && charge [(TConst,320)] "branch_align" [(TConst,99)] 2 /= charge [(TConst,200)] "jump" [] 0
  , check "an excessive redeposit is rejected" $
      rejected (charge [(TConst,100)] "redeposit_gas" [(TConst,101)] 0)
  , check "function calls pay the callee and the call overhead" $
      charge [(TConst,900),(TPedersen,2)] "function_call" [] 0 == expected [[]]
  , check "coupon refunds deduct unusable tokens" $
      charge [] "coupon_refund" [(TConst,150),(TPedersen,1)] 0 == expected [[(TConst,550),(TPedersen,1)]]
  , check "a gas cycle without a withdrawal is rejected only in metered mode" $
      case readSierra backEdge of
        Left _ -> False
        Right p -> case (compileProgram p, compileProgramWithGas False p) of
          (Left (MetadataError msg), Right _) -> "cycle" `isInfixOf` msg
          _ -> False
  ]
  where
    check = unit
    -- The prices come from the shipped descriptions.
    (reg, callee) = either error id $ do
      p <- readSierra declarations
      r <- either (Left . show) Right (buildRegistry p)
      case progFunctions p of
        [f] -> Right (r, f)
        _ -> Left "expected one function"
    declarations = BS8.unlines $
      [ "type " <> t <> " = " <> t <> " [storable: true, drop: false, dup: false, zero_sized: false];"
      | t <- ["RangeCheck", "GasBuiltin", "Pedersen"] ]
      <> [ "type BuiltinCosts = BuiltinCosts [storable: true, drop: true, dup: true, zero_sized: false];"
         , "type felt252 = felt252 [storable: true, drop: true, dup: true, zero_sized: false];"
         , "type u128 = u128 [storable: true, drop: true, dup: true, zero_sized: false];"
         , "type Ticket = Coupon<user@main> [storable: true, drop: true, dup: false, zero_sized: true];"
         , "libfunc function_call = function_call<user@main>;"
         , "libfunc coupon_refund = coupon_refund<Ticket>;" ]
      <> [ "libfunc " <> l <> " = " <> l <> ";"
         | l <- ["jump", "pedersen", "withdraw_gas", "withdraw_gas_all", "get_unspent_gas", "branch_align", "redeposit_gas"] ]
      <> ["start:", "return();", "main@start() -> ();"]
    fuel = Map.fromList [(TConst,700),(TPedersen,2)]
    initial costs = entryWallet (GasInfo Map.empty (Map.singleton (FunctionId 0) (Map.fromList costs))) (FunctionId 0)
    expected = traverse initial
    charge before op vars ap = do
      wallet <- initial before
      let gas = GasInfo (Map.fromList [((0,t),n) | (t,n) <- vars]) (Map.singleton (fnId callee) fuel)
      lf <- maybe (Left ("undeclared " <> op)) Right (find ((== op) . lfGeneric) (Map.elems (regLibfuncs reg)))
      branchWallets reg gas 0 ap lf wallet
    rejected (Left msg) = "insufficient gas" `isInfixOf` msg
    rejected (Right _) = False
    backEdge = BS8.unlines
      [ "libfunc skip = branch_align;"
      , "libfunc bounce = jump;"
      , "start:"
      , "skip() -> ();"
      , "again:"
      , "bounce() { again() };"
      , "forever@start() -> ();"
      ]

main :: IO ()
main = do
  dirs <- programDirs
  runTests (unit "corpus is present" (not (null dirs)) : rejectionMessage : enumMatchV2 : constantSegments : walletTests <> map golden dirs)
