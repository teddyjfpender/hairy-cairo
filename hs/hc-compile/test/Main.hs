{-# LANGUAGE OverloadedStrings #-}

-- | Golden tests against the pinned upstream corpus (@conformance/corpus/@, produced by
-- cairo-lang 2.19.6): every program in the subset compiles to byte-identical bytecode with the
-- same instruction placement, text (hint lines included) and hint renderings; every other program
-- is rejected naming its first unsupported libfunc.
module Main (main) where

import Control.Monad (filterM)
import Data.Aeson (FromJSON (..), eitherDecodeFileStrict, withObject, (.:))
import qualified Data.ByteString as BS
import Data.List (sort)
import HairyCairo.Casm.Assembly (CasmInstr (..), opSize, renderInstr)
import HairyCairo.Casm.Hint (renderHintDebug, renderHintPython)
import HairyCairo.Compile
import HairyCairo.Sierra.Registry (RegistryError (..))
import System.Directory (doesDirectoryExist, doesFileExist, listDirectory)
import System.FilePath ((</>))
import Test.QuickCheck (Property, counterexample, ioProperty, (.&&.))
import TestKit (Test, runTests, unit)

corpusDir :: FilePath
corpusDir = "../../conformance/corpus"

-- | Corpus programs outside the subset, with the generic libfunc they must be rejected for.
expectedRejections :: [(String, String)]
expectedRejections =
  [ ("array_ops", "alloc_local")
  , ("bitwise_ops", "bitwise")
  , ("bitwise_u256", "redeposit_gas")
  , ("byte_array", "redeposit_gas")
  , ("bytes31_ops", "redeposit_gas")
  , ("circuit_modmul", "try_into_circuit_modulus")
  , ("closures", "redeposit_gas")
  , ("dict_entry", "alloc_local")
  , ("dict_felt", "alloc_local")
  , ("ec_ops", "ec_point_try_new_nz")
  , ("enum_payloads", "redeposit_gas")
  , ("felt_compare", "u128s_from_felt252")
  , ("felt_div", "redeposit_gas")
  , ("generics_traits", "alloc_local")
  , ("hash_mix", "get_builtin_costs")
  , ("i128_math", "i128_overflowing_sub_impl")
  , ("i8_math", "i8_overflowing_sub_impl")
  , ("insertion_sort", "redeposit_gas")
  , ("integer_sqrt", "u64_sqrt")
  , ("keccak_u256", "bounded_int_trim_max")
  , ("loop_break", "redeposit_gas")
  , ("loop_sum", "redeposit_gas")
  , ("mutual_recursion", "withdraw_gas")
  , ("nested_arrays", "redeposit_gas")
  , ("nullable_box", "redeposit_gas")
  , ("option_result", "redeposit_gas")
  , ("panic_message", "redeposit_gas")
  , ("pedersen_hash", "redeposit_gas")
  , ("poseidon_hash", "get_builtin_costs")
  , ("recursion_fib", "alloc_local")
  , ("sha256_words", "redeposit_gas")
  , ("shifts_pow2", "redeposit_gas")
  , ("span_slice", "redeposit_gas")
  , ("struct_option", "i64_diff")
  , ("tuple_struct", "i64_diff")
  , ("u16_math", "redeposit_gas")
  , ("u256_divmod", "redeposit_gas")
  , ("u256_math", "bounded_int_trim_max")
  , ("u512_divmod", "u512_safe_divmod_by_u256")
  , ("u8_math", "bounded_int_div_rem")
  , ("wide_mul", "bounded_int_trim_max")
  ]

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

-- | One program: byte identity, or the expected rejection.
golden :: String -> Test
golden name = unit ("corpus " <> name) $ ioProperty $ do
  sierra <- BS.readFile (corpusDir </> name </> "program.sierra.json")
  case (compileSierraJson sierra, lookup name expectedRejections) of
    (Left (RegistryFailure (Unsupported g _)), Just expected) ->
      pure (counterexample ("rejected for " <> g <> ", expected " <> expected) (g == expected))
    (Left e, _) -> pure (counterexample (renderCompileError e) False)
    (Right _, Just expected) -> pure (counterexample ("compiled, but expected a rejection for " <> expected) False)
    (Right compiled, Nothing) -> compare' compiled <$> eitherDecodeFileStrict (corpusDir </> name </> "program.casm.json")
  where
    compare' :: CompiledProgram -> Either String Artifact -> Property
    compare' _ (Left err) = counterexample err False
    compare' compiled (Right (Artifact bytecode placed)) =
      let instrs = cpInstructions compiled
          pcs = scanl (+) 0 (map opSize instrs)
          ours = zipWith (\pc i -> (pc, opSize i, text i, map renderHintDebug (instrHints i))) pcs instrs
          text i = concat ["%{ " <> p <> " %}\n" | Just p <- map renderHintPython (instrHints i)] <> renderInstr i
          theirs = [(pc, size, t, hs) | Placed pc size t hs <- placed]
          firstDiff = take 1 [(k, x, y) | (k, x, y) <- zip3 [0 :: Int ..] ours theirs, x /= y]
          oursWords = cpBytecode compiled
          theirWords = map read bytecode :: [Integer]
       in counterexample ("first instruction difference: " <> show firstDiff <> " (" <> show (length ours) <> " vs " <> show (length theirs) <> ")") (ours == theirs)
            .&&. counterexample ("bytecode differs (" <> show (length oursWords) <> " vs " <> show (length theirWords) <> " words)") (oursWords == theirWords)

-- | The rejection message names the generic libfunc and its first concrete declaration.
rejectionMessage :: Test
rejectionMessage = unit "rejections name the first unsupported libfunc" $ ioProperty $ do
  sierra <- BS.readFile (corpusDir </> "bitwise_ops" </> "program.sierra.json")
  pure $ case compileSierraJson sierra of
    Left e -> counterexample (renderCompileError e) (renderCompileError e == "unsupported libfunc bitwise (first declared as bitwise)")
    Right _ -> counterexample "compiled" False

main :: IO ()
main = do
  dirs <- programDirs
  runTests (unit "corpus is present" (not (null dirs)) : rejectionMessage : map golden dirs)
