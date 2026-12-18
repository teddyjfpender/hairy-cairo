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
import HairyCairo.Casm.Hint (renderHintDebug, renderHintText)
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
  [ ("bounded_guarantees", "bounded_int_is_zero")
  , ("circuit_modmul", "try_into_circuit_modulus")
  , ("i128_ops", "i128_try_from_felt252")
  , ("sha512_block", "sha512_state_handle_init")
  , ("sint_ops", "i8_try_from_felt252")
  , ("sn_addresses", "contract_address_try_from_felt252")
  , ("sn_calls", "contract_address_const")
  , ("sn_cheatcode", "into_box")
  , ("sn_events", "emit_event_syscall")
  , ("sn_exec_info", "get_execution_info_syscall")
  , ("sn_secp256k1", "secp256k1_new_syscall")
  , ("sn_secp256r1", "secp256r1_new_syscall")
  , ("sn_storage", "storage_base_address_from_felt252")
  , ("u256_inv_mod", "u256_guarantee_inv_mod_n")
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
  pure $ case compileSierraJson sierra of
    Left e -> counterexample (renderCompileError e) (renderCompileError e == "unsupported libfunc try_into_circuit_modulus (first declared as try_into_circuit_modulus)")
    Right _ -> counterexample "compiled" False

main :: IO ()
main = do
  dirs <- programDirs
  runTests (unit "corpus is present" (not (null dirs)) : rejectionMessage : map golden dirs)
