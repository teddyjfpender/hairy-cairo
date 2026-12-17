{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import Control.Monad (filterM)
import Data.List (isSuffixOf)
import Data.Aeson (FromJSON (..), eitherDecodeFileStrict, withObject, (.:))
import Data.Bits (shiftL, (.|.))
import HairyCairo.Casm.Assembly (Body (..), CasmInstr (..), assemble, instr, instrWords, opSize, renderInstr)
import HairyCairo.Casm.Encoding (DecodeError (..), decode, encode)
import HairyCairo.Casm.Instruction (Register (..), instructionSize, retInstruction)
import HairyCairo.Casm.Operand
import System.Directory (doesDirectoryExist, listDirectory)
import System.FilePath ((</>))
import Test.QuickCheck (Gen, choose, counterexample, elements, forAll, ioProperty, oneof, property)
import TestKit (runTests, test, unit)

-- | The upstream @ret@ word.
retWord :: Integer
retWord = 0x208b7fff7fff7ffe

-- | Words with arbitrary flags and extension over fixed offsets.
anyWord :: Gen Integer
anyWord = do
  flags <- choose (0, 2 ^ (15 :: Int) - 1)
  ext <- choose (0, 3)
  pure ((ext `shiftL` 63) .|. (flags `shiftL` 48) .|. 0x80017fff8000)

-- | A cell with an offset upstream can encode.
anyCell :: Gen CellRef
anyCell = CellRef <$> elements [Ap, Fp] <*> (fromInteger <$> choose (-0x8000, 0x7fff))

anyImm :: Gen Integer
anyImm = oneof [choose (-1000, 1000), choose (-(2 ^ (128 :: Int)), 2 ^ (128 :: Int))]

anyDerefOrImm :: Gen DerefOrImm
anyDerefOrImm = oneof [Deref <$> anyCell, Imm <$> anyImm]

anyRes :: Gen ResOperand
anyRes =
  oneof
    [ ResDeref <$> anyCell
    , ResDoubleDeref <$> anyCell <*> (fromInteger <$> choose (-0x8000, 0x7fff))
    , ResImm <$> anyImm
    , ResBinOp <$> elements [OpAdd, OpMul] <*> anyCell <*> anyDerefOrImm
    ]

-- | Every instruction form the compiler emits, with every legal @ap++@ flag.
anyInstr :: Gen CasmInstr
anyInstr =
  oneof
    [ (`instr` False) . AddAp <$> anyRes
    , instr <$> (AssertEq <$> anyCell <*> anyRes) <*> elements [False, True]
    , (`instr` False) <$> (Call True <$> anyDerefOrImm)
    , instr <$> (Jump True <$> anyDerefOrImm) <*> elements [False, True]
    , instr <$> (Jnz <$> anyCell <*> anyDerefOrImm) <*> elements [False, True]
    , pure (instr Ret False)
    ]

-- | Assembly produces a canonical word whose decoded size is the instruction's size.
assemblyIsCanonical :: CasmInstr -> Bool
assemblyIsCanonical i = case (assemble i, instrWords i) of
  (Right (decoded, imm), Right (w : rest)) ->
    encode decoded == w
      && decode w == Right decoded
      && instructionSize decoded == opSize i
      && length (w : rest) == opSize i
      && rest == maybe [] pure imm
  _ -> False

data Placed = Placed Int Int

instance FromJSON Placed where
  parseJSON = withObject "PlacedInstruction" $ \o -> Placed <$> o .: "pc" <*> o .: "size"

data Artifact = Artifact [String] [Placed]

instance FromJSON Artifact where
  parseJSON = withObject "CasmArtifact" $ \o -> Artifact <$> o .: "bytecode" <*> o .: "instructions"

corpusDir :: FilePath
corpusDir = "../../conformance/corpus"

-- | Every instruction word in the pinned upstream corpus decodes and re-encodes to itself, and
-- its size agrees with the upstream placement.
corpusRoundTrips :: IO Bool
corpusRoundTrips = do
  present <- doesDirectoryExist corpusDir
  if not present
    then putStrLn (corpusDir <> " is missing") >> pure False
    else do
      dirs <- listDirectory corpusDir >>= filterM (doesDirectoryExist . (corpusDir </>))
      files <- concat <$> traverse (\d -> map ((corpusDir </> d) </>) . filter isCasm <$> listDirectory (corpusDir </> d)) dirs
      and <$> traverse checkFile files
  where
    isCasm f = ".casm.json" `isSuffixOf` f
    checkFile f = do
      parsed <- eitherDecodeFileStrict f
      case parsed of
        Left err -> putStrLn (f <> ": " <> err) >> pure False
        Right (Artifact bytecode placed) -> do
          let ok (Placed pc size) =
                let word = read (bytecode !! pc)
                 in either (const False) (\i -> encode i == word && instructionSize i == size) (decode word)
          pure (all ok placed)

main :: IO ()
main =
  runTests
    [ unit "ret encodes to the upstream word" (encode retInstruction == retWord)
    , unit "ret decodes" (decode retWord == Right retInstruction)
    , unit "two op1 sources are rejected" (decode (retWord .|. (1 `shiftL` 50)) == Left (NotOneHot "op1_addr"))
    , unit "words of 2^65 and above are rejected" (decode (2 ^ (65 :: Int)) == Left TooWide)
    , test "decode then encode is the identity" $
        forAll anyWord $ \w -> case decode w of
          Right i -> counterexample (show i) (encode i == w)
          Left _ -> property True
    , unit "every corpus instruction word round-trips" (ioProperty corpusRoundTrips)
    , test "every emitted instruction form assembles to a canonical word of its size" $
        forAll anyInstr $ \i -> counterexample (renderInstr i) (assemblyIsCanonical i)
    , unit "assert with ap++ renders like upstream" $
        renderInstr (instr (AssertEq (ap 0) (ResBinOp OpMul (fp (-4)) (Deref (fp (-3))))) True)
          == "[ap + 0] = [fp + -4] * [fp + -3], ap++"
    , unit "call rel assembles to the upstream word" $
        -- `call rel -18` from the felt_arith corpus program (pc 18): word 1226245742482522112.
        instrWords (instr (Call True (Imm (-18))) False) == Right [1226245742482522112, -18]
    ]
