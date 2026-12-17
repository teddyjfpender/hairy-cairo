-- | Instruction words (spec: @spec/HairyCairoSpec/Casm/Encoding.lean@). Must agree bit for bit
-- with upstream @cairo-lang-casm-2.19.6/src/encoder.rs@.
module HairyCairo.Casm.Encoding
  ( DecodeError (..)
  , encode
  , decode
  ) where

import Data.Bits (shiftL, shiftR, testBit, (.&.), (.|.))
import HairyCairo.Casm.Instruction

-- | Why a word is not an instruction.
data DecodeError
  = TooWide
  | UnknownExtension !Integer
  | NotOneHot !String
  | ResWithJnz
  | ApUpdateWithCall
  deriving stock (Eq, Show)

flagsShift, extensionShift :: Int
flagsShift = 48
extensionShift = 63

bias :: Integer
bias = 2 ^ (15 :: Int)

-- | Encodes the instruction word (the immediate, if any, is the next word).
encode :: Instruction -> Integer
encode i =
  (extensionCode (opcodeExtension i) `shiftL` extensionShift)
    .|. (flags `shiftL` flagsShift)
    .|. (biased (off2 i) `shiftL` 32)
    .|. (biased (off1 i) `shiftL` 16)
    .|. biased (off0 i)
  where
    biased o = fromIntegral o + bias
    bit k on = if on then 2 ^ (k :: Int) else 0
    flags =
      sum
        [ bit 0 (dstRegister i == Fp)
        , bit 1 (op0Register i == Fp)
        , bit 2 (op1Addr i == Op1Imm)
        , bit 3 (op1Addr i == Op1Fp)
        , bit 4 (op1Addr i == Op1Ap)
        , bit 5 (res i == ResAdd)
        , bit 6 (res i == ResMul)
        , bit 7 (pcUpdate i == PcJump)
        , bit 8 (pcUpdate i == PcJumpRel)
        , bit 9 (pcUpdate i == PcJnz)
        , bit 10 (apUpdate i == ApAdd)
        , bit 11 (apUpdate i == ApAdd1)
        , bit 12 (opcode i == Call)
        , bit 13 (opcode i == Ret)
        , bit 14 (opcode i == AssertEq)
        ]
    extensionCode = toInteger . fromEnum

oneHot :: String -> a -> [(Bool, a)] -> Either DecodeError a
oneHot group fallback options = case [a | (True, a) <- options] of
  [] -> Right fallback
  [a] -> Right a
  _ -> Left (NotOneHot group)

-- | Decodes an instruction word, rejecting every word 'encode' cannot produce.
decode :: Integer -> Either DecodeError Instruction
decode w
  | w < 0 || w `shiftR` 65 /= 0 = Left TooWide
  | otherwise = do
      ext <- case w `shiftR` extensionShift of
        e | e <= 3 -> Right (toEnum (fromInteger e))
        e -> Left (UnknownExtension e)
      let f = (w `shiftR` flagsShift) .&. 0x7fff
          b = testBit f
          reg k = if b k then Fp else Ap
          off k = fromInteger (((w `shiftR` k) .&. 0xffff) - bias)
      op1 <- oneHot "op1_addr" Op1Op0 [(b 2, Op1Imm), (b 3, Op1Fp), (b 4, Op1Ap)]
      pc <- oneHot "pc_update" PcRegular [(b 7, PcJump), (b 8, PcJumpRel), (b 9, PcJnz)]
      r <-
        if pc == PcJnz
          then if b 5 || b 6 then Left ResWithJnz else Right ResUnconstrained
          else oneHot "res" ResOp1 [(b 5, ResAdd), (b 6, ResMul)]
      op <- oneHot "opcode" Nop [(b 12, Call), (b 13, Ret), (b 14, AssertEq)]
      ap <-
        if op == Call
          then if b 10 || b 11 then Left ApUpdateWithCall else Right ApAdd2
          else oneHot "ap_update" ApRegular [(b 10, ApAdd), (b 11, ApAdd1)]
      pure (Instruction (off 0) (off 16) (off 32) (reg 0) (reg 1) op1 r pc ap op ext)
