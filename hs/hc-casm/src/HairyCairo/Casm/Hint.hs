-- | Hints: prover-supplied values attached to an instruction. Kept structured (name, named inputs,
-- named output cells) so a certificate can say which cells a hint writes and which assertions
-- constrain them (@docs/spec/04-certificates.md@ §4.4, forgery class F-HINT).
module HairyCairo.Casm.Hint
  ( Hint (..)
  , hintOutputCells
  ) where

import HairyCairo.Casm.Operand (CellRef, ResOperand)

-- | A core hint, e.g. @TestLessThan { lhs, rhs } into { dst }@.
data Hint = Hint
  { hintName :: !String
  , hintInputs :: ![(String, ResOperand)]
  , hintOutputs :: ![(String, CellRef)]
  }
  deriving stock (Eq, Show)

-- | The cells a hint writes.
hintOutputCells :: Hint -> [CellRef]
hintOutputCells = map snd . hintOutputs
