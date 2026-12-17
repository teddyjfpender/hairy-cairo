-- | The reference Sierra to CASM compiler. Skeleton: it compiles only the empty-return function.
-- Libfunc lowering is added one @libfuncs/<id>/@ at a time, each reproducing upstream byte for
-- byte before any improvement (see @docs/spec/07-optimiser.md@).
module HairyCairo.Compile
  ( CompileError (..)
  , compileProgram
  ) where

import HairyCairo.Casm.Instruction (Instruction, retInstruction)
import HairyCairo.Sierra.Program (Program (..))

-- | Why compilation stopped.
newtype CompileError = Unsupported String
  deriving stock (Eq, Show)

-- | Compiles every statement in order.
compileProgram :: Program -> Either CompileError [Instruction]
compileProgram = fmap concat . traverse statement . programStatements
  where
    statement "return();" = Right [retInstruction]
    statement other = Left (Unsupported other)
