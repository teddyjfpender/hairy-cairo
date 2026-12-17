module Main (main) where

import HairyCairo.Casm.Instruction (retInstruction)
import HairyCairo.Compile (CompileError (..), compileProgram)
import HairyCairo.Sierra.Program (Program (..), emptyProgram)
import TestKit (runTests, unit)

main :: IO ()
main =
  runTests
    [ unit "empty return compiles to ret" (compileProgram emptyProgram {programStatements = ["return();"]} == Right [retInstruction])
    , unit "unsupported statements are reported, not dropped" $
        compileProgram emptyProgram {programStatements = ["felt252_add([0], [1]) -> ([2]);"]}
          == Left (Unsupported "felt252_add([0], [1]) -> ([2]);")
    ]
