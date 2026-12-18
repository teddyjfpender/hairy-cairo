module Main (main) where

import HairyCairo.Opt.O2.Checked (runChecked)
import HairyCairo.Opt.O2.Unroll (unrollProgram)

main :: IO ()
main = runChecked "unroll" unrollProgram
