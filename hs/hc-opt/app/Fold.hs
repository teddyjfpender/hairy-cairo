module Main (main) where

import HairyCairo.Opt.O2.Checked (runPlanned)
import HairyCairo.Opt.O2.Fold (foldProgram)

main :: IO ()
main = runPlanned "fold" foldProgram
