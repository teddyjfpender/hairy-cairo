module Main (main) where

import HairyCairo.Opt.O2.Checked (runLocalPlan)
import HairyCairo.Opt.O2.Product (productProgram)

main :: IO ()
main = runLocalPlan "product" productProgram
