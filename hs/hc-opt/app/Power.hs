module Main (main) where

import HairyCairo.Opt.O2.Checked (runChecked)
import HairyCairo.Opt.O2.Power (powerProgram)

main :: IO ()
main = runChecked "power" powerProgram
