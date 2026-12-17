module Main (main) where

import HairyCairo.Front (FrontError (..), parseCairo)
import TestKit (runTests, unit)

main :: IO ()
main = runTests [unit "front end is an explicit placeholder" (parseCairo "fn main() {}" == Left NotYetImplemented)]
