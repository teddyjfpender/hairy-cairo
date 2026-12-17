module Main (main) where

import qualified Data.Map.Strict as Map
import HairyCairo.Core.Felt (felt, feltValue, prime, signedValue)
import HairyCairo.Core.Resources (ResourceReport (..), emptyReport)
import TestKit (runTests, test, unit)

main :: IO ()
main =
  runTests
    [ unit "prime is the STARK prime" (prime == 3618502788666131213697322783095070105623107215331596699973092056135872020481)
    , test "felt reduces into range" (\n -> let v = feltValue (felt n) in 0 <= v && v < prime)
    , test "addition is modular" (\a b -> felt a + felt b == felt (a + b))
    , test "signed value round-trips small integers" (\n -> signedValue (felt n) == n)
    , unit "empty report is empty" (builtins emptyReport == Map.empty && steps emptyReport == 0)
    ]
