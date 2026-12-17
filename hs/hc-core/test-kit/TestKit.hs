-- | A minimal test runner shared by every package's test-suite (included via hs-source-dirs).
-- Each test is a named QuickCheck property; unit tests use 'once'.
module TestKit
  ( Test
  , test
  , unit
  , runTests
  ) where

import Control.Monad (unless)
import System.Exit (exitFailure)
import Test.QuickCheck (Property, Result, Testable, isSuccess, once, property, quickCheckWithResult, stdArgs)
import qualified Test.QuickCheck as QC

-- | A named property.
data Test = Test String Property

-- | A property checked on random inputs.
test :: Testable p => String -> p -> Test
test name = Test name . property

-- | A property checked once (a unit test).
unit :: Testable p => String -> p -> Test
unit name = Test name . once

run :: Test -> IO Bool
run (Test name prop) = do
  putStrLn ("- " <> name)
  result <- quickCheckWithResult stdArgs {QC.chatty = True} prop :: IO Result
  pure (isSuccess result)

-- | Runs all tests; exits non-zero if any fails.
runTests :: [Test] -> IO ()
runTests tests = do
  results <- traverse run tests
  let failures = length (filter not results)
  putStrLn (show (length tests - failures) <> "/" <> show (length tests) <> " passed")
  unless (failures == 0) exitFailure
