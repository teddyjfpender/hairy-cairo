-- | The sequence of small rewrites behind the rule @superopt@. A state is the list of candidates
-- taken so far, so the engine can name it by numbers and nothing has to be kept between calls.
module HairyCairo.Superopt.Sequence
  ( Start (..)
  , start
  , step
  , open
  , replay
  ) where

import qualified Data.Map.Strict as Map
import HairyCairo.Opt.O2.Casm (Func (..))
import HairyCairo.Superopt.Code
import HairyCairo.Superopt.Flow (Flow (..), analyse)
import HairyCairo.Superopt.Rewrite

-- | The original program, and the cut label (its old pc) of each function with a loop.
data Start = Start {origin :: !Program, cuts :: ![(String, Int)]}

start :: Program -> Start
start p =
  Start p
    [ (fName (fcFunc fc), l)
    | fc <- pgFns p
    , Right fl <- [analyse p fc]
    , Just it <- [Map.lookup (flCut fl) (flItems fl)]
    , l : _ <- [itLabels it]
    ]

-- | The name of step @k@. Names sort like numbers.
step :: Int -> String
step k = let s = show k in replicate (3 - length s) '0' <> s

-- | The candidates after the ones already taken.
open :: Start -> [Candidate] -> [Candidate]
open s done = candidates defaultOpts $ case reverse done of
  c : _ -> prune (cFunction c) (cProgram c)
  [] -> origin s

replay :: Start -> [Int] -> Either String [Candidate]
replay s = go []
  where
    go done [] = Right done
    go done (k : ks) = case drop k (open s done) of
      c : _ -> go (done <> [c]) ks
      [] -> Left "no such candidate"
