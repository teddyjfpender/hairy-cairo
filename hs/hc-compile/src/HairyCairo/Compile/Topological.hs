-- | Upstream @reverse_topological_ordering@
-- (@cairo-lang-sierra-2.22.0/src/algorithm/topological_order.rs@, cited, not copied) over every
-- statement as a root, in index order. The traversal order matters: the ap-change
-- and gas solvers visit statements in exactly this order, which decides which of several merging
-- paths is seen first.
module HairyCairo.Compile.Topological
  ( reverseTopological
  , reverseTopologicalChecked
  ) where

import Control.Monad (foldM)
import Data.Functor.Identity (runIdentity)
import qualified Data.IntMap.Strict as IntMap

-- | The statements in upstream's @ordering@ (each pushed once all its children are done).
reverseTopological :: Int -> (Int -> [Int]) -> [Int]
reverseTopological n children = runIdentity (ordering (const (pure ())) n children)

-- | Reject a dependency on an unfinished ancestor. The wallet pass must
-- be acyclic after cutting the successful withdrawal edges. AP analysis
-- and the gas excess pass deliberately allow cycles.
reverseTopologicalChecked :: Int -> (Int -> [Int]) -> Either Int [Int]
reverseTopologicalChecked = ordering Left

ordering :: Monad m => (Int -> m ()) -> Int -> (Int -> [Int]) -> m [Int]
ordering cycleAt n children = reverse . snd <$> foldM root (IntMap.empty, []) [0 .. n - 1]
  where
    inRange i = i >= 0 && i < n
    root acc r = loop acc [r]
    loop acc [] = pure acc
    loop acc@(status, out) (i : stack)
      | not (inRange i) = loop acc stack
      | otherwise = case IntMap.findWithDefault NotStarted i status of
          NotStarted -> do
            let status' = IntMap.insert i InProgress status
                pending = [(c, IntMap.findWithDefault NotStarted c status') | c <- children i, inRange c]
            mapM_ cycleAt [c | (c, InProgress) <- pending]
            loop (status', out) (reverse [c | (c, NotStarted) <- pending] <> (i : stack))
          InProgress -> loop (IntMap.insert i Done status, i : out) stack
          Done -> loop acc stack

data Visit = NotStarted | InProgress | Done
  deriving stock (Eq)
