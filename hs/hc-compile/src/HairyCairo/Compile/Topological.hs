-- | Upstream @reverse_topological_ordering@
-- (@cairo-lang-sierra-2.19.6/src/algorithm/topological_order.rs@, cited, not copied) over every
-- statement as a root, in index order, cycles allowed. The traversal order matters: the ap-change
-- and gas solvers visit statements in exactly this order, which decides which of several merging
-- paths is seen first.
module HairyCairo.Compile.Topological
  ( reverseTopological
  ) where

import qualified Data.IntMap.Strict as IntMap

-- | The statements in upstream's @ordering@ (each pushed once all its children are done).
reverseTopological :: Int -> (Int -> [Int]) -> [Int]
reverseTopological n children = reverse (snd (foldl root (IntMap.empty, []) [0 .. n - 1]))
  where
    inRange i = i >= 0 && i < n
    root acc r = loop acc [r]
    loop acc [] = acc
    loop acc@(status, out) (i : stack)
      | not (inRange i) = loop acc stack
      | otherwise = case IntMap.findWithDefault NotStarted i status of
          NotStarted ->
            let status' = IntMap.insert i InProgress status
                kids = [c | c <- children i, inRange c, IntMap.findWithDefault NotStarted c status' == NotStarted]
             in loop (status', out) (reverse kids <> (i : stack))
          InProgress -> loop (IntMap.insert i Done status, i : out) stack
          Done -> loop acc stack

data Visit = NotStarted | InProgress | Done
  deriving stock (Eq)
