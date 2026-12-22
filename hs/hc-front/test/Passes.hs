-- | The optional passes on hand-written blocks, with every site allowed, and
-- the selection that refuses a site whose price goes up.
module Passes (tests) where

import Data.List (isInfixOf)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import HairyCairo.Front.Core
import HairyCairo.Front.Lower
import HairyCairo.Front.Lower.Passes
import HairyCairo.Front.Syntax (Span (..))
import HairyCairo.Front.Types hiding (never, unit)
import TestKit (Test, unit)

name :: String -> QualName
name "helper" = QualName ["app","helper"]
name _ = QualName ["app","main"]

source :: Program
source = Program mempty mempty [] [name "main"] []

-- Parameters come first. All variables are field elements unless listed.
function :: String -> Int -> [(Int,Ty)] -> [LBlock] -> LFunction
function owner params types blocks =
  LFunction (name owner) (map LVar [0 .. params - 1]) [felt]
    (Map.fromList [(LVar i,LVarInfo (Map.findWithDefault felt i (Map.fromList types)) (Span 8 15)) | i <- [0 .. 20]])
    (Map.fromList (zip (map BlockId [0 ..]) blocks)) (BlockId 0)

mul, add :: Int -> Int -> Int -> LStatement
mul x y z = Invoke (plain "felt252_mul") [LVar x,LVar y] [LVar z]
add x y z = Invoke (plain "felt252_add") [LVar x,LVar y] [LVar z]

call :: [Int] -> Int -> LStatement
call xs out = Invoke (Op "function_call" [UserFn (name "helper")]) (map LVar xs) [LVar out]

block :: [LStatement] -> Int -> LBlock
block ss x = LBlock ss (EndReturn [LVar x])

body :: LFunction -> [[LStatement]]
body = map lblockStmts . Map.elems . lfnBlocks

always, denied :: Transform -> [LFunction] -> [LFunction]
always pass = fst . pass (const True)
denied pass = fst . pass (const False)

-- One unit of gas per statement, all of it paid on entry, plus a surcharge
-- for functions that a test wants to make dearer.
quote :: (LFunction -> Integer) -> [LFunction] -> Maybe (Map.Map QualName Priced)
quote extra fns = Just $ Map.fromList
  [ (lfnName f,Priced f (count f) [toInteger (count f) + extra f] Map.empty Map.empty) | f <- fns]
  where count = sum . map length . body

tests :: [Test]
tests =
  [ unit "CSE reuses a product and its sum" $
      map body (always cse [repeated]) == [[[mul 0 1 2,add 2 0 3,mul 3 3 6]]]
  , unit "CSE does nothing without permission" (denied cse [repeated] == [repeated])
  , unit "CSE keeps an operation that only one arm computed" (always cse [oneArm] == [oneArm])
  , unit "CSE reuses a result computed before a branch" $
      map body (always cse [beforeArms]) == [[[mul 0 1 4],[add 4 4 7],[]]]
  , unit "CSE leaves values that cannot be copied" (always cse [linear] == [linear])
  , unit "equal blocks become one with a parameter for the difference" $
      let out = concatMap body (always mergeBlocks [twins])
      in length out == 4 && length (filter (not . null) out) == 1
  , unit "blocks that differ in one operation stay apart" (always mergeBlocks [cousins] == [cousins])
  , unit "an unread parameter disappears from a recursive helper and its callers" $
      let out = always (trimParameters source) recursion
      in map (length . lfnParams) out == [2,1] && body (head out) == [[call [0] 2]] && body (out !! 1) == [[call [0] 3,add 3 0 4]]
  , unit "an entry point keeps its signature" $
      let entry = function "main" 2 [] [block [] 0] in always (trimParameters source) [entry] == [entry]
  , unit "a dearer site is refused and a cheaper one is kept" $
      let surcharge f = if length (concat (body f)) < 5 then 9 else 0
          partial f = if length (concat (body f)) < 4 then 9 else 0
      in improve (quote surcharge) cse [repeated] == [repeated]
         && map body (improve (quote partial) cse [repeated]) == [[[mul 0 1 2,add 2 0 3,add 2 0 5,mul 3 5 6]]]
         && improve (quote (const 0)) cse [repeated] == always cse [repeated]
  , unit "an unpriced program is left alone" (improve (const Nothing) cse [repeated] == [repeated])
  , unit "each switch has its own name" (map fst passNames == ["cse","dedup","params"] && Set.size (Set.fromList (map snd passNames)) == 3
                                        && not ("," `isInfixOf` concatMap fst passNames))
  ]
  where
    cse = shareExpressions source
    arms = EndMatch (typed "enum_match" bool) [LVar 2] [MatchArmL (BlockId 1) [LVar 5],MatchArmL (BlockId 2) [LVar 6]]
    flags = [(2,bool),(5,unitType),(6,unitType)]
    unitType = TyTuple []
    repeated = function "main" 2 [] [block [mul 0 1 2,add 2 0 3,mul 0 1 4,add 4 0 5,mul 3 5 6] 6]
    oneArm = function "main" 3 flags
      [LBlock [] arms,block [mul 0 1 7] 7,block [mul 0 1 8] 8]
    beforeArms = function "main" 3 flags
      [LBlock [mul 0 1 4] arms,block [mul 0 1 8,add 4 8 7] 7,block [] 4]
    linear = function "main" 1 [(1,App "Array" felt),(2,App "Array" felt)]
      [block [Invoke (typed "into_box" (App "Array" felt)) [LVar 0] [LVar 1],Invoke (typed "into_box" (App "Array" felt)) [LVar 0] [LVar 2]] 0]
    twins = function "main" 3 flags
      [LBlock [] arms,block [mul 0 1 7,add 7 0 8] 8,block [mul 1 0 9,add 9 1 10] 10]
    cousins = function "main" 3 flags
      [LBlock [] arms,block [mul 0 1 7,add 7 0 8] 8,block [mul 0 1 9,mul 9 0 10] 10]
    recursion =
      [ function "main" 2 [] [block [call [0,1] 2] 2]
      , function "helper" 2 [] [block [call [0,1] 3,add 3 0 4] 4] ]
