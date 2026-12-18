-- | Flat SSA blocks. An edge to a shared continuation binds its parameters
-- simultaneously. A branching libfunc defines different outputs on each edge.
module HairyCairo.Front.Lower.IR
  ( LVar (..), BlockId (..), LVarInfo (..), LArg (..), Op (..), plain, typed
  , LStatement (..), MatchArmL (..), BlockEnd (..), LBlock (..)
  , LFunction (..), LProgram (..), blockOrder, useCount
  ) where

import Data.List (foldl')
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import HairyCairo.Front.Core (QualName, Ty, TypeDecl)
import HairyCairo.Front.Syntax (Span)

newtype LVar = LVar Int
  deriving stock (Eq, Ord, Show)

newtype BlockId = BlockId Int
  deriving stock (Eq, Ord, Show)

data LVarInfo = LVarInfo {lvarTy :: Ty, lvarSpan :: Span}
  deriving stock (Eq, Show)

data LArg = Type Ty | Value Integer | UserFn QualName
  deriving stock (Eq, Ord, Show)

data Op = Op Text [LArg]
  deriving stock (Eq, Ord, Show)

plain :: Text -> Op
plain n = Op n []

typed :: Text -> Ty -> Op
typed n t = Op n [Type t]

data LStatement = Invoke Op [LVar] [LVar]
  deriving stock (Eq, Show)

data MatchArmL = MatchArmL BlockId [LVar]
  deriving stock (Eq, Show)

data BlockEnd
  = EndReturn [LVar]
  | EndGoto BlockId [(LVar, LVar)] -- ^ (destination, source) pairs
  | EndMatch Op [LVar] [MatchArmL]
  deriving stock (Eq, Show)

data LBlock = LBlock {lblockStmts :: [LStatement], lblockEnd :: BlockEnd}
  deriving stock (Eq, Show)

data LFunction = LFunction
  { lfnName :: QualName
  , lfnParams :: [LVar]
  , lfnReturns :: [Ty]
  , lfnVars :: Map LVar LVarInfo
  , lfnBlocks :: Map BlockId LBlock
  , lfnEntry :: BlockId
  }
  deriving stock (Eq, Show)

data LProgram = LProgram
  { lprogTypes :: Map QualName TypeDecl
  , lprogFunctions :: [LFunction]
  }
  deriving stock (Eq, Show)

useCount :: LFunction -> LVar -> Int
useCount fn = count
  where
    inputs (LBlock ss end) = concat [args | Invoke _ args _ <- ss] <> case end of
      EndMatch _ xs _ -> xs
      EndGoto _ pairs -> map snd pairs
      EndReturn xs -> xs
    used = Map.fromListWith (+) [(v, 1 :: Int) | block <- Map.elems (lfnBlocks fn), v <- inputs block]
    count v = Map.findWithDefault 0 v used

-- | Reverse postorder, visiting the fallthrough last. Loops are function
-- calls by now, so all branches point forward in this order.
blockOrder :: LFunction -> [BlockId]
blockOrder fn = snd (walk (Set.empty, []) (lfnEntry fn))
  where
    walk acc@(seen, result) bid
      | Set.member bid seen = acc
      | otherwise =
          let edges = case lblockEnd <$> Map.lookup bid (lfnBlocks fn) of
                Just (EndGoto to _) -> [to]
                Just (EndMatch _ _ arms) -> reverse [to | MatchArmL to _ <- arms]
                _ -> []
              (seen', rest) = foldl' walk (Set.insert bid seen, result) edges
          in (seen', bid : rest)
