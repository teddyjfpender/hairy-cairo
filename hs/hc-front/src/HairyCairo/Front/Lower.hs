-- | Lowered: the flat-block, SSA, ownership-explicit IR (docs/spec/15-front-end.md §15.4; the
-- Haskell form of 03 §3.3 LIR), modelled on upstream @cairo-lang-lowering-2.19.6/src/objects.rs@
-- (cited, not copied). Seeded by fe-syntax as a skeleton; owned and extended by fe-lower.
module HairyCairo.Front.Lower
  ( LVar (..)
  , BlockId (..)
  , LVarInfo (..)
  , LStatement (..)
  , MatchInfo (..)
  , MatchArmL (..)
  , BlockEnd (..)
  , LBlock (..)
  , LFunction (..)
  , LProgram (..)
  ) where

import Data.Map.Strict (Map)
import HairyCairo.Front.Core (QualName, Ty)

-- | An SSA variable.
newtype LVar = LVar Int
  deriving stock (Eq, Ord, Show)

-- | A block of a function.
newtype BlockId = BlockId Int
  deriving stock (Eq, Ord, Show)

-- | A variable's type (monomorphic).
newtype LVarInfo = LVarInfo {lvarTy :: Ty}
  deriving stock (Eq, Show)

-- | Statements (upstream @Statement@).
data LStatement
  = LConst LVar Integer
  | LCall QualName [LVar] [LVar]
  | LStructConstruct LVar [LVar]
  | LStructDestructure LVar [LVar]
  | LEnumConstruct LVar Int LVar
  | LSnapshot LVar LVar LVar
  | LDesnap LVar LVar
  | LIntoBox LVar LVar
  | LUnbox LVar LVar
  | LDup LVar LVar LVar
  | LDrop LVar
  deriving stock (Eq, Show)

-- | A branching extern call or an enum match.
data MatchInfo
  = MatchExtern QualName [LVar] [MatchArmL]
  | MatchEnum LVar [MatchArmL]
  deriving stock (Eq, Show)

-- | A match arm: target block and the variables it binds.
data MatchArmL = MatchArmL BlockId [LVar]
  deriving stock (Eq, Show)

-- | Block ends (upstream @BlockEnd@ without @NotSet@, INV-LOW-7).
data BlockEnd
  = EndReturn [LVar]
  | EndPanic LVar
  | EndGoto BlockId [(LVar, LVar)]
  | EndMatch MatchInfo
  deriving stock (Eq, Show)

-- | A flat block.
data LBlock = LBlock {lblockStmts :: [LStatement], lblockEnd :: BlockEnd}
  deriving stock (Eq, Show)

-- | A lowered function.
data LFunction = LFunction
  { lfnName :: QualName
  , lfnParams :: [LVar]
  , lfnVars :: Map LVar LVarInfo
  , lfnBlocks :: Map BlockId LBlock
  , lfnEntry :: BlockId
  }
  deriving stock (Eq, Show)

-- | A lowered program.
newtype LProgram = LProgram {lprogFunctions :: [LFunction]}
  deriving stock (Eq, Show)
