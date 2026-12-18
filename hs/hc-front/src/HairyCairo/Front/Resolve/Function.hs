{-# LANGUAGE PatternSynonyms #-}

-- | Cairo's sealed function traits. Keep the environment type, input tuple
-- and associated result together for named and anonymous impl parameters.
module HairyCairo.Front.Resolve.Function
  ( Mode (..), Bound (..), owner, mode, bare, shapeOf, witness, project
  ) where

import HairyCairo.Front.Core
import HairyCairo.Front.Types (pattern Callable)

data Mode = Shared | Once deriving stock (Eq,Show)

data Bound = Bound Mode Ty Ty Ty deriving stock (Eq,Show)

owner :: Mode -> QualName
owner m = QualName ["core","ops","function",if m == Shared then "Fn" else "FnOnce"]

mode :: QualName -> Maybe Mode
mode (QualName ["core","ops",name]) = bare (QualName [name])
mode (QualName ["core","ops","function",name]) = bare (QualName [name])
mode _ = Nothing

bare :: QualName -> Maybe Mode
bare (QualName ["Fn"]) = Just Shared
bare (QualName ["FnOnce"]) = Just Once
bare _ = Nothing

shapeOf :: Mode -> Ty -> Maybe Bound
shapeOf m t = inspect t
  where
    inspect (TySnapshot inner) = inspect inner
    inspect (Callable _ inputs result _) = Just (Bound m t (TyTuple inputs) result)
    inspect _ = Nothing

witness :: Bound -> GenericArgC
witness (Bound m t args out) = GImpl (owner m) (map GType [t,args,out])

project :: GenericArgC -> Maybe Bound
project (GImpl q [GType t,GType args,GType out]) = (\m -> Bound m t args out) <$> mode q
project _ = Nothing
