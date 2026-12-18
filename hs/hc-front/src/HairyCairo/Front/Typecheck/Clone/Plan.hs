-- | The same candidate list drives trait selection and construction of a
-- clone. A user-declared Clone and the blanket Copy impl can both apply.
module HairyCairo.Front.Typecheck.Clone.Plan
  ( Plan(..), candidates, requirements, owner
  ) where

import Data.List (nub)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import HairyCairo.Front.Core
import HairyCairo.Front.Types

data Plan
  = Copy
  | ByteArray
  | Sequence Ty
  | Aggregate Bool [Ty]

owner :: QualName
owner = QualName ["core","clone","Clone"]

candidates :: Program -> Ty -> [Plan]
candidates program t = case t of
  TyCon (QualName ["$parameter",_]) _ -> []
  _ -> [Copy | implicit] ++ explicit
  where
    implicit = copyable program t
    structural = [Aggregate isEnum (map snd fields) | Just (isEnum,fields) <- [shape (progTypes program) t]]
    explicit = case t of
      Named "ByteArray" -> [ByteArray]
      Named family | family `elem` ["ByteArrayIter","ByteSpanIter"] -> structural
      App "Array" item -> [Sequence item]
      App family _ | family `elem` ["ArrayIter","Range","RangeInclusive","RangeIterator","RangeInclusiveIterator"] ->
        structural
      TyTuple _ | not implicit -> structural
      TyFixedArray {} | not implicit -> structural
      TyCon q _ | Just derives <- Map.lookup q (progDerives program), Set.member "Clone" derives -> structural
      _ -> []

requirements :: Plan -> [(Text,Ty)]
requirements = \case
  Copy -> []
  ByteArray -> []
  Sequence item -> [("Clone",item),("Drop",item)]
  Aggregate _ fields -> [("Clone",ty) | ty <- nub fields, ty /= unit]
