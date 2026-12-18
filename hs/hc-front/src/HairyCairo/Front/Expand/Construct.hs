-- | Syntax constructors for generated macro code. Generated names stay local
-- to a block. The expansion context supplies a prefix absent from the source.
module HairyCairo.Front.Expand.Construct
  ( Expansion
  , invalid
  , unsupported
  , decimal
  , integer
  , path
  , variable
  , arg
  , refArg
  , call
  , local
  , statement
  , block
  , array
  ) where

import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Syntax
import HairyCairo.Front.Syntax.Token (SyntaxError (..))

type Expansion = Either SyntaxError

invalid, unsupported :: Span -> Text -> Expansion a
invalid a = Left . SyntaxError "FE-SEM-1" a
unsupported a = Left . SyntaxError "FE-SEM-0" a

decimal :: Show a => a -> Text
decimal = T.pack . show

integer :: Span -> Integer -> Expr Span
integer a n
  | n < 0 = EUnary a UMinus (ELiteral a (decimal (negate n)))
  | otherwise = ELiteral a (decimal n)

path :: Span -> Text -> Path Span
path a name = Path a False [Segment a (Ident a part) Nothing | part <- T.splitOn "::" name]

variable :: Span -> Text -> Expr Span
variable a = EPath . path a

arg, refArg :: Expr Span -> Arg Span
arg e = Arg (exprAnn e) [] (ArgUnnamed e)
refArg e = Arg (exprAnn e) [ModRef] (ArgUnnamed e)

call :: Span -> Text -> [Arg Span] -> Expr Span
call a name = EFunctionCall a (path a name)

local :: Span -> [Modifier] -> Text -> Maybe (Expr Span) -> Expr Span -> Statement Span
local a mods name ty value = SLet a [] patternNode ty value Nothing
  where
    patternNode = case mods of
      [] -> PPath (path a name)
      _ -> PIdentifier a mods (Ident a name)

statement :: Span -> Expr Span -> Statement Span
statement a e = SExpr a [] e True

block :: Span -> [Statement Span] -> Expr Span -> Expr Span
block a body result = EBlock (Block a (body ++ [SExpr a [] result False]))

-- | The mutable builder is scoped to this expression. Arguments retain their
-- own spans, order and evaluation count, including for nested array literals.
array :: Span -> Text -> [Arg Span] -> Expr Span
array a prefix elements = block a (binding : map append elements) builder
  where
    name = prefix <> "array"
    builder = variable a name
    binding = local a [ModMut] name Nothing (call a "ArrayTrait::new" [])
    append x = statement a (EBinary a builder BDot (call a "append" [x]))
