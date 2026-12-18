-- | Cairo operators and binding powers (cairo-lang-parser/src/operators.rs).
-- Smaller numbers bind more tightly. Binary operators associate to the left.
module HairyCairo.Front.Syntax.Operator
  ( unaryKind
  , binaryKind
  , unaryOperator
  , binaryOperator
  , precedence
  , unaryPrecedence
  , postfixPrecedence
  , expressionPrecedence
  ) where

import Data.Map.Strict qualified as Map
import HairyCairo.Front.Syntax (BinaryOp (..), UnaryOp (..))
import HairyCairo.Front.Syntax.Token (TokenKind (..))

unaryKind :: UnaryOp -> TokenKind
unaryKind = \case
  UNot -> TNot
  UBitNot -> TBitNot
  UMinus -> TMinus
  UAt -> TAt
  UDesnap -> TMul
  URef -> TAnd

binaryKind :: BinaryOp -> TokenKind
binaryKind = fst . binaryInfo

precedence :: BinaryOp -> Int
precedence = snd . binaryInfo

unaryPrecedence, postfixPrecedence, expressionPrecedence :: Int
unaryPrecedence = precedence BMul
postfixPrecedence = 1
expressionPrecedence = precedence BEq + 1

binaryInfo :: BinaryOp -> (TokenKind, Int)
binaryInfo = \case
  BDot -> (TDot, 0)
  BMul -> (TMul, 2)
  BDiv -> (TDiv, 2)
  BMod -> (TMod, 2)
  BPlus -> (TPlus, 3)
  BMinus -> (TMinus, 3)
  BAnd -> (TAnd, 4)
  BXor -> (TXor, 5)
  BOr -> (TOr, 6)
  BEqEq -> (TEqEq, 7)
  BNeq -> (TNeq, 7)
  BLE -> (TLE, 7)
  BGE -> (TGE, 7)
  BLT -> (TLT, 7)
  BGT -> (TGT, 7)
  BAndAnd -> (TAndAnd, 8)
  BOrOr -> (TOrOr, 9)
  BDotDot -> (TDotDot, 10)
  BDotDotEq -> (TDotDotEq, 10)
  BEq -> (TEq, 11)
  BMulEq -> (TMulEq, 11)
  BDivEq -> (TDivEq, 11)
  BModEq -> (TModEq, 11)
  BPlusEq -> (TPlusEq, 11)
  BMinusEq -> (TMinusEq, 11)

unaryOperator :: TokenKind -> Maybe UnaryOp
unaryOperator = (`Map.lookup` unaryTable)
  where
    unaryTable = Map.fromList [(unaryKind op, op) | op <- [minBound .. maxBound]]

binaryOperator :: TokenKind -> Maybe BinaryOp
binaryOperator = (`Map.lookup` binaryTable)
  where
    binaryTable = Map.fromList [(binaryKind op, op) | op <- [minBound .. maxBound]]
