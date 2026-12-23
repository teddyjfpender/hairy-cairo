-- | Cell expressions: what a Sierra variable "is" in CASM terms, possibly not yet materialised
-- (deferred). Mirrors upstream @cairo-lang-casm-2.22.0/src/cell_expression.rs@ and
-- @ap_change.rs@ (cited, not copied).
module HairyCairo.Casm.Expression
  ( CellOperator (..)
  , CellExpr (..)
  , ApChange (..)
  , ApChangeError (..)
  , cellApplyKnown
  , exprApplyKnown
  , exprApplyApChange
  , exprCanApplyUnknown
  , resApplyKnown
  , dOrIApplyKnown
  , toDeref
  , toDerefOrImm
  , toDerefWithOffset
  , toBuffer
  , addWithConst
  , renderCellExpr
  ) where

import Data.Int (Int16)
import HairyCairo.Casm.Instruction (Register (..))
import HairyCairo.Casm.Operand

-- | The four operators a deferred expression may carry.
data CellOperator = CAdd | CSub | CMul | CDiv
  deriving stock (Eq, Ord, Show)

-- | A value expressed in terms of memory cells.
data CellExpr
  = EDeref !CellRef
  | EDoubleDeref !CellRef !Int16
  | EImm !Integer
  | EBinOp !CellOperator !CellRef !DerefOrImm
  deriving stock (Eq, Ord, Show)

-- | How far @ap@ moved.
data ApChange = Known !Int | Unknown
  deriving stock (Eq, Show)

-- | Why an expression cannot follow an @ap@ change.
data ApChangeError = UnknownApChange | OffsetOverflow
  deriving stock (Eq, Show)

-- | Rebases an @ap@-relative cell after @ap@ moved forward; 'Nothing' on @i16@ overflow.
cellApplyKnown :: Int -> CellRef -> Maybe CellRef
cellApplyKnown n c@(CellRef r k) = case r of
  Fp -> Just c
  Ap
    | n > fromIntegral (maxBound :: Int16) -> Nothing
    | otherwise ->
        let k' = toInteger k - toInteger n
         in if k' < toInteger (minBound :: Int16) then Nothing else Just (CellRef Ap (fromInteger k'))

-- | 'cellApplyKnown' on a deref or immediate.
dOrIApplyKnown :: Int -> DerefOrImm -> Maybe DerefOrImm
dOrIApplyKnown n = \case
  Deref c -> Deref <$> cellApplyKnown n c
  i -> Just i

-- | 'cellApplyKnown' on every cell of an expression.
exprApplyKnown :: Int -> CellExpr -> Maybe CellExpr
exprApplyKnown n = \case
  EDeref c -> EDeref <$> cellApplyKnown n c
  EDoubleDeref c k -> (`EDoubleDeref` k) <$> cellApplyKnown n c
  EImm v -> Just (EImm v)
  EBinOp op a b -> EBinOp op <$> cellApplyKnown n a <*> dOrIApplyKnown n b

-- | 'cellApplyKnown' on every cell of a @res@ operand.
resApplyKnown :: Int -> ResOperand -> Maybe ResOperand
resApplyKnown n = \case
  ResDeref c -> ResDeref <$> cellApplyKnown n c
  ResDoubleDeref c k -> (`ResDoubleDeref` k) <$> cellApplyKnown n c
  ResImm v -> Just (ResImm v)
  ResBinOp op a b -> ResBinOp op <$> cellApplyKnown n a <*> dOrIApplyKnown n b

-- | An expression survives an unknown @ap@ change only if it never mentions @ap@.
exprCanApplyUnknown :: CellExpr -> Bool
exprCanApplyUnknown = \case
  EDeref c -> fpOnly c
  EDoubleDeref c _ -> fpOnly c
  EImm _ -> True
  EBinOp _ a b -> fpOnly a && case b of Deref c -> fpOnly c; Imm _ -> True
  where
    fpOnly = (== Fp) . cellRegister

-- | Applies an 'ApChange', as upstream's @ApplyApChange::apply_ap_change@.
exprApplyApChange :: ApChange -> CellExpr -> Either ApChangeError CellExpr
exprApplyApChange ch e = case ch of
  Unknown
    | exprCanApplyUnknown e -> Right e
    | otherwise -> Left UnknownApChange
  Known n -> maybe (Left OffsetOverflow) Right (exprApplyKnown n e)

-- | The cell, if the expression is a plain deref.
toDeref :: CellExpr -> Maybe CellRef
toDeref = \case
  EDeref c -> Just c
  _ -> Nothing

-- | The operand, if the expression is a deref or an immediate.
toDerefOrImm :: CellExpr -> Maybe DerefOrImm
toDerefOrImm = \case
  EDeref c -> Just (Deref c)
  EImm v -> Just (Imm v)
  _ -> Nothing

-- | @[c]@ or @[c] + k@ as a base cell and an offset.
toDerefWithOffset :: CellExpr -> Maybe (CellRef, Integer)
toDerefWithOffset = \case
  EDeref c -> Just (c, 0)
  EBinOp CAdd c (Imm k) | inRangeI32 k -> Just (c, k)
  _ -> Nothing
  where
    inRangeI32 k = k >= -(2 ^ (31 :: Int)) && k < 2 ^ (31 :: Int)

-- | A buffer pointer that can be advanced @slack@ more times without leaving @i16@.
toBuffer :: Int -> CellExpr -> Maybe CellExpr
toBuffer slack e = do
  (base, k) <- toDerefWithOffset e
  let fitsI16 x = x >= toInteger (minBound :: Int16) && x <= toInteger (maxBound :: Int16)
  if fitsI16 k && fitsI16 (k + toInteger slack) then Just (addWithConst base k) else Nothing

-- | @[c] + k@, simplified to @[c]@ when @k = 0@.
addWithConst :: CellRef -> Integer -> CellExpr
addWithConst c 0 = EDeref c
addWithConst c k = EBinOp CAdd c (Imm k)

-- | Upstream's rendering.
renderCellExpr :: CellExpr -> String
renderCellExpr = \case
  EDeref c -> renderCellRef c
  EDoubleDeref c k -> "[" <> renderCellRef c <> " + " <> show k <> "]"
  EImm v -> show v
  EBinOp op a b -> renderCellRef a <> " " <> sym op <> " " <> renderDerefOrImm b
  where
    sym = \case CAdd -> "+"; CSub -> "-"; CMul -> "*"; CDiv -> "/"
