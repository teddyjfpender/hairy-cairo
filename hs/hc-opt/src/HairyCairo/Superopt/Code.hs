-- | Relocatable code: a CASM program as per-function lists of labelled items, so a pass can
-- delete, insert and copy instructions and have every relative jump and call recomputed.
--
-- Every item carries labels: the old pc it came from (one per original instruction) and the
-- labels of deleted items that fell through to it. Copies get fresh negative labels. A relative
-- jump, @jnz@ or call names its target by label, never by offset, until 'assemble'.
module HairyCairo.Superopt.Code
  ( Item (..)
  , FnCode (..)
  , Program (..)
  , fromDoc
  , assemble
  , freshLabel
  , itemTarget
  , retarget
  ) where

import qualified Data.Map.Strict as Map
import Data.List (sortOn)
import HairyCairo.Opt.O2.Casm

-- | One instruction with its labels and (for relative control flow) its target label.
data Item = Item {itLabels :: ![Int], itInstr :: !Instr, itTarget :: !(Maybe Int)}
  deriving stock (Eq, Show)

-- | A function: its header and items in layout order.
data FnCode = FnCode {fcFunc :: !Func, fcItems :: ![Item]}
  deriving stock (Eq, Show)

-- | A program: functions in layout order, and the next fresh label.
data Program = Program {pgFns :: ![FnCode], pgNextLabel :: !Int}
  deriving stock (Eq, Show)

-- | The relative target offset an instruction encodes, if any.
relTarget :: Instr -> Maybe Integer
relTarget i = case iBody i of
  BJump (DImm k) True -> Just k
  BJnz (DImm k) _ -> Just k
  BCall (DImm k) True -> Just k
  _ -> Nothing

-- | The target label of an item, if it jumps or calls.
itemTarget :: Item -> Maybe Int
itemTarget = itTarget

-- | Points an item's relative control flow at another label.
retarget :: Int -> Item -> Item
retarget l it = it {itTarget = Just l}

-- | Splits a document into functions (by entry) and labels every instruction with its pc.
fromDoc :: CasmDoc -> Either String Program
fromDoc (CasmDoc fs is) = do
  let pcs = scanl (+) 0 (map instrSize is)
      items = [Item [pc] i (fmap ((pc +) . fromInteger) (relTarget i)) | (pc, i) <- zip pcs is]
      size = last pcs
      sorted = sortOn fEntry fs
  case sorted of
    f : _ | fEntry f /= 0 -> Left "the first function does not start at pc 0"
    [] -> Left "no functions"
    _ -> pure ()
  let ends = map fEntry (drop 1 sorted) <> [size]
      split f e = FnCode f [it | it@(Item (pc : _) _ _) <- items, pc >= fEntry f, pc < e]
  pure (Program (zipWith split sorted ends) (-1))

-- | A fresh label (negative, never an old pc).
freshLabel :: Program -> (Int, Program)
freshLabel p = (pgNextLabel p, p {pgNextLabel = pgNextLabel p - 1})

-- | Lays the program out: assigns pcs, resolves every target label to a relative offset and
-- every function entry to its first item's pc. Also returns the old-pc to new-pc map (every
-- label that is an old pc, i.e. >= 0).
assemble :: Program -> Either String (CasmDoc, [(Int, Int)])
assemble (Program fns _) = do
  let items = concatMap fcItems fns
      sizes = map (instrSize . itInstr) items
      pcs = scanl (+) 0 sizes
      labelPc = Map.fromList [(l, pc) | (pc, it) <- zip pcs items, l <- itLabels it]
      resolve pc it = case itTarget it of
        Nothing -> Right (itInstr it)
        Just l -> case Map.lookup l labelPc of
          Nothing -> Left ("unresolved label " <> show l)
          Just t -> Right (setTarget (toInteger (t - pc)) (itInstr it))
  is' <- sequence (zipWith resolve pcs items)
  fs' <- mapM entryOf fns
  let pcMap = [(l, pc) | (pc, it) <- zip pcs items, l <- itLabels it, l >= 0]
  pure (CasmDoc fs' is', sortOn fst pcMap)
  where
    entryOf (FnCode f its) = case its of
      Item (l : _) _ _ : _ -> do
        let pcs = scanl (+) 0 (map (instrSize . itInstr) (concatMap fcItems fns))
            firstLabels = [(l', pc) | (pc, it) <- zip pcs (concatMap fcItems fns), l' <- itLabels it]
        case lookup l firstLabels of
          Just pc -> Right f {fEntry = pc}
          Nothing -> Left ("no entry for " <> fName f)
      _ -> Left ("function " <> fName f <> " has no labelled first item")
    setTarget k i = case iBody i of
      BJump (DImm _) True -> i {iBody = BJump (DImm k) True}
      BJnz (DImm _) c -> i {iBody = BJnz (DImm k) c}
      BCall (DImm _) True -> i {iBody = BCall (DImm k) True}
      _ -> i
