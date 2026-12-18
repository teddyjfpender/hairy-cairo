{-# LANGUAGE OverloadedStrings #-}

-- | Feed (0,n) to a pure loop directly from a typed unsigned entry point.
-- The checker matches the complete original and replacement blocks.
module HairyCairo.Opt.O2.ZeroRange (zeroRange) where

import Control.Monad (guard)
import Data.Aeson (Value, object, (.=))
import Data.List (sortOn)
import qualified Data.Map.Strict as Map
import HairyCairo.Opt.O2.Casm
import HairyCairo.Opt.O2.Rewrite (Block)
import HairyCairo.Sierra.Program

ap :: Int -> Cell
ap = Cell AP

fp :: Int -> Cell
fp = Cell FP

push :: Res -> Instr
push r = Instr (BAssert (ap 0) r) True []

comparison :: Value
comparison = object ["TestLessThan" .= object
  [ "dst" .= cell 0, "lhs" .= object ["Deref" .= cell (-1)]
  , "rhs" .= object ["Immediate" .= ("0x100000000000000000000000000000000" :: String)] ]]
  where
    cell i = object ["register" .= ("AP" :: String), "offset" .= (i :: Int)]

prologue :: Cell -> [Instr]
prologue rc =
  [ Instr (BAddAp (RImm 1)) False []
  , push (RImm 0)
  , Instr (BAssert (fp (-3)) (RBin OAdd (ap 0) (DCell (ap (-1))))) True []
  , Instr (BJnz (DImm 7) (ap 0)) True [comparison]
  , push (RBin OAdd (ap (-2)) (DImm (2 ^ (128 :: Int))))
  , Instr (BAssert (ap (-1)) (RDD rc 0)) False []
  , Instr (BJump (DImm 9) True) False []
  , Instr (BAssert (ap (-2)) (RDD rc 0)) False []
  , advance, push (RCell (ap (-4))), endpoint
  , Instr (BJump (DImm 6) True) False []
  , advance, endpoint, endpoint
  ]
  where
    advance = push (RBin OAdd rc (DImm 1))
    endpoint = push (RCell (fp (-3)))

argument :: Int -> Instr -> Bool
argument off (Instr (BAssert (Cell AP 0) r) True []) = case r of
  RImm _ -> True
  RCell (Cell FP n) -> n > off && n < -3
  _ -> False
argument _ _ = False

-- | Called only when the second function admits a power rewrite.
zeroRange :: Program -> Func -> Block -> Maybe ([Instr], Value)
zeroRange prog fn block = do
  [first, loop] <- pure (sortOn fnEntry (progFunctions prog))
  guard (fEntry fn == 0 && fEntryStatement fn == Just 0 && fnEntry first == 0 && fnEntry loop > 0)
  let decls = Map.fromList [(tdId t, tdLong t) | t <- progTypes prog]
      decl t = Map.lookup t decls
  rcTy : rest <- pure (fnParamTypes first)
  end : inputs <- pure (reverse rest)
  [cursor, result] <- pure (fnRetTypes first)
  LongId "RangeCheck" [] <- decl rcTy
  LongId "felt252" [] <- decl result
  LongId unsigned [] <- decl end
  guard (cursor == rcTy && elem unsigned ["u8", "u16", "u32", "u64", "u128"])
  guard (all (== result) inputs && fParams fn == length inputs + 2 && fReturns fn == 2)
  range : carried <- pure (fnParamTypes loop)
  LongId "IntRange" [ArgType bound] <- decl range
  guard (bound == end && not (null carried) && all (== result) carried)
  guard (fnRetTypes loop == fnParamTypes loop)
  let k = length carried
      off = -fParams fn - 2
      rc = fp off
      prefix = prologue rc
      (base, after) = splitAt (length prefix) (map snd block)
      (args, tailCode) = splitAt k after
      save = Instr (BAssert (fp 0) (RCell (ap (-k - 3)))) False []
      call = Instr (BCall (DImm 5) True) False []
      finish ptr slot = [call, push (RCell ptr), push (RCell (ap slot)), Instr BRet False []]
  guard (base == prefix && length args == k && all (argument off) args)
  [_, _, _, Instr (BAssert _ (RCell (Cell AP slot))) _ _, _] <- pure tailCode
  guard (slot >= -k - 1 && slot <= -2 && tailCode == save : finish (fp 0) slot)
  let code = [push (RImm 0), push (RCell (fp (-3)))] <> args <> finish rc slot
  pure (code, object ["function" .= fName fn, "kind" .= ("zero_range" :: String)])
