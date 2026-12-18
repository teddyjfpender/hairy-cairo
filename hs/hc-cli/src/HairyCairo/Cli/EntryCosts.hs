-- | Entry statement indices and Const costs have a deliberately small
-- JSON grammar. Preserve numeric spelling and every key occurrence so
-- duplicate entries cannot disappear during object decoding.
module HairyCairo.Cli.EntryCosts (parseEntryCosts) where

import Control.Monad (when)
import qualified Data.ByteString.Char8 as BS
import Data.Int (Int32)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

type Input = BS.ByteString

parseEntryCosts :: Input -> Either String (Map Int Int)
parseEntryCosts input = do
  body <- expect '{' (spaces input)
  case BS.uncons (spaces body) of
    Just ('}',rest) -> done Map.empty rest
    _ -> pairs Map.empty body
  where
    pairs costs raw = do
      key <- expect '"' (spaces raw)
      (index,suffix) <- number (maxBound :: Int) key
      next <- expect '"' suffix
      start <- expect ':' (spaces next)
      (amount,more) <- number (fromIntegral (maxBound :: Int32)) (spaces start)
      when (Map.member index costs) (Left ("duplicate entry statement " <> show index))
      let updated = Map.insert index amount costs
      case BS.uncons (spaces more) of
        Just (',',rest) -> pairs updated rest
        Just ('}',rest) -> done updated rest
        _ -> Left "expected comma or closing brace after entry cost"
    done costs rest
      | BS.null (spaces rest) = Right costs
      | otherwise = Left "trailing data after entry costs"

spaces :: Input -> Input
spaces = BS.dropWhile (`elem` [' ', '\n', '\r', '\t'])

expect :: Char -> Input -> Either String Input
expect expected raw = case BS.uncons raw of
  Just (c,rest) | c == expected -> Right rest
  _ -> Left ("expected " <> show expected <> " in entry costs")

-- Accumulate in Int with a precondition on each digit. A very long
-- numeric input must never wrap to a valid entry index or gas cost.
number :: Int -> Input -> Either String (Int,Input)
number limit raw = case BS.uncons raw of
  Just ('0',rest) -> Right (0,rest)
  Just (c,_) | digit c -> go 0 raw
  _ -> Left "expected an unsigned decimal integer in entry costs"
  where
    digit c = c >= '0' && c <= '9'
    go acc input = case BS.uncons input of
      Just (c,rest) | digit c ->
        let d = fromEnum c - fromEnum '0'
        in if acc > (limit - d) `quot` 10
            then Left "entry cost or statement out of range"
            else go (10 * acc + d) rest
      _ -> Right (acc,input)
