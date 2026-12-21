-- | Standalone access to the same plans that the optimizer scores.
module Main (main) where

import Data.Aeson (encode)
import qualified Data.ByteString.Lazy.Char8 as BS
import HairyCairo.Opt.O2.Casm (encodeDoc)
import HairyCairo.Opt.O2.Convolution (generate, plans)
import System.Environment (getArgs)
import System.Exit (die)
import Text.Read (readMaybe)

main :: IO ()
main = do
  args <- getArgs
  case args of
    [name,size] | Just plan <- lookup name plans, Just n <- readMaybe size,
                  n `elem` [4,8,16,32,64,128] ->
        BS.putStrLn (encode (encodeDoc "hc-convolution" (generate n plan)))
    _ -> die "usage: hc-convolution (direct|kar2|kar4|kar8|ntt) (4|8|16|32|64|128)"
