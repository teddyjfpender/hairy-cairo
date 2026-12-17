{-# LANGUAGE OverloadedStrings #-}

-- | The @hc-o2@ command: @o2-casm/v0@ JSON in (upstream's CASM for O1's Sierra), O2 CASM JSON and
-- an UNCHECKED @hc-cert/casm-o2/v0@ certificate out, a JSON report on stdout.
--
-- > hc-o2 <in.casm.json> -o <out.casm.json> --cert <cert.json> [--sierra <program.sierra.json>]
-- >       [--no-rotate] [--no-copies] [--no-iv] [--no-const] [--v1 <in-v1.json> <out-v1.json>]
--
-- Exit 0 written; 2 usage or I/O error; 3 refused (nothing written).
module HairyCairo.Opt.O2.Driver
  ( main
  ) where

import Data.Aeson (eitherDecodeStrict', encode, object, (.=))
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy.Char8 as BL
import HairyCairo.Opt.O2.Casm (CasmDoc (..), decodeDoc, encodeDoc, instrSize)
import HairyCairo.Opt.O2.Certificate (o2CertificateJson, remapV1)
import HairyCairo.Opt.O2.Loop
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.IO (hPutStrLn, stderr)

data Args = Args
  { aIn :: Maybe FilePath
  , aOut :: Maybe FilePath
  , aCert :: Maybe FilePath
  , aSierra :: Maybe FilePath
  , aOpts :: O2Options
  , aV1 :: Maybe (FilePath, FilePath)
  }

parse :: [String] -> Args -> Either String Args
parse [] a = Right a
parse ("-o" : f : r) a = parse r a {aOut = Just f}
parse ("--cert" : f : r) a = parse r a {aCert = Just f}
parse ("--sierra" : f : r) a = parse r a {aSierra = Just f}
parse ("--v1" : i : o : r) a = parse r a {aV1 = Just (i, o)}
parse ("--no-rotate" : r) a = parse r a {aOpts = (aOpts a) {o2Rotate = False}}
parse ("--no-copies" : r) a = parse r a {aOpts = (aOpts a) {o2Copies = False}}
parse ("--no-iv" : r) a = parse r a {aOpts = (aOpts a) {o2InductionVar = False}}
parse ("--no-const" : r) a = parse r a {aOpts = (aOpts a) {o2ConstFold = False}}
parse (f : r) a | Nothing <- aIn a, take 1 f /= "-" = parse r a {aIn = Just f}
parse (x : _) _ = Left ("unexpected argument " <> x)

die' :: Int -> String -> IO a
die' code msg = hPutStrLn stderr ("hc-o2: " <> msg) >> exitWith (ExitFailure code)

main :: IO ()
main = do
  argv <- getArgs
  args <- either (die' 2) pure (parse argv (Args Nothing Nothing Nothing Nothing defaultO2Options Nothing))
  (input, out, cert) <- case (aIn args, aOut args, aCert args) of
    (Just i, Just o, Just c) -> pure (i, o, c)
    _ -> die' 2 "usage: hc-o2 <in.casm.json> -o <out.casm.json> --cert <cert.json> [--sierra <f>] [--no-rotate] [--no-copies] [--no-iv] [--no-const]"
  bytes <- BS.readFile input
  doc <- either (die' 2) pure (eitherDecodeStrict' bytes >>= decodeDoc)
  case o2ProgramMap (aOpts args) doc of
    Left why -> die' 3 ("refused: " <> why)
    Right (doc', loops, pcMap) -> do
      BL.writeFile out (encode (encodeDoc "hc-o2 (hs/hc-opt) on upstream cairo-lang 2.19.6 CASM" doc') <> "\n")
      BL.writeFile cert (encode (o2CertificateJson input out (aSierra args) loops pcMap) <> "\n")
      case aV1 args of
        Nothing -> pure ()
        Just (v1In, v1Out) -> do
          v1 <- either (die' 2) pure . eitherDecodeStrict' =<< BS.readFile v1In
          let size = sum . map instrSize . docInstrs
              rewritten = [lrFunction l | l@(LoopReport _ (Right _)) <- loops]
          v1' <- either (die' 3) pure (remapV1 v1 (docFunctions doc) rewritten pcMap (size doc) (size doc'))
          BL.writeFile v1Out (encode v1' <> "\n")
      BL.putStrLn
        ( encode
            ( object
                [ "loops" .= map loopReportJson loops
                , "certificate" .= cert
                , "status" .= ("UNCHECKED" :: String)
                ]
            )
        )
