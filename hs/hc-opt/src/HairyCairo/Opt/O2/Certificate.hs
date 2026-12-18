{-# LANGUAGE OverloadedStrings #-}

-- | The O2 certificate, @hc-cert/casm-o2/v0@ (docs/spec/04-certificates.o2-addendum.md).
--
-- It relates the CASM upstream produced (the input) to the O2 CASM (the output) loop by loop:
-- the new header frame, every deleted copy with its replacement, the induction-variable rewrite
-- and the rotation. No checker entry reads it: every certificate says @"status": "UNCHECKED"@.
module HairyCairo.Opt.O2.Certificate
  ( o2CertificateJson
  , remapV1
  ) where

import Data.Aeson (Value (..), object, (.=))
import qualified Data.Aeson.KeyMap as KeyMap
import qualified Data.Map.Strict as Map
import Data.Scientific (toBoundedInteger)
import qualified Data.Vector as V
import HairyCairo.Opt.O2.Casm (Func (..))
import HairyCairo.Opt.O2.Loop (LoopReport (..), loopReportJson)

-- | Carries an @hc-cert/sierra-casm/v1@ certificate for the CASM upstream produced (from
-- @hc-hs compile --cert-v1@ or @hc-oracle cert@) over to the O2 CASM:
--
-- * every statement's @pc@ moves through the pc map (a vanished instruction to the next one
--   kept), and @code_size@ becomes the new code size;
-- * every statement of a function O2 rewrote is no longer claimed (@impl: uncertified@, no hint
--   entries), except @function_call@ and @return@, whose glue the checker re-checks at the new pcs;
-- * every other statement keeps its claim: its code is word for word upstream's.
--
-- @hc-check sierra-casm@ then certifies the untouched functions' statements, conditional on the
-- rewritten functions' claimed references (UNCHECKED), exactly as for any @partial@ certificate.
remapV1 :: Value -> [Func] -> [String] -> [(Int, Int)] -> Int -> Int -> Either String Value
remapV1 (Object cert) funcs rewritten pcMap oldSize newSize = do
  stmts <- case KeyMap.lookup "statements" cert of
    Just (Array xs) -> Right (V.toList xs)
    _ -> Left "v1 certificate without statements"
  let labels = Map.fromList pcMap
      newPc old
        | old >= oldSize = Right newSize
        | otherwise = case Map.lookupGE old labels of
            Just (_, x) -> Right x
            Nothing -> Right newSize
      entries = [(st, fName f) | f <- funcs, Just st <- [fEntryStatement f]]
      owner i = case [n | (st, n) <- entries, st <= i] of
        [] -> Nothing
        ns -> Just (snd (maximum [(st, n) | (st, n) <- entries, st <= i, n `elem` ns]))
  when' (null entries) (Left "the CASM JSON has no entry_statement per function (regenerate it with o2-run casm)")
  stmts' <- sequence
    [ case s of
        Object o -> do
          old <- case KeyMap.lookup "pc" o of
            Just (Number n) | Just x <- toBoundedInteger n -> Right x
            _ -> Left "statement without pc"
          pc <- newPc old
          let impl = KeyMap.lookup "impl" o
              glue = impl `elem` [Just (String "function_call"), Just (String "return")]
              inRewritten = maybe False (`elem` rewritten) (owner i)
              o1 = KeyMap.insert "pc" (Number (fromIntegral pc)) o
          pure . Object $
            if inRewritten && not glue
              then KeyMap.insert "hints" (Array V.empty) (KeyMap.insert "impl" (String "uncertified") (KeyMap.delete "align" o1))
              else o1
        _ -> Left "statement is not an object"
    | (i, s) <- zip [0 :: Int ..] stmts
    ]
  pure (Object (KeyMap.insert "scope" (String "partial") (KeyMap.insert "code_size" (Number (fromIntegral newSize)) (KeyMap.insert "statements" (Array (V.fromList stmts')) cert))))
  where
    when' c e = if c then e else Right ()
remapV1 _ _ _ _ _ _ = Left "v1 certificate is not an object"

-- | The certificate for one program.
o2CertificateJson :: FilePath -> FilePath -> Maybe FilePath -> [LoopReport] -> [(Int, Int)] -> Value
o2CertificateJson input output sierra loops pcMap =
  object
    [ "format" .= ("hc-cert/casm-o2/v0" :: String)
    , "status" .= ("UNCHECKED" :: String)
    , "inputs" .= object (["casm_in" .= input, "casm_out" .= output] <> maybe [] (\s -> ["sierra" .= s]) sierra)
    , "target" .= ("off-chain (ADR 0010 path C): unmetered executable; never a Starknet contract class" :: String)
    , "assumptions" .=
        ( [ "casm_in is the CASM upstream cairo-lang 2.19.6 produced for the Sierra program (not re-derived here)"
          , "the CASM semantics of cairo-lang-casm 2.19.6 / cairo-vm: field arithmetic, write-once memory, ap/fp, relative jumps"
          , "callee ap changes are as computed from casm_in (every ret of a callee agrees)"
          ] :: [String]
        )
    , "obligations" .= concatMap obligations loops
    , "loops" .= map loopReportJson loops
    , "pc_map" .= pcMap
    ]
  where
    obligations (LoopReport f r) = case r of
      Left _ -> []
      Right _ ->
        [ obl "OBL-O2-SIM" f "every kept instruction of the loop function is the old one with each cell reference replaced through the witness's location map (frame, deleted pushes, invariant and constant homes), so it asserts the same relation between the same values"
        , obl "OBL-O2-FRAME" f "at every entry of the header the new frame holds the values the old frame held: the new prologue establishes it from the function's arguments, one iteration preserves it (back-edge values land at frame offset - k_new, pass-throughs one period deeper)"
        , obl "OBL-O2-DELETE" f "every deleted push only defined its own cell (a copy, a constant), that cell is read only through its replacement, and no call or ret consumes it by position"
        , obl "OBL-O2-ROTATE" f "the header test duplicated before the back edge evaluates, for the next iteration, exactly the header's test"
        , obl "OBL-O2-IV" f "when present: the carried d equals sign * (s - e) at every header entry (initially by the prologue, then because d' = d + sign * step), so the exit test and every exit copy of s are unchanged"
        , obl "OBL-O2-AFFINE" f "when present: the carried w equals acc + e / (a - 1) at every header entry, so w' = a * w + sign * d and every exit copy acc = w - c are unchanged (felt252 identities); the rewrite applies only when nothing but the back edge reads the add's cell w' in its own iteration (review 3)"
        , obl "OBL-O2-FLOAT" f "code after a merge of different ap offsets is kept word for word and reads no moved cell"
        , obl "OBL-O2-RELOC" f "every relative jump and call offset lands on the instruction its old target became; untouched functions are word for word the old ones"
        ]
    obl i f what = object ["id" .= (i :: String), "function" .= f, "statement" .= (what :: String), "status" .= ("UNCHECKED" :: String)]
