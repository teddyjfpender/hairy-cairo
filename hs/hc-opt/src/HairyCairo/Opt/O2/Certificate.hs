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
import HairyCairo.Opt.O2.Loop (InlineReport (..), LoopReport (..), inlineReportJson, loopReportJson)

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
o2CertificateJson :: FilePath -> FilePath -> Maybe FilePath -> [LoopReport] -> [InlineReport] -> [(Int, Int)] -> Value
o2CertificateJson input output sierra loops inlines pcMap =
  object
    [ "format" .= ("hc-cert/casm-o2/v0" :: String)
    , "status" .= ("UNCHECKED" :: String)
    , "inputs" .= object (["casm_in" .= input, "casm_out" .= output] <> maybe [] (\s -> ["sierra" .= s]) sierra)
    , "target" .= ("off-chain (ADR 0010 path C): unmetered executable; never a Starknet contract class" :: String)
    , "assumptions" .=
        ( [ "casm_in is the CASM upstream cairo-lang 2.19.6 produced for the Sierra program (not re-derived here)"
          , "the CASM semantics of cairo-lang-casm 2.19.6 / cairo-vm: field arithmetic, write-once memory, ap/fp, relative jumps"
          , "callee ap changes are as computed from casm_in (every ret of a callee agrees)"
          , "O2-RANGE only: the caller of the entry function passes a value of the declared Sierra type for its last parameter (an unsigned integer below 2^128), the invariant upstream's own code assumes of every typed value"
          , "O2-RANGE only: after a call whose callee has no fixed ap change, upstream's code reads no cell pushed before the call ap-relatively (checked: no reference below the callee's return cells)"
          ] :: [String]
        )
    , "obligations" .= (map inlineObligation inlines <> concatMap obligations loops)
    , "inlined" .= map inlineReportJson inlines
    , "loops" .= map loopReportJson loops
    , "pc_map" .= pcMap
    ]
  where
    obligations (LoopReport f r) = case r of
      Left _ -> []
      Right w ->
        [ obl "OBL-O2-EXITDUP" f "the copy of the exit block after the rotated back edge runs at the ap offset and deletion list of the original (the back edge reaches the exit exactly as the header test's fallthrough does), so it asserts the same relations and ends in the same ret or jump"
        | nonEmpty "exit_duplicated" w
        ]
          <> [ obl "OBL-O2-BOUND" f "each fused pair X = R + a; c = Y + X becomes (c - a) = Y + R with c - a in an fp home: X was read by nothing else, so Y gets the same value; the push of X is deleted and the cell its ap++ allocated moves into X's slot"
             | nonEmpty "bound_fusions" w
             ]
          <> [ obl "OBL-O2-COPY" f "each deleted copy in the body (not only the tail) is a fresh push of a cell already known, its position is referenced by no earlier instruction and no call or ret consumes it by position, so every reader may read the source"
             | nonEmpty "mid_copies" w
             ]
          <> [ obl "OBL-O2-PTR" f "each folded pointer increment q = p + k is read only as a dereference base, an add of an immediate or a copy source, so [[q] + j] = [[p] + k + j] and q + k' = p + (k + k') address the same cells and values"
             | nonEmpty "pointer_folds" w
             ]
          <> 
        [ obl "OBL-O2-SIM" f "every kept instruction of the loop function is the old one with each cell reference replaced through the witness's location map (frame, deleted pushes, invariant and constant homes), so it asserts the same relation between the same values"
        , obl "OBL-O2-FRAME" f "at every entry of the header the new frame holds the values the old frame held: the new prologue establishes it from the function's arguments, one iteration preserves it (back-edge values land at frame offset - k_new, pass-throughs one period deeper)"
        , obl "OBL-O2-DELETE" f "every deleted push only defined its own cell (a copy, a constant), that cell is read only through its replacement, and no call or ret consumes it by position"
        , obl "OBL-O2-ROTATE" f "the header test duplicated before the back edge evaluates, for the next iteration, exactly the header's test"
        , obl "OBL-O2-IV" f "when present: the carried d equals sign * (s - e) at every header entry (initially by the prologue, then because d' = d + sign * step), so the exit test and every exit copy of s are unchanged"
        , obl "OBL-O2-AFFINE" f "when present: the carried w equals acc + e / (a - 1) at every header entry, so w' = a * w + sign * d and every exit copy acc = w - c are unchanged (felt252 identities); the rewrite applies only when nothing but the back edge reads the add's cell w' in its own iteration (review 3)"
        , obl "OBL-O2-FLOAT" f "code after a merge of different ap offsets is kept word for word and reads no moved cell"
        , obl "OBL-O2-RELOC" f "every relative jump and call offset lands on the instruction its old target became; untouched functions are word for word the old ones"
        ]
 
    inlineObligation r
      | irKind r == "range" = obl "OBL-O2-RANGE" (irCaller r) ("the test at pc " <> show (irCallPc r) <> " (" <> irCallee r <> ") always takes its in-range branch, because end < 2^128 by its type and start = 0: the push of start, d = end - start, the hint-driven jnz and the range check of d are deleted, the range-check pointer is passed on unchanged, copies of start become the immediate 0, readers after the test of cells pushed before start move 3 deeper, code only the out-of-range branch reached is dropped, and the entry function has no caller in the program whose code depends on its ap change (" <> show (irFixed r) <> " instructions rewritten)")
      | irKind r == "dead-return" = obl "OBL-O2-DEADRET" (irCaller r) ("the " <> show (negate (irCalleeDelta r)) <> " return cells of " <> irCallee r <> " that its only caller (the call at pc " <> show (irCallPc r) <> ") never reads are no longer pushed: every ret of the callee was preceded by exactly its return pushes, the dead ones are deleted (each defined only its own fresh cell), the kept ones and the caller's reads of return cells are re-addressed, and no ret or call of the caller consumes a return cell by position; the callee has no fixed ap change, so no caller code depended on it")
      | otherwise = obl "OBL-O2-INLINE" (irCaller r) ("the call at pc " <> show (irCallPc r) <> " to " <> irCallee r <> " is replaced by the callee's body run at the call's ap (no return frame): callee [fp + k] (k >= 0) and arguments [fp + c] (c <= -3) become [ap + k - t] and [ap + c + 2 - t] at callee offset t, ret becomes a jump to the return point (or falls through), and the caller's later references to cells pushed before the call move up by 2 because ap after the call is 2 lower; nothing reads the dropped return frame (" <> show (irFixed r) <> " caller instructions moved)")
    nonEmpty k = \case
      Object o -> case KeyMap.lookup k o of
        Just (Array xs) -> not (V.null xs)
        _ -> False
      _ -> False
    obl i f what = object ["id" .= (i :: String), "function" .= f, "statement" .= (what :: String), "status" .= ("UNCHECKED" :: String)]
