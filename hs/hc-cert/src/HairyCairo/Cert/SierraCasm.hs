{-# LANGUAGE OverloadedStrings #-}

-- | Certificates for a compiled Sierra program.
--
-- * 'encodingCertificate': the M0 @casm-encoding@ envelope (@docs/spec/04-certificates.md@ §4.7)
--   over the words this compiler produced. This is what @hc-check@ reads today.
-- * 'draftCertificate': the per-function and per-statement content of the v1 format (§4.2),
--   recorded from the compilation. Its format string is @hc-cert/sierra-casm/v1-draft@ so that no
--   checker mistakes it for v1: hints carry no @constrained_by@ yet (no Lean lemma exists to
--   name), there are no @gas@ fields (gas is outside the subset), and @impl.variant@ is always
--   @"upstream"@. The checker for v1 does not exist yet.
module HairyCairo.Cert.SierraCasm
  ( encodingCertificate
  , draftCertificate
  , draftFormat
  ) where

import Data.Aeson (Value, object, toJSON, (.=))
import Data.Aeson.Key (fromString)
import Data.Text (Text)
import qualified Data.Text as Text
import HairyCairo.Casm.Assembly (CasmInstr (..), instrWords, opSize)
import HairyCairo.Casm.Expression (ApChange (..), CellExpr (..), renderCellExpr)
import HairyCairo.Casm.Hint (Hint (..))
import HairyCairo.Casm.Operand (renderCellRef, renderResOperand)
import HairyCairo.Cert (PlacedWord (..), casmEncodingCertificate)
import HairyCairo.Compile
import HairyCairo.Compile.ApChange (Metadata (..))
import HairyCairo.Compile.Invocation
import HairyCairo.Sierra.Program
import qualified Data.Map.Strict as Map
import Numeric (showHex)

-- | The M0 envelope over this compiler's own output words (not over an upstream artifact).
encodingCertificate :: Text -> Text -> CompiledProgram -> Either String Value
encodingCertificate inputSha outputSha compiled = do
  placed <- traverse place (cpInstructions compiled)
  pure (casmEncodingCertificate inputSha outputSha placed)
  where
    place i = instrWords i >>= \case
      (w : _) -> Right (PlacedWord w (opSize i))
      [] -> Left "an instruction assembled to no words"

-- | The draft format string.
draftFormat :: Text
draftFormat = "hc-cert/sierra-casm/v1-draft"

-- | The v1 content this compilation can state today (see the module header for what is missing).
draftCertificate :: Program -> CompiledProgram -> Value
draftCertificate prog compiled =
  object
    [ "format" .= draftFormat
    , "upstream" .= ("cairo-lang-2.19.6" :: Text)
    , "functions" .= map function (progFunctions prog)
    , "statements" .= zipWith statement [0 :: Int ..] (cpStatements compiled)
    , "consts" .= ([] :: [Value])
    ]
  where
    infos = Map.fromList (zip [0 :: Int ..] (cpStatements compiled))
    instrs = cpInstructions compiled
    pcs = scanl (+) 0 (map opSize instrs)
    startOf s = maybe (-1) siStart (Map.lookup s infos)
    function f =
      object
        [ "id" .= funcId (fnId f)
        , "entry_statement" .= fnEntry f
        , "entry_pc" .= startOf (fnEntry f)
        , "params" .= [object ["var" .= varId v, "type" .= typeId t] | (v, t) <- fnParams f]
        , "returns" .= map typeId (fnRetTypes f)
        , "ap_change" .= case Map.lookup (fnId f) (mdFunctionApChange (cpMetadata compiled)) of
            Just n -> object ["known" .= n]
            Nothing -> toJSON ("unknown" :: Text)
        ]
    statement idx si =
      let range = take (countIn si) (drop (siInstruction si) (zip pcs instrs))
       in object
            [ "idx" .= idx
            , "pc_range" .= [siStart si, siEnd si]
            , "pre" .= pre (siPre si)
            , "impl" .= case siLibfunc si of
                Nothing -> toJSON ("return" :: Text)
                Just (generic, name) ->
                  object ["libfunc" .= generic, "variant" .= ("upstream" :: Text), "args" .= name]
            , "branches" .= map branch (siBranches si)
            , "hints" .= concat [map (hint pc) (instrHints i) | (pc, i) <- range]
            , "relocs" .=
                [ object
                    [ "instruction" .= (siInstruction si + relocInstruction r)
                    , "kind" .= ("RelativeStatementId" :: Text)
                    , "target_statement" .= relocStatement r
                    ]
                | r <- siRelocs si
                ]
            ]
    countIn si = length (takeWhile (< siEnd si) (dropWhile (< siStart si) pcs))
    pre p =
      object
        [ "refs" .= map ref (preRefs p)
        , "ap_tracking" .= tracking (preApTracking p)
        , "stack_size" .= preStackSize p
        ]
    ref (v, rv) =
      object
        ( [ "var" .= varId v
          , "type" .= typeId (rvType rv)
          , "cells" .= map cell (rvCells rv)
          ]
            <> maybe [] (\k -> ["stack_idx" .= k]) (rvStackIdx rv)
        )
    tracking = \case
      ApDisabled -> toJSON ("disabled" :: Text)
      ApEnabled n base ->
        object
          [ "ap_change" .= n
          , "base" .= case base of
              BaseFunctionStart -> toJSON ("function_start" :: Text)
              BaseStatement s -> object ["statement" .= s]
          ]
    branch b =
      object
        [ "target_statement" .= boTarget b
        , "target_pc" .= startOf (boTarget b)
        , "ap_change" .= case boApChange b of
            Known n -> object ["known" .= n]
            Unknown -> toJSON ("unknown" :: Text)
        , "refs_out" .= [object ["var" .= varId v, "cells" .= map cell cs] | (v, cs) <- boRefs b]
        ]
    hint pc h =
      object
        [ "pc" .= pc
        , "kind" .= hintName h
        , "inputs" .= object [fromString n .= renderResOperand r | (n, r) <- hintInputs h]
        , "outputs" .= object [fromString n .= renderCellRef c | (n, c) <- hintOutputs h]
        ]
    cell = \case
      EImm v -> Text.pack (feltHex v)
      e -> Text.pack (renderCellExpr e)
    varId (VarId n) = n
    typeId (TypeId n) = n
    funcId (FunctionId n) = n

-- | A field element as canonical lowercase hex (negative immediates reduced modulo the prime).
feltHex :: Integer -> String
feltHex v = "0x" <> showHex (v `mod` prime) ""
  where
    prime = 2 ^ (251 :: Int) + 17 * 2 ^ (192 :: Int) + 1
