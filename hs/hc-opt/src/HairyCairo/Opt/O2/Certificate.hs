{-# LANGUAGE OverloadedStrings #-}

-- | The O2 certificate, @hc-cert/casm-o2/v0@ (docs/spec/04-certificates.o2-addendum.md).
--
-- It relates the CASM upstream produced (the input) to the O2 CASM (the output) loop by loop:
-- the new header frame, every deleted copy with its replacement, the induction-variable rewrite
-- and the rotation. No checker entry reads it: every certificate says @"status": "UNCHECKED"@.
module HairyCairo.Opt.O2.Certificate
  ( o2CertificateJson
  ) where

import Data.Aeson (Value, object, (.=))
import HairyCairo.Opt.O2.Loop (LoopReport (..), loopReportJson)

-- | The certificate for one program.
o2CertificateJson :: FilePath -> FilePath -> Maybe FilePath -> [LoopReport] -> Value
o2CertificateJson input output sierra loops =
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
    ]
  where
    obligations (LoopReport f r) = case r of
      Left _ -> []
      Right w ->
        [ obl "OBL-O2-FRAME" f "the new header frame holds, at every entry of the header, the values the old frame held (per state cell: a frame offset or an invariant home); established by the new prologue and preserved by one iteration" w
        , obl "OBL-O2-COPY" f "each deleted copy's cell is only read through its replacement, which holds the same value" w
        , obl "OBL-O2-ROTATE" f "the duplicated header test before the back edge computes the same condition as the header for the next iteration" w
        , obl "OBL-O2-IV" f "when present: the carried d equals sign * (s - e) at every header entry, so the exit test and every exit copy of s are unchanged" w
        , obl "OBL-O2-RELOC" f "every relative jump and call offset lands on the instruction its old target became" w
        ]
    obl i f what w = object ["id" .= (i :: String), "function" .= f, "statement" .= (what :: String), "status" .= ("UNCHECKED" :: String), "witness_in" .= ("loops[].witness" :: String), "witness_header_pc" .= headerPc w]
    headerPc w = w
