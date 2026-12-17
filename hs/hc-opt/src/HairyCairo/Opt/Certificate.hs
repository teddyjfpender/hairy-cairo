{-# LANGUAGE OverloadedStrings #-}

-- | The O1 pilot's optimisation certificate, @hc-cert/sierra-opt/v0@
-- (docs/spec/04-certificates.o1-addendum.md).
--
-- It lists one obligation per applied rewrite, each with the witness a checker needs to re-derive
-- the rewrite from the two Sierra programs. No checker entry exists for it yet, so every
-- certificate says @"status": "UNCHECKED"@ and nothing produced by hc-opt is certified.
module HairyCairo.Opt.Certificate
  ( GasRelation (..)
  , Obligation (..)
  , Certificate (..)
  , certificateJson
  , gasRelationName
  ) where

import Data.Aeson (Value, object, (.=))

-- | The gas relation the certificate claims between the source and the optimised program
-- (ADR 0009 decision 8).
data GasRelation
  = -- | The program has no gas metering (off-chain executable); gas is not observable.
    Unmetered
  | -- | Metered; per path the optimised program charges at most what the source charges.
    GasMonotone
  | -- | Metered; the optimised program may charge /more/ than the source on some paths, by an
    -- amount hc-opt does not bound (it does not lower, so it cannot cost what upstream's gas
    -- solver adds around the new loop entry). The 'Int' is the number of @store_temp@s the entry
    -- adds per loop entry, recorded for information only: it is not a bound (review2 finding 8
    -- measured excesses of one @store_temp@ more than it on 4 of 7 workloads).
    GasExcess !Int
  deriving stock (Eq, Show)

-- | The relation's name in the certificate.
gasRelationName :: GasRelation -> String
gasRelationName = \case
  Unmetered -> "unmetered"
  GasMonotone -> "gas-monotone"
  GasExcess _ -> "gas-excess"

-- | One proof obligation of an applied rewrite.
data Obligation = Obligation
  { oblId :: !String
  -- ^ @OBL-O1-LOOP@, @OBL-O1-RANGE@, ...
  , oblRule :: !String
  , oblFunction :: !String
  , oblWitness :: !Value
  }
  deriving stock (Eq, Show)

-- | A whole certificate.
data Certificate = Certificate
  { certSource :: !FilePath
  , certOptimised :: !FilePath
  , certGas :: !GasRelation
  , certAssumptions :: ![String]
  , certObligations :: ![Obligation]
  }
  deriving stock (Eq, Show)

-- | Canonical JSON (aeson sorts object keys).
certificateJson :: Certificate -> Value
certificateJson c =
  object
    [ "format" .= ("hc-cert/sierra-opt/v0" :: String)
    , "status" .= ("UNCHECKED" :: String)
    , "checker" .= ("none: hc-check has no sierra-opt entry yet" :: String)
    , "inputs" .= object ["source" .= certSource c, "optimised" .= certOptimised c]
    , "gas_relation" .= gasJson (certGas c)
    , "assumptions" .= certAssumptions c
    , "obligations" .= map obligation (certObligations c)
    ]
  where
    gasJson g = case g of
      GasExcess k ->
        object
          [ "relation" .= gasRelationName g
          , "entry_store_temps_per_loop_entry" .= k
          , "bound" .= ("none: the optimised program may charge more than the source by an amount hc-opt does not bound; it needs a larger gas budget than the source on small inputs" :: String)
          ]
      _ -> object ["relation" .= gasRelationName g]
    obligation o =
      object
        [ "id" .= oblId o
        , "rule" .= oblRule o
        , "function" .= oblFunction o
        , "status" .= ("UNCHECKED" :: String)
        , "witness" .= oblWitness o
        ]
