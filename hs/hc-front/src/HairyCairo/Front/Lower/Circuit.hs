-- | Gate expressions are type-level DAGs. Evaluation always consumes the
-- range-check obligations, including on a failed modular inverse. The Sierra
-- registry validates numbered inputs, shared gates and requested outputs.
module HairyCairo.Front.Lower.Circuit (circuit) where

import HairyCairo.Front.Core
import HairyCairo.Front.Lower.Builder hiding (outputs)
import HairyCairo.Front.Lower.IR
import HairyCairo.Front.Types
import HairyCairo.Sierra.Target (CairoTarget (..))
import Data.Text (Text)

rc96, addMod, mulMod, modulus, failure, lt4 :: Ty
rc96 = Named "RangeCheck96"
addMod = Named "AddMod"
mulMod = Named "MulMod"
modulus = Named "CircuitModulus"
failure = Named "CircuitFailureGuarantee"
lt4 = lessThan 4

lessThan :: Integer -> Ty
lessThan n = TyCon (QualName ["U96LimbsLtGuarantee"]) [GConst (ConstInt n)]

-- Both corelibs consume the affine guarantee on success and on failed
-- inversion. In 2.19 the equal-leading-limb arm passes the remaining
-- proof to the next step. Every terminal arm supplies one U96Guarantee.
verify :: LVar -> Build ()
verify proof = do
  target <- currentTarget
  [] <- case target of
    Cairo222 -> effect [rc96] (Op "u96_limbs_less_than_guarantee_verify_v2" [Value 4]) [proof] []
    Cairo219 -> do
      token <- firstDifference 4 proof
      effect [rc96] (plain "u96_guarantee_verify") [token] []
  pure ()
  where
    witness = Named "U96Guarantee"
    firstDifference 1 v = one (plain "u96_single_limb_less_than_guarantee_verify") [v] witness
    firstDifference n v =
      split [] (Op "u96_limbs_less_than_guarantee_verify" [Value n]) [v]
        [ ([lessThan (n-1)], \vs -> do [rest] <- pure vs; firstDifference (n-1) rest)
        , ([witness], \vs -> do [token] <- pure vs; pure token)]

constants :: Build [LVar]
constants = traverse (\n -> literalValue (bounded n n) n) [0,1]

circuit :: Text -> Ty -> [LVar] -> Build LVar
circuit op t args = case (op,t,args) of
  ("gate", App "CircuitElement" _, _) -> construct t []
  ("modulus", App "Option" _, [limbs]) -> split [] (plain "try_into_circuit_modulus") [limbs]
    [ ([modulus], \vs -> do [m] <- pure vs; enum t 0 m)
    , ([],const (unitValue >>= enum t 1))]
  ("start",App "AddInputResult" c,_) -> do
    [acc] <- effect [rc96] (typed "init_circuit_data" c) [] [App "CircuitInputAccumulator" c]
    enum t 1 acc
  ("next",App "AddInputResult" c,[prev,value]) -> do
    acc <- enumCase prev [const (panic "All inputs have been filled"), pure]
    limbs <- deconstruct value
    let guarantee = Named "U96Guarantee"
    tokens <- traverse (\x -> one (typed "into_u96_guarantee" u96) [x] guarantee) limbs
    tuple <- construct (TyTuple (replicate 4 guarantee)) tokens
    split [] (typed "add_circuit_input" c) [acc,tuple]
      [ ([App "CircuitData" c], \vs -> do [v] <- pure vs; enum t 0 v)
      , ([App "CircuitInputAccumulator" c], \vs -> do [v] <- pure vs; enum t 1 v)]
  ("done",_,[prev]) -> enumCase prev [pure, const (panic "Not all inputs have been filled")]
  ("eval",App2 "Result" outputs@(App "CircuitOutputs" c) partial,[input,m]) -> do
    desc <- one (typed "get_circuit_descriptor" c) [] (App "CircuitDescriptor" c)
    zs <- constants
    split [addMod,mulMod] (typed "eval_circuit" c) ([desc,input,m] <> zs)
      [ ([outputs], \vs -> do [value] <- pure vs; enum t 0 value)
      , ([partial,failure], \vs -> do
          [value,token] <- pure vs
          ns <- constants
          [proof] <- effect [rc96,mulMod] (plain "circuit_failure_guarantee_verify") (token : ns) [lt4]
          verify proof
          enum t 1 value)]
  ("output",_,[values,selector]) -> do
    App "CircuitOutputs" c <- varType values
    App "CircuitElement" gate <- varType selector
    [value,proof] <- invoke (Op "get_circuit_output" [Type c,Type gate]) [values] [t,lt4]
    verify proof
    pure value
  _ -> refuse ("circuit operation " <> op)
