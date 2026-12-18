-- | Circuit layout from the declared graph (Sierra 2.19.6, circuit.rs).
-- Work in four-limb value indices until serialising the descriptor.
module HairyCairo.Sierra.Circuit
  ( Layout (..), CircuitOp (..), circuitLayouts, inputEnd, cellCount, descriptor
  ) where

import Control.Monad (foldM, unless, when)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import HairyCairo.Sierra.Program

data Layout = Layout
  { inputs :: !Int
  , positions :: !(Map TypeId Int)
  , addGates :: ![(Int, Int, Int)]
  , mulGates :: ![(Int, Int, Int)]
  }
  deriving stock (Eq, Show)

data CircuitOp
  = Modulus
  | Init !Int !Int
  | Input
  | Descriptor !TypeId !Int !Int ![Integer]
  | Eval !Int !Int !Int
  | Output !Int
  | VerifyFailure
  | VerifyU96
  | CompareLimbs !Int
  | CompareAll !Int
  deriving stock (Eq, Show)

inputEnd :: Layout -> Int
inputEnd l = 4 * (inputs l + 1)

cellCount :: Layout -> Int
cellCount l = inputEnd l + 4 * Map.size (positions l)

descriptor :: Layout -> [Integer]
descriptor l = [4 * toInteger i | (a, b, c) <- addGates l <> mulGates l, i <- [a, b, c]]

data Gate = Source Integer | Binary String TypeId TypeId | Inverse TypeId

-- | Visit the outputs and operands right to left. A gate shared between
-- outputs contributes exactly one value and one constraint.
circuitLayouts :: UserTypeId -> Program -> Either String (Map TypeId Layout)
circuitLayouts tuple p = traverse layout roots
  where
    types = Map.fromList [(tdId d, tdLong d) | d <- progTypes p]
    roots = Map.mapMaybe (\case LongId "Circuit" [ArgType t] -> Just t; _ -> Nothing) types
    layout t = do
      args <- case Map.lookup t types of
        Just (LongId "Struct" (ArgUserType tag : rest)) | tag == tuple -> traverse member rest
        _ -> Left "expected circuit output tuple"
      (_, nodes) <- foldM (visit Set.empty) (Set.empty, []) (reverse args)
      let ordered = reverse nodes
          raw = [(n, ty) | (ty, Source n) <- ordered]
          byIndex = Map.fromList raw
          count = length raw
      unless (count > 0 && Map.keys byIndex == [0 .. toInteger count - 1])
        (Left "circuit input indices must be consecutive from zero")
      let reduced = Map.fromList (zip (Map.elems byIndex) [count + 1 ..])
          reduces = [(0, i, count + i) | i <- [1 .. count]]
      result <- foldM place (Layout count reduced [] []) ordered
      pure result {addGates = reverse (addGates result), mulGates = reduces <> reverse (mulGates result)}
    member (ArgType ty) = Right ty
    member _ = Left "invalid circuit output"
    visit active (seen, nodes) t
      | Set.member t seen = pure (seen, nodes)
      | otherwise = do
          when (Set.member t active) (Left "cycle in circuit")
          (gate, children) <- case Map.lookup t types of
            Just (LongId "CircuitInput" [ArgValue n]) -> pure (Source n, [])
            Just (LongId op [ArgType x, ArgType y])
              | elem op ["AddModGate", "SubModGate", "MulModGate"] -> pure (Binary op x y, [y, x])
            Just (LongId "InverseGate" [ArgType x]) -> pure (Inverse x, [x])
            _ -> Left "invalid circuit gate"
          (used, rest) <- foldM (visit (Set.insert t active)) (seen, nodes) children
          pure (Set.insert t used, (t, gate) : rest)
    place l (t, op) = do
      let next = inputs l + 1 + Map.size (positions l)
          allocated = l {positions = Map.insert t next (positions l)}
          lookupPos x = maybe (Left "missing circuit input") Right (Map.lookup x (positions l))
          add eq = pure allocated {addGates = eq : addGates l}
          mul eq = pure allocated {mulGates = eq : mulGates l}
      case op of
        Source _ -> pure l
        Inverse x -> do
          a <- lookupPos x
          mul (next, a, 0)
        Binary name x y -> do
          a <- lookupPos x
          b <- lookupPos y
          case name of
            "AddModGate" -> add (a, b, next)
            "SubModGate" -> add (next, b, a)
            _ -> mul (a, b, next)
