-- | Field elements of the STARK prime field (spec: @spec/HairyCairoSpec/Felt.lean@).
module HairyCairo.Core.Felt
  ( Felt
  , prime
  , felt
  , feltValue
  , signedValue
  ) where

-- | The STARK prime @2^251 + 17 * 2^192 + 1@.
prime :: Integer
prime = 2 ^ (251 :: Int) + 17 * 2 ^ (192 :: Int) + 1

-- | A residue modulo 'prime', always stored reduced into @[0, prime)@.
newtype Felt = Felt Integer
  deriving stock (Eq, Ord, Show)

-- | Reduces an integer (negative values wrap).
felt :: Integer -> Felt
felt n = Felt (n `mod` prime)

-- | The canonical representative in @[0, prime)@.
feltValue :: Felt -> Integer
feltValue (Felt n) = n

-- | The representative in @(-prime/2, prime/2]@.
signedValue :: Felt -> Integer
signedValue (Felt n)
  | n <= prime `div` 2 = n
  | otherwise = n - prime

instance Num Felt where
  Felt a + Felt b = felt (a + b)
  Felt a - Felt b = felt (a - b)
  Felt a * Felt b = felt (a * b)
  negate (Felt a) = felt (negate a)
  abs = id
  signum (Felt 0) = Felt 0
  signum _ = Felt 1
  fromInteger = felt
