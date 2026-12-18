-- | The abstract domain of the representation pass (docs/spec/07-optimiser.repr-addendum.md
-- §R.2): the reduced product of an integer interval and a congruence (Granger's arithmetical
-- congruences), one 'Fact' per integer value.
--
-- A fact @Fact lo hi m r@ describes the set
--
-- > { v : Integer | lo <= v <= hi, v ≡ r (mod m) }
--
-- with @m = 0@ meaning "exactly @r@" (then @lo = hi = r@) and @m = 1@ meaning "no congruence".
-- Every operation returns a 'reduce'd fact: its bounds are elements of the set, so the interval
-- is the tightest one the congruence allows. An empty set is 'Nothing'.
--
-- Soundness of every operation here is the statement "if @x ∈ γ(a)@ and @y ∈ γ(b)@ then
-- @x ∘ y ∈ γ(a ∘# b)@"; the checker re-implements the same operations
-- (@checker/HairyCairoChecker/Opt/Repr/Domain.lean@) and proves them there. The analysis here is
-- untrusted: it only proposes the facts the certificate lists.
module HairyCairo.Opt.Repr.Domain
  ( Fact (..)
  , Rng
  , mkFact
  , exactly
  , range
  , reduce
  , join
  , meet
  , widenTo
  , leq
  , member
  , isConst
  , factRange
  , addF
  , subF
  , mulF
  , divF
  , remF
  , strengthenUpper
  , strengthenLower
  , showFact
  ) where

import Data.Maybe (fromMaybe)

-- | A closed integer interval.
type Rng = (Integer, Integer)

-- | Interval × congruence (see the module header).
data Fact = Fact
  { fLo :: !Integer
  , fHi :: !Integer
  , fMod :: !Integer
  , fRes :: !Integer
  }
  deriving stock (Eq, Ord, Show)

-- | Builds and reduces a fact.
mkFact :: Integer -> Integer -> Integer -> Integer -> Maybe Fact
mkFact lo hi m r = reduce (Fact lo hi (abs m) r)

-- | The singleton @{v}@.
exactly :: Integer -> Fact
exactly v = Fact v v 0 v

-- | The interval @[lo, hi]@ with no congruence.
range :: Rng -> Maybe Fact
range (lo, hi) = mkFact lo hi 1 0

-- | Normal form: residue in @[0, m)@, bounds moved inward onto the congruence class, a single
-- element written as a constant.
reduce :: Fact -> Maybe Fact
reduce (Fact lo hi m r)
  | lo > hi = Nothing
  | m == 0 = if lo <= r && r <= hi then Just (exactly r) else Nothing
  | otherwise =
      let r' = r `mod` m
          lo' = lo + ((r' - lo) `mod` m)
          hi' = hi - ((hi - r') `mod` m)
       in if lo' > hi'
            then Nothing
            else
              if lo' == hi'
                then Just (exactly lo')
                else Just (Fact lo' hi' (if m == 1 then 1 else m) (if m == 1 then 0 else r'))

-- | Least upper bound.
join :: Fact -> Fact -> Fact
join a b =
  let g = gcd (gcd (fMod a) (fMod b)) (abs (fRes a - fRes b))
      lo = min (fLo a) (fLo b)
      hi = max (fHi a) (fHi b)
   in case reduce (Fact lo hi g (if g == 0 then fRes a else fRes a `mod` g)) of
        Just f -> f
        Nothing -> Fact lo hi 1 0 -- unreachable: lo <= hi and both residues are members

-- | Greatest lower bound of the intervals, keeping the congruence of the first argument when the
-- two congruences are not comparable (a sound over-approximation of the intersection).
meet :: Fact -> Fact -> Maybe Fact
meet a b =
  let lo = max (fLo a) (fLo b)
      hi = min (fHi a) (fHi b)
      (m, r)
        | fMod b == 0 = (0, fRes b)
        | fMod a == 0 = (0, fRes a)
        | fMod a `mod` fMod b == 0 = (fMod a, fRes a)
        | fMod b `mod` fMod a == 0 = (fMod b, fRes b)
        | otherwise = (fMod a, fRes a)
   in if (fMod a == 0 && not (member (fRes a) b)) || (fMod b == 0 && not (member (fRes b) a))
        then Nothing
        else mkFact lo hi m r

-- | Widening: a bound that moved is pushed to the given limit (the value's type range).
widenTo :: Rng -> Fact -> Fact -> Fact
widenTo (tlo, thi) old new =
  let j = join old new
      lo = if fLo j < fLo old then tlo else fLo j
      hi = if fHi j > fHi old then thi else fHi j
   in fromMaybe j (reduce j {fLo = lo, fHi = hi})

-- | Inclusion of the concretisations: @leq a b@ iff @γ(a) ⊆ γ(b)@ (exact for reduced facts).
leq :: Fact -> Fact -> Bool
leq a b =
  fLo a >= fLo b
    && fHi a <= fHi b
    && case (fMod a, fMod b) of
      (_, 0) -> fMod a == 0 && fRes a == fRes b
      (0, mb) -> fRes a `mod` mb == fRes b
      (ma, mb) -> ma `mod` mb == 0 && fRes a `mod` mb == fRes b

-- | Membership.
member :: Integer -> Fact -> Bool
member v f = fLo f <= v && v <= fHi f && (if fMod f == 0 then v == fRes f else v `mod` fMod f == fRes f)

-- | The constant a fact pins, if any.
isConst :: Fact -> Maybe Integer
isConst f = if fMod f == 0 then Just (fRes f) else Nothing

-- | The interval part.
factRange :: Fact -> Rng
factRange f = (fLo f, fHi f)

-- | A result fact; never empty for nonempty operands (the corner built from the two lower bounds
-- is in the residue class), the interval alone otherwise.
combine :: Integer -> Integer -> Integer -> Integer -> Fact
combine lo hi m r = fromMaybe (Fact lo hi 1 0) (mkFact lo hi m r)

-- | @x + y@.
addF :: Fact -> Fact -> Fact
addF a b =
  combine (fLo a + fLo b) (fHi a + fHi b) (gcd (fMod a) (fMod b)) (fRes a + fRes b)

-- | @x - y@.
subF :: Fact -> Fact -> Fact
subF a b =
  combine (fLo a - fHi b) (fHi a - fLo b) (gcd (fMod a) (fMod b)) (fRes a - fRes b)

-- | @x * y@: interval corners; @(r1 + m1 Z)(r2 + m2 Z) ⊆ r1 r2 + gcd(r1 m2, r2 m1, m1 m2) Z@.
mulF :: Fact -> Fact -> Fact
mulF a b =
  let cs = [x * y | x <- [fLo a, fHi a], y <- [fLo b, fHi b]]
      m = gcd (gcd (fRes a * fMod b) (fRes b * fMod a)) (fMod a * fMod b)
   in combine (minimum cs) (maximum cs) m (fRes a * fRes b)

-- | @x div d@ for a dividend @x >= 0@ and a constant divisor @d > 0@.
divF :: Fact -> Integer -> Maybe Fact
divF a d
  | d <= 0 || fLo a < 0 = Nothing
  | otherwise = case isConst a of
      Just v -> Just (exactly (v `div` d))
      Nothing
        | fMod a `mod` d == 0 -> mkFact (fLo a `div` d) (fHi a `div` d) (fMod a `div` d) (fRes a `div` d)
        | otherwise -> range (fLo a `div` d, fHi a `div` d)

-- | @x mod d@ for @x >= 0@, @d > 0@: a constant when @d@ divides the modulus.
remF :: Fact -> Integer -> Maybe Fact
remF a d
  | d <= 0 || fLo a < 0 = Nothing
  | otherwise = case isConst a of
      Just v -> Just (exactly (v `mod` d))
      Nothing
        | fMod a `mod` d == 0 -> Just (exactly (fRes a `mod` d))
        | fHi a < d -> Just a
        | otherwise -> range (0, d - 1)

-- | The largest member of @f@ that is @<= u@: a check @v <= u@ is the check @v <= u'@ on every
-- value the fact allows (no member lies in @(u', u]@).
strengthenUpper :: Fact -> Integer -> Maybe Integer
strengthenUpper f u = fHi <$> meet f Fact {fLo = fLo f, fHi = u, fMod = 1, fRes = 0}

-- | The smallest member of @f@ that is @>= l@.
strengthenLower :: Fact -> Integer -> Maybe Integer
strengthenLower f l = fLo <$> meet f Fact {fLo = l, fHi = fHi f, fMod = 1, fRes = 0}

-- | Compact rendering for reports.
showFact :: Fact -> String
showFact f = case isConst f of
  Just v -> "{" <> show v <> "}"
  Nothing ->
    "[" <> show (fLo f) <> ", " <> show (fHi f) <> "]"
      <> (if fMod f > 1 then " ≡ " <> show (fRes f) <> " mod " <> show (fMod f) else "")
