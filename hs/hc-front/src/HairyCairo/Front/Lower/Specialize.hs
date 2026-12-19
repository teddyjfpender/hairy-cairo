-- | Measured argument specialization. A function can have one
-- candidate per distinct literal tuple at its incoming call sites. A
-- recursive continuation may retain a subset of those facts. Repeated
-- choices share a body, and changing counters lose their specialization.
module HairyCairo.Front.Lower.Specialize (specializeCalls, foldScalars, foldBounded, foldByteFields) where

import Data.Functor.Identity (Identity (..))
import Data.Graph (SCC (..), stronglyConnComp)
import Data.List (elemIndex, foldl')
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (isNothing)
import Data.Set qualified as Set
import Data.Text qualified as T
import HairyCairo.Front.Core
import HairyCairo.Front.Core.Traversal qualified as Traversal
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Lower.IR
import HairyCairo.Front.Lower.Inline (inlineCalls, variables)
import HairyCairo.Front.Lower.Numeric (literalTry)
import HairyCairo.Front.Lower.Ownership (substituteValues)
import HairyCairo.Front.Mono (calls, descendants, mapChildren)
import HairyCairo.Front.Types
import HairyCairo.Sierra.Registry (primeP)

type Known = Map VarId Fact
data Fact = Scalar Integer | EmptyArray | Product [(Ty,Fact)]
          -- A borrowed ByteArray with no full words. The second field
          -- remains a runtime felt. Its caller's variable ID is never
          -- part of the specialization key.
          | ShortSnapshot Integer
  deriving stock (Eq, Ord)
type Choice = [Maybe Fact]
type Request = (QualName,Choice)
type Lowered = (LFunction, [Maybe Integer])

-- Drop a propagated fact as soon as the variable may have been mutated.
-- Retain both arms of every control-flow split. This is intentionally
-- conservative even when a condition becomes statically known.
invalidate :: Expr -> Known -> Known
invalidate e known = foldl' remove known (descendants e)
  where
    remove m (Expr _ _ (ERef v)) = Map.delete v m
    remove m (Expr _ _ (EAssign v _)) = Map.delete v m
    remove m _ = m

scalar :: Ty -> Bool
scalar t | t == felt || nameOf t == "BoundedInt" = True
scalar t = case integerWidth t of
  Just (_,w) -> w <= 128
  Nothing -> False

literal :: Expr -> Maybe Integer
literal (Expr t _ (ELit n)) | scalar t = Just n
literal _ = Nothing

-- Checked integer expressions fold only when the exact result fits in
-- the target type. A failing expression keeps its normal panic path.
arithmetic :: Expr -> Expr
arithmetic (Expr t sp (EIntrinsic "expect" _
    [Expr _ _ (EIntrinsic "try_into" _ [a]), Expr _ _ (ELit _)]))
  | scalar t, Just (Just n) <- literalTry t a = Expr t sp (ELit n)
arithmetic (Expr t sp (EIntrinsic op _ [Expr a _ (ELit x),Expr b _ (ELit y)]))
  | boundedResult op a b == Just t
  , Just (lo,hi) <- integerRange a, lo <= x, x <= hi
  , Just (low,high) <- integerRange b, low <= y, y <= high =
      Expr t sp (ELit (case op of
        "bounded_int_mul" -> x*y
        "bounded_int_sub" -> x-y
        _ -> x+y))
arithmetic (Expr t sp (EIntrinsic "unwrap" _
    [Expr _ _ (EIntrinsic "try_into" _ [Expr src _ (ELit n)])]))
  | src == felt, t == nonzero felt, n `mod` primeP /= 0 = Expr t sp (ELit (n `mod` primeP))
arithmetic (Expr t sp (EIntrinsic "felt252_div" _ [a,Expr divisor _ (ELit n)]))
  | t == felt, divisor == nonzero felt, n `mod` primeP == 1 = a
  | t == felt, divisor == nonzero felt, n `mod` primeP /= 0
  , Just x <- literal a =
      let -- Remainders and the corresponding coefficients of n in
          -- Bézout's identity. A NonZero residue has gcd 1 with p.
          inverse _ 0 previous _ = previous
          inverse r s previous current =
            let (q,next) = quotRem r s
            in inverse s next current (previous - q*current)
          y = inverse primeP (n `mod` primeP) 0 1
      in Expr t sp (ELit ((x*y) `mod` primeP))
arithmetic (Expr t sp (EIntrinsic "unwrap" _ [Expr _ _ (EIntrinsic "try_into" _ [a])]))
  | scalar t, Just (Just n) <- literalTry t a = Expr t sp (ELit n)
arithmetic (Expr t sp (EIntrinsic "upcast" _ [Expr src _ (ELit n)]))
  | nameOf src == "BoundedInt", Just (lo,hi) <- integerRange src, Just (lo',hi') <- integerRange t
  , lo' <= lo, lo <= n, n <= hi, hi <= hi' = Expr t sp (ELit (if t == felt then n `mod` primeP else n))
arithmetic (Expr t sp (EIntrinsic "bounded_int_div_rem" _ [Expr lhs _ (ELit x), Expr (App "NonZero" rhs) _ (ELit y)]))
  | TyTuple [qTy,rTy] <- t, y > 0, x >= 0
  , let (q,r) = x `quotRem` y
        fits ty n = case integerRange ty of
          Just (lo,hi) -> lo <= n && n <= hi
          Nothing -> False
  , fits lhs x, fits rhs y, fits qTy q, fits rTy r =
      Expr t sp (ETuple [Expr qTy sp (ELit q), Expr rTy sp (ELit r)])
arithmetic (Expr t sp (EIntrinsic "into" _ [a]))
  | t == Named "bytes31", Just (Just n) <- literalTry t a = Expr t sp (ELit n)
  | t == felt, Just (_,w) <- integerWidth (exprTy a), w <= 128
  , Just n <- literal a = Expr t sp (ELit (n `mod` primeP))
arithmetic e@(Expr t sp (EIntrinsic op _ [a,b]))
  | scalar t, exprTy a == t, exprTy b == t =
      let evaluate x y = case op of
            "add" -> Just (x+y)
            "sub" -> Just (x-y)
            "mul" -> Just (x*y)
            "div" | t /= felt && x >= 0 && y > 0 -> Just (x `quot` y)
            "mod" | t /= felt && x >= 0 && y > 0 -> Just (x `rem` y)
            _ -> Nothing
      in case (op,literal a,literal b) of
          (_,Just x,Just y)
            | Just z <- evaluate x y
            , t == felt -> Expr t sp (ELit (z `mod` primeP))
          (_,Just x,Just y)
            | Just z <- evaluate x y
            , Just (lo,hi) <- integerRange t, lo <= z && z <= hi -> Expr t sp (ELit z)
          ("add",Just 0,_) -> b
          ("add",_,Just 0) -> a
          ("sub",_,Just 0) -> a
          ("mul",Just 1,_) -> b
          ("mul",_,Just 1) -> a
          -- The scalar types above all have Copy and Drop. A read can
          -- disappear, but a call or a checked expression may mutate,
          -- panic or incur an observable gas withdrawal even under * 0.
          ("mul",Just 0,_) | EVar {} <- exprKind b -> a
          ("mul",_,Just 0) | EVar {} <- exprKind a -> b
          _ -> e
arithmetic e = e

-- The condition can disappear only when both operands are pure constants.
-- Field equality must normalize even for negative literal spellings.
knownCondition :: Expr -> Maybe Bool
knownCondition (Expr _ _ (EIntrinsic "not" _ [x])) = not <$> knownCondition x
knownCondition (Expr _ _ (EIntrinsic "is_zero" _ [x])) = (== 0) <$> literal x
knownCondition (Expr _ _ (EIntrinsic op _ [a,b])) | exprTy a == exprTy b = do
  x <- literal a
  y <- literal b
  let same = if exprTy a == felt then (x-y) `mod` primeP == 0 else x == y
  case op of
    "eq" -> Just same
    "ne" -> Just (not same)
    "lt" -> Just (x < y)
    "le" -> Just (x <= y)
    "gt" -> Just (x > y)
    "ge" -> Just (x >= y)
    _ -> Nothing
knownCondition _ = Nothing

foldScalars :: Expr -> Expr
foldScalars = simplify Map.empty

-- Inlining a method can expose a destructuring of a caller's literal
-- (for example, appending a dynamic byte). Only fold after such a product
-- becomes visible. Keep the binding itself for its linear array field.
foldByteFields :: FnDecl -> FnDecl
foldByteFields fn
  | any literalBytes nodes, any unpackBytes nodes = fn {fnBody = foldScalars body}
  | otherwise = fn
  where
    body = fnBody fn
    nodes = descendants body
    literalBytes (Expr (Named "ByteArray") _ (EConstruct _ [Expr _ _ (EIntrinsic "array_init" _ []),_,_])) = True
    literalBytes _ = False
    unpackBytes (Expr _ _ (ELet (PStruct _ _) (Expr (Named "ByteArray") _ _) _)) = True
    unpackBytes _ = False

-- A static bounded division does not need a range-check input. Reduce
-- it before inferring function signatures, including in a root function
-- that never gets inlined. Keep control flow and side effects intact.
-- Discard a binding only if its value is a product of proven, droppable
-- integer literals and its variables have all been substituted.
foldBounded :: FnDecl -> FnDecl
foldBounded fn
  | any division (descendants (fnBody fn)) = fn {fnBody = visit Map.empty (fnBody fn)}
  | otherwise = fn
  where
    division (Expr _ _ (EIntrinsic "bounded_int_div_rem" _ _)) = True
    division _ = False
    disposable (Expr t _ (ELit n)) | Just (lo,hi) <- integerRange t =
      t == bounded lo hi && lo <= n && n <= hi
    disposable (Expr (App "NonZero" t) _ (ELit n)) | Just (lo,hi) <- integerRange t =
      t == bounded lo hi && n /= 0 && lo <= n && n <= hi
    disposable (Expr _ _ (ETuple xs)) = all disposable xs
    disposable _ = False
    unconditional PBind{} = True
    unconditional PWild = True
    unconditional (PTuple ps) = all unconditional ps
    unconditional _ = False
    visit known e = case exprKind e of
      ELet p rhs body ->
        let value = visit known rhs
            next = invalidate rhs known
            facts = maybe next (\fact -> bindFact p fact next) (knownValue known value)
            body' = visit facts body
        in if disposable value && unconditional p && Set.disjoint (Traversal.bound p) (Map.keysSet (Traversal.captures body'))
             then body'
             else e {exprKind = ELet p value body'}
      EIntrinsic op gs args | op `elem` ["bounded_int_div_rem","upcast"] ->
        let next = invalidate e known
            operand arg = case knownValue next arg of
              Just (Scalar n) -> arg {exprKind = ELit n}
              _ -> visit next arg
            folded = arithmetic (e {exprKind = EIntrinsic op gs (map operand args)})
        in case exprKind folded of
          ELit _ -> folded
          ETuple _ -> folded
          _ -> e
      _ -> runIdentity (mapChildren (Identity . visit (invalidate e known)) e)

-- A straight-line write kills the old fact but can establish a new one
-- if its reduced RHS is a literal. Only carry the fact past that write,
-- never into the RHS or through an unproved control-flow join.
afterWrite :: Expr -> Known -> Known
afterWrite (Expr _ _ (EAssign v rhs)) known
  | Just n <- literal rhs = Map.insert v (Scalar n) known
afterWrite (Expr _ _ (ESeq first second)) known =
  afterWrite second (afterWrite first known)
afterWrite (Expr _ _ (EIf test yes no)) known =
  continuations [yes,no] (invalidate test known)
afterWrite (Expr _ _ (EMatch test arms)) known =
  continuations [body | MatchArmC _ body <- arms] (invalidate test known)
afterWrite e known = invalidate e known

-- A tail call introduced for continue cannot mutate variables on the
-- fall-through path. Intersect facts only across branches which actually
-- reach the next statement. The condition itself always runs.
continuations :: [Expr] -> Known -> Known
continuations alternatives known =
  case [afterWrite branch known | branch <- alternatives, not (terminal branch)] of
    [] -> Map.empty
    first : rest -> foldl' common first rest
  where
    common xs ys = Map.filterWithKey (\key value -> Map.lookup key ys == Just value) xs
    terminal e = case exprKind e of
      EReturn _ -> True
      EPanic _ -> True
      ESeq a b -> terminal a || terminal b
      ELet _ a b -> terminal a || terminal b
      EIf _ a b -> terminal a && terminal b
      EMatch _ arms -> all (\(MatchArmC _ x) -> terminal x) arms
      _ -> False

-- A linear product still has to be unpacked. Propagate only facts
-- about the individual fields, preserving the original binding.
bindFact :: Pattern -> Fact -> Known -> Known
bindFact (PBind v) value = Map.insert v value
bindFact (PTuple ps) (Product fs) = bindFields ps fs
bindFact (PStruct _ ps) (Product fs) = bindFields ps fs
bindFact _ _ = id

bindFields :: [Pattern] -> [(Ty,Fact)] -> Known -> Known
bindFields ps fs known = foldl' (\acc (p,(_,value)) -> bindFact p value acc) known (zip ps fs)

knownValue :: Known -> Expr -> Maybe Fact
knownValue known (Expr _ _ (EVar v)) = Map.lookup v known
knownValue _ (Expr (App "NonZero" t) _ (ELit n))
  | n > 0, nameOf t == "BoundedInt" = Just (Scalar n)
  | t == felt, n `mod` primeP /= 0 = Just (Scalar (n `mod` primeP))
knownValue _ (Expr t _ (ELit n)) | nameOf t == "BoundedInt" = Just (Scalar n)
knownValue _ (Expr (Named "ByteArray") _
    (EConstruct _ [Expr wordsTy _ (EIntrinsic "array_init" _ []),word,size]))
  | Just n <- literal word, Just len <- literal size =
      Just (Product [(wordsTy,EmptyArray),(exprTy word,Scalar n),(exprTy size,Scalar len)])
knownValue facts (Expr (App "SpanIter" _) _ (EConstruct _ [spanValue]))
  | Just EmptyArray <- knownValue facts spanValue = Just EmptyArray
knownValue facts (Expr (App "Span" _) _ (EIntrinsic "span" _ [input]))
  | Just EmptyArray <- knownValue facts input = Just EmptyArray
knownValue facts (Expr _ _ (EMember (Expr _ _ (EVar v)) 0))
  | Just ShortSnapshot{} <- Map.lookup v facts = Just EmptyArray
knownValue facts (Expr _ _ (ETuple es))
  | not (null es), all ((== "BoundedInt") . nameOf . exprTy) es =
      Product <$> traverse (\e -> (,) (exprTy e) <$> knownValue facts e) es
knownValue _ e = Scalar <$> literal e

-- A known wide zero is a product of zero limbs. Only remove a read of
-- the original Copy value. Neither operand's effects, including a
-- user-defined addition, can disappear through this rule.
wideZero :: Known -> Expr -> Bool
wideZero facts (Expr t _ (EVar v))
  | t == uint 256 = Map.lookup v facts == Just (Product (replicate 2 (uint 128, Scalar 0)))
wideZero _ _ = False

simplify :: Known -> Expr -> Expr
simplify known e = arithmetic $ case exprKind e of
  EVar v | Just (Scalar n) <- Map.lookup v known -> e {exprKind = ELit n}
  EDesnap (Expr _ _ (EMember (Expr _ _ (EVar v)) 2))
    | Just (ShortSnapshot n) <- Map.lookup v known -> e {exprKind = ELit n}
  ELet p rhs body ->
    let value = simplify known rhs
        next = afterWrite value known
        facts = maybe next (\fact -> bindFact p fact next) (knownValue known value)
        simplifiedBody = simplify facts body
        -- A nested inline call can reduce to a literal behind its
        -- argument binding. Expose it to the next call only when both
        -- sides are scalar literals and the binding cannot fail.
    in case (p,literal value,literal simplifiedBody) of
      (PBind _,Just _,Just _) -> simplifiedBody
      (PWild,Just _,Just _) -> simplifiedBody
      _ -> e {exprKind = ELet p value simplifiedBody}
  ESeq before after ->
    let first = simplify known before
    in e {exprKind = ESeq first (simplify (afterWrite first known) after)}
  -- If any child mutates a binding, don't assume its old value within
  -- siblings. EAssign reads its RHS before writing the destination.
  EAssign v rhs -> e {exprKind = EAssign v (simplify known rhs)}
  -- A specialized empty array is allocated in the prologue. A failed
  -- pop leaves it unchanged and returns None, even when the caller
  -- catches the failure. Do not fold iterators, projections or calls
  -- whose receiver could itself evaluate code.
  EIntrinsic "array_pop_front" _ [Expr (App "Array" t) _ (ERef v)]
    | exprTy e == option t, Map.lookup v known == Just EmptyArray ->
        e {exprKind = EEnumVariant (QualName ["Option"]) 1 (Expr unit (exprSpan e) (ETuple []))}
  EIntrinsic "unwrap" gs [x] ->
    e {exprKind = EIntrinsic "unwrap" gs [simplify known x]}
  -- An expression in an operand can inspect a fact on entry, before
  -- its own reference arguments are mutated. Keep invalidating every
  -- write in the other operand regardless of evaluation order.
  EIntrinsic op gs [x,y] | op `elem` ["add","sub","mul","div","mod"] ->
    let leftFacts = invalidate y known
        rightFacts = invalidate x known
        a = simplify leftFacts x
        b = simplify rightFacts y
    in case op of
      "add" | wideZero leftFacts a -> b
      _ | op `elem` ["add","sub"], wideZero rightFacts b -> a
      _ -> e {exprKind = EIntrinsic op gs [a,b]}
  EMatch x arms ->
    let test = simplify known x
        -- The discriminant itself must have folded to a pure literal.
        -- Preserve arm priority and stop at the first nonliteral pattern.
        number _ [] = Nothing
        number n (MatchArmC (PLit m) body:rest)
          | (if exprTy x == felt then (n-m) `mod` primeP == 0 else n == m) = Just body
          | otherwise = number n rest
        number _ (MatchArmC PWild body:_) = Just body
        number _ _ = Nothing
        choose k v = select arms
          where
            select (MatchArmC (PVariant _ index pat) body : more)
              | k /= index = select more
              | Just () <- simple pat = Just (simplify known (Expr (exprTy e) (exprSpan x) (ELet pat v body)))
              | otherwise = Nothing
            select (MatchArmC PWild body : _) = Just (simplify known body)
            select _ = Nothing
            simple PWild = Just ()
            simple (PBind _) = Just ()
            simple (PTuple []) = Just ()
            simple _ = Nothing
        normal = e {exprKind = EMatch test
          [MatchArmC p (simplify (invalidate x known) body) | MatchArmC p body <- arms]}
    in case exprKind test of
      ELit n | scalar (exprTy test), Just body <- number n arms -> simplify known body
      EIntrinsic "byte_index_inc" _ [len] | Just n <- literal len ->
        let selected = if n == 30 then choose 1 (Expr unit (exprSpan x) (ETuple []))
                       else choose 0 (len {exprKind = ELit (n+1)})
        in maybe normal id selected
      EIntrinsic "byte_append_info" _ [arg] | Just n <- literal arg, 1 <= n, n <= 61 ->
        let field = Expr (bounded 0 30) (exprSpan x) (ELit (n `mod` 31))
        in maybe normal id (choose (if n < 31 then 0 else 1) field)
      EIntrinsic "byte_nonempty_index" _ [arg] | Just n <- literal arg, 0 <= n, n <= 30 ->
        let selected = if n == 0 then choose 1 (Expr unit (exprSpan x) (ETuple []))
                       else choose 0 (Expr (bounded 1 30) (exprSpan x) (ELit n))
        in maybe normal id selected
      EIntrinsic "byte_length_sub_offset" _ [len,offset]
        | Just n <- literal len, Just i <- literal offset, 0 <= n, n <= 31, 0 <= i, i <= 30 ->
            let selected = if n < i then choose 1 (Expr unit (exprSpan x) (ETuple []))
                           else choose 0 (len {exprKind = ELit (n-i)})
            in maybe normal id selected
      EIntrinsic op _ [Expr (App receiver _) _ (ERef v)]
        | op `elem` ["span_pop_front","span_pop_back"], receiver `elem` ["Span","SpanIter"]
        , Map.lookup v known == Just EmptyArray ->
            maybe normal id (choose 1 (Expr unit (exprSpan x) (ETuple [])))
      EIntrinsic op _ [a,b]
        | op `elem` ["checked_add","checked_sub"], exprTy a == exprTy b
        , exprTy test == option (exprTy a), Just (_,w) <- integerWidth (exprTy a), w <= 128
        , Just (lo,hi) <- integerRange (exprTy a), Just u <- literal a, Just v <- literal b
        , lo <= u && u <= hi && lo <= v && v <= hi ->
            let n = if op == "checked_add" then u + v else u - v
                selected = if lo <= n && n <= hi then choose 0 (a {exprKind = ELit n})
                           else choose 1 (Expr unit (exprSpan x) (ETuple []))
            in maybe normal id selected
      _ -> normal
  EIf cond yes no ->
    let next = invalidate cond known
        test = simplify known cond
    in case knownCondition test of
      Just takeYes -> simplify next (if takeYes then yes else no)
      Nothing -> e {exprKind = EIf test (simplify next yes) (simplify next no)}
  _ -> runIdentity (mapChildren (Identity . simplify (invalidate e known)) e)

-- A closed literal input needs no stack space at the specialised call
-- site. Initialise the corresponding Core variable so any earlier return
-- still returns the original value for a ref parameter.
instantiateFn :: FnDecl -> Choice -> FnDecl
instantiateFn fn choice =
  let body = fnBody fn
      sp = exprSpan body
      first = case Set.lookupMax (variables fn) of
        Just (VarId n) -> n+1
        Nothing -> 0
      supplied = zip (fnParams fn) choice
      short = Map.fromList [(v,(VarId i,n))
                           | ((Param v _ False,Just (ShortSnapshot n)),i) <- zip supplied [first..]]
      param p = case Map.lookup (paramVar p) short of
        Just (word,_) -> Param word felt False
        Nothing -> p
      bound = [(p,value) | (p,Just value) <- supplied]
      facts = Map.fromList [(paramVar p,value) | (p,value) <- bound]
      spelling (Scalar n) = decimal n
      spelling EmptyArray = "array![]"
      spelling (ShortSnapshot n) = "@{ array![], NotSpecialized, " <> decimal n <> " }"
      spelling (Product fs) = "{ " <> T.intercalate ", " (map (spelling . snd) fs) <> " }"
      materialize word (t,value) = Expr t sp $ case value of
        Scalar n -> ELit n
        EmptyArray -> EIntrinsic "array_new" [] []
        Product fs -> ETuple (map (materialize word) fs)
        ShortSnapshot n ->
          let contents = [Expr (array (Named "bytes31")) sp (EIntrinsic "array_new" [] []),
                          Expr felt sp (EVar word), Expr (bounded 0 30) sp (ELit n)]
          in ESnapshot (Expr (Named "ByteArray") sp (EConstruct (QualName ["ByteArray"]) contents))
      initVar (p,value) rest =
        let word = maybe (paramVar p) fst (Map.lookup (paramVar p) short)
            rhs = materialize word (paramTy p,value)
            assign = Expr unit sp (EAssign (paramVar p) rhs)
        in Expr (exprTy rest) sp (if Map.member (paramVar p) short
          then ELet (PBind (paramVar p)) rhs rest else ESeq assign rest)
      -- A field read can refer directly to the new parameter only for an
      -- immutable snapshot. The original view is rebuilt once for all
      -- other uses, including slices and passing it to another function.
      stable = Map.restrictKeys short (Map.keysSet (invalidate body facts))
      projected e = case exprKind e of
        EDesnap (Expr _ _ (EMember (Expr _ _ (EVar v)) 1))
          | Just (word,_) <- Map.lookup v stable -> e {exprKind = EVar word}
        _ -> runIdentity (mapChildren (Identity . projected) e)
      name = QualName [nameText (fnName fn) <> "{" <>
        T.concat [maybe "NotSpecialized" spelling x <> ", " | x <- choice] <> "}"]
      initialize e = foldr initVar (simplify facts (if Map.null stable then e else projected e)) bound
      -- The loop entry withdrawal must run before any specialized segment
      -- allocation. Its position affects the cost visible to the caller.
      specialized = case exprKind body of
        ESeq pay@(Expr _ _ (EIntrinsic "withdraw_gas" _ [])) rest ->
          body {exprKind = ESeq pay (initialize rest)}
        _ -> initialize body
  in fn {fnName = name, fnParams = map param (fnParams fn), fnBody = specialized}

-- A specialization can expose a closed table lookup inside arithmetic.
-- Evaluate a single pure scalar call only after its selected path reduces
-- to a literal and literal let-bindings. No call, effect, assignment,
-- withdrawal, potentially failing conversion or destructor can vanish.
foldTables :: Map QualName FnDecl -> FnDecl -> FnDecl
foldTables declarations fn = fn {fnBody = visit (fnBody fn)}
  where
    visit root =
      let e = runIdentity (mapChildren (Identity . visit) root)
      in case exprKind e of
        ECall (CallFn q []) [arg]
          | Just target <- Map.lookup q declarations
          , all (== rc) (fnImplicits target)
          , [Param v t False] <- fnParams target, t == exprTy arg
          , Just n <- literal arg
          , Just resultValue <- pureValue (simplify (Map.singleton v (Scalar n)) (fnBody target))
          , exprTy resultValue == exprTy e -> resultValue
        _ -> arithmetic e
    pureValue e = case exprKind e of
      ELit _ | scalar (exprTy e) -> Just e
      ELit n | App "NonZero" t <- exprTy e, Just (False,w) <- integerWidth t
             , w <= 128, 0 < n, n < 2 ^ w -> Just e
      ELet (PBind _) arg rest | Just _ <- literal arg -> pureValue rest
      _ -> Nothing

-- Skip the provisional compilation unless specialization removed some
-- work. The actual profitability decision uses lowered body sizes.
work :: FnDecl -> Int
work f = length [() | Expr _ _ node <- descendants (fnBody f), relevant node]
  where
    relevant EIf {} = True
    relevant EMatch {} = True
    relevant (EIntrinsic op _ _) = op `elem` ["add","sub","mul","div","mod"]
    relevant _ = False

-- An ordinary call can use all literal SSA definitions. A recursive
-- continuation can keep a scalar fact across a join only when the same
-- SSA binding with the same value dominates every incoming edge. Never
-- transfer a fact to a reassigned ref or phi destination, even when one
-- incoming value is constant.
-- The Bool records whether the definition crossed a goto. Source-level
-- writes may already have been commoned by the literal cache at this point.
type SiteValues = Map LVar (Fact,Bool)

-- Recognise a fresh, unaliased, short ByteArray in a single straight-line
-- block. A literal may have been unpacked once by an inlined method. Its
-- array must still flow directly to the new constructor; neither a push
-- nor a ref write can produce the same SSA variable. Only the snapshot
-- is replaced at the call. All code computing the word still executes.
shortSnapshots :: LFunction -> Map LVar (Integer,LVar)
shortSnapshots fn = foldMap views (lfnBlocks fn)
  where
    uses = useCount fn
    sole v = uses v == 1
    views (LBlock ss _) =
      let arrays = Set.fromList [v | Invoke (Op "array_new" [Type (Named "bytes31")]) [] [v] <- ss, sole v]
          packs = Map.fromList [(v,(a,x,len)) | Invoke (Op "struct_construct" [Type (Named "ByteArray")])
                                                [a,x,len] [v] <- ss, sole v]
          carried = Set.fromList [a | Invoke (Op "struct_deconstruct" [Type (Named "ByteArray")]) [v] [a,_,_] <- ss
                                    , sole a, Just (old,_,_) <- [Map.lookup v packs], Set.member old arrays]
          lengths = Map.fromList
            [(v,n) | Invoke (Op "const_as_immediate" [Type (TyCon _ [GType t,GConst (ConstInt n)])]) [] [v] <- ss
                   , t == bounded 0 30, 0 <= n, n <= 30]
      in Map.fromList
          [(view,(n,word))
          | Invoke (Op "snapshot_take" [Type (Named "ByteArray")]) [v] [kept,view] <- ss
          , kept == v, sole view, Just (a,word,len) <- [Map.lookup v packs]
          , Set.member a arrays || Set.member a carried, Just n <- [Map.lookup len lengths]]

siteValues :: Program -> Maybe Request -> LFunction -> BlockId -> SiteValues
siteValues prog previous fn = case previous of
  Nothing -> const (shorts <> foldMap (direct . lblockStmts) (lfnBlocks fn))
  Just _ -> \bid -> Map.findWithDefault Map.empty bid facts
  where
    -- Moving a segment allocation into a specialised body is valid only
    -- when its sole use passes ownership directly to that call.
    count = useCount fn
    shorts = Map.map (\(n,_) -> (ShortSnapshot n,False)) (shortSnapshots fn)
    own = foldl' collect Map.empty
    direct = Map.map (,False) . own
    limb (GType (TyCon (QualName ["Const"]) [GType t,GConst (ConstInt n)]))
      | t == uint 128 = Just (t,Scalar n)
    limb _ = Nothing
    collect table (Invoke (Op "const_as_immediate" [Type (TyCon _ [GType t,GConst (ConstInt n)])]) [] [v])
      | scalar t = Map.insert v (Scalar n) table
    collect table (Invoke (Op "const_as_immediate" [Type (TyCon (QualName ["Const"]) (GType t : parts))]) [] [v])
      | t == uint 256, length parts == 2, Just fields <- traverse limb parts =
          Map.insert v (Product fields) table
    collect table (Invoke (Op "array_new" _) [] [v])
      | count v == 1 = Map.insert v EmptyArray table
    collect table (Invoke (Op "struct_construct" [Type t]) fields [v])
      | not (null fields), count v == 1
      , t `elem` [Named "ByteArray", Named "Formatter"] || (copyable prog t && droppable prog t)
      , let field x = (,) <$> (lvarTy <$> Map.lookup x (lfnVars fn)) <*> Map.lookup x table
      , Just parts <- traverse field fields = Map.insert v (Product parts) table
    collect table (Invoke (Op "struct_deconstruct" [Type t]) [arg] [v])
      | t == Named "Formatter", count v == 1
      , Just (Product [(_,value)]) <- Map.lookup arg table = Map.insert v value table
    collect table _ = table
    facts = foldl' expand Map.empty (blockOrder fn)
    common new old = Map.mapMaybeWithKey agree new
      where
        agree v (value,crossed) = case Map.lookup v old of
          Just (prior,wasCrossed) | prior == value -> Just (value,crossed || wasCrossed)
          _ -> Nothing
    immutable (value@Scalar{},_) = Just (value,True)
    immutable _ = Nothing
    expand table bid = case Map.lookup bid (lfnBlocks fn) of
      Nothing -> table
      Just (LBlock ss end) ->
        let values = direct ss <> Map.findWithDefault Map.empty bid table
            here = Map.insert bid values table
            forward keep t (to,bound) =
              Map.insertWith common to (Map.withoutKeys keep (Set.fromList bound)) t
        in case end of
          EndMatch _ _ arms -> foldl' (forward values) here [(to,bound) | MatchArmL to bound <- arms]
          EndGoto to pairs -> forward (Map.mapMaybe immutable values) here (to,map fst pairs)
          EndReturn _ -> here

-- The lowered call still receives all implicit arguments and reference
-- results retain their original ABI.
site :: Map QualName FnDecl -> Map QualName (Set.Set QualName) -> Set.Set (QualName,Int)
     -> Maybe Request -> QualName -> SiteValues -> LStatement -> Maybe Request
site declarations cycles forwarded previous caller values (Invoke (Op "function_call" [UserFn q]) args _)
  | q /= caller, Set.notMember q (Map.findWithDefault Set.empty caller cycles)
  , Just fn <- Map.lookup q declarations =
      let fact (i,p) v = case Map.lookup v values of
            Just (ShortSnapshot _,_) | paramTy p /= TySnapshot (Named "ByteArray") || paramRef p -> Nothing
            Just (_,True) | (fst <$> previous) == Just q, Set.notMember (q,i) forwarded -> Nothing
            found -> fst <$> found
          literals = zipWith fact (zip [0..] (fnParams fn)) (drop (length (fnImplicits fn)) args)
          unchanged x y = if x == y then x else Nothing
          choice = case previous of
            Just (base,old) | base == q -> zipWith unchanged literals old
            Just (base,_) | Set.member q (Map.findWithDefault Set.empty base cycles) -> []
            _ -> literals
      in if all isNothing choice then Nothing else Just (q,choice)
site _ _ _ _ _ _ _ = Nothing

dynamic :: Map LVar (Integer,LVar) -> Choice -> [LVar] -> [LVar]
dynamic snapshots choice args =
  let (fixed,actual) = splitAt (length args - length choice) args
      -- The helper's replacement parameter is already a felt. The
      -- caller instead has the snapshot and its original word binding.
      keep (v,Nothing) = [v]
      keep (v,Just ShortSnapshot{}) = [maybe v snd (Map.lookup v snapshots)]
      keep _ = []
  in fixed <> concatMap keep (zip actual choice)

-- Once constant folding removes all conversions, a specialized helper
-- may return its range-check argument untouched. Prove this on the
-- lowered CFG: the original SSA name must occupy the ABI return slot on
-- every exit, and these exits must be its only uses. Keep all public
-- signatures and the unspecialized declaration unchanged.
unusedRange :: FnDecl -> LFunction -> Maybe Int
unusedRange source fn = do
  i <- elemIndex rc (fnImplicits source)
  v : _ <- pure (drop i (lfnParams fn))
  let exits = [vs | LBlock _ (EndReturn vs) <- Map.elems (lfnBlocks fn)]
  if not (null exits) && all ((== [v]) . take 1 . drop i) exits && useCount fn v == length exits
    then Just i else Nothing

omit :: Int -> [a] -> [a]
omit i xs = take i xs <> drop (i+1) xs

omitRange :: Int -> Lowered -> Lowered
omitRange i (fn,panics) =
  let trim (LBlock ss (EndReturn vs)) = LBlock ss (EndReturn (omit i vs))
      trim b = b
  in (fn {lfnParams = omit i (lfnParams fn), lfnReturns = omit i (lfnReturns fn),
          lfnBlocks = fmap trim (lfnBlocks fn)},panics)

specializeCalls :: Program -> ([Lowered] -> Maybe [Int]) -> (FnDecl -> Either FrontError Lowered)
                -> [FnDecl] -> [Lowered] -> Maybe [Lowered]
specializeCalls prog measure lower fns base =
  let declarations = Map.fromList [(fnName fn,fn) | fn <- fns, fnInline fn /= InlineNever]
      -- A specialized outer loop may expose constants at an inner
      -- loop's entry. Propagate them down the call graph, stopping on
      -- mutual recursion. A self call can only retain existing facts.
      graph = [(fnName f,fnName f,calls (fnBody f)) | f <- fns]
      cycles = Map.fromList [(name,component) | CyclicSCC names <- stronglyConnComp graph,
                              let component = Set.fromList names, name <- names]
      -- Require an unchanged parameter edge in the original graph before
      -- specializing a value carried through a join in the folded graph.
      -- In particular, `if p { c += i; }` can fold to the initial constant
      -- on both arms without having forwarded c unchanged at source.
      forwarded = Set.fromList
        [ (q,i) | (f,_) <- base, let q = lfnName f, Just decl <- [Map.lookup q declarations]
        , let explicit = drop (length (fnImplicits decl))
        , LBlock ss _ <- Map.elems (lfnBlocks f), Invoke (Op "function_call" [UserFn q']) args _ <- ss
        , q' == q, (i,p,v) <- zip3 [0..] (explicit (lfnParams f)) (explicit args), p == v ]
      request = site declarations cycles forwarded
      requests parent f =
        let values = siteValues prog parent f
        in Set.fromList [key | (bid,LBlock ss _) <- Map.toList (lfnBlocks f), s <- ss,
                          Just key <- [request parent (lfnName f) (values bid) s]]
      baseSites = Map.fromList [(lfnName f,requests Nothing f) | (f,_) <- base]
      incoming = foldMap id baseSites
      enumerate seen acc todo = case Set.minView (todo Set.\\ seen) of
        Nothing -> acc
        Just (key@(q,choice),rest) ->
          let next = enumerate (Set.insert key seen)
          in case Map.lookup q declarations of
            Just f | let candidate = foldTables declarations (instantiateFn f choice)
                   , work candidate < work f || q `elem` calls (fnBody f)
                   , Right (generated,panics) <- lower candidate ->
                let generated' = generated {lfnParams = dynamic Map.empty choice (lfnParams generated)}
                    more = requests (Just key) generated'
                in next (Map.insert key (generated',panics) acc) (rest <> more)
            _ -> next acc rest
      standalone = enumerate Set.empty Map.empty incoming
      -- Inlining follows constant folding in cairo-lang. A formerly
      -- expensive function can become a small leaf at a literal call
      -- exposed inside another specialization. Price its caller with
      -- the expanded child *before* applying the 80% size criterion.
      -- Only literal scalar arguments are substituted here. The inliner
      -- still binds every by-value argument in order. Avoid reference,
      -- recursive and shape-changing specializations in this pass.
      literalArgs args = map (fmap Scalar . literal) args
      candidateFor q args
        | Map.notMember q cycles, Just f <- Map.lookup q declarations
        , let choice = literalArgs args, any (/= Nothing) choice
        , length args == length (fnParams f), not (any paramRef (fnParams f))
        , Map.member (q,choice) standalone = Just (q,choice)
        | otherwise = Nothing
      sourceFor (q,choice) = foldTables declarations . (`instantiateFn` choice) <$> Map.lookup q declarations
      quoted =
        let bodies = base <> Map.elems standalone
        in Map.fromList . zip (map (lfnName . fst) bodies) <$> measure bodies
      small key@(q,_) = do
        (child,_) <- Map.lookup key standalone
        sizes <- quoted
        original <- Map.lookup q sizes
        n <- Map.lookup (lfnName child) sizes
        if n > 0 && n < 120 && 10 * n < 8 * original then do
          declaration <- sourceFor key
          pure (declaration,n)
        else Nothing
      expandChild key@(_,choice) lowered
        | Just parent <- sourceFor key
        , let sites = Set.fromList
                [child | Expr _ _ (ECall (CallFn q []) args) <- descendants (fnBody parent)
                       , Just child <- [candidateFor q args]]
              priced = Map.mapMaybe id (Map.fromSet small sites)
        , not (Map.null priced) =
            let redirect root =
                  let e = runIdentity (mapChildren (Identity . redirect) root)
                  in case exprKind e of
                    ECall (CallFn q []) args | Just siteKey <- candidateFor q args
                        , Just (child,_) <- Map.lookup siteKey priced ->
                            e {exprKind = ECall (CallFn (fnName child) []) args}
                    _ -> e
                changed = parent {fnBody = redirect (fnBody parent)}
                (nested,weights) = unzip (Map.elems priced)
                synthetic = Set.fromList (map fnName nested)
            in case inlineCalls foldScalars (120 : weights) (changed : nested) of
              rebuilt : _ | all (`Set.notMember` synthetic) (calls (fnBody rebuilt))
                          , Right (generated,panics) <- lower rebuilt ->
                  (generated {lfnParams = dynamic Map.empty choice (lfnParams generated)}, panics)
              _ -> lowered
        | otherwise = lowered
      trials = Map.mapWithKey expandChild standalone
      ranges = Map.mapMaybeWithKey
        (\(q,_) (f,_) -> Map.lookup q declarations >>= (`unusedRange` f)) trials
      proposed = Map.mapWithKey (\key body -> maybe body (`omitRange` body) (Map.lookup key ranges)) trials
      childSites = Map.mapWithKey (\key -> requests (Just key) . fst) proposed
      -- A specialized outer loop can expose new constant arguments to
      -- an inner loop. Price both versions of the caller *after* choosing
      -- these callees, or their argument stores distort the 80% test.
      -- Self calls only narrow the current facts and need no size test.
      -- Other calls inside a recursive component are excluded by site.
      dependencies key@(q,_) =
        let outgoing = Map.findWithDefault Set.empty q baseSites
                    <> Map.findWithDefault Set.empty key childSites
        in Set.filter ((/= q) . fst) outgoing
      sizesFor chosen =
        let trial = map (visit chosen Nothing) base
                 <> [visit chosen (Just key) body | (key,body) <- Map.toAscList proposed]
        in case measure trial of
          Just ns | length ns >= length trial ->
            Just (Map.fromList [(lfnName f,n) | ((f,_),n) <- zip trial ns])
          _ -> Nothing
      profitable sizes (q,_) (candidate,_) = case (Map.lookup q sizes, Map.lookup (lfnName candidate) sizes) of
        (Just original,Just reduced) -> reduced > 0 && 10 * reduced < 8 * original
        _ -> False
      decide chosen pending =
        let keys = Map.keysSet pending
            ready = Map.filterWithKey (\key _ -> Set.disjoint keys (dependencies key)) pending
        in if Map.null ready then chosen else case sizesFor chosen of
          Nothing -> Set.empty
          Just sizes ->
            let winners = Map.keysSet (Map.filterWithKey (profitable sizes) ready)
            in decide (chosen <> winners) (Map.difference pending ready)
      -- Apply the size threshold to an ordinary call. Once its body is
      -- selected, the recursive calls inside it can retain the surviving
      -- subset of the same facts even when that smaller subset would not
      -- have justified specializing an independent call.
      accepted = decide Set.empty proposed
      selected chosen parent key@(q,_) = (fst <$> parent) == Just q || Set.member key chosen
      reachable visited pending = case Set.minView (pending Set.\\ visited) of
        Nothing -> visited
        Just (key,rest) -> case Map.lookup key childSites of
          Nothing -> reachable visited rest
          Just next -> reachable (Set.insert key visited) (rest <> Set.filter (selected accepted (Just key)) next)
      fresh = Map.restrictKeys proposed (reachable Set.empty (incoming `Set.intersection` accepted))
      rewrite chosen parent q snapshots values s@(Invoke _ args outs)
        | Just key@(_,choice) <- request parent q values s
        , selected chosen parent key
        , Just (target,_) <- Map.lookup key proposed =
            let op = Op "function_call" [UserFn (lfnName target)]
                supplied = dynamic snapshots choice args
            in case Map.lookup key ranges of
                 Nothing -> (Invoke op supplied outs,[])
                 Just i -> case (drop i supplied,drop i outs) of
                   (src : _,dst : _) | src /= dst ->
                     (Invoke op (omit i supplied) (omit i outs),[(dst,src)])
                   _ -> (s,[])
        | otherwise = (s,[])
      visit chosen parent (f,panics) =
        let values = siteValues prog parent f
            snapshots = shortSnapshots f
            block bid b =
              let change = rewrite chosen parent (lfnName f) snapshots (values bid)
                  (ss,outs) = unzip (map change (lblockStmts b))
              in (b {lblockStmts = ss},concat outs)
            updated = Map.mapWithKey block (lfnBlocks f)
            -- Call results are fresh, and each input dominates its
            -- invocation. Chains of these aliases are therefore acyclic.
            aliases = Map.fromList (foldMap snd updated)
            changed = substituteValues (Map.keysSet aliases) aliases (f {lfnBlocks = fmap fst updated})
            old = useCount f
            prune test current =
              let new = useCount current
                  keep (Invoke op _ [v]) | test op = old v /= 1 || new v /= 0
                  keep _ = True
                  remove b = b {lblockStmts = filter keep (lblockStmts b)}
              in current {lfnBlocks = Map.map remove (lfnBlocks current)}
            -- Prune only snapshots whose consuming call was rewritten.
            -- The source and all other generated outputs must be dead
            -- before removing an unpack or its constructor.
            remaining = useCount changed
            keepView (Invoke (Op "snapshot_take" _) _ [_,v])
              | Map.member v snapshots = remaining v /= 0
            keepView _ = True
            dropViews = changed {lfnBlocks = Map.map
              (\b -> b {lblockStmts = filter keepView (lblockStmts b)}) (lfnBlocks changed)}
            dropFields = prune (== typed "struct_deconstruct" (Named "Formatter")) dropViews
            dropWrapper = prune (== typed "struct_construct" (Named "Formatter")) dropFields
            productDef (Op "struct_construct" [Type t]) =
              t == Named "ByteArray" || (copyable prog t && droppable prog t)
            productDef _ = False
            dropProducts = prune productDef dropWrapper
            surviving = useCount dropProducts
            keepUnpack (Invoke (Op "struct_deconstruct" [Type (Named "ByteArray")]) _ vs)
              | any (\v -> old v == 1) vs = any (\v -> surviving v /= 0) vs
            keepUnpack _ = True
            dropUnpack = dropProducts {lfnBlocks = Map.map
              (\b -> b {lblockStmts = filter keepUnpack (lblockStmts b)}) (lfnBlocks dropProducts)}
            dropInputs = prune (== typed "struct_construct" (Named "ByteArray")) dropUnpack
            dropArrays = prune (\(Op op _) -> op == "array_new") dropInputs
        in (dropArrays,panics)
      helpers = [visit accepted (Just key) body | (key,body) <- Map.toAscList fresh]
  in if Map.null fresh then Nothing else Just (map (visit accepted Nothing) base <> helpers)
