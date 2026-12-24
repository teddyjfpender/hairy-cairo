module Main (main) where

import CoreLint qualified
import Data.Either (isLeft, isRight)
import Data.Foldable (toList)
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front (CairoTarget (..), compileSource, compileSourceFor, defaultCairoTarget, parseCairoFor)
import HairyCairo.Front.Diagnostic (unsupported)
import HairyCairo.Sierra.Program (Program (..), fnId, functionName, ldLong, longGeneric)
import HairyCairo.Sierra.Program qualified as S
import HairyCairo.Sierra.Registry (primeP)
import LowerLint qualified
import TestKit (Test, runTests, unit)

emits :: String -> Text -> [String] -> Test
emits label source wanted = unit label $ case compileSource source True of
  Left _ -> False
  Right p -> all (`elem` operations p) wanted

operations :: Program -> [String]
operations = map (longGeneric . ldLong) . progLibfuncs

-- Value and snapshot matches must carry the concrete input type. Changing
-- only the generic libfunc name would feed the registry the wrong layouts.
matchTarget :: CairoTarget -> Bool -> Bool
matchTarget target metered = case compileSourceFor target source metered of
  Left _ -> False
  Right p ->
    let declarations = [(n,ty) | d <- progLibfuncs p, S.LongId n [S.ArgType ty] <- [ldLong d]]
        heads name = [longGeneric (S.tdLong d) | (n,t) <- declarations, n == name,
                      d <- progTypes p, S.tdId d == t]
        legacy = ["enum_match","enum_snapshot_match"]
    in case target of
      Cairo219 -> all (`elem` operations p) legacy && null (heads "enum_match_v2")
      Cairo222 -> all (`notElem` operations p) legacy && all (`elem` heads "enum_match_v2") ["Enum","Snapshot"]
  where
    source = "#[derive(Drop)] enum E { A:Array<u8>, B, C } "
          <> "fn view(x:@E)->bool { match x { E::A(_) => true, E::B => false, E::C => true } } "
          <> "fn take(x:E)->bool { match x { E::A(_) => true, E::B => false, E::C => true } }"

-- Every proof emitted by eval/get_output must be discharged using the
-- target corelib's verifier, including when no gas counter is requested.
circuitTarget :: CairoTarget -> Bool -> Bool
circuitTarget target metered = case compileSourceFor target source metered of
  Left _ -> False
  Right p ->
    let legacy = ["u96_limbs_less_than_guarantee_verify", "u96_single_limb_less_than_guarantee_verify",
                  "u96_guarantee_verify"]
        current = "u96_limbs_less_than_guarantee_verify_v2"
    in case target of
      Cairo219 -> all (`elem` operations p) legacy && current `notElem` operations p
      Cairo222 -> all (`notElem` operations p) legacy && current `elem` operations p
  where
    source = "use core::circuit::{AddInputResultTrait, CircuitElement, CircuitInput, CircuitInputs, "
          <> "CircuitModulus, CircuitOutputsTrait, EvalCircuitTrait, circuit_mul, u384}; "
          <> "fn eval(a:u384,b:u384)->u384 { let x=CircuitElement::<CircuitInput<0>> {}; "
          <> "let y=CircuitElement::<CircuitInput<1>> {}; let out=circuit_mul(x,y); "
          <> "let m=TryInto::<_,CircuitModulus>::try_into([7919,0,0,0]).unwrap(); "
          <> "let r=(out,).new_inputs().next(a).next(b).done().eval(m).unwrap(); r.get_output(out) }"

rejects :: String -> Text -> Test
rejects label source = unit label (isLeft (compileSource source True))

countdown :: Text
countdown = "fn main(mut n: u32) -> u32 { while n != 0 { n -= 1; }; n }"

-- Check branch-local token order and the exact RangeCheck dependency,
-- independently of how the compiler allocates variable numbers.
wideProducts :: Bool -> Bool
wideProducts gas = case compileSource source gas of
  Left _ -> False
  Right p ->
    let name call = lookup (S.invLibfunc call) [(S.ldId d,longGeneric (ldLong d)) | d <- progLibfuncs p]
        branches op = [(i,bs) | (i,S.Invoke call) <- zip [0..] (toList (progStatements p)),
                               name call == Just op, let bs = S.invBranches call]
        checks _ _ [] = True
        checks i rc (token:tokens) = case S.statementAt p i of
          Just (S.Invoke call) | name call == Just "u128_mul_guarantee_verify"
              , S.invArgs call == [rc,token], [S.BranchInfo S.Fallthrough [next]] <- S.invBranches call ->
                checks (i+1) next tokens
          _ -> False
        arm i skip count (S.BranchInfo target (rc:ordinary)) =
          let start = S.nextStatement i target
              tokens = drop skip ordinary
          in length tokens == count && case S.statementAt p start of
            Just (S.Invoke call) | name call == Just "branch_align" -> checks (start+1) rc (reverse tokens)
            _ -> checks start rc (reverse tokens)
        arm _ _ _ _ = False
    in case (branches "u256_guarantee_inv_mod_n", branches "u512_safe_divmod_by_u256") of
      ([(i,[yes,no])], [(j,[quotient])]) -> arm i 1 8 yes && arm i 0 2 no && arm j 2 5 quotient
      _ -> False
  where
    source = "fn inverse(a:u256,n:NonZero<u256>)->Option<NonZero<u256>> { core::math::u256_inv_mod(a,n) } "
          <> "fn divide(a:u512,n:NonZero<u256>)->(u512,u256) { core::integer::u512_safe_div_rem_by_u256(a,n) }"

-- The low limb always fits. A panic helper or PanicResult here would
-- change the ABI of a function returning only the two product forms.
splitProduct :: CairoTarget -> Bool -> Int -> Bool
splitProduct target metered width = case compileSourceFor target source metered of
  Right p | [f] <- progFunctions p ->
    let decl i = lookup i [(S.tdId d,S.tdLong d) | d <- progTypes p]
        splits = [(decl x,decl y) | d <- progLibfuncs p,
                     S.LongId "bounded_int_div_rem" [S.ArgType x,S.ArgType y] <- [ldLong d]]
        radix = S.ArgValue (2 ^ width)
    in map (fmap longGeneric . decl) (S.fnRetTypes f) == [Just "RangeCheck",Just "Struct"]
       && splits == [(Just (S.LongId ("u" <> show (2*width)) []),
                      Just (S.LongId "BoundedInt" [radix,radix]))]
       && all (`notElem` operations p) ["downcast","function_call"]
  _ -> False
  where
    ty = T.pack ("u" <> show width)
    source = "use core::num::traits::{OverflowingMul,WrappingMul}; "
          <> "fn main(x:" <> ty <> ",y:" <> ty <> ")->((" <> ty <> ",bool)," <> ty <> ") { "
          <> "(x.overflowing_mul(y), x.wrapping_mul(y)) }"

-- A successful user withdrawal cuts the recursive cost graph. A path
-- through a failed withdrawal still needs an automatic guard.
recursiveWithdrawal :: Text -> Bool -> Bool
recursiveWithdrawal arms automatic =
  let src = "fn count(n: felt252) -> felt252 { if n == 0 { return 0; } "
         <> "match core::gas::withdraw_gas_all(core::gas::get_builtin_costs()) { "
         <> arms <> " } }"
  in case compileSource src True of
    Left _ -> False
    Right p -> "withdraw_gas_all" `elem` operations p
               && ("withdraw_gas" `elem` operations p) == automatic

-- Only the checked, nonzero literal case may remove the branch and helpers.
fieldDivisors :: CairoTarget -> Bool -> Bool
fieldDivisors target metered =
  all checked [("1_felt252",1), ("7_felt252",7), ("(-1_felt252)",primeP - 1),
               (number (primeP - 1),primeP - 1)]
  && all dynamic ["0_felt252","x"]
  && all (isLeft . compile . number) [primeP,primeP + 7]
  where
    number n = T.pack (show n) <> "_felt252"
    compile divisor = compileSourceFor target
      ("fn main(x:felt252)->felt252 { felt252_div(x," <> divisor <> ".try_into().unwrap()) }") metered
    constants p =
      [n | d <- progTypes p, S.LongId "Const" [S.ArgType t,S.ArgType inner] <- [S.tdLong d],
           z <- progTypes p, S.tdId z == t, S.LongId "NonZero" [S.ArgType f] <- [S.tdLong z],
           c <- progTypes p, S.tdId c == inner, S.LongId "Const" [S.ArgType g,S.ArgValue n] <- [S.tdLong c],
           f == g, field <- progTypes p, S.tdId field == f, S.tdLong field == S.LongId "felt252" []]
    checked (divisor, expected) = case compile divisor of
      Right p -> constants p == [expected] && "felt252_div" `elem` operations p
              && all (`notElem` operations p) ["felt252_is_zero","array_new"]
      Left _ -> False
    dynamic divisor = case compile divisor of
      Right p -> null (constants p) && all (`elem` operations p) ["felt252_is_zero","array_new","felt252_div"]
      Left _ -> False

main :: IO ()
main = runTests $ CoreLint.tests <> LowerLint.tests <>
  [ emits "field arithmetic" "fn main(a: felt252) -> felt252 { a + 7 }" ["felt252_add"]
  , unit "NonZero field literals preserve the zero and runtime panic paths"
      (and [fieldDivisors target metered | target <- [Cairo219,Cairo222], metered <- [True,False]])
  , emits "recursive loops withdraw gas" countdown ["withdraw_gas", "function_call"]
  , unit "Cairo 2.19.6 loop debug spans include function-relative UTF-8 trivia" (case compileSourceFor Cairo219
      ("// α proof\n/// Counts a loop.\n#[inline(never)]\nfn main(mut n: u32) -> u32 {\n"
      <> "    // λ\n    while n != 0 {\n        n -= 1;\n    } // end\n    n\n}\n") True of
        Right p -> "program::program::main[65-123]" `elem` map (functionName p . fnId) (progFunctions p)
        Left _ -> False)
  , unit "Cairo 2.22.0 numbers loops per scope, independently of closures" (case compileSourceFor Cairo222
      ("fn main(mut n:u32) -> u32 { "
      <> "let first = |x:u32| { let mut m = 0; while m < x {m += 1;}; m }; "
      <> "let mut acc = first(n); while n != 0 { for _k in 0..n {acc += 1;}; n -= 1; }; "
      <> "for k in 0..acc { if k == 8 { break; }; n += k; }; acc + n }") False of
        Right p -> all (\suffix -> ("program::program::main" <> suffix) `elem` map (functionName p . fnId) (progFunctions p))
          ["::{closure#0}::{loop#0}", "::{loop#0}", "::{loop#0}::{loop#0}", "::{loop#1}"]
        Left _ -> False)
  , unit "Cairo 2.22.0 indexes a for-loop before its iterable in the same scope" (case compileSourceFor Cairo222
      ("fn main(mut n:u32) -> u32 { let mut acc = 0_u32; "
      <> "for i in 0..({ while n > 10 { n -= 1; }; n }) { acc += i; }; acc }") False of
        Right p -> take 3 (map (functionName p . fnId) (progFunctions p)) ==
          ["program::program::main","program::program::main::{loop#1}","program::program::main::{loop#0}"]
        Left _ -> False)
  , unit "unmetered loops omit withdrawal" (case compileSource countdown False of
      Right p -> "withdraw_gas" `notElem` operations p
      Left _ -> False)
  , unit "explicit success protects recursion" (recursiveWithdrawal
      "Some(_) => count(n - 1), None => n" False)
  , unit "explicit failure still needs a recursive guard" (recursiveWithdrawal
      "Some(_) => n, None => count(n - 1)" True)
  , unit "metered reserve cannot be created unmetered"
      (isLeft (compileSource "fn main() { let _ = core::gas::gas_reserve_create(2); }" False))
  , emits "a read-only equality capture is borrowed at loop entry"
      "fn main(limit: u16) -> u16 { let mut i = 0; while i != limit { i += 1; }; i }"
      ["snapshot_take", "rename", "function_call"]
  , unit "equality keeps the arithmetic operands as values" (case compileSource
      "fn main(scale: u16) -> u16 { let mut i = 1; while i * scale != 12 { i += 1; }; i }" True of
        Right p -> "snapshot_take" `notElem` operations p
        Left _ -> False)
  , emits "typed ranges use native iterator state"
      "fn main(hi: u64) -> u64 { let mut total = 0; for i in 0..hi { total += i; }; total }"
      ["int_range_try_new", "int_range_pop_front"]
  , unit "Cairo 2.22 selects Sierra 1.10 matching for owned values and snapshots"
      (all (matchTarget Cairo222) [True,False])
  , unit "Cairo 2.19 preserves the legacy value and snapshot match signatures"
      (all (matchTarget Cairo219) [True,False])
  , unit "Circuit result and failure guarantees use the target verifier"
      (and [circuitTarget target metered | target <- [Cairo219,Cairo222], metered <- [True,False]])
  , unit "Narrow unsigned products split at the exact radix without a panic path"
      (and [splitProduct target gas w | target <- [Cairo219,Cairo222], gas <- [True,False], w <- [8,16,32,64]])
  , unit "Narrowed quotient and u256 branch keep both checked limb operations with gas disabled"
      (let source = "fn narrow(x:u128,n:u256)->u64 { if n!=0 { "
                 <> "(x/0x10000000000000000).try_into().unwrap() } else { 0 } }"
           canonical mode = case compileSource source mode of
             Right p -> all (`elem` operations p) ["u128_safe_divmod","u128_is_zero","downcast"]
                     && all (`notElem` operations p) ["bounded_int_div_rem","u256_is_zero"]
             Left _ -> False
       in all canonical [False,True])
  , unit "Cairo 2.22 SpanToSpan reuses the span while 2.19 rejects this receiver"
      (let source = "fn main()->u32 {let s=array![1_u32].span(); *s.span().at(0)}"
       in isRight (compileSourceFor Cairo222 source True) && isLeft (compileSourceFor Cairo219 source True))
  , unit "target grammar validates all declarative macro parameters and negative constants"
      (all (\source -> isRight (parseCairoFor Cairo219 source) && isLeft (parseCairoFor Cairo222 source))
        ["type T = Foo<-0x>;", "type T = Foo<-1_>;", "macro m { ($a:expr $b) => { $a }; }"])
  , unit "extern warnings respect target and enclosing module allow attributes"
      (let declaration = "extern type X; fn main()->u32 {1}"
           attr = "#[allow(extern_outside_corelib)] "
           accepts t s = isRight (compileSourceFor t s True)
       in accepts Cairo219 declaration && not (accepts Cairo222 declaration)
          && not (accepts Cairo219 (attr <> declaration)) && accepts Cairo222 (attr <> declaration)
          && accepts Cairo222 (attr <> "mod nested { extern type X; } fn main()->u32 {1}"))
  , unit "an extern call with an enum result runs when the tuple is needed" (case compileSource
      "fn main() -> (Option<core::gas::GasReserve>, u128) { (core::gas::gas_reserve_create(9), core::testing::get_available_gas()) }" True of
        Left _ -> False
        Right p ->
          let names = [(S.ldId d,longGeneric (ldLong d)) | d <- progLibfuncs p]
              called = [n | S.Invoke call <- toList (progStatements p), Just n <- [lookup (S.invLibfunc call) names]]
          in filter (`elem` ["gas_reserve_create","get_available_gas"]) called == ["get_available_gas","gas_reserve_create"])
  , unit "a tuple member can be borrowed before the tuple moves it" (isRight (compileSource
      "fn main() -> u32 { let v = array![1_u8]; let (w, n) = (v, v.len()); w.len() + n }" True))
  , rejects "a member that moves a value at once leaves nothing to borrow"
      "fn id(v: Array<u8>) -> Array<u8> { v } fn main() -> u32 { let v = array![1_u8]; let (w, n) = (id(v), v.len()); w.len() + n }"
  -- Upstream reads x after the write. Refuse the form instead of reading it early.
  , unit "a place after let-else is refused if a later member writes it" (case compileSource
      "fn main(o: Option<u8>) -> (u8, u8) { let mut x = 1_u8; ({ let Some(_) = o else { return (0, 0); }; x }, { x = 7; x }) }" True of
        Left e -> unsupported e
        Right _ -> False)
  , unit "explicit boxed dispatch keeps the declared operation in either release"
      (let source target = "#[derive(Drop)] enum E { A: felt252, B, C } "
                        <> "enum EB { A: Box<felt252>, B: Box<()>, C: Box<()> } "
                        <> (if target == Cairo222 then "#[allow(extern_outside_corelib)] " else "")
                        <> "extern fn enum_boxed_match<T>(b: Box<T>) -> EB nopanic; "
                        <> "fn main(b: Box<E>) -> felt252 { match enum_boxed_match(b) { "
                        <> "EB::A(x) => x.unbox(), EB::B(_) => 8, EB::C(_) => 7 } }"
           matches t = case compileSourceFor t (source t) True of
             Right p -> "enum_boxed_match" `elem` operations p
             Left _ -> False
       in all matches [Cairo219,Cairo222])
  , emits "dense integer dispatch uses a range-checked enum"
      ("fn main(x: u8) -> u8 { match x { 4 => 12, 0 => 11, 2 => 9, 1 => 8, "
      <> "5 => 7, 3 => 3, 6 => 1, _ => 0 } }")
      ["downcast", "enum_from_bounded_int", if defaultCairoTarget == Cairo222 then "enum_match_v2" else "enum_match"]
  , emits "checked increments and decrements trim just the offending endpoint"
      "fn main(x: i16) -> (i16, i16) { (x + 1, x - 1) }"
      ["bounded_int_trim_min", "bounded_int_trim_max", "bounded_int_add", "bounded_int_sub"]
  , unit "private literal array lengths need no allocation" (case compileSource
      "fn main(x: felt252) -> u32 { array![x, 2, 3].len() }" True of
        Right p -> all (`notElem` operations p) ["array_new","array_append","array_len"]
        Left _ -> False)
  , unit "procedures elide the unwrapped Unit return" (case compileSource "fn main() {}" True of
      Right p -> null (operations p)
      Left _ -> False)
  , emits "boxed sum literals use static data"
      ("#[derive(Drop)] enum A { Left: felt252, Right: (u32, u64) } "
      <> "fn main() -> Box<A> { BoxTrait::new(A::Right((4, 7))) }")
      ["const_as_box"]
  , unit "private dynamic boxes disappear" (case compileSource
      "fn main(x: u128) -> u128 { let y = BoxTrait::new(x); y.unbox() }" True of
        Right p -> all (`notElem` operations p) ["into_box","unbox"]
        Left _ -> False)
  , emits "u128 multiplication verifies the guarantee"
      "fn main(a: u128, b: u128) -> u128 { a * b }"
      ["u128_guarantee_mul", "u128_mul_guarantee_verify"]
  , unit "wide division and both modular inverse arms verify guarantees in reverse order"
      (all wideProducts [True,False])
  , emits "array literals and snapshot iteration"
      "fn main(n: felt252) -> felt252 { let a = array![n, 42]; let mut s = 0; for x in a.span() { s += *x; }; s }"
      ["array_new", "array_append", "array_snapshot_pop_front"]
  , emits "monomorphise a trait parameter on a user type"
      ("trait Read<T> { fn read(self: @T) -> u8; } #[derive(Drop)] struct A { n: u8 } "
      <> "impl ARead of Read<A> { fn read(self: @A) -> u8 { *self.n } } "
      <> "fn generic<T, impl R: Read<T>>(x: @T) -> u8 { R::read(x) } "
      <> "fn main() -> u8 { generic(@A { n: 3 }) }")
      ["function_call"]
  , emits "serialization of nested arrays"
      ("#[derive(Drop,Serde)] struct Batch { items: Array<u64> } "
      <> "fn main() -> u32 { let x = Batch { items: array![1, 2, 3] }; let mut a = array![]; "
      <> "x.serialize(ref a); let mut s = a.span(); let y: Batch = Serde::deserialize(ref s).unwrap(); y.items.len() }")
      ["array_append", "array_snapshot_pop_front", "u64_try_from_felt252"]
  , unit "formatted panic uses the same native Core pipeline"
      (isRight (compileSource "fn main(x: u128) { panic!(\"{}\", x); }" True))
  , unit "explicit inline leaves no call" (case compileSource
      ("#[inline(always)] fn twice(x: felt252) -> felt252 { x + x } "
      <> "fn main(x: felt252) -> felt252 { twice(x) }") True of
        Right p -> "function_call" `notElem` operations p
        Left _ -> False)
  , emits "explicit no-inline keeps the call"
      ("#[inline(never)] fn twice(x: felt252) -> felt252 { x + x } "
      <> "fn main(x: felt252) -> felt252 { twice(x) }") ["function_call"]
  , rejects "inlining cannot erase an array move"
      ("#[inline(always)] fn consume(x: Array<u32>) {} "
      <> "fn main() -> u32 { let a = array![1]; consume(a); a.len() }")
  , rejects "inline arguments are validated" "#[inline(sometimes)] fn main() {}"
  , rejects "inline policy cannot be duplicated" "#[inline(never)] #[inline] fn main() {}"
  , rejects "always-inline recursion"
      "#[inline(always)] fn f(x: felt252) -> felt252 { if x == 0 { 0 } else { f(x-1) } }"
  , unit "unmetered mutually recursive always-inline rejected" (isLeft (compileSource
      "#[inline(always)] fn f(n:u32)->u32 { g(n) } fn g(n:u32)->u32 { if n==0 {0} else {f(n-1)} }" False))
  , rejects "mismatched result" "fn main() -> bool { 42 }"
  , rejects "bound check on numeric literal" "fn main() -> u8 { 256 }"
  , rejects "unknown name" "fn main() -> felt252 { missing }"
  , rejects "immutable assignment" "fn main() -> u32 { let x = 0; x += 1; x }"
  , rejects "mismatched arithmetic" "fn main() -> u8 { 1_u8 + 1_u16 }"
  , rejects "indeterminate type" "fn main() { let _ = array![]; }"
  , rejects "refutable binding" "fn main() { let Some(x) = Some(3); }"
  , rejects "non-exhaustive match" "fn main(b: bool) -> u32 { match b { true => 1 } }"
  , rejects "use after move" "fn main() -> (Array<u8>, Array<u8>) { let a = array![4]; (a, a) }"
  , rejects "unused linear resource" "struct R { n: u32 } fn main() { let _ = R { n: 1 }; }"
  , rejects "fallible conversion" "fn main(x: u64) -> u8 { x.into() }"
  , rejects "missing derive" ("#[derive(Drop)] struct D { x: u64 } fn main() { "
      <> "let mut out = array![]; D { x: 2 }.serialize(ref out); }")
  , rejects "violation of nopanic" "fn main(x: u8) -> u8 nopanic { x + 1 }"
  , rejects "duplicate field" "struct D { a: u8, a: u32 } fn main() {}"
  , rejects "recursive alias" "type A = B; type B = A; fn main(x: A) {}"
  ]
