-- | Small corelib operations expressed in the supported source language.
-- They share the same resolver, inference, ownership checks and loop lowering
-- as user code. These helpers are parsed once and instantiated only if used.
module HairyCairo.Front.Library (install, helperName, helpers) where

import Control.Monad (foldM)
import Data.Bifunctor (first)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core (QualName (..))
import HairyCairo.Front.DeriveDebug (derivedDebug, formatImpls)
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Parser (parseCairo, SyntaxError (..))
import HairyCairo.Front.Resolve
import HairyCairo.Front.Syntax qualified as S
import HairyCairo.Front.Types (nameText)

namespace :: [Text]
namespace = ["core", "native"]

helperName :: Text -> QualName
helperName n = QualName (namespace <> [n])

helpers :: [Text]
helpers = ["format_unsigned", "format_signed", "format_bool", "format_text", "append_word", "format_panic_data"
          , "print_byte_array_as_string", "print_felt252", "print_bool", "print_u256"
          , "poseidon_hash_span", "byte_at", "byte_array_at", "byte_array_len", "append_byte", "append_word_rev"
          , "byte_array_append", "byte_array_add", "byte_array_clone", "byte_array_concat", "byte_array_rev", "byte_array_equal"
          , "byte_array_iter", "byte_array_next", "byte_span_next"
          , "keccak_u256s_be_inputs","keccak_u256s_le_inputs","cairo_keccak","compute_keccak_byte_array"
          , "compute_sha256_u32_array"
          , "compute_sha256_byte_array","compute_sha512_byte_array","compute_sha512_u64_array"]
          <> map ("format_" <>) unsignedTypes

install :: Index -> Either FrontError Index
install table = case library of
  Left (SyntaxError _ sp msg) -> lowError sp ("invalid builtin definition: " <> msg)
  Right (S.SyntaxFile _ contents) -> do
    let entry item = case item of
          S.ItemFunction _ _ _ fn _ -> [(helperName (S.identText (S.fnName fn)), Definition namespace item S.VisPub)]
          S.ItemEnum _ _ _ ident _ _ -> [(helperName (S.identText ident), Definition namespace item S.VisDefault)]
          _ -> []
        given = [implementation namespace item | item <- contents]
    derived <- sequence
      [ implementation ns <$> first builtinError made
      | Definition ns item _ <- Map.elems (items table), "Debug" `elem` derives item
      , Just made <- [derivedDebug item] ]
    foldM add table {items = items table <> Map.fromList (concatMap entry contents)} (concat (given <> derived))
  where
    builtinError (SyntaxError _ sp msg) = FrontError "FE-LOW-0" sp ("invalid builtin definition: " <> msg)
    derives = \case
      S.ItemStruct _ attrs _ _ _ _ -> attributeNames attrs
      S.ItemEnum _ attrs _ _ _ _ -> attributeNames attrs
      _ -> mempty
    implementation ns item = case item of
      S.ItemImpl _ _ _ name _ _ body ->
        let q = ns <> [S.identText name]
        in [(QualName q, Definition ns item S.VisPub, [(QualName (q <> [S.identText (S.fnName fn)]), Definition ns member S.VisPub)
             | member@(S.ItemFunction _ _ _ fn _) <- fromMaybe [] body])]
      _ -> []
    add current (q, definition@(Definition _ item _), members)
      | Map.member q (items current) = semError (S.itemAnn item) ("duplicate item " <> nameText q)
      | otherwise = pure current {impls = impls current <> [(q, definition)]
                                 , items = Map.fromList ((q, definition) : members) <> items current}

library :: Either SyntaxError (S.SyntaxFile S.Span)
library = parseCairo $ (formatImpls <>) $ T.unlines $
  [ "#[inline(always)]"
  , "fn poseidon_hash_span(mut input: Span<felt252>) -> felt252 {"
  , "    poseidon_absorb(core::gas::get_builtin_costs(), (0, 0, 0), ref input)"
  , "}"
  , "fn poseidon_absorb(cost: core::gas::BuiltinCosts, lanes: (felt252,felt252,felt252),"
  , "                   ref input: Span<felt252>) -> felt252 {"
  , "    let (a,b,c) = lanes;"
  , "    let Some(first) = input.pop_front() else {"
  , "        let (out,_,_) = hades_permutation(a + 1,b,c); return out;"
  , "    };"
  , "    let Some(second) = input.pop_front() else {"
  , "        let (out,_,_) = hades_permutation(a + *first,b + 1,c); return out;"
  , "    };"
  , "    let next = hades_permutation(a + *first,b + *second,c);"
  , "    let Some(_) = core::gas::withdraw_gas_all(cost) else {"
  , "        core::panic_with_felt252('Out of gas')"
  , "    };"
  , "    poseidon_absorb(cost,next,ref input)"
  , "}"
  -- bytes31 is a little-endian integer view. ByteArray is a byte
  -- sequence whose complete and pending words are packed high byte first.
  , "fn byte_at(word: @bytes31, i: u32) -> u8 {"
  , "    let raw: felt252 = (*word).into();"
  , "    byte_at_u256(raw.into(), i)"
  , "}"
  , "#[inline(always)]"
  , "fn byte_at_u256(x: u256, i: u32) -> u8 {"
  , "    let part = match i.checked_sub(16) {"
  , "        Some(off) => { let (q, _) = DivRem::div_rem(x.high, byte_factor(off)); q },"
  , "        None => { let (q, _) = DivRem::div_rem(x.low, byte_factor(i)); q },"
  , "    };"
  , "    let (_, byte) = core::internal::bounded_int::div_rem::<u128, core::internal::bounded_int::BoundedInt<256, 256>>(part, 256);"
  , "    core::internal::bounded_int::upcast(byte)"
  , "}"
  , "fn byte_factor(i: u32) -> NonZero<u128> {"
  , "    match i {"
  , T.concat [T.pack (show i) <> " => " <> T.pack (show ((256 :: Integer) ^ i)) <> ", "
             | i <- [0 :: Int .. 15]]
  , "        _ => panic_with_felt252('n_bytes too big'),"
  , "    }"
  , "}"
  , "fn byte_array_len(s: @ByteArray) -> u32 { byte_count(s.data.len(), s.pending_word_len) }"
  -- Retain the same cursors as corelib, including the pending word when
  -- data is empty. A cursor holds the bytes still to consume, not a byte
  -- offset into a repeatedly indexed Array.
  , "fn byte_array_iter(text: ByteArray) -> ByteArrayIter {"
  , "    let ByteArray { data, pending_word, pending_word_len } = text;"
  , "    let mut data_iter = data.span().into_iter();"
  , "    let pending = ShortString { data: pending_word, len: core::internal::bounded_int::upcast(pending_word_len) };"
  , "    let (current_word, remainder) = match data_iter.next() {"
  , "        Some(w) => (ShortString { data: (*w).into(), len: 31 }, pending),"
  , "        None => (pending, ShortString { data: 0, len: 0 }),"
  , "    };"
  , "    ByteArrayIter { inner: ByteSpanIter { data_iter, current_word, remainder } }"
  , "}"
  , "#[inline(always)]"
  , "fn byte_array_next(ref iter: ByteArrayIter) -> Option<u8> {"
  , "    let ByteArrayIter { mut inner } = iter;"
  , "    let byte = byte_span_next(ref inner);"
  , "    iter = ByteArrayIter { inner };"
  , "    byte"
  , "}"
  -- A word and its length form one cursor. A failed read leaves that
  -- cursor intact; consuming the last byte only decrements its length.
  , "fn byte_word_next(ref cursor: ShortString) -> Option<u8> {"
  , "    let Some(position) = byte_length_dec(cursor.len) else { return None; };"
  , "    let byte = byte_at_u256(cursor.data.into(), core::internal::bounded_int::upcast(position));"
  , "    cursor = ShortString { data: cursor.data, len: core::internal::bounded_int::upcast(position) };"
  , "    Some(byte)"
  , "}"
  , "#[inline(always)]"
  , "fn byte_span_next(ref iter: ByteSpanIter) -> Option<u8> {"
  , "    let ByteSpanIter { mut data_iter, mut current_word, mut remainder } = iter;"
  , "    let first = byte_word_next(ref current_word);"
  , "    let result = match first {"
  , "        Some(_) => first,"
  , "        None => {"
  , "            match data_iter.next() {"
  , "                Some(w) => { current_word = ShortString { data: (*w).into(), len: 31 }; },"
  , "                None => {"
  , "                    current_word = remainder;"
  , "                    remainder = ShortString { data: remainder.data, len: 0 };"
  , "                },"
  , "            };"
  , "            byte_word_next(ref current_word)"
  , "        },"
  , "    };"
  , "    iter = ByteSpanIter { data_iter, current_word, remainder };"
  , "    result"
  , "}"
  -- When several reads share one cursor the remainder word is immutable.
  -- Keep it outside the successive branch joins. Only its length is
  -- consumed when the span of complete bytes31 words becomes empty.
  , "#[inline(always)]"
  , "fn byte_tail_next(ref data_iter: core::array::SpanIter<bytes31>, ref current_word: ShortString,"
  , "                  pending: felt252, ref left: core::internal::bounded_int::BoundedInt<0, 31>) -> Option<u8> {"
  , "    let first = byte_word_next(ref current_word);"
  , "    match first {"
  , "        Some(_) => first,"
  , "        None => {"
  , "            match data_iter.next() {"
  , "                Some(w) => { current_word = ShortString { data: (*w).into(), len: 31 }; },"
  , "                None => { current_word = ShortString { data: pending, len: left }; left = 0; },"
  , "            };"
  , "            byte_word_next(ref current_word)"
  , "        },"
  , "    }"
  , "}"
  , "fn byte_array_append(ref dest: ByteArray, other: @ByteArray) {"
  , "    for word in other.data.span() { append_word(ref dest, (*word).into(), 31); };"
  , "    append_word(ref dest, other.pending_word, core::internal::bounded_int::upcast(other.pending_word_len));"
  , "}"
  , "fn byte_array_clone(s: @ByteArray) -> ByteArray {"
  , "    let mut out: ByteArray = Default::default();"
  , "    byte_array_append(ref out, s);"
  , "    out"
  , "}"
  , "fn byte_array_add(mut left: ByteArray, right: ByteArray) -> ByteArray {"
  , "    byte_array_append(ref left, @right);"
  , "    left"
  , "}"
  , "fn byte_array_concat(left: @ByteArray, right: @ByteArray) -> ByteArray {"
  , "    let mut out = byte_array_clone(left);"
  , "    byte_array_append(ref out, right);"
  , "    out"
  , "}"
  , "fn byte_array_equal(a: @ByteArray, b: @ByteArray) -> bool {"
  , "    if a.pending_word != b.pending_word || a.pending_word_len != b.pending_word_len { return false; }"
  , "    if a.data.len() != b.data.len() { return false; }"
  , "    for i in 0..a.data.len() {"
  , "        if *a.data.at(i) != *b.data.at(i) { return false; }"
  , "    };"
  , "    true"
  , "}"
  -- A packed word is big-endian. Consume the low bytes first, keeping
  -- the quotient for the next iteration so no dynamic shift is needed.
  -- The length determines how many zero bytes to append as well.
  , "fn append_reverse_limb(ref dest: ByteArray, mut limb: u128, mut count: usize) {"
  , "    while count != 0 {"
  , "        let (q, byte) = core::internal::bounded_int::div_rem::<u128, core::internal::bounded_int::BoundedInt<256, 256>>(limb, 256);"
  , "        limb = core::internal::bounded_int::upcast(q);"
  , "        append_byte(ref dest, core::internal::bounded_int::upcast(byte));"
  , "        count -= 1;"
  , "    };"
  , "}"
  , "fn append_word_rev(ref dest: ByteArray, word: felt252, len: usize) {"
  , "    let value: u256 = word.into();"
  , "    if len <= 16 {"
  , "        append_reverse_limb(ref dest, value.low, len);"
  , "    } else {"
  , "        if len > 32 { panic_with_felt252('n_bytes too big'); }"
  , "        append_reverse_limb(ref dest, value.low, 16);"
  , "        append_reverse_limb(ref dest, value.high, len - 16);"
  , "    }"
  , "}"
  , "fn byte_array_rev(s: @ByteArray) -> ByteArray {"
  , "    let mut out: ByteArray = Default::default();"
  , "    append_word_rev(ref out, s.pending_word, core::internal::bounded_int::upcast(s.pending_word_len));"
  , "    let mut words = s.data.span();"
  , "    while let Some(next) = words.pop_back() { append_word_rev(ref out, (*next).into(), 31); };"
  , "    out"
  , "}"
  , "fn byte_array_at(s: @ByteArray, i: u32) -> Option<u8> {"
  , "    let (q, r) = core::internal::bounded_int::div_rem::<u32, core::internal::bounded_int::BoundedInt<31, 31>>(i, 31);"
  , "    let word: usize = core::internal::bounded_int::upcast(q);"
  , "    let at: usize = core::internal::bounded_int::upcast(r);"
  , "    if word == s.data.len() {"
  , "        let len: usize = core::internal::bounded_int::upcast(s.pending_word_len);"
  , "        if at >= len { return None; }"
  , "        Some(byte_at_u256(s.pending_word.into(), len - 1 - at))"
  , "    } else {"
  , "        let Some(w) = s.data.get(word) else { return None; };"
  , "        Some(w.unbox().at(30 - at))"
  , "    }"
  , "}"
  , "fn append_byte(ref dest: ByteArray, x: u8) {"
  , "    let ByteArray { mut data, pending_word, pending_word_len } = dest;"
  , "    let len: felt252 = core::internal::bounded_int::upcast(pending_word_len);"
  , "    if len == 0 {"
  , "        dest = ByteArray { data, pending_word: x.into(), pending_word_len: 1 };"
  , "    } else {"
  , "        let v = pending_word * 256 + x.into();"
  , "        match byte_index_inc(pending_word_len) {"
  , "            Some(size) => { dest = ByteArray { data, pending_word: v, pending_word_len: size }; },"
  , "            None => {"
  , "                data.append(v.try_into().unwrap_or('BA_ILLEGAL_USAGE'_u128.into()));"
  , "                dest = ByteArray { data, pending_word: 0, pending_word_len: 0 };"
  , "            },"
  , "        }"
  , "    }"
  , "}"
  , "#[inline(never)]"
  , "fn format_panic_data(err: @ByteArray) -> never {"
  , "    let mut serialized: Array<felt252> = Default::default();"
  , "    serialized.append(0x46a6158a16a947e5916b2a2ca68501a45e93d7110e81aa2d6438b1c57c879a3);"
  , "    err.serialize(ref serialized);"
  , "    core::panics::panic(serialized)"
  , "}"
  -- The end of print! and println!. The runner knows a text by the same first word.
  , "fn print_byte_array_as_string(text: @ByteArray) {"
  , "    let mut serialized: Array<felt252> = Default::default();"
  , "    serialized.append(0x46a6158a16a947e5916b2a2ca68501a45e93d7110e81aa2d6438b1c57c879a3);"
  , "    text.serialize(ref serialized);"
  , "    core::debug::print(serialized)"
  , "}"
  , "fn print_felt252(message: felt252) {"
  , "    let mut serialized: Array<felt252> = Default::default();"
  , "    serialized.append(message);"
  , "    core::debug::print(serialized)"
  , "}"
  , "fn print_bool(message: bool) { if message { print_felt252('true') } else { print_felt252('false') } }"
  , "fn print_u256(message: u256) { print_felt252(message.low.into()); print_felt252(message.high.into()) }"
  -- Validate the public length before calling the bounded worker.
  , "fn append_word(ref dest: ByteArray, word: felt252, len: u32) {"
  , "    if len != 0 {"
  , "        append_word_ex(ref dest, word, len.try_into().expect('bad append len'));"
  , "    }"
  , "}"
  , "#[inline(never)]"
  , "fn byte_power(i: u32) -> felt252 {"
  , "    match i {"
  , T.concat [T.pack (show i) <> " => " <> T.pack (show ((256 :: Integer) ^ i)) <> ", "
             | i <- [0 :: Int .. 31]]
  , "        _ => panic_with_felt252('bad append len'),"
  , "    }"
  , "}"
  , "fn append_digits(ref buf: ByteArray, value: u256, base: NonZero<u256>) {"
  , "    let (q, r) = DivRem::div_rem(value, base);"
  , "    if !q.is_zero() { append_digits(ref buf, q, base); }"
  , "    let digit: u8 = r.try_into().unwrap();"
  , "    buf.append_byte(if digit < 10 { digit + 48 } else { digit + 87 });"
  , "}"
  , "fn append_small_digits(ref buf: ByteArray, value: u128, base: NonZero<u128>) {"
  , "    let (q, r) = DivRem::div_rem(value, base);"
  , "    if q != 0 { append_small_digits(ref buf, q, base); }"
  , "    let digit: u8 = r.try_into().unwrap();"
  , "    buf.append_byte(if digit < 10 { digit + 48 } else { digit + 87 });"
  , "}"
  -- Signed formatting emits the sign first, then its unsigned magnitude.
  , "fn append_decimal(ref buf: ByteArray, value: u128) {"
  , "    let (q, r) = core::internal::bounded_int::div_rem::<u128, core::internal::bounded_int::BoundedInt<10, 10>>(value, 10);"
  , "    let next: u128 = core::internal::bounded_int::upcast(q);"
  , "    if next != 0 { append_decimal(ref buf, next); }"
  , "    let digit: u8 = core::internal::bounded_int::upcast(r);"
  , "    buf.append_byte(digit + 48);"
  , "}"
  , "fn format_unsigned(value: u256, ref fmt: Formatter, base: u256) -> Result<(), Error> {"
  , "    let Formatter { mut buffer } = fmt;"
  , "    if value.high == 0 {"
  , "        append_small_digits(ref buffer, value.low, base.low.try_into().unwrap());"
  , "    } else {"
  , "        append_digits(ref buffer, value, base.try_into().unwrap());"
  , "    }"
  , "    fmt = Formatter { buffer };"
  , "    Ok(())"
  , "}"
  , "fn format_signed(value: i128, ref fmt: Formatter) -> Result<(), Error> {"
  , "    let Formatter { mut buffer } = fmt;"
  , "    let x: felt252 = value.into();"
  , "    let magnitude = if value < 0 { buffer.append_byte(45); 0 - x } else { x };"
  , "    append_decimal(ref buffer, magnitude.try_into().unwrap());"
  , "    fmt = Formatter { buffer };"
  , "    Ok(())"
  , "}"
  , "fn format_text(value: @ByteArray, ref fmt: Formatter, debug: bool) -> Result<(), Error> {"
  , "    let Formatter { mut buffer } = fmt;"
  , "    if debug { buffer.append_byte(34); }"
  , "    byte_array_append(ref buffer, value);"
  , "    if debug { buffer.append_byte(34); }"
  , "    fmt = Formatter { buffer };"
  , "    Ok(())"
  , "}"
  , "fn format_bool(value: bool, ref fmt: Formatter) -> Result<(), Error> {"
  , "    let text = if value { \"true\" } else { \"false\" };"
  , "    format_text(@text, ref fmt, false)"
  , "}"
  , "fn append_half(ref input: Array<u64>, half: u128) {"
  , "    let (high, low) = core::internal::bounded_int::div_rem::<u128,"
  , "        core::internal::bounded_int::BoundedInt<0x10000000000000000, 0x10000000000000000>>(half, 0x10000000000000000);"
  , "    input.append(core::internal::bounded_int::upcast(low));"
  , "    input.append(core::internal::bounded_int::upcast(high));"
  , "}"
  -- Compute the remaining capacity once. The marker and high bit may
  -- share the final cell of the 17-word rate block.
  , "fn pad_keccak(ref w: Array<u64>, marker: u64) {"
  , "    let used = w.len() % 17;"
  , "    if used == 16 {"
  , "        w.append(marker + 0x8000000000000000);"
  , "    } else {"
  , "        let remaining = 16 - used;"
  , "        w.append(marker);"
  , "        finalize_padding(ref w, remaining);"
  , "    }"
  , "}"
  -- The last word belongs to the recursive call. Its withdrawal and
  -- final branch differ from a loop followed by an unconditional append.
  , "fn finalize_padding(ref input: Array<u64>, remaining: u32) {"
  , "    if remaining == 1 {"
  , "        input.append(0x8000000000000000);"
  , "    } else {"
  , "        let next = remaining - 1;"
  , "        input.append(0);"
  , "        finalize_padding(ref input, next);"
  , "    }"
  , "}"
  , "fn finish_keccak(mut w: Array<u64>) -> u256 {"
  , "    pad_keccak(ref w, 1);"
  , "    keccak_syscall(w.span()).unwrap_syscall()"
  , "}"
  , "fn cairo_keccak(ref input: Array<u64>, last: u64, n: usize) -> u256 {"
  , "    let marker = match n {"
  , "        0 => 1_u64,"
  , T.concat [let power = T.pack (show ((256 :: Integer) ^ i))
              in T.pack (show i) <> " => " <> power <> " + (last % " <> power <> "), "
             | i <- [1 :: Int .. 7]]
  , "        _ => panic_with_felt252('Keccak last input word >7b'),"
  , "    };"
  , "    pad_keccak(ref input, marker);"
  , "    keccak_syscall(input.span()).unwrap_syscall()"
  , "}"
  , "fn compute_keccak_byte_array(arr: @ByteArray) -> u256 {"
  , "    let mut words: Array<u64> = Default::default();"
  , "    let mut partial = 0_u64;"
  , "    let mut offset = 0_u32;"
  , "    let mut index = 0_u32;"
  , "    let len = byte_array_len(arr);"
  , "    while index < len {"
  , "        let byte: u64 = byte_array_at(arr, index).unwrap().into();"
  , "        let factor: u64 = match offset {"
  , T.concat [T.pack (show i) <> " => " <> T.pack (show ((256 :: Integer) ^ i)) <> ", "
             | i <- [0 :: Int .. 6]]
  , "            _ => 0x100000000000000,"
  , "        };"
  , "        partial += byte * factor;"
  , "        if offset == 7 {"
  , "            words.append(partial); partial = 0; offset = 0;"
  , "        } else { offset += 1; }"
  , "        index += 1;"
  , "    };"
  , "    cairo_keccak(ref words, partial, offset)"
  , "}"
  -- Keep the corelib entry frame. Factoring the shared padding and
  -- syscall into finish_keccak makes this wrapper look artificially
  -- small to the initial, pre-inlining size estimate.
  , "#[inline(never)]"
  , "fn keccak_u256s_be_inputs(mut words: Span<u256>) -> u256 {"
  , "    let mut w: Array<u64> = Default::default();"
  , "    while let Some(item) = words.pop_front() {"
  , "        let word = *item;"
  , "        append_half(ref w, u128_byte_reverse(word.high));"
  , "        append_half(ref w, u128_byte_reverse(word.low));"
  , "    };"
  , "    finish_keccak(w)"
  , "}"
  , "#[inline(never)]"
  , "fn keccak_u256s_le_inputs(mut words: Span<u256>) -> u256 {"
  , "    let mut w: Array<u64> = Default::default();"
  , "    while let Some(item) = words.pop_front() {"
  , "        let word = *item;"
  , "        append_half(ref w, word.low);"
  , "        append_half(ref w, word.high);"
  , "    };"
  , "    finish_keccak(w)"
  , "}"
  ] <> appendPackedWord
    <> concatMap formatInteger unsignedTypes
    <> byteStorage
    <> shaSource "256" "u32" 4 [ "6a09e667","bb67ae85","3c6ef372","a54ff53a"
                               , "510e527f","9b05688c","1f83d9ab","5be0cd19" ]
    <> shaSource "512" "u64" 8 [ "6a09e667f3bcc908","bb67ae8584caa73b","3c6ef372fe94f82b","a54ff53a5f1d36f1"
                               , "510e527fade682d1","9b05688c2b3e6c1f","1f83d9abfb41bd6b","5be0cd19137e2179" ]

-- A word can straddle at most one array boundary. Avoid a full u256
-- division: the split is either on the limb boundary or inside one limb,
-- where the quotient/remainder fit a single u128. Every nonzero divisor
-- in the split table is a power of 256 with exponent in 1..15.
appendPackedWord :: [Text]
appendPackedWord =
  let number :: Integer -> Text
      number = T.pack . show
      power :: Integer -> Text
      power i = number (256 ^ i)
      bound lo hi = "core::internal::bounded_int::BoundedInt<" <> number lo <> "," <> number hi <> ">"
      row i value = number i <> " => " <> value <> ","
      shift i = row i (power (31-i))
      split i
        | i < 16 = "ByteFragments::Lower((" <> power i <> "," <> power (16-i) <> "))"
        | i == 16 = "ByteFragments::Aligned"
        | otherwise = "ByteFragments::Upper((" <> power (i-16) <> ",))"
      unreachable = "        _ => panic_with_felt252('unreachable - no code generated'),"
  in [ "#[derive(Copy, Drop)]"
     , "enum ByteFragments { Aligned, Lower: (NonZero<u128>, felt252), Upper: (NonZero<u128>,), }"
     , "fn byte_fragments(n: " <> bound 1 30 <> ") -> ByteFragments {"
     , "    let one: " <> bound 1 1 <> " = 1;"
     , "    match bounded_int_sub(n, one) {"
     , T.concat [row (i-1) (split i) | i <- [1..30]]
     , unreachable
     , "    }"
     , "}"
     -- Keep corelib's split_bytes31 entry separate from split_bytes31_nz.
     -- The size estimator can inline one or the other depending on the
     -- enum representation, so folding the zero branch into append_word
     -- before estimating changes the metered cost on older targets.
     , "fn split_word(word: felt252, i: " <> bound 0 30 <> ") -> (felt252, felt252) {"
     , "    match byte_nonempty_index(i) {"
     , "        Some(n) => split_word_nonzero(word,n),"
     , "        None => (word,0_felt252),"
     , "    }"
     , "}"
     , "fn split_word_nonzero(word: felt252, n: " <> bound 1 30 <> ") -> (felt252, felt252) {"
     , "    let halves: u256 = word.into();"
     , "    match byte_fragments(n) {"
     , "        ByteFragments::Aligned => (halves.high.into(), halves.low.into()),"
     , "        ByteFragments::Lower(pair) => {"
     , "            let (divisor, multiplier) = pair;"
     , "            let (q,r) = DivRem::div_rem(halves.low, divisor);"
     , "            let high: felt252 = halves.high.into();"
     , "            (high * multiplier + q.into(), r.into())"
     , "        },"
     , "        ByteFragments::Upper(pair) => {"
     , "            let (divisor,) = pair;"
     , "            let (q,r) = DivRem::div_rem(halves.high, divisor);"
     , "            let upper: felt252 = r.into();"
     , "            (q.into(), upper * 0x100000000000000000000000000000000_felt252 + halves.low.into())"
     , "        },"
     , "    }"
     , "}"
     , "fn word_scale(n: " <> bound 1 31 <> ") -> felt252 {"
     , "    let one: " <> bound 1 1 <> " = 1;"
     , "    match bounded_int_sub(n, one) {"
     , T.concat [row i (power (i+1)) | i <- [0..30]]
     , unreachable
     , "    }"
     , "}"
     , "fn append_word_ex(ref dest: ByteArray, word: felt252, len: " <> bound 1 31 <> ") {"
     , "    let ByteArray { mut data, pending_word, pending_word_len } = dest;"
     , "    match byte_append_info(bounded_int_add(pending_word_len, len)) {"
     , "        Ok(size) => {"
     , "            let fused = word + pending_word * word_scale(len);"
     , "            dest = ByteArray { data, pending_word: fused, pending_word_len: size };"
     , "        },"
     , "        Err(spill) => {"
     , "            let multiple: felt252 = match pending_word_len {"
     , T.concat [shift i | i <- [0..30]]
     , unreachable
     , "            };"
     , "            let (first,last) = split_word(word,spill);"
     , "            let full = first + pending_word * multiple;"
     , "            data.append(full.try_into().unwrap_or('BA_ILLEGAL_USAGE'_u128.into()));"
     , "            dest = ByteArray { data, pending_word: last, pending_word_len: spill };"
     , "        },"
     , "    }"
     , "}"
     ]

unsignedTypes :: [Text]
unsignedTypes = ["u8","u16","u32","u64","u128"]

-- Use the operand's actual DivRem implementation and snapshot ABI. The
-- two digit loops differ in their checked ASCII conversion, and the
-- final backwards traversal writes to the caller's existing buffer. This
-- also retains corelib's withdrawal boundaries (including a zero digit).
formatInteger :: Text -> [Text]
formatInteger t =
  let params = ", base_nz: NonZero<" <> t <> ">"
      digits alphabetic =
        [ "        loop {"
        , "            let (q,r) = DivRem::div_rem(*value, base_nz);"
        , "            value = @q;"
        , "            let digit: u8 = r.try_into().unwrap();"
        , if alphabetic
            then "            reversed.append(if digit < 10 { digit + 48 } else { digit - 10 + 97 });"
            else "            reversed.append(digit + 48);"
        , "            if (*value).is_zero() { break; }"
        , "        }"
        ]
  in [ "#[inline(always)]"
     , "fn format_" <> t <> "(value: @" <> t <> ", ref fmt: Formatter" <> params <> ") -> Result<(), Error> {"
     , "    let Formatter { mut buffer } = fmt;"
     , "    append_formatted_" <> t <> "(value, ref buffer, base_nz);"
     , "    fmt = Formatter { buffer };"
     , "    Ok(())"
     , "}"
     , "fn append_formatted_" <> t <> "(mut value: @" <> t <> ", ref target: ByteArray" <> params <> ") {"
     , "    let radix: " <> t <> " = base_nz.into();"
     , "    let base: u8 = radix.try_into().unwrap();"
     , "    assert(base > 1, 'base must be > 1');"
     , "    assert(base <= 36, 'base must be <= 36');"
     , "    let mut reversed: Array<u8> = Default::default();"
     , "    if base <= 10 {"
     ] <> digits False <> [ "    } else {" ] <> digits True <>
     [ "    }"
     , "    let mut bytes = reversed.span();"
     , "    loop {"
     , "        match bytes.pop_back() {"
     , "            Some(b) => { target.append_byte(*b); },"
     , "            None => { break; },"
     , "        }"
     , "    }"
     , "}"
     ]

-- A ByteArray occupies one length slot. Its 31-byte words use a fresh
-- Poseidon-derived page at every 256th offset. Read and write use the
-- same cursor and preserve the first syscall error for Store callers.
byteStorage :: [Text]
byteStorage =
  [ "fn storage_bytes_page(slot: StorageAddress, page: felt252) -> StorageBaseAddress {"
  , "    let (digest, _, _) = hades_permutation(slot.into(), page, 'ByteArray');"
  , "    storage_base_address_from_felt252(digest)"
  , "}"
  , "fn storage_bytes_next(slot: StorageAddress, ref page: felt252, ref base: StorageBaseAddress, ref i: u8) {"
  , "    if i == 255 {"
  , "        i = 0; page += 1; base = storage_bytes_page(slot, page);"
  , "    } else { i += 1; }"
  , "}"
  , "fn storage_bytes_error(reason: felt252) -> Array<felt252> {"
  , "    let mut data = ArrayTrait::new(); data.append(reason); data"
  , "}"
  , "fn storage_bytes_read(d: u32, slot: StorageAddress) -> Result<ByteArray, Array<felt252>> {"
  , "    let length: Option<u32> = storage_read_syscall(d,slot)?.try_into();"
  , "    let Some(n) = length else { return Err(storage_bytes_error('Invalid ByteArray length')); };"
  , "    let mut page = 0_felt252;"
  , "    let mut cursor = storage_bytes_page(slot,page);"
  , "    let mut i = 0_u8;"
  , "    let mut data: Array<bytes31> = ArrayTrait::new();"
  , "    let mut count = n / 31;"
  , "    while count != 0 {"
  , "        let ptr = storage_address_from_base_and_offset(cursor,i);"
  , "        let word: Option<bytes31> = storage_read_syscall(d,ptr)?.try_into();"
  , "        let Some(x) = word else { return Err(storage_bytes_error('Invalid value')); };"
  , "        data.append(x);"
  , "        storage_bytes_next(slot,ref page,ref cursor,ref i);"
  , "        count -= 1;"
  , "    };"
  , "    let len = n % 31;"
  , "    let pending_word = if len == 0 { 0 } else {"
  , "        let ptr = storage_address_from_base_and_offset(cursor,i);"
  , "        let tail = storage_read_syscall(d,ptr)?;"
  , "        let word: u256 = tail.into();"
  , "        if word >= byte_power(len).into() { return Err(storage_bytes_error('Invalid pending word')); }"
  , "        tail"
  , "    };"
  , "    Ok(ByteArray { data, pending_word, pending_word_len: len.try_into().unwrap() })"
  , "}"
  , "fn storage_bytes_write(d: u32, slot: StorageAddress, value: ByteArray) -> Result<(), Array<felt252>> {"
  , "    storage_write_syscall(d,slot,byte_array_len(@value).into())?;"
  , "    let mut page = 0_felt252;"
  , "    let mut cursor = storage_bytes_page(slot,page);"
  , "    let mut i = 0_u8;"
  , "    let mut input = value.data.span();"
  , "    while let Some(word) = input.pop_front() {"
  , "        let ptr = storage_address_from_base_and_offset(cursor,i);"
  , "        storage_write_syscall(d,ptr,(*word).into())?;"
  , "        storage_bytes_next(slot,ref page,ref cursor,ref i);"
  , "    };"
  , "    let tail: u32 = core::internal::bounded_int::upcast(value.pending_word_len);"
  , "    if tail != 0 {"
  , "        let ptr = storage_address_from_base_and_offset(cursor,i);"
  , "        storage_write_syscall(d,ptr,value.pending_word)?;"
  , "    }"
  , "    Ok(())"
  , "}"
  ]

-- SHA-2 block preparation is shared across word widths. System calls execute
-- at runtime in the VM; the compiler neither hashes inputs nor simulates them.
shaSource :: Text -> Text -> Int -> [Text] -> [Text]
shaSource bits word width iv =
  let prefix = "sha" <> bits
      public = "compute_" <> prefix <> "_" <> word <> "_array"
      number :: Show a => a -> Text
      number = T.pack . show
      up x = "core::internal::bounded_int::upcast(" <> x <> ")"
      bound lo hi = "core::internal::bounded_int::BoundedInt<" <> number (lo :: Integer)
                    <> "," <> number (hi :: Integer) <> ">"
      constant v = bound v v
      count = bound 0 (toInteger width - 1)
      wordBits = 8 * toInteger width
      modulus = (256 :: Integer) ^ width
      pad k = 256 ^ (width-k) `quot` 2 :: Integer
      arrayTy = "Array<" <> word <> ">"
      digestTy = "[" <> word <> ";8]"
      -- The 64-bit family returns a boxed state to its algorithm-specific
      -- wrapper. The 32-bit core unboxes at the end of the block loop.
      resultTy = if width == 4 then digestTy else "Box<" <> digestTy <> ">"
      publicResult = if width == 4 then ".unbox()" else ""
      unwrapState = if width == 4 then "" else ".unbox()"
      initWords = T.intercalate ", " (map ("0x" <>) iv)
      -- ByteSpan's high-to-low cursor crosses the 31-byte boundary when
      -- necessary. Each incomplete word exits before reading another byte.
      -- The intermediate after k bytes is in [0,256^k-1].
      byte k = "b" <> number k
      partial k = "p" <> number k
      putBack = "iter = ByteSpanIter { data_iter: words, current_word, "
             <> "remainder: ShortString { data: tail_word, len: left } };"
      next k =
        let previous = if k == 1 then "b0" else partial (k-1)
            value = if k == 0 then "0" else up previous
            advance = if k == 0 then "byte_span_next(ref iter)"
                      else "byte_tail_next(ref words, ref current_word, tail_word, ref left)"
            readByte = "        let Some(" <> byte k <> ") = " <> advance <> " else { "
                    <> (if k == 0 then "" else putBack <> " ")
                    <> "break (" <> value <> ", " <> number k <> "); };"
            extend = "        let " <> partial k <> " = bounded_int_add(bounded_int_mul("
                  <> previous <> ", radix), " <> byte k <> ");"
        in readByte : if k > 0 then [extend] else
           [ "        let ByteSpanIter { data_iter: mut words, mut current_word, remainder } = iter;"
           , "        let ShortString { data: tail_word, len: mut left } = remainder;" ]
      -- Ignoring unused high bits is part of the public word-array ABI.
      -- For nonempty tails, reduce (2*word + 1) * 2^(8*(width-k)-1)
      -- modulo one word. All intermediates are bounded before narrowing.
      scales = T.concat [number k <> " => " <> number (pad k) <> ", " | k <- [1..width-2]]
      scaleTy = bound 0 (pad 1)
      shifted = bound 0 ((2*modulus-1) * pad 1)
      remainder =
        [ "        let two: " <> constant 2 <> " = 2; let one: " <> constant 1 <> " = 1;"
        , "        let marked = bounded_int_add(bounded_int_mul(tail, two), one);"
        , "        let shifted = bounded_int_mul(marked, scale);"
        , "        let (_, r) = core::internal::bounded_int::div_rem::<" <> shifted <> ", "
                            <> constant modulus <> ">(shifted, " <> number modulus <> ");"
        , "        " <> up "r" ]
      scale = "let scale: " <> scaleTy <> " = match bytes { "
      padding
        | width == 4 =
            [ "    let padded = match bytes { 0 => " <> number (pad 0) <> ", _ => {"
            , "        " <> scale <> scales <> "_ => 128, };" ]
            <> remainder <> [ "    }, };" ]
        | otherwise = ["    let padded = " <> prefix <> "_last(tail, bytes);"]
      lastWord
        | width == 4 = []
        | otherwise =
            [ "fn " <> prefix <> "_last(tail: " <> word <> ", bytes: " <> count <> ") -> " <> word <> " {"
            , "    " <> scale <> "0 => { return " <> number (pad 0) <> "; }, " <> scales <> "_ => 128, };" ]
            <> remainder <> [ "}" ]
      -- A u32 word count always fits in the 64-bit bit-length field.
      -- SHA-256 instead downcasts its bit length and can fail explicitly.
      size = if width == 4 then "bits.try_into().unwrap()" else up "bits"
      -- SHA-2/64 has an independently priced padding routine around
      -- conversions::to_last_word. Price both boundaries, since changing
      -- the jump-table encoding can move this match across the threshold.
      startWords
        | width == 4 = wordsHeader
        | otherwise =
            [ "fn " <> prefix <> "_padding(ref input: " <> arrayTy <> ", tail: " <> word
                <> ", bytes: " <> count <> ") {" ]
      wordsHeader =
        [ "fn " <> prefix <> "_words(mut input: " <> arrayTy <> ", tail: " <> word <> ", bytes: " <> count
              <> ") -> " <> resultTy <> " {" ]
      afterPadding
        | width == 4 = []
        | otherwise = ["}"] <> wordsHeader <> ["    " <> prefix <> "_padding(ref input, tail, bytes);"]
  in [ "fn compute_" <> prefix <> "_byte_array(s: @ByteArray) -> " <> digestTy <> " {"
     , "    " <> prefix <> "_bytes(s)" <> unwrapState
     , "}"
     , "fn " <> prefix <> "_bytes(s: @ByteArray) -> " <> resultTy <> " {"
     , "    let mut data_iter = s.data.span().into_iter();"
     , "    let pending_len: " <> bound 0 31 <> " = " <> up "s.pending_word_len" <> ";"
     , "    let pending = s.pending_word;"
     , "    let (current_word, remainder) = match data_iter.next() {"
     , "        Some(w) => (ShortString { data: (*w).into(), len: 31 },"
     , "                    ShortString { data: pending, len: pending_len }),"
     -- A ByteArray view starts at offset 0. Keep the corelib ByteSpan
     -- length adjustment until both the offset and length are known.
     , "        None => {"
     , "            let len = match byte_length_sub_offset(pending_len, 0) {"
     , "                Some(n) => n, None => 0,"
     , "            };"
     , "            (ShortString { data: pending, len }, ShortString { data: 0, len: 0 })"
     , "        },"
     , "    };"
     , "    let mut iter = ByteSpanIter { data_iter, current_word, remainder };"
     , "    let mut input: " <> arrayTy <> " = Default::default();"
     , "    let (tail, bytes): (" <> word <> "," <> count <> ") = loop {"
     , "        let radix: " <> constant 256 <> " = 256;"
     ] <> concatMap next [0..width-1] <>
     [ "        " <> putBack
     , "        input.append(" <> up (partial (width-1)) <> ");"
     , "    };"
     , "    " <> prefix <> "_words(input, tail, bytes)"
     , "}"
     , "fn " <> public <> "(input: " <> arrayTy <> ", tail: " <> word <> ", n: u32) -> " <> digestTy <> " {"
     , "    let bytes: " <> count <> " = n.try_into().expect('`last_input_num_bytes` > " <> number (width-1) <> "');"
     , "    " <> prefix <> "_words(input, tail, bytes)" <> unwrapState
     , "}"
     ] <> startWords <>
     [ "    let bits_per_word: " <> constant wordBits <> " = " <> number wordBits <> ";"
     , "    let bits_per_byte: " <> constant 8 <> " = 8;"
     , "    let full = bounded_int_mul(input.len(), bits_per_word);"
     , "    let partial = bounded_int_mul(bytes, bits_per_byte);"
     , "    let bits = bounded_int_add(full, partial);"
     , "    let size: " <> word <> " = " <> size <> ";"
     ] <> padding <>
     [ "    input.append(padded);"
     , "    let zero = 0; input.append(zero);"
     , "    let zeros = 15_felt252 - (input.len() % 16).into();"
     , "    " <> prefix <> "_fill(ref input, zeros, zero);"
     , "    input.append(size);"
     ] <> afterPadding <>
     [ "    let mut blocks = input.span();"
     , "    let mut state = " <> prefix <> "_state_handle_init(BoxTrait::new([" <> initWords <> "]));"
     , "    while let Some(block) = blocks.multi_pop_front::<16>() {"
     , "        state = " <> prefix <> "_process_block_syscall(state, *block).unwrap_syscall();"
     , "    };"
     , "    " <> prefix <> "_state_handle_digest(state)" <> publicResult
     , "}"
     , "fn " <> prefix <> "_fill(ref input: " <> arrayTy <> ", mut n: felt252, value: " <> word <> ") {"
     -- The final decrement cannot be observed. Keep its read as the
     -- fifteenth zero test and avoid a dead field subtraction and drop.
     , T.replicate 14 "    if n == 0 { return; } n -= 1; input.append(value);\n"
     , "    if n == 0 { return; } input.append(value);"
     , "}"
     ] <> lastWord
