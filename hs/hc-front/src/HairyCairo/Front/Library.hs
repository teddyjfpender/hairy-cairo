-- | Small corelib operations expressed in the supported source language.
-- They share the same resolver, inference, ownership checks and loop lowering
-- as user code. These helpers are parsed once and instantiated only if used.
module HairyCairo.Front.Library (install, helperName, helpers) where

import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import HairyCairo.Front.Core (QualName (..))
import HairyCairo.Front.Diagnostic
import HairyCairo.Front.Parser (parseCairo, SyntaxError (..))
import HairyCairo.Front.Resolve
import HairyCairo.Front.Syntax qualified as S

namespace :: [Text]
namespace = ["core", "native"]

helperName :: Text -> QualName
helperName n = QualName (namespace <> [n])

helpers :: [Text]
helpers = ["format_unsigned", "format_signed", "format_bool", "format_text", "append_word", "format_panic_data"
          , "poseidon_hash_span", "byte_at", "byte_array_at", "byte_array_len", "append_byte"
          , "keccak_u256s_be_inputs","keccak_u256s_le_inputs","compute_sha256_u32_array"
          , "compute_sha256_byte_array","compute_sha512_byte_array","compute_sha512_u64_array"]

install :: Index -> Either FrontError Index
install table = case library of
  Left (SyntaxError _ sp msg) -> lowError sp ("invalid builtin definition: " <> msg)
  Right (S.SyntaxFile _ contents) -> do
    let entry item = case item of
          S.ItemFunction _ _ _ fn _ -> [(helperName (S.identText (S.fnName fn)), Definition namespace item S.VisPub)]
          _ -> []
    pure table {items = items table <> Map.fromList (concatMap entry contents)}

library :: Either SyntaxError (S.SyntaxFile S.Span)
library = parseCairo $ T.unlines $
  [ "fn poseidon_hash_span(mut input: Span<felt252>) -> felt252 {"
  , "    let mut a: felt252 = 0; let mut b: felt252 = 0; let mut c: felt252 = 0;"
  , "    loop {"
  , "        match input.pop_front() {"
  , "            Some(x) => { a += *x; },"
  , "            None => { a += 1; break; },"
  , "        }"
  , "        match input.pop_front() {"
  , "            Some(y) => { b += *y; },"
  , "            None => { b += 1; break; },"
  , "        }"
  , "        let (x, y, z) = hades_permutation(a, b, c);"
  , "        a = x; b = y; c = z;"
  , "    };"
  , "    let (digest, _, _) = hades_permutation(a, b, c);"
  , "    digest"
  , "}"
  -- bytes31 is a little-endian integer view. ByteArray is a byte
  -- sequence whose complete and pending words are packed high byte first.
  , "fn byte_at(word: bytes31, i: u32) -> u8 {"
  , "    let raw: felt252 = word.into();"
  , "    let x: u256 = raw.into();"
  , "    let part = match i.checked_sub(16) {"
  , "        Some(off) => { let (q, _) = DivRem::div_rem(x.high, byte_factor(off)); q },"
  , "        None => { let (q, _) = DivRem::div_rem(x.low, byte_factor(i)); q },"
  , "    };"
  , "    let (_, byte) = core::internal::bounded_int::div_rem::<u128, core::internal::bounded_int::BoundedInt<256, 256>>(part, 256);"
  , "    core::internal::bounded_int::upcast(byte)"
  , "}"
  , "#[inline(never)]"
  , "fn byte_factor(i: u32) -> NonZero<u128> {"
  , "    match i {"
  , T.concat [T.pack (show i) <> " => " <> T.pack (show ((256 :: Integer) ^ i)) <> ", "
             | i <- [0 :: Int .. 15]]
  , "        _ => panic_with_felt252('n_bytes too big'),"
  , "    }"
  , "}"
  , "fn byte_array_len(s: @ByteArray) -> u32 { s.data.len() * 31 + *s.pending_word_len }"
  , "fn byte_array_at(s: @ByteArray, i: u32) -> Option<u8> {"
  , "    let len = s.data.len() * 31;"
  , "    if i < len {"
  , "        Some((*s.data.at(i / 31)).at(30 - (i % 31)))"
  , "    } else if i < len + *s.pending_word_len {"
  , "        let w: bytes31 = (*s.pending_word).try_into().unwrap();"
  , "        Some(w.at(*s.pending_word_len - 1 - (i - len)))"
  , "    } else { None }"
  , "}"
  , "fn append_byte(ref dest: ByteArray, x: u8) {"
  , "    let ByteArray { mut data, pending_word, pending_word_len } = dest;"
  , "    let v = pending_word * 256 + x.into();"
  , "    if pending_word_len == 30 {"
  , "        data.append(v.try_into().unwrap());"
  , "        dest = ByteArray { data, pending_word: 0, pending_word_len: 0 };"
  , "    } else {"
  , "        dest = ByteArray { data, pending_word: v, pending_word_len: pending_word_len + 1 };"
  , "    }"
  , "}"
  , "fn format_panic_data(err: @ByteArray) -> Array<felt252> {"
  , "    let mut serialized: Array<felt252> = Default::default();"
  , "    serialized.append(0x46a6158a16a947e5916b2a2ca68501a45e93d7110e81aa2d6438b1c57c879a3);"
  , "    err.serialize(ref serialized);"
  , "    serialized"
  , "}"
  -- Append one packed word in at most two pieces. The final
  -- bytes become the next pending word, and the remaining high bytes
  -- finish the current 31-byte array entry.
  , "fn append_word(ref dest: ByteArray, word: felt252, len: u32) {"
  , "    if len == 0 { return; }"
  , "    assert(len <= 31, 'bad append len');"
  , "    let ByteArray { mut data, pending_word, pending_word_len } = dest;"
  , "    let total = pending_word_len + len;"
  , "    if total < 31 {"
  , "        let fused = pending_word * byte_power(len) + word;"
  , "        dest = ByteArray { data, pending_word: fused, pending_word_len: total };"
  , "    } else {"
  , "        let spill = total - 31;"
  , "        let (first, last) = if spill == 0 {"
  , "            (word, 0_felt252)"
  , "        } else {"
  , "            let divisor: u256 = byte_power(spill).into();"
  , "            let value: u256 = word.into();"
  , "            let (q, r) = DivRem::div_rem(value, divisor.try_into().unwrap());"
  , "            (q.try_into().unwrap(), r.try_into().unwrap())"
  , "        };"
  , "        let full = pending_word * byte_power(31 - pending_word_len) + first;"
  , "        data.append(full.try_into().unwrap());"
  , "        dest = ByteArray { data, pending_word: last, pending_word_len: spill };"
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
  , "    if q != 0 { append_digits(ref buf, q, base); }"
  , "    let digit: u8 = r.try_into().unwrap();"
  , "    buf.append_byte(if digit < 10 { digit + 48 } else { digit + 87 });"
  , "}"
  , "fn append_small_digits(ref buf: ByteArray, value: u128, base: NonZero<u128>) {"
  , "    let (q, r) = DivRem::div_rem(value, base);"
  , "    if q != 0 { append_small_digits(ref buf, q, base); }"
  , "    let digit: u8 = r.try_into().unwrap();"
  , "    buf.append_byte(if digit < 10 { digit + 48 } else { digit + 87 });"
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
  , "    append_small_digits(ref buffer, magnitude.try_into().unwrap(), 10);"
  , "    fmt = Formatter { buffer };"
  , "    Ok(())"
  , "}"
  , "fn format_text(value: @ByteArray, ref fmt: Formatter, debug: bool) -> Result<(), Error> {"
  , "    let Formatter { mut buffer } = fmt;"
  , "    if debug { buffer.append_byte(34); }"
  , "    for i in 0..value.len() { buffer.append_byte(value.at(i).unwrap()); };"
  , "    if debug { buffer.append_byte(34); }"
  , "    fmt = Formatter { buffer };"
  , "    Ok(())"
  , "}"
  , "fn format_bool(value: bool, ref fmt: Formatter) -> Result<(), Error> {"
  , "    let text = if value { \"true\" } else { \"false\" };"
  , "    format_text(@text, ref fmt, false)"
  , "}"
  , "fn append_half(ref input: Array<u64>, half: u128) {"
  , "    input.append((half % 0x10000000000000000).try_into().unwrap());"
  , "    input.append((half / 0x10000000000000000).try_into().unwrap());"
  , "}"
  , "fn finish_keccak(mut w: Array<u64>) -> u256 {"
  , "    if w.len() % 17 == 16 {"
  , "        w.append(0x8000000000000001);"
  , "    } else {"
  , "        w.append(1);"
  , "        while w.len() % 17 != 16 { w.append(0); };"
  , "        w.append(0x8000000000000000);"
  , "    }"
  , "    keccak_syscall(w.span()).unwrap_syscall()"
  , "}"
  , "fn keccak_u256s_be_inputs(words: Span<u256>) -> u256 {"
  , "    let mut w: Array<u64> = Default::default();"
  , "    for word in words {"
  , "        append_half(ref w, u128_byte_reverse(*word.high));"
  , "        append_half(ref w, u128_byte_reverse(*word.low));"
  , "    };"
  , "    finish_keccak(w)"
  , "}"
  , "fn keccak_u256s_le_inputs(words: Span<u256>) -> u256 {"
  , "    let mut w: Array<u64> = Default::default();"
  , "    for word in words {"
  , "        append_half(ref w, *word.low);"
  , "        append_half(ref w, *word.high);"
  , "    };"
  , "    finish_keccak(w)"
  , "}"
  ] <> shaSource "256" "u32" 4 [ "6a09e667","bb67ae85","3c6ef372","a54ff53a"
                               , "510e527f","9b05688c","1f83d9ab","5be0cd19" ]
    <> shaSource "512" "u64" 8 [ "6a09e667f3bcc908","bb67ae8584caa73b","3c6ef372fe94f82b","a54ff53a5f1d36f1"
                               , "510e527fade682d1","9b05688c2b3e6c1f","1f83d9abfb41bd6b","5be0cd19137e2179" ]

-- SHA-2 block preparation is shared across word widths. System calls execute
-- at runtime in the VM; the compiler neither hashes inputs nor simulates them.
shaSource :: Text -> Text -> Int -> [Text] -> [Text]
shaSource bits word width iv =
  let prefix = "sha" <> bits
      f = "compute_" <> prefix <> "_" <> word <> "_array"
      n = T.pack (show width)
      initWords = T.intercalate ", " (map ("0x" <>) iv)
      -- Keep only the requested least-significant bytes and append the
      -- SHA-2 marker bit. Using an explicit shift for each possible count
      -- avoids a recursive loop at this fixed word size.
      shift k = T.pack (show ((256 :: Integer) ^ (width-k)))
      pad k = T.pack (show ((256 :: Integer) ^ (width-k) `quot` 2))
      cases = T.concat [T.pack (show k) <> " => tail.wrapping_mul(" <> shift k <> ") + " <> pad k <> ", "
                       | k <- [1..width-1]]
      -- A ByteArray word has 15 high and 16 low bytes. Repack those
      -- halves in order, carrying at most one incomplete message word.
      -- Every division discards at least one byte from at most sixteen,
      -- so the divisor fits in a nonzero u128.
      pack = prefix <> "_pack"
      segment value len = "        " <> pack <> "(ref input, ref tail, ref bytes, " <> value <> ", " <> len <> ");"
  in [ "fn compute_" <> prefix <> "_byte_array(s: @ByteArray) -> [" <> word <> ";8] {"
     , "    let mut input: Array<" <> word <> "> = Default::default();"
     , "    let mut tail: u128 = 0; let mut bytes: u32 = 0;"
     , "    for entry in s.data.span() {"
     , "        let raw: felt252 = (*entry).into();"
     , "        let parts: u256 = raw.into();"
     , segment "parts.high" "15"
     , segment "parts.low" "16"
     , "    };"
     , "    let len = *s.pending_word_len;"
     , "    if len > 16 {"
     , "        let parts: u256 = (*s.pending_word).into();"
     , segment "parts.high" "len - 16"
     , segment "parts.low" "16"
     , "    } else if len != 0 {"
     , segment "(*s.pending_word).try_into().unwrap()" "len"
     , "    }"
     , "    " <> f <> "(input, tail.try_into().unwrap(), bytes)"
     , "}"
     , "fn " <> pack <> "(ref input: Array<" <> word <> ">, ref tail: u128, ref bytes: u32,"
     , "                    mut value: u128, mut count: u32) {"
     , "    if bytes != 0 {"
     , "        let need = " <> n <> " - bytes;"
     , "        if count < need {"
     , "            tail = tail * byte_factor(count).into() + value;"
     , "            bytes += count;"
     , "            return;"
     , "        }"
     , "        count -= need;"
     , "        let (head, rest) = DivRem::div_rem(value, byte_factor(count));"
     , "        let whole = tail * byte_factor(need).into() + head;"
     , "        input.append(whole.try_into().unwrap());"
     , "        value = rest;"
     , "    }"
     , "    while count >= " <> n <> " {"
     , "        count -= " <> n <> ";"
     , "        let (head, rest) = DivRem::div_rem(value, byte_factor(count));"
     , "        input.append(head.try_into().unwrap());"
     , "        value = rest;"
     , "    };"
     , "    bytes = count; tail = value;"
     , "}"
     , "fn " <> f <> "(mut input: Array<" <> word <> ">, tail: " <> word <> ", bytes: u32) -> [" <> word <> ";8] {"
     , "    assert(bytes < " <> n <> ", '`last_input_num_bytes` > " <> T.pack (show (width-1)) <> "');"
     , "    let size: " <> word <> " = input.len().into() * " <> T.pack (show (8*width)) <> " + bytes.into() * 8;"
     , "    let word = match bytes { " <> cases <> "_ => " <> pad 0 <> ", };"
     , "    input.append(word); input.append(0);"
     , "    let zeros = 15_felt252 - (input.len() % 16).into();"
     , "    " <> prefix <> "_fill(ref input, zeros);"
     , "    input.append(size);"
     , "    let mut blocks = input.span();"
     , "    let mut state = " <> prefix <> "_state_handle_init(BoxTrait::new([" <> initWords <> "]));"
     , "    while let Some(block) = blocks.multi_pop_front::<16>() {"
     , "        state = " <> prefix <> "_process_block_syscall(state, *block).unwrap_syscall();"
     , "    };"
     , "    " <> prefix <> "_state_handle_digest(state).unbox()"
     , "}"
     , "fn " <> prefix <> "_fill(ref input: Array<" <> word <> ">, mut count: felt252) {"
     , T.replicate 15 "    if count == 0 { return; } input.append(0); count -= 1;\n"
     , "}"
     ]
