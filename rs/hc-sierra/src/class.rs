//! A reader for the Sierra program inside a Starknet contract class, independent of upstream.
//!
//! The field `sierra_program` is a list of field elements. Six of them name two versions. The rest
//! is a dictionary of words followed by the packed indices of the program's words. The layout
//! follows `felt252_serde.rs` and `felt252_vec_compression.rs` of cairo-lang-starknet-classes
//! 2.22.0 (cited, not copied). This reader is stricter: it refuses unused words and unused bits.

use num_bigint::BigUint;
use serde_json::{Value, json};
use sha3::{Digest, Keccak256};

type Parse<T> = Result<T, String>;

/// Bits that a field element can hold for every value: the prime is just above 2^251.
const FELT_BITS: u32 = 251;
/// The smallest dictionary has room for this many words.
const MIN_DICTIONARY: usize = 256;
/// Names of operations with more than 31 characters do not fit in a field element. The class holds
/// their hash, and these are the only ones that it can name.
const LONG_NAMES: [&str; 10] = [
    "storage_address_from_base_and_offset",
    "contract_address_try_from_felt252",
    "storage_base_address_from_felt252",
    "storage_address_try_from_felt252",
    "secp256k1_get_point_from_x_syscall",
    "secp256r1_get_point_from_x_syscall",
    "circuit_failure_guarantee_verify",
    "u96_limbs_less_than_guarantee_verify",
    "u96_limbs_less_than_guarantee_verify_v2",
    "u96_single_limb_less_than_guarantee_verify",
];

/// The versions of Sierra and of the compiler that a class names. They are only labels: neither
/// this reader nor the checker depends on them.
///
/// # Errors
/// The list does not start with six small numbers.
pub fn class_versions(words: &Value) -> Result<[String; 2], String> {
    let words = words.as_array().and_then(|w| w.get(..6)).ok_or("sierra_program is too short")?;
    let words = words.iter().map(|word| small(&felt(word)?)).collect::<Parse<Vec<_>>>()?;
    let text = |part: &[u64]| part.iter().map(u64::to_string).collect::<Vec<_>>().join(".");
    Ok([text(&words[..3]), text(&words[3..])])
}

/// Read the field `sierra_program` of a class. The result is versioned Sierra JSON without names,
/// which [`crate::parse_json`] reads.
///
/// # Errors
/// The list is not the encoding of exactly one Sierra program.
pub fn class_sierra(words: &Value) -> Result<Value, String> {
    let words = words.as_array().ok_or("sierra_program is not a list")?;
    let words = words.iter().map(felt).collect::<Parse<Vec<_>>>()?;
    let packed = words.get(6..).ok_or("sierra_program is too short")?;
    for version in &words[..6] {
        small(version)?;
    }
    let words = unpack(packed)?;
    let mut input = Input { words: &words, names: LONG_NAMES.map(|name| (hash(name), name)) };
    let program = input.program()?;
    if !input.words.is_empty() {
        return Err("sierra_program has words after the program".into());
    }
    Ok(program)
}

fn felt(value: &Value) -> Parse<BigUint> {
    let digits = value.as_str().and_then(|s| s.strip_prefix("0x"));
    let number = digits
        .filter(|s| s.bytes().all(|b| b.is_ascii_hexdigit()))
        .and_then(|s| BigUint::parse_bytes(s.as_bytes(), 16))
        .ok_or("sierra_program has a word that is not a hexadecimal number")?;
    let prime = (BigUint::from(1_u8) << 251) + (BigUint::from(17_u8) << 192) + 1_u8;
    if number < prime { Ok(number) } else { Err("a word is not a field element".into()) }
}

fn small(word: &BigUint) -> Parse<u64> {
    u64::try_from(word).map_err(|_| format!("{word} is not a 64-bit number"))
}

fn size(word: &BigUint) -> Parse<usize> {
    usize::try_from(word).map_err(|_| format!("{word} is not a size"))
}

/// The low 250 bits of Keccak-256.
fn hash(name: &str) -> BigUint {
    let mut bytes = Keccak256::digest(name.as_bytes());
    bytes[0] &= 3;
    BigUint::from_bytes_be(&bytes)
}

/// Undo the packing: `[words, room, word..., length, packed...]`.
fn unpack(packed: &[BigUint]) -> Parse<Vec<BigUint>> {
    let [count, room, rest @ ..] = packed else { return Err("missing dictionary".into()) };
    let (count, room) = (size(count)?, size(room)?);
    let (dictionary, rest) = rest.split_at_checked(count).ok_or("the dictionary is cut off")?;
    let (length, rest) = rest.split_first().ok_or("missing program length")?;
    let length = size(length)?;
    let total = count.checked_add(room).filter(|n| *n >= MIN_DICTIONARY && n.is_power_of_two());
    let bits = total.ok_or("wrong size of the dictionary")?.trailing_zeros();
    let per_word = (FELT_BITS / bits) as usize;
    if length.div_ceil(per_word) != rest.len() {
        return Err("the program has another length than it says".into());
    }
    let mask = (BigUint::from(1_u8) << bits) - 1_u8;
    let mut out = Vec::with_capacity(length);
    for word in rest {
        let mut word = word.clone();
        for _ in 0..per_word.min(length - out.len()) {
            let entry = dictionary.get(size(&(&word & &mask))?).ok_or("unknown dictionary word")?;
            out.push(entry.clone());
            word >>= bits;
        }
        if word != BigUint::ZERO {
            return Err("a packed word has unused bits".into());
        }
    }
    Ok(out)
}

struct Input<'a> {
    words: &'a [BigUint],
    names: [(BigUint, &'static str); LONG_NAMES.len()],
}

impl Input<'_> {
    fn next(&mut self) -> Parse<&BigUint> {
        let (first, rest) = self.words.split_first().ok_or("the program is cut off")?;
        self.words = rest;
        Ok(first)
    }

    fn number(&mut self) -> Parse<u64> {
        small(self.next()?)
    }

    fn times(
        &mut self,
        count: u64,
        mut one: impl FnMut(&mut Self) -> Parse<Value>,
    ) -> Parse<Value> {
        // Every item has at least one word, so a wrong count ends at the last word.
        let mut out = Vec::new();
        for _ in 0..count {
            out.push(one(self)?);
        }
        Ok(Value::Array(out))
    }

    fn list(&mut self, one: impl FnMut(&mut Self) -> Parse<Value>) -> Parse<Value> {
        let count = self.number()?;
        self.times(count, one)
    }

    /// Declarations have no id of their own. The position is the id.
    fn numbered(&mut self, mut one: impl FnMut(&mut Self, Value) -> Parse<Value>) -> Parse<Value> {
        let mut position = 0_u64;
        self.list(|input| {
            let value = one(input, id(position))?;
            position += 1;
            Ok(value)
        })
    }

    fn id(&mut self) -> Parse<Value> {
        Ok(id(self.number()?))
    }

    fn name(&mut self) -> Parse<Value> {
        let word = self.next()?.clone();
        if let Some((_, name)) = self.names.iter().find(|(hash, _)| *hash == word) {
            return Ok(json!(name));
        }
        let text = String::from_utf8(word.to_bytes_be()).unwrap_or_default();
        let plain = text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_');
        if text.is_empty() || text.len() > 31 || !plain {
            return Err(format!("{word} names no known type or operation"));
        }
        Ok(json!(text))
    }

    fn argument(&mut self) -> Parse<Value> {
        Ok(match self.number()? {
            0 => json!({"UserType": {"id": digits(self.next()?), "debug_name": null}}),
            1 => json!({"Type": self.id()?}),
            2 => value(self.next()?, 1),
            3 => json!({"UserFunc": self.id()?}),
            4 => json!({"Libfunc": self.id()?}),
            5 => value(self.next()?, -1),
            kind => return Err(format!("unknown kind {kind} of a generic argument")),
        })
    }

    fn type_declaration(&mut self, id: &Value) -> Parse<Value> {
        let name = self.name()?;
        // The low half is the number of arguments. The high half has a mark and four flags.
        let word = self.next()?.clone();
        let count = small(&(&word & BigUint::from(u128::MAX)))?;
        let flags = small(&(word >> 128_u32))?;
        let info = match (flags >> 63, flags & !(1 << 63)) {
            (0, 0) => Value::Null,
            (1, flags @ 0..16) => json!({
                "storable": flags & 1 != 0, "droppable": flags & 2 != 0,
                "duplicatable": flags & 4 != 0, "zero_sized": flags & 8 != 0,
            }),
            _ => return Err("unknown properties of a type".into()),
        };
        let args = self.times(count, Self::argument)?;
        Ok(json!({"id": id, "long_id": {"generic_id": name, "generic_args": args},
                  "declared_type_info": info}))
    }

    fn branch(&mut self) -> Parse<Value> {
        let target = match self.number()? {
            u64::MAX => json!("Fallthrough"),
            statement => json!({"Statement": statement}),
        };
        Ok(json!({"target": target, "results": self.list(Self::id)?}))
    }

    fn statement(&mut self) -> Parse<Value> {
        Ok(match self.number()? {
            0 => json!({"Invocation": {
                "libfunc_id": self.id()?, "args": self.list(Self::id)?,
                "branches": self.list(Self::branch)?,
            }}),
            1 => json!({"Return": self.list(Self::id)?}),
            kind => return Err(format!("unknown kind {kind} of a statement")),
        })
    }

    fn function(&mut self, id: &Value) -> Parse<Value> {
        let types = self.list(Self::id)?;
        let returns = self.list(Self::id)?;
        let mut params = Vec::new();
        for ty in types.as_array().into_iter().flatten() {
            params.push(json!({"id": self.id()?, "ty": ty}));
        }
        Ok(json!({"id": id, "signature": {"param_types": types, "ret_types": returns},
                  "params": params, "entry_point": self.number()?}))
    }

    fn program(&mut self) -> Parse<Value> {
        let types = self.numbered(|input, id| input.type_declaration(&id))?;
        let libfuncs = self.numbered(|input, id| {
            let (name, args) = (input.name()?, input.list(Self::argument)?);
            Ok(json!({"id": id, "long_id": {"generic_id": name, "generic_args": args}}))
        })?;
        let statements = self.list(Self::statement)?;
        let functions = self.numbered(|input, id| input.function(&id))?;
        Ok(json!({"version": 1, "type_declarations": types, "libfunc_declarations": libfuncs,
                  "statements": statements, "funcs": functions}))
    }
}

fn id(number: u64) -> Value {
    json!({"id": number, "debug_name": null})
}

/// The JSON has no digits for zero.
fn digits(number: &BigUint) -> Vec<u32> {
    number.iter_u32_digits().collect()
}

fn value(number: &BigUint, sign: i8) -> Value {
    let sign = if *number == BigUint::ZERO { 0 } else { sign };
    json!({"Value": [sign, digits(number)]})
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Pack words the way a class does, with one dictionary word for each program word.
    fn class(words: &[BigUint]) -> Vec<BigUint> {
        let n = |n: usize| BigUint::from(n);
        let mut out = vec![n(1), n(10), n(0), n(2), n(22), n(0), n(words.len())];
        out.push(n(MIN_DICTIONARY - words.len()));
        out.extend_from_slice(words);
        out.push(n(words.len()));
        for start in (0..words.len()).step_by(31) {
            let stop = words.len().min(start + 31);
            out.push((start..stop).rev().fold(BigUint::ZERO, |sum, i| sum * 256_u16 + i));
        }
        out
    }

    fn read(words: &[BigUint]) -> Parse<Value> {
        class_sierra(&words.iter().map(|w| json!(format!("{w:#x}"))).collect())
    }

    /// `type 0 = felt252; libfunc 0 = LONG<-7>; 0() { fallthrough(1) }; return(1); f0@0() -> (0)`
    fn program() -> Vec<BigUint> {
        let text = |s: &str| BigUint::from_bytes_be(s.as_bytes());
        let mut words = vec![1_u8.into(), text("felt252"), BigUint::from((1_u64 << 63) + 7) << 128];
        words.extend([1_u8.into(), hash(LONG_NAMES[2]), 1_u8.into(), 5_u8.into(), 7_u8.into()]);
        words.extend([2_u8, 0, 0, 0, 1].map(BigUint::from));
        words.push(u64::MAX.into());
        words.extend([1_u8, 1, 1, 1, 1].map(BigUint::from));
        words.extend([1_u8, 0, 1, 0, 0].map(BigUint::from));
        words
    }

    #[test]
    fn reads_every_part() {
        let id = |n: u64| json!({"id": n, "debug_name": null});
        let sierra = read(&class(&program())).unwrap();
        let expected = json!({
            "version": 1,
            "type_declarations": [{"id": id(0), "long_id": {"generic_id": "felt252", "generic_args": []},
                "declared_type_info": {"storable": true, "droppable": true, "duplicatable": true,
                                       "zero_sized": false}}],
            "libfunc_declarations": [{"id": id(0), "long_id": {
                "generic_id": "storage_base_address_from_felt252", "generic_args": [{"Value": [-1, [7]]}]}}],
            "statements": [
                {"Invocation": {"libfunc_id": id(0), "args": [],
                                "branches": [{"target": "Fallthrough", "results": [id(1)]}]}},
                {"Return": [id(1)]}],
            "funcs": [{"id": id(0), "signature": {"param_types": [], "ret_types": [id(0)]},
                       "params": [], "entry_point": 0}],
        });
        assert_eq!(sierra, expected);
        assert!(crate::parse_json(sierra.to_string().as_bytes()).is_ok());
    }

    #[test]
    fn refuses_everything_else() {
        let good = program();
        for cut in 0..good.len() {
            assert!(read(&class(&good[..cut])).is_err(), "cut after {cut}");
        }
        let mut long = good.clone();
        long.push(0_u8.into());
        assert!(read(&class(&long)).is_err(), "a word after the program");
        let packed = class(&good);
        for cut in 0..packed.len() {
            assert!(read(&packed[..cut]).is_err(), "packed words cut after {cut}");
        }
        let mut bits = packed.clone();
        *bits.last_mut().unwrap() += BigUint::from(1_u8) << 250;
        assert!(read(&bits).is_err(), "unused bits");
        let mut room = packed;
        room[7] += 1_u8;
        assert!(read(&room).is_err(), "a dictionary whose size is no power of two");
        for word in [
            json!(1),
            json!("1"),
            json!("0x"),
            json!("0x+1"),
            json!(format!("0x{}", "f".repeat(64))),
        ] {
            assert!(felt(&word).is_err(), "{word}");
        }
    }
}
