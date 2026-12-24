//! How the types of an ABI are written as field elements, and whether a reader of one type
//! understands the values of another.
//!
//! The rules are those of `Serde` in the core library. A type with a `Serde` of its own can break
//! them, and an ABI does not show that.

use std::collections::BTreeMap;

use num_bigint::BigInt;
use serde_json::Value;

use super::program::{last, short};
use super::report::plural;

/// Longer arrays of a fixed length are not looked at.
const LONGEST: usize = 1024;

/// What a change means for somebody who still uses the old ABI. The order goes from harmless to bad.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Effect {
    /// All values are written and read as before.
    Compatible,
    /// The same with another name. The name can stand for another meaning.
    Renamed,
    Unknown,
    Breaking,
}

impl Effect {
    pub(super) const fn word(self) -> &'static str {
        match self {
            Self::Compatible => "compatible",
            Self::Renamed => "renamed",
            Self::Unknown => "unknown",
            Self::Breaking => "breaking",
        }
    }
}

/// An effect with its reason.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Fit {
    pub(super) effect: Effect,
    pub(super) why: String,
}

impl Fit {
    pub(super) fn new(effect: Effect, why: impl Into<String>) -> Self {
        Self { effect, why: why.into() }
    }

    pub(super) fn fine() -> Self {
        Self::new(Effect::Compatible, "")
    }

    /// The worse of the two, or the first one.
    pub(super) fn and(self, other: Self) -> Self {
        if other.effect > self.effect { other } else { self }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Shape {
    Felt,
    /// One field element between two numbers. Negative numbers are counted down from the prime.
    Number(BigInt, BigInt),
    /// One after the other.
    Fields(Vec<(String, Shape)>),
    /// The length, and then the elements.
    List(Box<Shape>),
    /// The number of the variant, and then its data.
    Choice(Vec<(String, Shape)>),
    /// A type that the ABI does not explain.
    Opaque(String),
}

/// The structs and enums of an ABI by name.
#[derive(Debug, Default)]
pub(super) struct Types<'a>(BTreeMap<&'a str, &'a Value>);

fn power(bits: u32) -> BigInt {
    BigInt::from(1) << bits
}

/// The parts of a list such as `a, b::<c, d>`.
fn parts(text: &str) -> Vec<&str> {
    let (mut depth, mut start, mut out) = (0usize, 0, vec![]);
    for (at, c) in text.char_indices() {
        match c {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(text[start..at].trim());
                start = at + 1;
            }
            _ => {}
        }
    }
    out.push(text[start..].trim());
    out.retain(|part| !part.is_empty());
    out
}

/// `a::b::<c>` as `a::b` and `[c]`.
fn split(name: &str) -> (&str, Vec<&str>) {
    match name.split_once('<') {
        Some((base, args)) => {
            (base.trim_end_matches("::"), args.strip_suffix('>').map(parts).unwrap_or_default())
        }
        None => (name, vec![]),
    }
}

fn integer(name: &str) -> Option<Shape> {
    let (sign, bits) = name.split_at_checked(1)?;
    let bits: u32 = bits.parse().ok().filter(|bits| [8, 16, 32, 64, 96, 128].contains(bits))?;
    match sign {
        "u" => Some(Shape::Number(0.into(), power(bits) - 1)),
        "i" => Some(Shape::Number(-power(bits - 1), power(bits - 1) - 1)),
        _ => None,
    }
}

impl<'a> Types<'a> {
    pub(super) fn new(items: impl Iterator<Item = &'a Value>) -> Self {
        let types =
            items.filter(|item| ["struct", "enum"].iter().any(|kind| item["type"] == *kind));
        Self(types.filter_map(|item| Some((item["name"].as_str()?, item))).collect())
    }

    pub(super) fn all(&self) -> impl Iterator<Item = (&'a str, &'a Value)> + '_ {
        self.0.iter().map(|(name, item)| (*name, *item))
    }

    pub(super) fn get(&self, name: &str) -> Option<&'a Value> {
        self.0.get(name).copied()
    }

    pub(super) fn shape(&self, name: &str) -> Shape {
        self.within(name, &mut vec![])
    }

    /// Types of the core library that every version writes in the same way. Some versions describe
    /// them with other words.
    fn core(&self, base: &str, args: &[&str], around: &mut Vec<String>) -> Option<Shape> {
        if !base.starts_with("core::") {
            return None;
        }
        let number = |text: &&str| text.parse::<BigInt>().ok();
        Some(match (last(base).as_str(), args) {
            ("felt252", []) => Shape::Felt,
            ("ContractAddress" | "StorageAddress", []) => Shape::Number(0.into(), power(251) - 257),
            ("ClassHash", []) => Shape::Number(0.into(), power(251) - 1),
            ("EthAddress", []) => Shape::Number(0.into(), power(160) - 1),
            ("bytes31", []) => Shape::Number(0.into(), power(248) - 1),
            ("bool", []) => {
                let nothing = || Shape::Fields(vec![]);
                Shape::Choice(vec![("False".into(), nothing()), ("True".into(), nothing())])
            }
            ("BoundedInt", [low, high]) => Shape::Number(number(low)?, number(high)?),
            ("Array" | "Span", [item]) => Shape::List(Box::new(self.within(item, around))),
            // Its last length was a `u32` in the ABI of older versions, and never more than 30.
            ("ByteArray", []) => Shape::Fields(vec![
                ("data".into(), Shape::List(Box::new(Shape::Number(0.into(), power(248) - 1)))),
                ("pending_word".into(), Shape::Felt),
                ("pending_word_len".into(), Shape::Number(0.into(), 30.into())),
            ]),
            (name, []) => return integer(name),
            _ => return None,
        })
    }

    fn within(&self, name: &str, around: &mut Vec<String>) -> Shape {
        let name = name.trim().trim_start_matches('@').trim();
        if let Some(inside) = name.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
            let fields = parts(inside).into_iter().enumerate();
            return Shape::Fields(
                fields.map(|(i, part)| (i.to_string(), self.within(part, around))).collect(),
            );
        }
        if let Some(inside) = name.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
            let array = inside.rsplit_once(';').and_then(|(item, count)| {
                Some((item, count.trim().parse().ok().filter(|n: &usize| *n <= LONGEST)?))
            });
            let Some((item, count)) = array else { return Shape::Opaque(name.to_owned()) };
            let item = self.within(item, around);
            return Shape::Fields((0..count).map(|i| (i.to_string(), item.clone())).collect());
        }
        let (base, args) = split(name);
        if let Some(shape) = self.core(base, &args, around) {
            return shape;
        }
        let Some(item) = self.get(name) else { return Shape::Opaque(name.to_owned()) };
        // A type that contains itself has no end.
        if around.iter().any(|outer| outer == name) {
            return Shape::Opaque(name.to_owned());
        }
        around.push(name.to_owned());
        let mut list = |key: &str| {
            let rows = item[key].as_array().into_iter().flatten();
            rows.map(|row| {
                let part = |key: &str| row[key].as_str().unwrap_or_default();
                (part("name").to_owned(), self.within(part("type"), around))
            })
            .collect()
        };
        let shape = if item["type"] == "enum" {
            Shape::Choice(list("variants"))
        } else {
            Shape::Fields(list("members"))
        };
        around.pop();
        shape
    }

    /// The structs and enums that a type is made of, with itself.
    pub(super) fn mentioned(&self, name: &str) -> Vec<&'a str> {
        let mut out: Vec<&'a str> = vec![];
        let mut todo = vec![name.to_owned()];
        while let Some(text) = todo.pop() {
            for (name, item) in self.all() {
                if out.contains(&name) || !mentions(&text, name) {
                    continue;
                }
                out.push(name);
                for key in ["members", "variants"] {
                    let rows = item[key].as_array().into_iter().flatten();
                    todo.extend(rows.filter_map(|row| Some(row["type"].as_str()?.to_owned())));
                }
            }
        }
        out
    }
}

/// Whether a type contains the name of another as a whole.
pub(super) fn mentions(text: &str, name: &str) -> bool {
    let inside = |c: char| c.is_alphanumeric() || c == '_' || c == ':';
    text.match_indices(name).any(|(at, _)| {
        let after = &text[at + name.len()..];
        let more = after.starts_with(inside) && !after.starts_with("::<");
        !text[..at].ends_with(inside) && (!more || name.ends_with('>'))
    })
}

/// All parts of a shape that take an element or have a length of their own.
fn leaves<'s>(shape: &'s Shape, path: &str, out: &mut Vec<(String, &'s Shape)>) {
    match shape {
        Shape::Fields(fields) => {
            for (name, field) in fields {
                leaves(field, &join(path, name), out);
            }
        }
        _ => out.push((path.to_owned(), shape)),
    }
}

fn join(path: &str, name: &str) -> String {
    if path.is_empty() { name.to_owned() } else { format!("{path}.{name}") }
}

fn describe(shape: &Shape) -> String {
    match shape {
        Shape::Felt => "any field element".into(),
        Shape::Number(low, high) => {
            let bits = high.bits();
            if *low == BigInt::ZERO && *high == power(u32::try_from(bits).unwrap_or(0)) - 1 {
                format!("a number of {bits} bits")
            } else if bits > 64 {
                format!("a number up to {high:#x}")
            } else {
                format!("a number from {low} to {high}")
            }
        }
        Shape::Fields(fields) if fields.is_empty() => "nothing".into(),
        Shape::Fields(fields) => format!("{} values", fields.len()),
        Shape::List(_) => "a list".into(),
        Shape::Choice(variants) => format!("one of {} variants", variants.len()),
        Shape::Opaque(name) => short(name),
    }
}

/// Names at the same positions of two lists. One that moved to another position is a trap: every
/// value can still be read, but as something else.
fn names(given: &[(String, Shape)], wanted: &[(String, Shape)], path: &str, what: &str) -> Fit {
    let has = |list: &[(String, Shape)], name: &str| list.iter().any(|(other, _)| other == name);
    let mut fit = Fit::fine();
    for (i, ((a, _), (b, _))) in given.iter().zip(wanted).enumerate() {
        if a == b {
            continue;
        }
        let place = join(path, &format!("{what} {}", i + 1));
        fit = fit.and(if has(wanted, a) || has(given, b) {
            Fit::new(Effect::Breaking, format!("{place} is {a} on one side and {b} on the other"))
        } else {
            Fit::new(Effect::Renamed, format!("{place} has the names {a} and {b}"))
        });
    }
    fit
}

/// Can a reader of `wanted` read every value that `given` writes, as the same value?
pub(super) fn fit(given: &Shape, wanted: &Shape, path: &str) -> Fit {
    let at = |text: String| if path.is_empty() { text } else { format!("{path}: {text}") };
    let no = |text: String| Fit::new(Effect::Breaking, at(text));
    let other = || no(format!("{} is written, {} is read", describe(given), describe(wanted)));
    match (given, wanted) {
        (Shape::Opaque(a), Shape::Opaque(b)) if a == b && a.starts_with("core::") => Fit::fine(),
        (Shape::Opaque(name), _) | (_, Shape::Opaque(name)) => Fit::new(
            Effect::Unknown,
            at(format!("the ABI does not say how {} is written", short(name))),
        ),
        (Shape::Fields(a), Shape::Fields(b)) if a.len() == b.len() => {
            let start = names(a, b, path, "value");
            a.iter().zip(b).fold(start, |fit_so_far, ((name, a), (_, b))| {
                fit_so_far.and(fit(a, b, &join(path, name)))
            })
        }
        (Shape::Fields(_), _) | (_, Shape::Fields(_)) => {
            let (mut a, mut b) = (vec![], vec![]);
            leaves(given, path, &mut a);
            leaves(wanted, path, &mut b);
            let opaque = |list: &[(String, &Shape)]| {
                list.iter().any(|(_, shape)| matches!(shape, Shape::Opaque(_)))
            };
            if a.len() != b.len() {
                if opaque(&a) || opaque(&b) {
                    return Fit::new(
                        Effect::Unknown,
                        at("the number of values is not known".into()),
                    );
                }
                let written = plural(a.len(), "value is written", "values are written");
                return no(format!("{written}, and the reader expects {}", b.len()));
            }
            a.iter()
                .zip(&b)
                .fold(Fit::fine(), |so_far, ((place, a), (_, b))| so_far.and(fit(a, b, place)))
        }
        (Shape::Felt | Shape::Number(..), Shape::Felt) => Fit::fine(),
        (Shape::Number(low, high), Shape::Number(least, most)) if least <= low && high <= most => {
            Fit::fine()
        }
        (Shape::List(a), Shape::List(b)) => fit(a, b, &join(path, "each")),
        (Shape::Choice(a), Shape::Choice(b)) => {
            let mut out = names(a, b, path, "variant");
            for (i, (name, data)) in a.iter().enumerate() {
                out = out.and(match b.get(i) {
                    Some((_, wanted)) => fit(data, wanted, &join(path, name)),
                    None => no(format!("the reader does not know the variant {name}")),
                });
            }
            out
        }
        _ => other(),
    }
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    fn abi() -> Value {
        json!([
            { "type": "struct", "name": "a::P", "members": [
                { "name": "size", "type": "core::integer::u64" },
                { "name": "owner", "type": "core::starknet::contract_address::ContractAddress" }] },
            { "type": "struct", "name": "a::Q", "members": [
                { "name": "owner", "type": "core::integer::u64" },
                { "name": "size", "type": "core::felt252" }] },
            { "type": "enum", "name": "core::option::Option::<a::P>", "variants": [
                { "name": "Some", "type": "a::P" }, { "name": "None", "type": "()" }] },
            { "type": "enum", "name": "a::E", "variants": [
                { "name": "A", "type": "()" }, { "name": "B", "type": "core::felt252" }] },
            { "type": "enum", "name": "a::F", "variants": [
                { "name": "A", "type": "()" }, { "name": "B", "type": "core::felt252" },
                { "name": "C", "type": "()" }] },
            { "type": "enum", "name": "a::G", "variants": [
                { "name": "B", "type": "core::felt252" }, { "name": "A", "type": "()" }] },
            { "type": "enum", "name": "a::H", "variants": [
                { "name": "A", "type": "()" }, { "name": "Z", "type": "core::felt252" }] },
            { "type": "struct", "name": "a::Loop", "members": [
                { "name": "next", "type": "core::array::Array::<a::Loop>" }] },
        ])
    }

    fn effect(given: &str, wanted: &str) -> Effect {
        let abi = abi();
        let types = Types::new(abi.as_array().into_iter().flatten());
        fit(&types.shape(given), &types.shape(wanted), "").effect
    }

    #[test]
    fn a_wider_type_reads_a_narrower_one() {
        let cases = [("u64", "u128"), ("u128", "i128"), ("i8", "i16"), ("u8", "u8"), ("i8", "u8")];
        let want = [
            Effect::Compatible,
            Effect::Breaking,
            Effect::Compatible,
            Effect::Compatible,
            Effect::Breaking,
        ];
        for ((a, b), want) in cases.into_iter().zip(want) {
            let name = |t: &str| format!("core::integer::{t}");
            assert_eq!(effect(&name(a), &name(b)), want, "{a} {b}");
        }
        assert_eq!(effect("core::integer::u128", "core::felt252"), Effect::Compatible);
        assert_eq!(effect("core::felt252", "core::integer::u128"), Effect::Breaking);
        let address = "core::starknet::contract_address::ContractAddress";
        assert_eq!(effect(address, "core::felt252"), Effect::Compatible);
        assert_eq!(effect("core::starknet::class_hash::ClassHash", address), Effect::Breaking);
    }

    #[test]
    fn a_list_is_read_as_a_list() {
        let of = |kind: &str, item: &str| format!("core::array::{kind}::<core::integer::{item}>");
        assert_eq!(effect(&of("Array", "u8"), &of("Span", "u16")), Effect::Compatible);
        assert_eq!(effect(&of("Span", "u16"), &of("Array", "u8")), Effect::Breaking);
        assert_eq!(effect(&of("Span", "u16"), "core::felt252"), Effect::Breaking);
    }

    #[test]
    fn the_same_values_can_be_written_by_another_type() {
        let tuple = "(core::integer::u64, core::starknet::contract_address::ContractAddress)";
        assert_ne!(effect("a::P", tuple), Effect::Breaking);
        assert_eq!(effect("a::P", "core::felt252"), Effect::Breaking);
        assert_eq!(
            effect("[core::felt252; 2]", "(core::felt252, core::felt252)"),
            Effect::Compatible
        );
        assert_eq!(
            effect("[core::felt252; 3]", "(core::felt252, core::felt252)"),
            Effect::Breaking
        );
    }

    #[test]
    fn members_and_variants_that_change_places_are_a_trap() {
        // Every P is a valid Q for the types, but the owner would be the size.
        assert_eq!(effect("a::P", "a::Q"), Effect::Breaking);
        assert_eq!(effect("a::E", "a::F"), Effect::Compatible);
        assert_eq!(effect("a::F", "a::E"), Effect::Breaking);
        assert_eq!(effect("a::E", "a::G"), Effect::Breaking);
        assert_eq!(effect("a::E", "a::H"), Effect::Renamed);
    }

    #[test]
    fn a_type_without_a_description_is_unknown() {
        assert_eq!(effect("a::X", "a::X"), Effect::Unknown);
        assert_eq!(effect("a::X", "core::felt252"), Effect::Unknown);
        assert_eq!(effect("a::Loop", "a::Loop"), Effect::Unknown);
        let nonzero = "core::zeroable::NonZero::<core::felt252>";
        assert_eq!(effect(nonzero, nonzero), Effect::Compatible);
        assert_eq!(effect(nonzero, "core::felt252"), Effect::Unknown);
    }

    #[test]
    fn text_of_all_versions_is_the_same() {
        let abi = json!([{ "type": "struct", "name": "core::byte_array::ByteArray", "members": [
            { "name": "pending_word_len", "type": "core::integer::u32" }] }]);
        let types = Types::new(abi.as_array().into_iter().flatten());
        let name = "core::byte_array::ByteArray";
        assert_eq!(types.shape(name), Types::default().shape(name));
    }

    #[test]
    fn a_name_is_found_as_a_whole() {
        assert!(mentions("core::option::Option::<a::P>", "a::P"));
        assert!(mentions("(a::P, a::Q)", "a::Q"));
        assert!(!mentions("a::Position", "a::P"));
        assert!(!mentions("b::a::P", "a::P"));
        let abi = abi();
        let types = Types::new(abi.as_array().into_iter().flatten());
        let mut found = types.mentioned("core::option::Option::<a::P>");
        found.sort_unstable();
        assert_eq!(found, ["a::P", "core::option::Option::<a::P>"]);
    }
}
