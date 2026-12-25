//! Entry points and argument types of a contract class, and arguments of these types.

use std::collections::BTreeMap;

use cairo_lang_starknet_classes::keccak::starknet_keccak;
use cairo_vm::Felt252;
use num_bigint::BigUint;
use serde_json::Value;

use super::draw::{Draw, Random, largest, power};

/// How the values of a type are written as felts.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Shape {
    /// One felt below the bound.
    Number(BigUint),
    /// One felt from 1 up to the bound.
    NonZero(BigUint),
    /// Members one after the other.
    Struct(Vec<String>),
    /// Number of the variant and its value.
    Enum(Vec<String>),
    /// Length and items.
    Array(String),
    /// The core type for text.
    Text,
    /// Not known. One felt.
    Unknown,
}

/// An argument of an entry point.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Param {
    pub(super) name: String,
    pub(super) ty: String,
}

/// What the ABI of a class says.
#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Abi {
    types: BTreeMap<String, Shape>,
    /// Name and arguments by selector.
    functions: BTreeMap<Felt252, (String, Vec<Param>)>,
}

fn text<'a>(value: &'a Value, key: &str) -> &'a str {
    value[key].as_str().unwrap_or_default()
}

fn members(value: &Value, key: &str) -> Vec<Param> {
    let list = value[key].as_array().into_iter().flatten();
    list.map(|m| Param { name: text(m, "name").into(), ty: text(m, "type").into() }).collect()
}

/// The selector of an entry point.
pub(super) fn selector(name: &str) -> Felt252 {
    Felt252::from(starknet_keccak(name.as_bytes()))
}

impl Abi {
    /// Reads the ABI of a class file, which can also be a string with JSON in it.
    pub(super) fn read(class: &Value) -> Self {
        let parsed = class["abi"].as_str().and_then(|text| serde_json::from_str(text).ok());
        let mut abi = Self::default();
        abi.items(parsed.as_ref().unwrap_or(&class["abi"]));
        abi
    }

    fn items(&mut self, items: &Value) {
        for item in items.as_array().into_iter().flatten() {
            let name = text(item, "name");
            let types = |key| members(item, key).into_iter().map(|m| m.ty).collect();
            match text(item, "type") {
                "interface" => self.items(&item["items"]),
                "function" | "constructor" | "l1_handler" => {
                    self.functions
                        .insert(selector(name), (name.to_owned(), members(item, "inputs")));
                }
                "struct" => {
                    self.types.insert(name.to_owned(), Shape::Struct(types("members")));
                }
                "enum" => {
                    self.types.insert(name.to_owned(), Shape::Enum(types("variants")));
                }
                _ => {}
            }
        }
    }

    /// Name and arguments of an entry point.
    pub(super) fn function(&self, selector: &Felt252) -> Option<&(String, Vec<Param>)> {
        self.functions.get(selector)
    }

    fn shape(&self, ty: &str) -> Shape {
        let ty = ty.trim_start_matches('@');
        let bits = |bits| Shape::Number(power(bits));
        if let Some(inner) = ty.strip_prefix('(').and_then(|t| t.strip_suffix(')')) {
            return Shape::Struct(split(inner));
        }
        if let Some((item, count)) =
            ty.strip_prefix('[').and_then(|t| t.strip_suffix(']')).and_then(|t| t.rsplit_once(';'))
        {
            let count = count.trim().parse().unwrap_or(0).min(64);
            return Shape::Struct(vec![item.trim().to_owned(); count]);
        }
        let (name, args) = ty.split_once("::<").unwrap_or((ty, ""));
        let args = args.strip_suffix('>').unwrap_or(args);
        match name {
            "core::felt252" => Shape::Number(largest() + 1u8),
            "core::bool" => Shape::Number(BigUint::from(2u8)),
            "core::integer::u8" => bits(8),
            "core::integer::u16" => bits(16),
            "core::integer::u32" => bits(32),
            "core::integer::u64" => bits(64),
            "core::integer::u96" => bits(96),
            "core::integer::u128" => bits(128),
            "core::integer::u256" => Shape::Struct(vec!["core::integer::u128".into(); 2]),
            "core::integer::u512" => Shape::Struct(vec!["core::integer::u128".into(); 4]),
            "core::starknet::eth_address::EthAddress" => bits(160),
            "core::bytes_31::bytes31" => bits(248),
            "core::starknet::contract_address::ContractAddress"
            | "core::starknet::class_hash::ClassHash"
            | "core::starknet::storage_access::StorageAddress" => bits(251),
            "core::byte_array::ByteArray" => Shape::Text,
            "core::array::Array" | "core::array::Span" => Shape::Array(args.to_owned()),
            "core::zeroable::NonZero" => match self.shape(args) {
                Shape::Number(end) => Shape::NonZero(end),
                other => other,
            },
            _ => self.types.get(ty).cloned().unwrap_or(Shape::Unknown),
        }
    }

    /// The simplest value of a type.
    pub(super) fn simplest(&self, ty: &str) -> Vec<Felt252> {
        let mut out = Vec::new();
        self.least(ty, 0, &mut out);
        out
    }

    fn least(&self, ty: &str, depth: usize, out: &mut Vec<Felt252>) {
        match self.shape(ty) {
            Shape::NonZero(_) => out.push(Felt252::ONE),
            Shape::Text => out.extend([Felt252::ZERO; 3]),
            Shape::Struct(parts) if depth < 12 => {
                for part in &parts {
                    self.least(part, depth + 1, out);
                }
            }
            Shape::Enum(variants) if depth < 12 => {
                out.push(Felt252::ZERO);
                if let Some(part) = variants.first() {
                    self.least(part, depth + 1, out);
                }
            }
            _ => out.push(Felt252::ZERO),
        }
    }

    /// A value of a type.
    pub(super) fn value(&self, ty: &str, draw: &Draw, random: &mut Random) -> Vec<Felt252> {
        let mut out = Vec::new();
        self.write(ty, 0, draw, random, &mut out);
        out
    }

    fn write(
        &self,
        ty: &str,
        depth: usize,
        draw: &Draw,
        random: &mut Random,
        out: &mut Vec<Felt252>,
    ) {
        match self.shape(ty) {
            Shape::Number(end) => out.push(Felt252::from(draw.below(random, &end))),
            Shape::NonZero(end) => {
                let value = draw.below(random, &end);
                out.push(Felt252::from(value.max(BigUint::from(1u8))));
            }
            Shape::Unknown => out.push(draw.value(random)),
            Shape::Text => {
                let words = random.below(3);
                out.push(Felt252::from(words));
                for _ in 0..words {
                    out.push(Felt252::from(draw.below(random, &power(248))));
                }
                let rest = random.below(31);
                let end = power(u32::try_from(rest * 8).unwrap_or(0));
                out.push(Felt252::from(draw.below(random, &end)));
                out.push(Felt252::from(rest));
            }
            Shape::Struct(parts) if depth < 12 => {
                for part in &parts {
                    self.write(part, depth + 1, draw, random, out);
                }
            }
            Shape::Enum(variants) if depth < 12 && !variants.is_empty() => {
                let variant = random.below(variants.len());
                out.push(Felt252::from(variant));
                self.write(&variants[variant], depth + 1, draw, random, out);
            }
            Shape::Array(item) if depth < 12 => {
                let length = [0, 1, 1, 2, 2, 3, 4, 7][random.below(8)];
                out.push(Felt252::from(length));
                for _ in 0..length {
                    self.write(&item, depth + 1, draw, random, out);
                }
            }
            _ => out.push(Felt252::ZERO),
        }
    }
}

/// The parts of a tuple type.
fn split(inner: &str) -> Vec<String> {
    let (mut parts, mut depth, mut part) = (Vec::new(), 0usize, String::new());
    for c in inner.chars() {
        match c {
            '(' | '<' | '[' => depth += 1,
            ')' | '>' | ']' => depth = depth.saturating_sub(1),
            _ => {}
        }
        if c == ',' && depth == 0 {
            parts.push(std::mem::take(&mut part));
        } else {
            part.push(c);
        }
    }
    parts.push(part);
    parts.iter().map(|p| p.trim().to_owned()).filter(|p| !p.is_empty()).collect()
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    #[test]
    fn writes_values_as_the_abi_says() {
        let abi = Abi::read(&json!({ "abi": [
            { "type": "struct", "name": "a::P", "members": [
                { "name": "x", "type": "core::integer::u8" },
                { "name": "y", "type": "(core::bool, core::array::Span::<core::integer::u256>)" }] },
            { "type": "enum", "name": "core::option::Option::<a::P>", "variants": [
                { "name": "Some", "type": "a::P" }, { "name": "None", "type": "()" }] },
            { "type": "interface", "name": "I", "items": [
                { "type": "function", "name": "f", "inputs": [
                    { "name": "p", "type": "core::option::Option::<a::P>" }] }] },
        ] }));
        let (name, params) = abi.function(&selector("f")).expect("the function f");
        assert_eq!((name.as_str(), params[0].name.as_str()), ("f", "p"));
        assert_eq!(abi.simplest(&params[0].ty), vec![Felt252::ZERO; 4]);
        let draw = Draw {
            seed: 1,
            storage: true,
            answers: true,
            used: vec![],
            pool: std::sync::Arc::default(),
        };
        let mut random = Random(7);
        let mut variants = [0, 0];
        for _ in 0..200 {
            let value = abi.value(&params[0].ty, &draw, &mut random);
            if value[0] == Felt252::ONE {
                variants[1] += 1;
                assert_eq!(value.len(), 1);
            } else {
                variants[0] += 1;
                assert!(value[1] < Felt252::from(256) && value[2] < Felt252::from(2));
                assert_eq!(Felt252::from((value.len() - 4) / 2), value[3]);
            }
        }
        assert!(variants.iter().all(|&n| n > 50));
    }
}
