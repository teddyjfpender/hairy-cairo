//! Names of structs and enums in a class without debug names, such as a release build.
//!
//! Sierra knows a struct or an enum by the hash of its name. The ABI has the names of many of them,
//! and names of the core library follow from their parts. A name counts only if its hash is there.

use std::collections::{BTreeSet, HashMap};

use hc_sierra::{GenericArg, SierraProgram, TypeId};
use num_bigint::BigUint;
use serde_json::Value;

use crate::names::selector;

/// The hash of a name as Sierra has it. It is the one of selectors.
fn hash(name: &str) -> Option<BigUint> {
    BigUint::parse_bytes(selector(name).trim_start_matches("0x").as_bytes(), 16)
}

/// All names of types in an ABI, also those inside of others.
fn mentioned(value: &Value, out: &mut BTreeSet<String>) {
    match value {
        Value::Array(rows) => rows.iter().for_each(|row| mentioned(row, out)),
        Value::Object(rows) => rows.values().for_each(|row| mentioned(row, out)),
        Value::String(text) => {
            let mut open = vec![];
            for (at, c) in text.char_indices() {
                match c {
                    '<' | '(' => open.push(at + 1),
                    '>' | ')' | ',' => {
                        if let Some(start) = open.pop() {
                            out.insert(text[start..at].trim().trim_start_matches('@').to_owned());
                        }
                        if c == ',' {
                            open.push(at + 1);
                        }
                    }
                    _ => {}
                }
            }
            out.insert(text.trim_start_matches('@').to_owned());
        }
        _ => {}
    }
}

struct Titles<'a> {
    kinds: HashMap<TypeId, &'a hc_sierra::LongId>,
    known: HashMap<BigUint, String>,
    done: HashMap<TypeId, Option<String>>,
}

impl Titles<'_> {
    fn of(&mut self, id: TypeId) -> Option<String> {
        if let Some(known) = self.done.get(&id) {
            return known.clone();
        }
        // A type can contain itself. Then its name has to come from the ABI.
        self.done.insert(id, None);
        let name = self.find(id);
        self.done.insert(id, name.clone());
        name
    }

    fn find(&mut self, id: TypeId) -> Option<String> {
        let long = *self.kinds.get(&id)?;
        let parts: Vec<Option<String>> = long
            .args
            .iter()
            .filter_map(|arg| match arg {
                GenericArg::Type(id) => Some(self.of(*id)),
                _ => None,
            })
            .collect();
        let part = |n: usize| parts.get(n).cloned().flatten();
        let Some(GenericArg::UserType(id)) = long.args.first() else {
            return Some(match (long.generic.as_str(), parts.len()) {
                ("Snapshot", 1) => format!("@{}", part(0)?),
                ("Array", 1) => format!("core::array::Array::<{}>", part(0)?),
                ("Box", 1) => format!("core::box::Box::<{}>", part(0)?),
                ("felt252", 0) => "core::felt252".into(),
                ("bytes31", 0) => "core::bytes_31::bytes31".into(),
                ("ContractAddress", 0) => {
                    "core::starknet::contract_address::ContractAddress".into()
                }
                ("ClassHash", 0) => "core::starknet::class_hash::ClassHash".into(),
                (name, 0) if name.trim_start_matches(['u', 'i']).parse::<u32>().is_ok() => {
                    format!("core::integer::{name}")
                }
                _ => return None,
            });
        };
        if hash("Tuple").as_ref() == Some(id) {
            let parts = parts.into_iter().collect::<Option<Vec<_>>>()?;
            let comma = if parts.len() == 1 { "," } else { "" };
            return Some(format!("({}{comma})", parts.join(", ")));
        }
        if let Some(name) = self.known.get(id) {
            return Some(name.clone());
        }
        let first = part(0);
        let element = first.as_deref().and_then(|name| {
            name.strip_prefix("@core::array::Array::<").and_then(|name| name.strip_suffix('>'))
        });
        let guesses = [
            element.map(|item| format!("core::array::Span::<{item}>")),
            first.as_ref().map(|item| format!("core::option::Option::<{item}>")),
            first.as_ref().map(|item| format!("core::panics::PanicResult::<{item}>")),
            first.zip(part(1)).map(|(a, b)| format!("core::result::Result::<{a}, {b}>")),
        ];
        guesses.into_iter().flatten().find(|name| hash(name).as_ref() == Some(id))
    }
}

/// The names that can be found, by the number of the type.
pub(super) fn of_types(program: &SierraProgram, abi: &Value) -> HashMap<u64, String> {
    let mut names: BTreeSet<String> =
        ["core::bool", "core::integer::u256", "core::panics::Panic", "core::byte_array::ByteArray"]
            .map(str::to_owned)
            .into();
    mentioned(abi, &mut names);
    // The state of a contract and of its components is in most signatures, but not in the ABI.
    let modules: BTreeSet<String> =
        names.iter().filter_map(|name| Some(name.strip_suffix("::Event")?.to_owned())).collect();
    for module in &modules {
        names.insert(format!("{module}::ContractState"));
        names.extend(
            modules.iter().map(|m| format!("{module}::ComponentState::<{m}::ContractState>")),
        );
    }
    let mut titles = Titles {
        kinds: program.types.iter().map(|t| (t.id, &t.long)).collect(),
        known: names.into_iter().filter_map(|name| Some((hash(&name)?, name))).collect(),
        done: HashMap::new(),
    };
    program.types.iter().filter_map(|t| Some((t.id.0, titles.of(t.id)?))).collect()
}

#[cfg(test)]
mod tests {
    use hc_sierra::{LongId, TypeDeclaration};
    use serde_json::json;

    use super::*;

    #[test]
    fn a_name_counts_only_with_its_hash() {
        let user = |name: &str| GenericArg::UserType(hash(name).expect("a hash"));
        let row = |id: u64, generic: &str, args: Vec<GenericArg>| TypeDeclaration {
            id: TypeId(id),
            long: LongId { generic: generic.into(), args },
            info: None,
        };
        let ty = |id: u64| GenericArg::Type(TypeId(id));
        let program = SierraProgram {
            types: vec![
                row(0, "u64", vec![]),
                row(1, "Struct", vec![user("a::P"), ty(0)]),
                row(2, "Struct", vec![user("Tuple"), ty(1)]),
                row(3, "Enum", vec![user("core::panics::PanicResult::<(a::P,)>"), ty(2)]),
                row(4, "Enum", vec![user("core::option::Option::<a::P>"), ty(1), ty(5)]),
                row(5, "Struct", vec![user("Tuple")]),
                row(6, "Struct", vec![user("a::Hidden"), ty(0)]),
                row(7, "Struct", vec![user("a::Loop"), ty(7)]),
            ],
            ..SierraProgram::default()
        };
        let abi = json!([{ "type": "function", "inputs": [{ "type": "(a::Q, core::array::Span::<a::P>)" }] }]);
        let names = of_types(&program, &abi);
        let of = |id: u64| names.get(&id).map(String::as_str);
        assert_eq!(of(1), Some("a::P"));
        assert_eq!(of(2), Some("(a::P,)"));
        assert_eq!(of(3), Some("core::panics::PanicResult::<(a::P,)>"));
        assert_eq!(of(4), Some("core::option::Option::<a::P>"));
        assert_eq!((of(5), of(6), of(7)), (Some("()"), None, None));
    }
}
