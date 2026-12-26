//! Names of entry points.
//!
//! The network knows an entry point by its selector, which is a hash of its name. A class file can
//! call it anything. So a name counts only if its hash is the selector.

use std::collections::BTreeMap;

use num_bigint::BigUint;
use serde_json::Value;
use sha3::{Digest, Keccak256};

/// The selector of a name, in the form of [`normal`].
pub(crate) fn selector(name: &str) -> String {
    let mut hash: [u8; 32] = Keccak256::digest(name.as_bytes()).into();
    hash[0] &= 3;
    normal(&BigUint::from_bytes_be(&hash).to_str_radix(16))
}

/// A hexadecimal number without zeros in front.
pub(crate) fn normal(text: &str) -> String {
    let digits = text.trim_start_matches("0x").trim_start_matches('0').to_lowercase();
    format!("0x{}", if digits.is_empty() { "0" } else { &digits })
}

/// Whether the network takes `name` to this selector. The names of the default entry points have no
/// hash: their selector is 0.
pub(crate) fn fits(name: &str, wanted: &str) -> bool {
    let default = ["__default__", "__l1_default__"].contains(&name);
    let wanted = normal(wanted);
    if default { wanted == "0x0" } else { selector(name) == wanted }
}

/// The name of an entry point from the debug information, if its hash is the selector. The compiler
/// calls the function `Contract::__wrapper__Impl__name`.
pub(crate) fn from_debug(function: &str, wanted: &str) -> Option<String> {
    let path = function.split("::<").next().unwrap_or(function);
    let name = path.rsplit("::").next().unwrap_or(path);
    let after = name.match_indices("__").map(|(at, _)| &name[at + 2..]);
    // A name can start with underscores itself, as `__execute__` does.
    let inside = name.match_indices("__").map(|(at, _)| &name[at..]);
    std::iter::once(name).chain(after).chain(inside).find(|n| fits(n, wanted)).map(str::to_owned)
}

/// The name that the debug information claims for an entry point, if its hash is another selector.
pub(crate) fn false_name(function: &str, wanted: &str) -> Option<String> {
    if from_debug(function, wanted).is_some() {
        return None;
    }
    let path = function.split("::<").next().unwrap_or(function);
    let name = path.rsplit("::").next().unwrap_or(path);
    // The compiler puts __wrapper__Impl__ before the name.
    Some(name.rsplit("__").find(|part| !part.is_empty()).unwrap_or(name).to_owned())
}

/// The name of a function without its generic arguments.
pub(crate) fn plain(name: &str) -> String {
    let (mut out, mut depth) = (String::new(), 0usize);
    for c in name.chars() {
        match c {
            '<' => depth += 1,
            '>' => depth = depth.saturating_sub(1),
            c if depth == 0 => out.push(c),
            _ => {}
        }
    }
    out.replace("::::", "::").trim_end_matches("::").to_owned()
}

/// The names of entry points in an ABI, by selector.
pub(crate) fn interface(abi: &Value) -> BTreeMap<String, String> {
    let mut names = BTreeMap::new();
    collect(abi, &mut names);
    names
}

fn collect(items: &Value, names: &mut BTreeMap<String, String>) {
    for item in items.as_array().into_iter().flatten() {
        match (item["type"].as_str(), item["name"].as_str()) {
            (Some("interface"), _) => collect(&item["items"], names),
            (Some("function" | "constructor" | "l1_handler"), Some(name)) => {
                names.insert(selector(name), name.to_owned());
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn function_names_lose_their_generic_arguments() {
        assert_eq!(plain("a::b::<c::D, e::<f>>::g"), "a::b::g");
        assert_eq!(plain("a::Vault::__wrapper__Impl__get::<x>"), "a::Vault::__wrapper__Impl__get");
    }

    /// The selector of `transfer` that all token contracts share.
    const TRANSFER: &str = "0x83afd3f4caedc6eebf44246fe54e38c95e3179a5ec9ea81740eca5b482d12e";

    #[test]
    fn names_have_the_selectors_of_starknet() {
        assert_eq!(selector("transfer"), TRANSFER);
        assert_eq!(normal("0x00aB"), "0xab");
        assert!(fits("transfer", &TRANSFER.replace("0x", "0x00")));
        assert!(fits("__default__", "0x0") && !fits("__default__", TRANSFER));
    }

    #[test]
    fn an_interface_has_the_names_of_its_items() {
        let item = |kind: &str, name: &str| serde_json::json!({ "type": kind, "name": name });
        let abi = serde_json::json!([{ "type": "interface", "name": "I",
            "items": [item("function", "get")] }, item("constructor", "constructor"),
            item("struct", "S")]);
        let names: Vec<String> = interface(&abi).into_values().collect();
        assert!(names.len() == 2 && names.contains(&"get".into()));
    }

    #[test]
    fn a_name_counts_only_with_its_selector() {
        let known = |function: &str, name: &str| from_debug(function, &selector(name));
        assert_eq!(known("a::V::__wrapper__Impl__get::<x>", "get").as_deref(), Some("get"));
        assert_eq!(known("a::V::transfer", "transfer").as_deref(), Some("transfer"));
        for name in ["__execute__", "a__b"] {
            let function = format!("a::V::__wrapper__Impl__{name}");
            assert_eq!(known(&function, name).as_deref(), Some(name));
        }
        let lie = "a::V::__wrapper__Impl__get_version";
        assert_eq!(known(lie, "drain"), None);
        assert_eq!(false_name(lie, &selector("drain")).as_deref(), Some("get_version"));
        assert_eq!(false_name(lie, &selector("get_version")), None);
    }
}
