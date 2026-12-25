//! Names for the storage addresses and the entry points in a difference.
//!
//! The network knows both only by the hash of a name. The names can be in the ABI, in the debug
//! information or in the source, and a word from there counts only if its hash is the address or the
//! selector. For an entry of a map the runs say which map and which keys the address was made of.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::PathBuf;

use num_bigint::BigUint;
use serde_json::{Map, Value, json};

use super::class::Class;
use super::report::{list, text_of};
use crate::{fresh, names};

/// The largest distance between the first felt of a value in storage and another one.
const WIDTH: u32 = 255;

/// Words by their hash.
#[derive(Debug, Default)]
pub(super) struct Words(BTreeMap<BigUint, String>);

fn number(text: &str) -> Option<BigUint> {
    BigUint::parse_bytes(text.strip_prefix("0x")?.as_bytes(), 16)
}

/// The identifiers in a text.
fn identifiers(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .filter(|word| word.starts_with(|c: char| !c.is_ascii_digit()) && word.len() < 256)
}

fn named<'a>(value: &'a Value, out: &mut BTreeSet<&'a str>) {
    match value {
        Value::Array(rows) => rows.iter().for_each(|row| named(row, out)),
        Value::Object(row) => {
            out.extend(row.get("name").and_then(Value::as_str).into_iter().flat_map(identifiers));
            row.values().for_each(|part| named(part, out));
        }
        _ => {}
    }
}

impl Words {
    fn new<'a>(words: impl IntoIterator<Item = &'a str>) -> Self {
        let hash = |word: &str| Some((number(&names::selector(word))?, word.to_owned()));
        Self(words.into_iter().filter_map(hash).collect())
    }

    /// The words of both versions, and of their source files on this computer.
    pub(super) fn of(classes: [&Class; 2]) -> Self {
        let mut files: BTreeSet<PathBuf> = BTreeSet::new();
        let mut words = BTreeSet::new();
        for class in classes {
            files.extend(class.sources.iter().cloned());
            files.extend(fresh::sources(&class.path));
            named(&class.abi, &mut words);
            words.extend(class.functions().flat_map(identifiers));
        }
        let texts: Vec<String> =
            files.iter().filter_map(|file| std::fs::read_to_string(file).ok()).collect();
        words.extend(texts.iter().flat_map(|text| identifiers(text)));
        Self::new(words)
    }

    fn word(&self, hash: &str) -> Option<&str> {
        self.0.get(&number(hash)?).map(String::as_str)
    }

    /// The variable at an address. `place` says how a run made the address, if it is in a map.
    fn variable(&self, at: &str, place: &Value) -> Option<String> {
        let (mut name, offset) = if let Some(root) = place["root"].as_str() {
            let keys = list(&place["keys"]).map(|key| match self.word(text_of(key)) {
                Some(word) => format!("selector!(\"{word}\")"),
                None => text_of(key).to_owned(),
            });
            let keys = keys.collect::<Vec<_>>().join(", ");
            (format!("{}[{keys}]", self.word(root)?), number(text_of(&place["offset"]))?)
        } else {
            let at = number(at)?;
            let (base, name) = self.0.range(..=&at).next_back()?;
            (name.clone(), at - base)
        };
        if offset > BigUint::from(WIDTH) {
            return None;
        }
        if offset != BigUint::ZERO {
            let _ = write!(name, " + {offset}");
        }
        Some(name)
    }

    /// The names of all addresses and selectors in a difference.
    pub(super) fn names(&self, difference: &Value) -> Value {
        let mut out = Map::new();
        let runs = [&difference["input"], &difference["old"], &difference["new"]];
        let first = [&difference["first"]["old"], &difference["first"]["new"]];
        for pair in runs.into_iter().chain(first).flat_map(|part| list(&part["storage"])) {
            let at = text_of(&pair[0]);
            if let Some(name) = self.variable(at, &difference["places"][at]) {
                out.insert(at.to_owned(), json!(name));
            }
        }
        let effects = runs.into_iter().flat_map(|part| list(&part["effects"]));
        let before = list(&difference["input"]["calls"]).flat_map(|call| list(&call["answers"]));
        for call in list(&difference["input"]["answers"]).chain(before).chain(effects).chain(first)
        {
            if let Some(selector) = call["selector"].as_str()
                && let Some(name) = self.word(selector)
            {
                out.insert(selector.to_owned(), json!(name));
            }
        }
        Value::Object(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_word_with_the_right_hash_is_a_name() {
        let abi =
            json!([{ "type": "struct", "name": "a::Entry", "members": [{ "name": "owner" }] }]);
        let mut words = BTreeSet::new();
        named(&abi, &mut words);
        assert_eq!(words, BTreeSet::from(["", "Entry", "a", "owner"].map(|w| w)).split_off("A"));
        let text = "struct Storage { balances: Map<felt252, u8>, #[flat] total_2: u8 } // 2x";
        let words = Words::new(identifiers(text).chain(["owner", "MINTER"]));
        let hash = names::selector;
        let after = |name: &str, n: u32| format!("{:#x}", number(&hash(name)).expect("a hash") + n);
        let direct = |at: &str| words.variable(at, &Value::Null);
        assert_eq!(direct(&hash("total_2")), Some("total_2".into()));
        assert_eq!(direct(&after("owner", 3)), Some("owner + 3".into()));
        assert_eq!(
            (direct(&after("owner", 256)), direct(&hash("supply")), direct("0x5")),
            (None, None, None)
        );
        let place =
            json!({ "root": hash("balances"), "keys": [hash("MINTER"), "0x7"], "offset": "0x0" });
        assert_eq!(
            words.variable("0x99", &place),
            Some("balances[selector!(\"MINTER\"), 0x7]".into())
        );
        let asked = json!({ "calls": [{ "answers": [{ "selector": hash("owner") }] }] });
        assert_eq!(words.names(&json!({ "input": asked }))[hash("owner")], "owner");
        // An address of a map without a name has none, even next to the hash of a word.
        let place = json!({ "root": "0x1", "keys": ["0x7"], "offset": "0x0" });
        assert_eq!(words.variable(&hash("owner"), &place), None);
    }
}
