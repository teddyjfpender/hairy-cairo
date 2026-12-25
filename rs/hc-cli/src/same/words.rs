//! Names for the storage addresses and the entry points in a difference.
//!
//! The network knows both only by the hash of a name. The names can be in the ABI, in the debug
//! information or in the source, and a word from there counts only if its hash is the address or the
//! selector. For an entry of a map the runs say which map and which keys the address was made of.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::PathBuf;

use num_bigint::BigUint;
use serde_json::{Map, Value, json};

use super::class::Class;
use super::report::{list, text_of};
use crate::{fresh, words};

/// The words of both versions.
#[derive(Debug, Default)]
pub(super) struct Words(words::Words);

fn number(text: &str) -> Option<BigUint> {
    BigUint::parse_bytes(text.strip_prefix("0x")?.as_bytes(), 16)
}

impl Words {
    /// The words of both versions, and of their source files on this computer.
    pub(super) fn of(classes: [&Class; 2]) -> Self {
        let mut files: BTreeSet<PathBuf> = BTreeSet::new();
        for class in classes {
            files.extend(class.sources.iter().cloned());
            files.extend(fresh::sources(&class.path));
        }
        let labels = classes.into_iter().flat_map(Class::functions);
        Self(words::Words::of(classes.map(|class| &class.abi), labels, &files))
    }

    fn word(&self, hash: &str) -> Option<&str> {
        self.0.word(&number(hash)?)
    }

    /// The variable at an address. `place` says how a run made the address, if it is in a map.
    fn variable(&self, at: &str, place: &Value) -> Option<String> {
        let (mut name, offset) = if let Some(root) = place["root"].as_str() {
            let keys = list(&place["keys"]).map(|key| match self.word(text_of(key)) {
                Some(word) => format!("selector!(\"{word}\")"),
                None => text_of(key).to_owned(),
            });
            let keys = keys.collect::<Vec<_>>().join(", ");
            let offset = u32::try_from(number(text_of(&place["offset"]))?).ok()?;
            (format!("{}[{keys}]", self.word(root)?), offset)
        } else {
            let (name, offset) = self.0.variable(&number(at)?)?;
            (name.to_owned(), offset)
        };
        if offset > words::WIDTH {
            return None;
        }
        if offset != 0 {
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
    use crate::names;

    #[test]
    fn a_place_has_the_name_of_its_variable() {
        let text = "struct Storage { balances: Map<felt252, u8>, #[flat] total_2: u8 } // 2x";
        let labels = [text, "owner", "MINTER"].into_iter();
        let words = Words(words::Words::of([&Value::Null], labels, &BTreeSet::new()));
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
