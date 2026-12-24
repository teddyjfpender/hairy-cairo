//! The hash by which Starknet knows a Sierra class.
//!
//! The hash covers the program, the entry points and the text of the ABI. A class from the network has
//! this text. A class file from Scarb has the ABI as JSON, and the tool that declares the class writes
//! the text. This module writes it as `sncast` does, in the form of Python's `json.dumps`. The
//! official Cairo libraries do not compute this hash.

use std::fmt;

use anyhow::{Context, Result, bail};
use cairo_lang_starknet_classes::keccak::starknet_keccak;
use cairo_vm::Felt252;
use serde::de::{Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};
use serde_json::Value;
use starknet_types_core::hash::{Poseidon, StarkHash};

/// The version of the only form of a Sierra class.
const VERSION: &str = "CONTRACT_CLASS_V0.1.0";

/// JSON whose objects keep the order of the file.
enum Ordered {
    Object(Vec<(String, Ordered)>),
    List(Vec<Ordered>),
    Other(Value),
}

impl<'de> Deserialize<'de> for Ordered {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Any;
        impl<'de> Visitor<'de> for Any {
            type Value = Ordered;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("JSON without fractions")
            }
            fn visit_bool<E>(self, value: bool) -> Result<Ordered, E> {
                Ok(Ordered::Other(value.into()))
            }
            fn visit_i64<E>(self, value: i64) -> Result<Ordered, E> {
                Ok(Ordered::Other(value.into()))
            }
            fn visit_u64<E>(self, value: u64) -> Result<Ordered, E> {
                Ok(Ordered::Other(value.into()))
            }
            fn visit_str<E>(self, value: &str) -> Result<Ordered, E> {
                Ok(Ordered::Other(value.into()))
            }
            fn visit_unit<E>(self) -> Result<Ordered, E> {
                Ok(Ordered::Other(Value::Null))
            }
            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Ordered, A::Error> {
                let mut items = Vec::new();
                while let Some(item) = seq.next_element()? {
                    items.push(item);
                }
                Ok(Ordered::List(items))
            }
            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Ordered, A::Error> {
                let mut members = Vec::new();
                while let Some(member) = map.next_entry()? {
                    members.push(member);
                }
                Ok(Ordered::Object(members))
            }
        }
        deserializer.deserialize_any(Any)
    }
}

impl Ordered {
    /// As `json.dumps` of Python writes it.
    fn write(&self, out: &mut String) {
        match self {
            Self::Object(members) => {
                out.push('{');
                for (i, (name, value)) in members.iter().enumerate() {
                    out.push_str(if i == 0 { "" } else { ", " });
                    quote(name, out);
                    out.push_str(": ");
                    value.write(out);
                }
                out.push('}');
            }
            Self::List(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    out.push_str(if i == 0 { "" } else { ", " });
                    item.write(out);
                }
                out.push(']');
            }
            Self::Other(Value::String(text)) => quote(text, out),
            Self::Other(value) => out.push_str(&value.to_string()),
        }
    }
}

/// A JSON string in ASCII.
fn quote(text: &str, out: &mut String) {
    use fmt::Write;
    for c in Value::from(text).to_string().chars() {
        if c.is_ascii() {
            out.push(c);
        } else {
            for unit in c.encode_utf16(&mut [0; 2]) {
                let _ = write!(out, "\\u{unit:04x}");
            }
        }
    }
}

#[derive(serde::Deserialize)]
struct Class {
    sierra_program: Vec<String>,
    contract_class_version: String,
    entry_points_by_type: Points,
    #[serde(default)]
    abi: Option<Ordered>,
}

#[derive(serde::Deserialize)]
struct Points {
    #[serde(rename = "EXTERNAL")]
    external: Vec<Point>,
    #[serde(rename = "L1_HANDLER")]
    l1_handler: Vec<Point>,
    #[serde(rename = "CONSTRUCTOR")]
    constructor: Vec<Point>,
}

#[derive(serde::Deserialize)]
struct Point {
    selector: String,
    function_idx: u64,
}

fn felt(text: &str) -> Result<Felt252> {
    Felt252::from_hex(text).with_context(|| format!("{text} is not a number in the class"))
}

fn points(list: &[Point]) -> Result<Felt252> {
    let mut felts = Vec::new();
    for point in list {
        felts.extend([felt(&point.selector)?, point.function_idx.into()]);
    }
    Ok(Poseidon::hash_array(&felts))
}

/// The hash of a class file from Scarb or from the network. A class without an ABI has none, because
/// the text of its ABI is not known.
pub fn class_hash(source: &[u8]) -> Result<Option<Felt252>> {
    let class: Class = serde_json::from_slice(source).context("not a Sierra contract class")?;
    if format!("CONTRACT_CLASS_V{}", class.contract_class_version) != VERSION {
        bail!("contract class version {} is not known", class.contract_class_version);
    }
    let abi = match class.abi {
        None | Some(Ordered::Other(Value::Null)) => return Ok(None),
        // The network has the text itself.
        Some(Ordered::Other(Value::String(text))) => text,
        Some(value) => {
            let mut text = String::new();
            value.write(&mut text);
            text
        }
    };
    let program = class.sierra_program.iter().map(|word| felt(word)).collect::<Result<Vec<_>>>()?;
    let table = &class.entry_points_by_type;
    Ok(Some(Poseidon::hash_array(&[
        Felt252::from_bytes_be_slice(VERSION.as_bytes()),
        points(&table.external)?,
        points(&table.l1_handler)?,
        points(&table.constructor)?,
        Felt252::from(starknet_keccak(abi.as_bytes())),
        Poseidon::hash_array(&program),
    ])))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_has_the_form_that_is_hashed() {
        let text = r#"[ {"type":"function","name":"a\"é",
            "inputs":[],"b":null,"a":[1,true]} ,{}]"#;
        let value: Ordered = serde_json::from_str(text).expect("JSON");
        let mut out = String::new();
        value.write(&mut out);
        let expected = r#"[{"type": "function", "name": "a\"\u00e9", "inputs": [], "b": null, "a": [1, true]}, {}]"#;
        assert_eq!(out, expected);
    }

    #[test]
    fn the_abi_counts_as_text() {
        let class = |abi: &str| {
            let text = format!(
                r#"{{"sierra_program":["0x1","0x2"],"contract_class_version":"0.1.0","abi":{abi},
                "entry_points_by_type":{{"EXTERNAL":[{{"selector":"0x3","function_idx":0}}],
                "L1_HANDLER":[],"CONSTRUCTOR":[]}}}}"#
            );
            class_hash(text.as_bytes()).expect("a class")
        };
        assert_eq!(class("null"), None);
        assert_eq!(class(r#"[{"b":1,"a":2}]"#), class(r#""[{\"b\": 1, \"a\": 2}]""#));
        assert_ne!(class(r#"[{"b":1,"a":2}]"#), class(r#"[{"a":2,"b":1}]"#));
    }
}
