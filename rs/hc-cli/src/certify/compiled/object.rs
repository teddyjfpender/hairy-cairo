//! Read external CASM without resolving duplicate object keys by input order.
//!
//! Check each decoded key before inserting it, including in arrays of entry points.
//! Keep `serde_json`'s parsing, recursion limit and check for trailing data.

use std::fmt::{self, Write};

use serde::de::{DeserializeSeed, Deserializer, Error, MapAccess, SeqAccess, Visitor};
use serde_json::{Map, Value};

pub(in crate::certify) fn parse(bytes: &[u8]) -> serde_json::Result<Value> {
    let mut reader = serde_json::Deserializer::from_slice(bytes);
    let value = At(&mut String::new()).deserialize(&mut reader)?;
    reader.end()?;
    Ok(value)
}

/// Keep the field path for diagnostics, reusing the string as we return up the tree.
struct At<'a>(&'a mut String);

impl<'de> DeserializeSeed<'de> for At<'_> {
    type Value = Value;

    fn deserialize<D: Deserializer<'de>>(self, reader: D) -> Result<Value, D::Error> {
        reader.deserialize_any(self)
    }
}

impl<'de> Visitor<'de> for At<'_> {
    type Value = Value;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("JSON with unique object keys")
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Value, A::Error> {
        let mut fields = Map::new();
        let start = self.0.len();
        while let Some(key) = map.next_key::<String>()? {
            if !key.is_empty() && key.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_') {
                if start != 0 {
                    self.0.push('.');
                }
                self.0.push_str(&key);
            } else {
                let _ = write!(self.0, "[{key:?}]");
            }
            if fields.contains_key(&key) {
                return Err(A::Error::custom(format!("duplicate JSON key at {}", self.0)));
            }
            fields.insert(key, map.next_value_seed(At(self.0))?);
            self.0.truncate(start);
        }
        Ok(Value::Object(fields))
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Value, A::Error> {
        let mut items = Vec::new();
        let start = self.0.len();
        loop {
            let _ = write!(self.0, "[{}]", items.len());
            let item = seq.next_element_seed(At(self.0))?;
            self.0.truncate(start);
            let Some(value) = item else { break };
            items.push(value);
        }
        Ok(Value::Array(items))
    }

    fn visit_bool<E>(self, value: bool) -> Result<Value, E> {
        Ok(value.into())
    }
    fn visit_i64<E>(self, value: i64) -> Result<Value, E> {
        // Positive integers arrive via visit_u64. With arbitrary_precision enabled
        // serde_json delivers -0 here instead of via visit_f64. Preserve the sign
        // so that a signed token cannot become an unsigned entry point offset.
        if value == 0 {
            return Ok(Value::from(-0.0));
        }
        Ok(value.into())
    }
    fn visit_u64<E>(self, value: u64) -> Result<Value, E> {
        Ok(value.into())
    }
    fn visit_f64<E>(self, value: f64) -> Result<Value, E> {
        Ok(value.into())
    }
    fn visit_str<E>(self, value: &str) -> Result<Value, E> {
        Ok(value.into())
    }
    fn visit_unit<E>(self) -> Result<Value, E> {
        Ok(Value::Null)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reject_repeated_decoded_keys_at_any_depth() {
        for (text, path) in [
            (r#"{"bytecode":[],"bytecode":[]}"#, "bytecode"),
            (
                r#"{"entry_points_by_type":{"EXTERNAL":[{"offset":0,"o\u0066fset":1}]}}"#,
                "entry_points_by_type.EXTERNAL[0].offset",
            ),
            (r#"{"hints":[[0,{"x":1,"x":2}]]}"#, "hints[0][1].x"),
        ] {
            let error = parse(text.as_bytes()).unwrap_err().to_string();
            assert!(error.contains(&format!("duplicate JSON key at {path}")), "{error}");
        }
    }

    #[test]
    fn offsets_only_accept_unsigned_integer_tokens() {
        for text in ["-0", "0.0", "0e0", "-1", "18446744073709551616"] {
            assert!(parse(text.as_bytes()).unwrap().as_u64().is_none(), "{text}");
        }
        assert_eq!(parse(b"0").unwrap().as_u64(), Some(0));
    }

    #[test]
    fn distinct_objects_may_use_the_same_names() {
        let text = br#"{"a":[{"x":1},{"x":null}],"hints":[false,-1,"ok"]}"#;
        assert_eq!(parse(text).unwrap(), serde_json::from_slice::<Value>(text).unwrap());
        assert!(parse(b"{} {}").is_err());
    }
}
