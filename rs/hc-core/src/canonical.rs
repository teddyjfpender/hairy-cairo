//! Canonical JSON (docs/spec/04-certificates.md §4.1, principle 3).
//!
//! UTF-8, object keys sorted by byte order, no insignificant whitespace. Two producers that agree
//! on content therefore agree on bytes, which is how certificates from `hs/` and `rs/` are
//! compared. Floats are rejected rather than printed in some implementation-defined way.

use std::fmt::Write as _;

use serde_json::Value;

/// Why a value has no canonical encoding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CanonicalError {
    /// A float (or an integer outside `i64`/`u64`) appears at the given JSON pointer.
    NotAnInteger(String),
    /// A `null` appears at the given JSON pointer.
    Null(String),
}

impl std::fmt::Display for CanonicalError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NotAnInteger(at) => write!(f, "non-integer number at {at:?}"),
            Self::Null(at) => write!(f, "null at {at:?}"),
        }
    }
}

impl std::error::Error for CanonicalError {}

/// The canonical encoding of `value`, without a trailing newline.
pub fn to_canonical(value: &Value) -> Result<String, CanonicalError> {
    let mut out = String::new();
    write_value(value, "", &mut out)?;
    Ok(out)
}

fn write_value(value: &Value, at: &str, out: &mut String) -> Result<(), CanonicalError> {
    match value {
        Value::Null => return Err(CanonicalError::Null(at.to_owned())),
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                let _ = write!(out, "{i}");
            } else if let Some(u) = n.as_u64() {
                let _ = write!(out, "{u}");
            } else {
                return Err(CanonicalError::NotAnInteger(at.to_owned()));
            }
        }
        Value::String(s) => out.push_str(&Value::String(s.clone()).to_string()),
        Value::Array(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_value(item, &format!("{at}/{i}"), out)?;
            }
            out.push(']');
        }
        Value::Object(map) => {
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            out.push('{');
            for (i, key) in keys.into_iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str(&Value::String(key.clone()).to_string());
                out.push(':');
                write_value(&map[key], &format!("{at}/{key}"), out)?;
            }
            out.push('}');
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::{CanonicalError, to_canonical};

    #[test]
    fn sorts_keys_and_drops_whitespace() {
        let value = json!({ "b": [1, -2, { "z": true, "a": "x" }], "a": "\"q\"" });
        assert_eq!(to_canonical(&value).unwrap(), r#"{"a":"\"q\"","b":[1,-2,{"a":"x","z":true}]}"#);
    }

    #[test]
    fn rejects_floats_and_nulls() {
        assert_eq!(
            to_canonical(&json!({ "a": 1.5 })),
            Err(CanonicalError::NotAnInteger("/a".into()))
        );
        assert_eq!(to_canonical(&json!([null])), Err(CanonicalError::Null("/0".into())));
    }
}
