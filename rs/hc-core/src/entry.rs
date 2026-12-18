//! Decode the deliberately restricted entry-cost JSON object. Parsing the
//! object as a generic JSON map would silently collapse duplicate keys.
use std::collections::BTreeMap;

fn trim(s: &str) -> &str {
    s.trim_matches([' ', '\n', '\r', '\t'])
}

fn decimal(s: &str) -> bool {
    !s.is_empty() && (s == "0" || !s.starts_with('0')) && s.bytes().all(|b| b.is_ascii_digit())
}

/// Read canonical decimal statement indices and nonnegative i32 costs.
/// Reject repeated indices, escaped keys and numeric aliases.
pub fn parse(input: &str) -> Result<BTreeMap<usize, i64>, String> {
    let object = trim(input)
        .strip_prefix('{')
        .and_then(|s| s.strip_suffix('}'))
        .ok_or("entry costs must be a JSON object")?;
    let mut out = BTreeMap::new();
    if trim(object).is_empty() {
        return Ok(out);
    }
    for pair in object.split(',') {
        let (key, value) = pair.split_once(':').ok_or("missing entry-cost pair")?;
        let index = trim(key)
            .strip_prefix('"')
            .and_then(|s| s.strip_suffix('"'))
            .ok_or("entry statement must be a quoted decimal index")?;
        let cost = trim(value);
        if !decimal(index) || !decimal(cost) {
            return Err("expected canonical decimal entry and cost".into());
        }
        let i = index.parse().map_err(|_| "entry index out of range")?;
        let n = cost.parse::<i32>().map_err(|_| "entry cost out of range")?;
        if out.insert(i, i64::from(n)).is_some() {
            return Err(format!("duplicate entry statement {i}"));
        }
    }
    Ok(out)
}

/// Numeric, ordered budget rows in a verifier-selected v2 cost table.
pub fn rows(costs: &BTreeMap<usize, i64>) -> serde_json::Value {
    serde_json::Value::Array(
        costs
            .iter()
            .map(|(statement, cost)| serde_json::json!({ "statement": statement, "cost": cost }))
            .collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_and_sparse() -> Result<(), String> {
        assert!(parse(" { } ")?.is_empty());
        assert_eq!(
            parse("{\n \"87\" : 10000, \"0\": 0\t}")?,
            BTreeMap::from([(0, 0), (87, 10000)])
        );
        Ok(())
    }

    #[test]
    fn reject_ambiguous_or_invalid_costs() {
        for bad in [
            "",
            "[]",
            "{,}",
            r#"{"0":1,}"#,
            r#"{"1":0,"1":1}"#,
            r#"{"01":1}"#,
            r#"{"\u0031":1}"#,
            r#"{"1":1.2}"#,
            r#"{"1":-0}"#,
            r#"{"0":1e2}"#,
            r#"{"0":01}"#,
            r#"{"0":2147483648}"#,
            r#"{"0":"1"}"#,
            r#"{"18446744073709551616":4}"#,
        ] {
            assert!(parse(bad).is_err(), "{bad}");
        }
    }
}
