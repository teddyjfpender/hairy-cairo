//! Compare a compiled class from elsewhere with the code that the checks accepted.
//!
//! The network runs a compiled class. A claim about the CASM that `hc` made covers such a file only if
//! both have the same words, and if each selector starts the same function with the same builtins.

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, ensure};
use hc_core::sha256_hex;
use num_bigint::BigInt;
use num_traits::Zero;
use serde_json::{Value, json};

use super::checks::{Check, Status};
use super::unit::{CASM, Unit};
use crate::class::ENTRY_KINDS;
use crate::problem::{Code, Problem};

pub(super) const ID: &str = "compiled-class";

/// Sierra types of the builtins with their names in a compiled class.
const BUILTINS: [(&str, &str); 9] = [
    ("Pedersen", "pedersen"),
    ("RangeCheck", "range_check"),
    ("Bitwise", "bitwise"),
    ("EcOp", "ec_op"),
    ("Poseidon", "poseidon"),
    ("SegmentArena", "segment_arena"),
    ("RangeCheck96", "range_check96"),
    ("AddMod", "add_mod"),
    ("MulMod", "mul_mod"),
];

fn prime() -> BigInt {
    (BigInt::from(1) << 251) + (BigInt::from(17) << 192) + 1
}

/// The checked compiler artifact contains signed decimal immediates. Its encoding
/// of -1, for example, corresponds to a field word of p - 1 in a compiled class.
fn internal(value: &Value) -> Option<BigInt> {
    let number: BigInt = value.as_str()?.parse().ok()?;
    let rest = number % prime();
    Some(if rest < BigInt::zero() { rest + prime() } else { rest })
}

/// Class fields use unsigned 0x strings. Check the digits before parsing because
/// `BigInt` also permits a sign and underscores. Leading zeroes do not affect the value.
fn hexadecimal(text: &str) -> Option<BigInt> {
    let hex = text.strip_prefix("0x")?;
    if hex.is_empty() || !hex.bytes().all(|c| c.is_ascii_hexdigit()) {
        return None;
    }
    let digits = hex.trim_start_matches('0');
    if digits.is_empty() {
        return Some(BigInt::zero());
    }
    // Neither the prime nor a field word has more than 252 significant bits.
    if digits.len() > 63 {
        return None;
    }
    BigInt::parse_bytes(digits.as_bytes(), 16)
}

pub(super) fn field(text: &str) -> Option<BigInt> {
    hexadecimal(text).filter(|n| n < &prime())
}

fn supplied(class: &Value) -> Result<Vec<BigInt>> {
    ensure!(
        class["prime"].as_str().and_then(hexadecimal) == Some(prime()),
        "expected prime {:#x}",
        prime()
    );
    let words = class["bytecode"].as_array().context("no bytecode")?;
    words
        .iter()
        .enumerate()
        .map(|(i, value)| {
            value.as_str().and_then(field).with_context(|| {
                format!("bytecode[{i}] must be a 0x hexadecimal string below the field prime")
            })
        })
        .collect()
}

/// Kind, selector, first word and builtins of an entry point.
type Point = (&'static str, String, u64, Vec<String>);

/// A matching set of points is meaningful only if each selector occurs once per kind.
/// Check both inputs before collecting rows, including aliases with leading zeros.
fn unique(
    seen: &mut BTreeSet<(&'static str, String)>,
    kind: &'static str,
    selector: &str,
) -> Result<String> {
    let number =
        field(selector).context("expected a 0x hexadecimal selector below the field prime")?;
    let key = format!("{number:#x}");
    ensure!(seen.insert((kind, key.clone())), "repeated {kind} selector {key}");
    Ok(key)
}

fn given(class: &Value) -> Result<BTreeSet<Point>> {
    let mut rows = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let table =
        class["entry_points_by_type"].as_object().context("missing entry_points_by_type")?;
    for name in table.keys() {
        ensure!(
            ENTRY_KINDS.iter().any(|(key, _)| name == key),
            "unknown entry_points_by_type key {name:?}"
        );
    }
    for (key, kind) in ENTRY_KINDS {
        let entries = table
            .get(key)
            .and_then(Value::as_array)
            .with_context(|| format!("expected a list at entry_points_by_type.{key}"))?;
        for (i, point) in entries.iter().enumerate() {
            let at = format!("entry_points_by_type.{key}[{i}]");
            let selector =
                point["selector"].as_str().with_context(|| format!("missing {at}.selector"))?;
            let selector =
                unique(&mut seen, kind, selector).with_context(|| format!("{at}.selector"))?;
            let offset =
                point["offset"].as_u64().with_context(|| format!("invalid {at}.offset"))?;
            let builtins =
                point["builtins"].as_array().with_context(|| format!("missing {at}.builtins"))?;
            let builtins = builtins.iter().map(|name| name.as_str().map(str::to_owned));
            let builtins = builtins
                .collect::<Option<_>>()
                .with_context(|| format!("invalid {at}.builtins"))?;
            rows.insert((kind, selector, offset, builtins));
        }
    }
    Ok(rows)
}

/// The same list from the program and the code that the checks accepted.
fn certified(unit: &Unit) -> Result<BTreeSet<Point>> {
    let mut seen = BTreeSet::new();
    let point = |entry: &super::unit::Entry| {
        let function = unit.program.functions.get(entry.function).context("missing function")?;
        let start = unit.starts.get(entry.function).context("missing code")?;
        let builtin = |ty: &hc_sierra::TypeId| {
            let name = &unit.program.types.iter().find(|row| row.id == *ty)?.long.generic;
            BUILTINS.iter().find(|(sierra, _)| sierra == name).map(|(_, casm)| (*casm).to_owned())
        };
        let builtins = function.param_types.iter().filter_map(builtin).collect();
        Ok((
            entry.kind,
            unique(&mut seen, entry.kind, &entry.selector)?,
            u64::try_from(*start)?,
            builtins,
        ))
    };
    unit.entries.iter().map(point).collect()
}

/// What differs first, or nothing.
fn difference(unit: &Unit, class: &Value) -> Result<Option<String>> {
    let own: Value = serde_json::from_slice(unit.bytes(CASM).context("missing CASM")?)?;
    let own = own["bytecode"]
        .as_array()
        .context("missing certified bytecode")?
        .iter()
        .map(internal)
        .collect::<Option<Vec<_>>>()
        .context("invalid certified bytecode")?;
    let other = supplied(class)?;
    let first = own.iter().zip(&other).position(|(a, b)| a != b);
    if let Some(at) = first {
        return Ok(Some(format!(
            "word {at} of the bytecode is {:#x}, and the certified code has {:#x}",
            other[at], own[at]
        )));
    }
    if own.len() != other.len() {
        let (own, other) = (own.len(), other.len());
        return Ok(Some(format!("it has {other} words, and the certified code has {own}")));
    }
    let (other, own) = (given(class)?, certified(unit)?);
    let show = |(kind, selector, start, builtins): &Point| {
        format!("{kind} {selector} at word {start} with builtins [{}]", builtins.join(", "))
    };
    if let Some(row) = other.difference(&own).next() {
        return Ok(Some(format!("the certified code does not have the entry point {}", show(row))));
    }
    Ok(own.difference(&other).next().map(|row| format!("it lacks the entry point {}", show(row))))
}

/// The answer has no claim of its own. It says whether the claims also fit this file.
fn image_difference(actual: &Value, expected: &Value) -> Option<String> {
    let mut public = actual.clone();
    // Historical rendering. No interpreter in this profile evaluates Python.
    if let Some(map) = public.as_object_mut() {
        map.remove("pythonic_hints");
    }
    if public == *expected {
        return None;
    }
    let field = ["hints", "bytecode_segment_lengths", "compiler_version", "entry_points_by_type"]
        .into_iter()
        .find(|k| public[*k] != expected[*k])
        .unwrap_or("compiled class");
    Some(format!("{field} differs from the freshly compiled metered class"))
}

/// A whole-call comparison requires the exact image the runner sees. This
/// check is independent of the ordinary proof about all possible hints.
fn compare_image(unit: &Unit, supplied: &Value) -> Result<Option<String>> {
    let stock = unit.path("metered-stock.json");
    let output = crate::process::output(
        Command::new(crate::oracle())
            .arg("class-casm")
            .arg(unit.path(super::unit::CLASS))
            .arg("-o")
            .arg(&stock),
    )?;
    ensure!(output.status.success(), "could not reproduce the metered class with hc-oracle");
    let expected = crate::unique_json::parse(&std::fs::read(stock)?)?;
    Ok(image_difference(supplied, &expected))
}

/// Compare the exact compiled file read here. Publish only the checks that ran.
pub(super) fn check(unit: &Unit, path: &Path, full: bool) -> Result<Check> {
    let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    let check = Check::new(ID, &[]);
    let class = crate::unique_json::parse(&bytes).map_err(anyhow::Error::from);
    let found = class.and_then(|class| Ok((difference(unit, &class)?, class)));
    let (mut found, class) = found.map_err(|error| {
        let reason = format!("{} is not a compiled class: {error:#}", path.display());
        Problem::new(Code::Usage, reason, "give a *.compiled_contract_class.json to --casm")
    })?;
    if full && found.is_none() {
        found = compare_image(unit, &class)?;
    }
    if let Some(why) = found {
        let why = format!("{} is not the certified code: {why}", path.display());
        return Ok(check.says(Status::Refused, why));
    }
    if full {
        let receipt = json!({
            "evidence": "compared", "file": path, "file_sha256": sha256_hex(&bytes),
            "equal": ["bytecode", "entry points", "hints", "segment lengths", "compiler version"],
            "not_compared": ["pythonic_hints"],
        });
        let reason = format!(
            "{} matches the metered image including structured hints and segment lengths. Python hints are never executed.",
            path.display()
        );
        return Ok(Check { reason: Some(reason), ..check.accepts(None, receipt) });
    }
    let receipt = json!({
        "evidence": "compared", "file": path, "file_sha256": sha256_hex(&bytes),
        "equal": ["bytecode", "entry points"], "not_compared": ["hints", "segment lengths"],
    });
    let reason = format!(
        "{} has the certified bytecode and entry points. Its hints were not compared, and the claim \
         holds for any hints.",
        path.display()
    );
    Ok(Check { reason: Some(reason), ..check.accepts(None, receipt) })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn whole_calls_bind_the_executable_image() {
        let expected = json!({"hints": [[0,[]]], "bytecode_segment_lengths": [2,3],
                              "compiler_version":"2.22.0","entry_points_by_type":{"EXTERNAL":[]}});
        let mut written = expected.clone();
        written["pythonic_hints"] = json!([]);
        assert!(image_difference(&written, &expected).is_none());
        for (field, value) in [
            ("hints", json!([])),
            ("bytecode_segment_lengths", json!([3, 2])),
            ("compiler_version", json!("2.21.0")),
            ("entry_points_by_type", json!({})),
            ("other", json!(false)),
        ] {
            let mut changed = written.clone();
            changed[field] = value;
            assert!(image_difference(&changed, &expected).is_some(), "{field}");
        }
    }

    #[test]
    fn dispatch_requires_unique_selectors_within_a_kind() {
        let mut seen = BTreeSet::new();
        assert_eq!(unique(&mut seen, "external", "0x000A").unwrap(), "0xa");
        assert!(unique(&mut seen, "external", "0xa").is_err());
        assert!(unique(&mut seen, "l1-handler", "0xa").is_ok());
        assert!(unique(&mut seen, "l1-handler", "0x0x1").is_err());
    }

    #[test]
    fn every_dispatch_kind_must_be_compared() {
        let mut class = json!({
            "entry_points_by_type": { "EXTERNAL": [], "L1_HANDLER": [], "CONSTRUCTOR": [] }
        });
        assert!(given(&class).is_ok());
        class["entry_points_by_type"]["UNRECOGNIZED"] = json!([]);
        assert!(given(&class).unwrap_err().to_string().contains("UNRECOGNIZED"));
    }

    #[test]
    fn only_the_checked_artifact_uses_signed_immediates() {
        let last = format!("{:#x}", prime() - 1);
        assert_eq!(internal(&json!("-1")), field(&last));
        assert_eq!(internal(&json!("16")), field("0x0010"));
        assert_eq!(field("0x0"), Some(BigInt::from(0)));
        assert_eq!(field("0x00AF"), Some(BigInt::from(175)));
        for bad in ["16", "-1", "0x-1", "0x+1", "0x", "0x1_0", "0X1", " 0x1", "0x0x1"] {
            assert_eq!(field(bad), None, "{bad}");
        }
    }

    #[test]
    fn external_words_and_selectors_must_be_in_range() {
        let p = format!("{:#x}", prime());
        for word in [json!(p), json!(format!("{:#x}", prime() + 7)), json!(7), json!(7.0)] {
            let class = json!({"prime":p,"bytecode":["0x0",word]});
            assert!(supplied(&class).unwrap_err().to_string().contains("bytecode[1]"));
        }
        let mut seen = BTreeSet::new();
        assert!(unique(&mut seen, "external", &p).is_err());
        assert!(unique(&mut seen, "external", &format!("{:#x}", prime() - 1)).is_ok());
        for header in [json!(null), json!("0x0"), json!(prime().to_string()), json!(42)] {
            let class = json!({"prime":header,"bytecode":["0x0"]});
            assert!(supplied(&class).unwrap_err().to_string().contains("prime"));
        }
    }
}
