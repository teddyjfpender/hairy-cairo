//! Compare a compiled class from elsewhere with the code that the checks accepted.
//!
//! The network runs a compiled class. A claim about the CASM that `hc` made covers such a file only if
//! both have the same words, and if each selector starts the same function with the same builtins.

use std::collections::BTreeSet;
use std::path::Path;

use anyhow::{Context, Result, ensure};
use hc_core::sha256_hex;
use num_bigint::{BigInt, BigUint};
use num_traits::Zero;
use serde_json::{Value, json};

use super::checks::{Check, Status};
use super::unit::{CASM, Unit};
use crate::names::normal;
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

/// A word in the range of the field.
fn word(value: &Value) -> Option<BigInt> {
    let text = value.as_str()?;
    let number: BigInt = match text.strip_prefix("0x") {
        Some(hex) => BigUint::parse_bytes(hex.as_bytes(), 16)?.into(),
        None => text.parse().ok()?,
    };
    let rest = number % prime();
    Some(if rest < BigInt::zero() { rest + prime() } else { rest })
}

fn words(class: &Value) -> Result<Vec<BigInt>> {
    let list = class["bytecode"].as_array().context("no bytecode")?;
    list.iter().map(word).collect::<Option<_>>().context("a word of the bytecode is not a number")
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
    let digits = selector.strip_prefix("0x").context("expected a hexadecimal selector")?;
    ensure!(
        !digits.is_empty() && digits.bytes().all(|c| c.is_ascii_hexdigit()),
        "invalid selector"
    );
    let key = normal(selector);
    ensure!(seen.insert((kind, key.clone())), "repeated {kind} selector {key}");
    Ok(key)
}

fn given(class: &Value) -> Result<BTreeSet<Point>> {
    let mut rows = BTreeSet::new();
    let mut seen = BTreeSet::new();
    for (kind, point) in crate::class::points(class)? {
        let selector = point["selector"].as_str().context("an entry point has no selector")?;
        let offset = point["offset"].as_u64().context("an entry point has no offset")?;
        let builtins = point["builtins"].as_array().context("an entry point has no builtins")?;
        let builtins = builtins.iter().map(|name| name.as_str().map(str::to_owned));
        let builtins = builtins.collect::<Option<_>>().context("a builtin has no name")?;
        rows.insert((kind, unique(&mut seen, kind, selector)?, offset, builtins));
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
    let (own, other) = (words(&own)?, words(class)?);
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
    let (own, other) = (certified(unit)?, given(class)?);
    let show = |(kind, selector, start, builtins): &Point| {
        format!("{kind} {selector} at word {start} with builtins [{}]", builtins.join(", "))
    };
    if let Some(row) = other.difference(&own).next() {
        return Ok(Some(format!("the certified code does not have the entry point {}", show(row))));
    }
    Ok(own.difference(&other).next().map(|row| format!("it lacks the entry point {}", show(row))))
}

/// The answer has no claim of its own. It says whether the claims also fit this file.
pub(super) fn check(unit: &Unit, path: &Path) -> Result<Check> {
    let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    let check = Check::new(ID, &[]);
    let found = serde_json::from_slice(&bytes)
        .map_err(anyhow::Error::from)
        .and_then(|class: Value| difference(unit, &class));
    let found = found.map_err(|error| {
        let reason = format!("{} is not a compiled class: {error:#}", path.display());
        Problem::new(Code::Usage, reason, "give a *.compiled_contract_class.json to --casm")
    })?;
    if let Some(why) = found {
        let why = format!("{} is not the certified code: {why}", path.display());
        return Ok(check.says(Status::Refused, why));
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
    fn dispatch_requires_unique_selectors_within_a_kind() {
        let mut seen = BTreeSet::new();
        assert_eq!(unique(&mut seen, "external", "0x000A").unwrap(), "0xa");
        assert!(unique(&mut seen, "external", "0xa").is_err());
        assert!(unique(&mut seen, "l1-handler", "0xa").is_ok());
        assert!(unique(&mut seen, "l1-handler", "0x0x1").is_err());
    }

    #[test]
    fn words_are_numbers_in_the_field() {
        let minus = json!("-1");
        let last = json!("0x800000000000011000000000000000000000000000000000000000000000000");
        assert_eq!(word(&minus), word(&last));
        assert_eq!(word(&json!("0x10")), word(&json!("16")));
        assert_eq!(word(&json!("0x-1")), None);
        assert_eq!(word(&json!(1)), None);
    }
}
