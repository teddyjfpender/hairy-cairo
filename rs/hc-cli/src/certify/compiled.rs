//! Compare compiled classes from elsewhere with the code that the checks accepted.
//!
//! The network runs a compiled class. A claim about the CASM that `hc` made covers such a class only if
//! both have the same words, and if each selector starts the same function with the same builtins.
//!
//! The network also has a hash of the compiled class. It covers the words with their segments and the
//! entry points in their order. The checks know no segments, so the official compiler makes the class
//! too. If its words and entry points are the certified ones, its hash is the hash of the certified
//! code. Then a reader can compare this hash with the network and needs no file.

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, ensure};
use hc_core::sha256_hex;
use num_bigint::{BigInt, BigUint};
use num_traits::Zero;
use serde_json::{Value, json};

use super::checks::{Check, Status};
use super::unit::{CASM, TARGET, Unit};
use crate::names::normal;
use crate::problem::{Code, Problem};
use crate::report::Basis;
use crate::{oracle, process};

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

/// A number in hexadecimal or decimal form.
fn number(text: &str) -> Option<BigInt> {
    match text.strip_prefix("0x") {
        Some(hex) => Some(BigUint::parse_bytes(hex.as_bytes(), 16)?.into()),
        None => text.parse().ok(),
    }
}

/// A word in the range of the field.
fn word(value: &Value) -> Option<BigInt> {
    let rest = number(value.as_str()?)? % prime();
    Some(if rest < BigInt::zero() { rest + prime() } else { rest })
}

fn words(class: &Value) -> Result<Vec<BigInt>> {
    let list = class["bytecode"].as_array().context("no bytecode")?;
    list.iter().map(word).collect::<Option<_>>().context("a word of the bytecode is not a number")
}

/// Kind, selector, first word and builtins of an entry point.
type Point = (&'static str, String, u64, Vec<String>);

fn given(class: &Value) -> Result<Vec<Point>> {
    let mut rows = Vec::new();
    for (kind, point) in crate::class::points(class)? {
        let selector = point["selector"].as_str().context("an entry point has no selector")?;
        let offset = point["offset"].as_u64().context("an entry point has no offset")?;
        let builtins = point["builtins"].as_array().context("an entry point has no builtins")?;
        let builtins = builtins.iter().map(|name| name.as_str().map(str::to_owned));
        let builtins = builtins.collect::<Option<_>>().context("a builtin has no name")?;
        rows.push((kind, normal(selector), offset, builtins));
    }
    Ok(rows)
}

/// The same list from the program and the code that the checks accepted.
fn certified(unit: &Unit) -> Result<Vec<Point>> {
    let point = |entry: &super::unit::Entry| {
        let function = unit.program.functions.get(entry.function).context("missing function")?;
        let start = unit.starts.get(entry.function).context("missing code")?;
        let builtin = |ty: &hc_sierra::TypeId| {
            let name = &unit.program.types.iter().find(|row| row.id == *ty)?.long.generic;
            BUILTINS.iter().find(|(sierra, _)| sierra == name).map(|(_, casm)| (*casm).to_owned())
        };
        let builtins = function.param_types.iter().filter_map(builtin).collect();
        Ok((entry.kind, normal(&entry.selector), u64::try_from(*start)?, builtins))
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
    let named = class["prime"].as_str().unwrap_or("none");
    if number(named) != Some(prime()) {
        return Ok(Some(format!("its prime is {named}, not the one of Starknet")));
    }
    let (own, other) = (certified(unit)?, given(class)?);
    let show = |(kind, selector, start, builtins): &Point| {
        format!("{kind} {selector} at word {start} with builtins [{}]", builtins.join(", "))
    };
    let set = |list: &[Point]| list.iter().cloned().collect::<BTreeSet<_>>();
    if let Some(row) = set(&other).difference(&set(&own)).next() {
        return Ok(Some(format!("the certified code does not have the entry point {}", show(row))));
    }
    if let Some(row) = set(&own).difference(&set(&other)).next() {
        return Ok(Some(format!("it lacks the entry point {}", show(row))));
    }
    let moved = own.iter().zip(&other).find(|(a, b)| a != b);
    Ok(moved.map_or_else(
        || (own.len() != other.len()).then(|| "it has an entry point twice".to_owned()),
        |(_, row)| Some(format!("its entry points are in another order, from {}", show(row))),
    ))
}

/// The hashes of a compiled class file, as the official library computes them.
fn hashes(path: &Path) -> Result<Value> {
    let run = process::output(Command::new(oracle()).arg("compiled-class-hash").arg(path))
        .context("cannot run hc-oracle (set HC_ORACLE)")?;
    let text = String::from_utf8_lossy(&run.stderr);
    let message = text.trim().trim_start_matches("Error: ");
    ensure!(run.status.success() || message.is_empty(), "{message}");
    ensure!(run.status.success(), "hc-oracle failed ({})", run.status);
    let found: Value = serde_json::from_slice(&run.stdout).context("hc-oracle wrote no hash")?;
    let known = |key: &str| found[key].as_str().is_some_and(|hash| hash.starts_with("0x"));
    ensure!(known("blake2s") && known("poseidon"), "hc-oracle wrote no hash");
    Ok(json!({ "blake2s": found["blake2s"], "poseidon": found["poseidon"] }))
}

/// The class that the official compiler makes, if it has the certified code.
pub(super) struct Official {
    segments: Value,
    hashes: Value,
}

/// The official compiler gives an error for the class. This is a fact about the class and not about the tool.
#[derive(Debug)]
pub(super) struct Refused(String);

impl std::fmt::Display for Refused {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "the official compiler {} refuses the class: {}", TARGET.version(), self.0)
    }
}

impl std::error::Error for Refused {}

/// Why the official compiler refuses the class, if it does.
pub(super) fn refusal(official: &Result<Official>) -> Option<String> {
    let error = official.as_ref().err()?.downcast_ref::<Refused>()?;
    Some(error.0.clone())
}

/// The error says why the hash of the certified code is not known.
pub(super) fn official(unit: &Unit) -> Result<Official> {
    let file = unit.path("official.compiled_contract_class.json");
    let mut command = Command::new(oracle());
    command.arg("class-casm").arg(unit.path(super::unit::CLASS)).arg("-o").arg(&file);
    let name = "the official compiler in hc-oracle";
    let done = process::output(&mut command).with_context(|| format!("cannot run {name}"))?;
    let said = String::from_utf8_lossy(&done.stderr);
    if done.status.code() == Some(1)
        && let Some(why) = said.trim().strip_prefix("Error: ")
    {
        return Err(Refused(why.split_whitespace().collect::<Vec<_>>().join(" ")).into());
    }
    ensure!(done.status.success(), "{name} failed ({}): {}", done.status, said.trim());
    let class: Value = serde_json::from_slice(&std::fs::read(&file)?)?;
    if let Some(why) = difference(unit, &class)? {
        let version = TARGET.version();
        anyhow::bail!(
            "the class of the official compiler {version} is not the certified code: {why}"
        );
    }
    Ok(Official { segments: class["bytecode_segment_lengths"].clone(), hashes: hashes(&file)? })
}

/// The hash of the certified code for the report.
pub(super) fn named(official: &Result<Official>) -> Value {
    match official {
        Ok(official) => json!({
            "basis": Basis::Compared.word(), "blake2s": official.hashes["blake2s"],
            "poseidon": official.hashes["poseidon"], "reason": null,
        }),
        Err(why) => json!({
            "basis": "unknown", "blake2s": null, "poseidon": null,
            "reason": format!("{why:#}"),
        }),
    }
}

/// The answer has no claim of its own. It says whether the claims also fit this file.
pub(super) fn check(unit: &Unit, path: &Path, official: &Result<Official>) -> Result<Check> {
    let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    let check = Check::new(ID, &[]);
    let wrong = |error: &anyhow::Error| {
        let reason = format!("{} is not a compiled class: {error:#}", path.display());
        Problem::new(Code::Usage, reason, "give a *.compiled_contract_class.json to --casm")
    };
    let class: Value = serde_json::from_slice(&bytes).map_err(|error| wrong(&error.into()))?;
    let refused = |why: &str| {
        let why = format!("{} is not the certified code: {why}", path.display());
        Ok(Check::new(ID, &[]).says(Status::Refused, why))
    };
    if let Some(why) = difference(unit, &class).map_err(|error| wrong(&error))? {
        return refused(&why);
    }
    // The hash belongs to the bytes that were compared, whatever happens to the file.
    let copy = unit.path("given.compiled_contract_class.json");
    std::fs::write(&copy, &bytes)?;
    let hashes = match hashes(&copy) {
        Ok(hashes) => hashes,
        Err(why) => return refused(&format!("{why:#}")),
    };
    let mut equal = vec!["bytecode", "entry points"];
    let mut open = vec!["hints", "compiler version"];
    let mut rest = "";
    if let Ok(official) = official {
        let hash = |hashes: &Value| hashes["blake2s"].as_str().unwrap_or_default().to_owned();
        if hashes != official.hashes || class["bytecode_segment_lengths"] != official.segments {
            return refused(&format!(
                "its words and entry points are the same, but its segment lengths are not. So its \
                 compiled class hash is {} and not {}",
                hash(&hashes),
                hash(&official.hashes)
            ));
        }
        equal.push("segment lengths");
    } else {
        open.push("segment lengths");
        rest = " Its segment lengths were not compared, so its compiled class hash can differ from the \
                one on the network.";
    }
    let digest = sha256_hex(&bytes);
    let reason = format!(
        "{} has the certified {}.{rest} Its hints and compiler version were not compared. No class hash \
         covers them, and the claim holds for any hints. File sha256: {digest}",
        path.display(),
        if equal.len() == 3 {
            "bytecode, entry points and segment lengths"
        } else {
            "bytecode and entry points"
        },
    );
    let receipt = json!({
        "evidence": "compared", "file": path, "file_sha256": digest,
        "compiled_class_hash": hashes, "equal": equal, "not_compared": open,
    });
    Ok(Check { reason: Some(reason), ..check.accepts(None, receipt) })
}

#[cfg(test)]
mod tests {
    use super::*;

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
