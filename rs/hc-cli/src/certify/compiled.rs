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

use anyhow::{Context, Result, bail, ensure};
use hc_core::sha256_hex;
use num_bigint::BigInt;
use num_traits::Zero;
use serde_json::{Value, json};

use super::checks::{Check, Status};
use super::unit::{CASM, TARGET, Unit};
use crate::class::ENTRY_KINDS;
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

/// The entry points in the order of the file, because the hash of the class depends on it.
fn given(class: &Value) -> Result<Vec<Point>> {
    let mut rows = Vec::new();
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
            rows.push((kind, selector, offset, builtins));
        }
    }
    Ok(rows)
}

/// The same list from the program and the code that the checks accepted.
fn certified(unit: &Unit) -> Result<Vec<Point>> {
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
    /// The whole class.
    image: Value,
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
    let class = crate::unique_json::parse(&std::fs::read(&file)?)?;
    if let Some(why) = difference(unit, &class)? {
        let version = TARGET.version();
        bail!("the class of the official compiler {version} is not the certified code: {why}");
    }
    let hashes = hashes(&file)?;
    Ok(Official { segments: class["bytecode_segment_lengths"].clone(), image: class, hashes })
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

/// The first field in which the executable image differs from the expected one, or nothing.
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

/// Compare the exact compiled file read here. Publish only the checks that ran. The answer has no claim
/// of its own. It says whether the claims also fit this file.
///
/// With `full` the whole image has to be the one of the official compiler, with its hints and version. The
/// claim `contract-class` needs that, because it is about the image that the runner sees. The proofs of
/// `hc-check` hold for any hints.
pub(super) fn check(
    unit: &Unit,
    path: &Path,
    official: &Result<Official>,
    full: bool,
) -> Result<Check> {
    let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    let check = Check::new(ID, &[]);
    let wrong = |error: &anyhow::Error| {
        let reason = format!("{} is not a compiled class: {error:#}", path.display());
        Problem::new(Code::Usage, reason, "give a *.compiled_contract_class.json to --casm")
    };
    let class = crate::unique_json::parse(&bytes).map_err(|error| wrong(&error.into()))?;
    let refused = |why: &str| {
        let why = format!("{} is not the certified code: {why}", path.display());
        Ok(Check::new(ID, &[]).says(Status::Refused, why))
    };
    if let Some(why) = difference(unit, &class).map_err(|error| wrong(&error))? {
        return refused(&why);
    }
    if full {
        let image = match official {
            Ok(official) => image_difference(&class, &official.image),
            Err(why) if why.is::<Refused>() => Some(format!("{why:#}")),
            Err(why) => bail!("could not reproduce the metered class with hc-oracle: {why:#}"),
        };
        if let Some(why) = image {
            return refused(&why);
        }
    }
    // The hash belongs to the bytes that were compared, whatever happens to the file.
    let copy = unit.path("given.compiled_contract_class.json");
    std::fs::write(&copy, &bytes)?;
    let hashes = match hashes(&copy) {
        Ok(hashes) => hashes,
        Err(why) => return refused(&format!("{why:#}")),
    };
    // `equal` and `not_compared` say how the file was compared with the certified code, which has no segments.
    // Other programs read both lists as a whole, so what the class of the official compiler adds has a field
    // of its own.
    let mut segments = "not compared";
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
        segments = "equal";
    } else {
        rest = " Its segment lengths were not compared, so its compiled class hash can differ from the \
                one on the network.";
    }
    let digest = sha256_hex(&bytes);
    if full {
        let receipt = json!({
            "evidence": "compared", "file": path, "file_sha256": digest,
            "compiled_class_hash": hashes, "official_class": {"segment_lengths": segments, "compiler_version": "equal"},
            "equal": ["bytecode", "entry points", "hints", "segment lengths", "compiler version"],
            "not_compared": ["pythonic_hints"],
        });
        let reason = format!(
            "{} matches the metered image including structured hints and segment lengths. Python hints \
             are never executed. File sha256: {digest}",
            path.display()
        );
        return Ok(Check { reason: Some(reason), ..check.accepts(None, receipt) });
    }
    let reason = format!(
        "{} has the certified {}.{rest} Its hints and compiler version were not compared. No class hash \
         covers them, and the claim holds for any hints. File sha256: {digest}",
        path.display(),
        if segments == "equal" {
            "bytecode, entry points and segment lengths"
        } else {
            "bytecode and entry points"
        },
    );
    let receipt = json!({
        "evidence": "compared", "file": path, "file_sha256": digest,
        "compiled_class_hash": hashes, "official_class": {"segment_lengths": segments, "compiler_version": "not compared"},
        "equal": ["bytecode", "entry points"], "not_compared": ["hints", "segment lengths"],
    });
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
