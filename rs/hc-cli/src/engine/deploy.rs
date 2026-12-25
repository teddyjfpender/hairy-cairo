//! The class file that a user declares.
//!
//! A bundle has only Sierra programs, and its verdict is about the last one. So it says nothing about
//! a class file until somebody compares the two. The comparison also covers what the class adds to
//! its program: which selector calls which function, the ABI and the versions.

use std::fs;
use std::path::Path;

use anyhow::{Context, Result, bail, ensure};
use hc_sierra::SierraProgram;
use serde_json::{Value, json};

use super::store::Store;
use crate::class::{Decoded, abi, decode, is_class, points, position};
use crate::problem::{Code, Problem};
use crate::report::Basis;
use crate::{identity, names};

/// A class file in place of its Sierra program. It also gives the prices of the entry points.
pub(super) struct Original {
    class: Value,
    pub(super) decoded: Decoded,
}

/// Read a class, or nothing if the bytes are something else.
fn read(store: &Store, path: &Path, bytes: &[u8], name: &str) -> Result<Option<Original>> {
    let Some(class) = serde_json::from_slice(bytes).ok().filter(is_class) else { return Ok(None) };
    let copy = store.path(&format!("{name}.contract_class.json"));
    fs::write(&copy, bytes)?;
    let decoded = decode(&class, &copy, &store.path(name))
        .with_context(|| format!("reading {}", path.display()))?;
    Ok(Some(Original { class, decoded }))
}

/// The first Sierra version that the network compiles with the settings of the current one, which are
/// the ones that the checks here know. Before 1.4 the charges come from another solver, and before
/// 1.5 the code has no segments. `hc-oracle class-repack` has the same limit.
const OLDEST: [u64; 2] = [1, 5];

/// Refuse an old class before the work, and not when it is packed again.
fn supported(class: &Value, path: &Path) -> Result<()> {
    let [sierra, cairo] =
        hc_sierra::class_versions(&class["sierra_program"]).map_err(anyhow::Error::msg)?;
    let numbers: Vec<u64> = sierra.split('.').filter_map(|part| part.parse().ok()).collect();
    if numbers.get(..2).is_some_and(|version| version >= OLDEST.as_slice()) {
        return Ok(());
    }
    let reason = format!(
        "{} has Sierra {sierra} from Cairo {cairo}. The network compiles a class before Sierra {}.{} \
         with other settings than the ones that are checked here",
        path.display(),
        OLDEST[0],
        OLDEST[1]
    );
    Err(Problem::new(Code::Unsupported, reason, "build the contract with a newer Scarb").into())
}

impl Original {
    pub(super) fn read(store: &Store, path: &Path, bytes: &[u8]) -> Result<Option<Self>> {
        let class = read(store, path, bytes, "original")?;
        if let Some(original) = &class {
            supported(&original.class, path)?;
        }
        Ok(class)
    }

    /// Whether `path` is this class with the verified program in place of its own.
    pub(super) fn declares(&self, store: &Store, path: &Path) -> Result<Value> {
        let bytes = fs::read(path).with_context(|| format!("reading {}", path.display()))?;
        let new = read(store, path, &bytes, "declared")?;
        let new = new.ok_or_else(|| {
            let reason = format!("{} is not a contract class", path.display());
            Problem::new(Code::Usage, reason, "give the *.contract_class.json to --class")
        })?;
        let verified = hc_sierra::parse_json(store.bytes("program.sierra.json")?)?;
        if let Some(what) = other(&verified, &new.decoded.program) {
            bail!("{} has another program than the bundle: {what}", path.display());
        }
        if let Some(what) = moved(&self.class, &new.class)? {
            bail!("{} has other entry points than the original class: {what}", path.display());
        }
        ensure!(
            abi(&self.class) == abi(&new.class),
            "{} has another ABI than the original class",
            path.display()
        );
        let versions = |class: &Value| {
            let version = &class["contract_class_version"];
            let program = hc_sierra::class_versions(&class["sierra_program"]);
            program.map(|program| (version.clone(), program)).map_err(anyhow::Error::msg)
        };
        ensure!(
            versions(&self.class)? == versions(&new.class)?,
            "{} names other versions than the original class",
            path.display()
        );
        let mut report = identity::class(path, &bytes)?;
        report["path"] = json!(path);
        report["basis"] = json!(Basis::Compared.word());
        report["equal"] = json!(["program", "entry points", "ABI", "versions"]);
        Ok(report)
    }
}

/// The first part that differs. Names are not part of a class.
fn other(old: &SierraProgram, new: &SierraProgram) -> Option<String> {
    fn part<T: PartialEq>(what: &str, old: &[T], new: &[T]) -> Option<String> {
        let first = old.iter().zip(new).position(|(a, b)| a != b);
        let first = first.or_else(|| (old.len() != new.len()).then(|| old.len().min(new.len())))?;
        Some(format!("{what} {first} differs"))
    }
    part("type", &old.types, &new.types)
        .or_else(|| part("operation", &old.libfuncs, &new.libfuncs))
        .or_else(|| part("function", &old.functions, &new.functions))
        .or_else(|| part("statement", &old.statements, &new.statements))
}

/// The first entry point that is new, missing or calls another function.
fn moved(old: &Value, new: &Value) -> Result<Option<String>> {
    let table = |class| {
        let row = |(kind, point): (&'static str, &Value)| {
            let selector = point["selector"].as_str().context("an entry point has no selector")?;
            Ok((kind, names::normal(selector), position(point)?))
        };
        points(class)?.into_iter().map(row).collect::<Result<Vec<_>>>()
    };
    let (old, new) = (table(old)?, table(new)?);
    let absent = |all: &[_], rows: &[(&str, String, usize)], what: &str| {
        let row = rows.iter().find(|row| !all.contains(*row))?;
        Some(format!("{} {} calls function {} only in the {what} class", row.0, row.1, row.2))
    };
    let order = || (old != new).then(|| "their order differs".to_owned());
    Ok(absent(&old, &new, "new").or_else(|| absent(&new, &old, "original")).or_else(order))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn class(external: &Value) -> Value {
        json!({ "entry_points_by_type":
            { "EXTERNAL": external, "L1_HANDLER": [], "CONSTRUCTOR": [] } })
    }

    #[test]
    fn an_entry_point_keeps_its_function() {
        let row =
            |selector: &str, index: u64| json!({ "selector": selector, "function_idx": index });
        let old = class(&json!([row("0x1", 0), row("0x2", 1)]));
        let same = |new: &Value| moved(&old, new).expect("two classes");
        assert_eq!(same(&class(&json!([row("0x01", 0), row("0x2", 1)]))), None);
        let swapped = same(&class(&json!([row("0x1", 1), row("0x2", 0)])));
        assert_eq!(swapped.as_deref(), Some("external 0x1 calls function 1 only in the new class"));
        let short = same(&class(&json!([row("0x1", 0)])));
        assert_eq!(
            short.as_deref(),
            Some("external 0x2 calls function 1 only in the original class")
        );
        assert!(same(&class(&json!([row("0x2", 1), row("0x1", 0)]))).is_some());
    }
}
