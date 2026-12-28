//! A Starknet contract class as the commands decode it.
//!
//! Two programs decode a class: this one and `hc-oracle`, which has the official library. They must
//! agree, so a mistake in one of them cannot point a proof at another program.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, ensure};
use hc_sierra::SierraProgram;
use serde_json::Value;

use crate::names::normal;
use crate::problem::{self, Code, Problem};
use crate::{oracle, process, same};

/// The gas that Starknet takes before it calls an entry point.
const ENTRY_POINT_COST: i64 = 10_000;

/// Whether this JSON value is a Sierra class, as Scarb and the network write it.
pub(crate) fn is_class(value: &Value) -> bool {
    value["sierra_program"].is_array() && value["entry_points_by_type"].is_object()
}

/// The first Sierra version that the network compiles with the settings of the current one, which are
/// the ones that the checks here know. Before 1.4 the charges come from another solver, and before
/// 1.5 the code has no segments. `hc-oracle class-repack` has the same limit.
pub(crate) const OLDEST: [u64; 2] = [1, 5];

/// The versions of Sierra and Cairo that a class names, if the network compiles it with other settings.
pub(crate) fn outdated(class: &Value) -> Result<Option<[String; 2]>> {
    let versions =
        hc_sierra::class_versions(&class["sierra_program"]).map_err(anyhow::Error::msg)?;
    let numbers: Vec<u64> = versions[0].split('.').filter_map(|part| part.parse().ok()).collect();
    let current = numbers.get(..2).is_some_and(|version| version >= OLDEST.as_slice());
    Ok((!current).then_some(versions))
}

/// The bytes of a class file, and the class in it.
pub(crate) fn load(path: &Path) -> Result<(Vec<u8>, Value)> {
    if !path.exists() {
        return Err(problem::missing_class(path).into());
    }
    if path.is_dir() {
        // The commands for several classes have the same error for a directory without one.
        let files: Vec<String> = same::classes(path)?
            .values()
            .map(|file| process::word(&file.to_string_lossy()))
            .collect();
        let reason =
            format!("{} is a directory, and this has to be one class file", path.display());
        let next = format!("give {}", files.join(" or "));
        return Err(Problem::new(Code::Usage, reason, next).into());
    }
    let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    let class = parse(path, &bytes)?;
    Ok((bytes, class))
}

/// The class in the file `path` with these bytes. Every command that takes a class refuses another
/// file with the same words.
pub(crate) fn parse(path: &Path, bytes: &[u8]) -> Result<Value, Problem> {
    let wrong = |what: &str| {
        let next = "give the *.contract_class.json that Scarb writes into target/dev";
        Problem::new(Code::Usage, format!("{} {what}", path.display()), next)
    };
    match crate::unique_json::parse(bytes) {
        Ok(class) if is_class(&class) => match kinds(&class).or_else(|| twice(&class)) {
            Some(why) => Err(Problem::new(
                Code::Usage,
                format!("{}: {why}", path.display()),
                "build the class again",
            )),
            None => Ok(class),
        },
        Ok(other) if other["bytecode"].is_array() => {
            Err(wrong("is a compiled class, without the Sierra program"))
        }
        Ok(other) if other["funcs"].is_array() && other["statements"].is_array() => {
            Err(wrong("is a Sierra program and not a contract class"))
        }
        Ok(_) => Err(wrong("is not a contract class")),
        Err(error) => Err(wrong(&format!("is not a contract class: {error}"))),
    }
}

/// A list of entry points that is not there, or that Starknet does not know. A command would read the class
/// without these entry points and not say so.
fn kinds(class: &Value) -> Option<String> {
    let table = class["entry_points_by_type"].as_object()?;
    let known = |name: &str| ENTRY_KINDS.iter().any(|(key, _)| *key == name);
    if let Some(name) = table.keys().find(|name| !known(name)) {
        return Some(format!("entry_points_by_type has the unknown kind {name:?}"));
    }
    let missing = |key: &str| !table.get(key).is_some_and(Value::is_array);
    let (key, _) = ENTRY_KINDS.iter().find(|(key, _)| missing(key))?;
    Some(format!("entry_points_by_type has no list {key}"))
}

/// Two entry points of one kind with the same selector. Which of them would run is not defined.
fn twice(class: &Value) -> Option<String> {
    let lists = class["entry_points_by_type"].as_object()?.values().filter_map(Value::as_array);
    lists.into_iter().find_map(|points| {
        let mut seen = BTreeSet::new();
        let mut selectors =
            points.iter().filter_map(|point| point["selector"].as_str()).map(normal);
        let selector = selectors.find(|selector| !seen.insert(selector.clone()))?;
        Some(format!(
            "two entry points have the selector {selector}, and Starknet refuses such a class"
        ))
    })
}

/// The ABI. A class file has it as JSON, and the network gives the text of that JSON.
pub(crate) fn abi(class: &Value) -> Value {
    match &class["abi"] {
        // The class hash covers any text, so a broken one must not pass for a class without an ABI.
        Value::String(text) => {
            crate::unique_json::parse(text.as_bytes()).unwrap_or_else(|_| text.as_str().into())
        }
        abi => abi.clone(),
    }
}

pub(crate) struct Decoded {
    /// The Sierra program without names.
    pub(crate) sierra: Value,
    pub(crate) program: SierraProgram,
    /// The price of each entry point by the first statement of its function.
    pub(crate) prices: BTreeMap<usize, i64>,
    /// The same program and prices as `hc-oracle` wrote them.
    pub(crate) files: [PathBuf; 2],
}

/// JSON entry table names and the corresponding report labels.
pub(crate) const ENTRY_KINDS: [(&str, &str); 3] =
    [("EXTERNAL", "external"), ("L1_HANDLER", "l1-handler"), ("CONSTRUCTOR", "constructor")];

/// The rows of the three lists of entry points, with their kinds.
pub(crate) fn points(class: &Value) -> Result<Vec<(&'static str, &Value)>> {
    let mut rows = Vec::new();
    for (key, kind) in ENTRY_KINDS {
        let points = class["entry_points_by_type"][key].as_array();
        let points = points.with_context(|| format!("the class has no list {key}"))?;
        rows.extend(points.iter().map(|point| (kind, point)));
    }
    Ok(rows)
}

/// The position of the function that an entry point calls.
pub(crate) fn position(point: &Value) -> Result<usize> {
    let index = point["function_idx"].as_u64().and_then(|n| usize::try_from(n).ok());
    index.context("an entry point names no function")
}

fn own(class: &Value) -> Result<(Value, SierraProgram, BTreeMap<usize, i64>)> {
    let sierra = hc_sierra::class_sierra(&class["sierra_program"]).map_err(anyhow::Error::msg)?;
    let program = hc_sierra::parse_json(&serde_json::to_vec(&sierra)?)?;
    let mut prices = BTreeMap::new();
    for (_, point) in points(class)? {
        let function = program.functions.get(position(point)?);
        let function = function.context("an entry point names no function")?;
        prices.insert(function.entry, ENTRY_POINT_COST);
    }
    Ok((sierra, program, prices))
}

/// Decode `class`, which `file` contains. `hc-oracle` writes its answer into the new directory `out`.
pub(crate) fn decode(class: &Value, file: &Path, out: &Path) -> Result<Decoded> {
    let mut command = Command::new(oracle());
    command.arg("class-inputs").arg(file).arg("-o").arg(out);
    process::tool(&mut command, "hc-oracle (set HC_ORACLE)")
        .context("reading the Sierra program of the class")?;
    let (sierra, program, prices) =
        own(class).context("reading the Sierra program of the class")?;
    let files = ["input.sierra.json", "input.entries.json"].map(|name| out.join(name));
    let other = std::fs::read(&files[0]).context("hc-oracle wrote no Sierra")?;
    let other: Value = serde_json::from_slice(&other).context("invalid Sierra from hc-oracle")?;
    let entries = std::fs::read_to_string(&files[1]).context("hc-oracle wrote no entry points")?;
    let entries = hc_core::entry::parse(&entries).map_err(anyhow::Error::msg)?;
    ensure!(
        other == sierra && entries == prices,
        "hc-oracle gave another Sierra program or other entry points than the class has"
    );
    Ok(Decoded { sierra, program, prices, files })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_selector_belongs_to_one_entry_point() {
        let class = |kind: &str, other: &str| {
            let point =
                |selector: &str| serde_json::json!({ "selector": selector, "function_idx": 0 });
            let mut lists = serde_json::json!({ "EXTERNAL": [point("0x5"), point("0x7")], "L1_HANDLER": [], "CONSTRUCTOR": [] });
            lists[kind] = serde_json::json!([point("0x5"), point(other)]);
            let class = serde_json::json!({ "sierra_program": [], "entry_points_by_type": lists });
            parse(Path::new("a.json"), class.to_string().as_bytes())
        };
        // Another spelling is the same selector. Another kind of entry point can have it too.
        assert!(class("EXTERNAL", "0x05").is_err_and(|e| e.reason.contains("the selector 0x5")));
        assert!(class("L1_HANDLER", "0x8").is_ok());
    }

    #[test]
    fn a_class_has_the_three_kinds_of_entry_points_and_no_other() {
        let class = |change: fn(&mut Value)| {
            let mut lists =
                serde_json::json!({ "EXTERNAL": [], "L1_HANDLER": [], "CONSTRUCTOR": [] });
            change(&mut lists);
            let class = serde_json::json!({ "sierra_program": [], "entry_points_by_type": lists });
            parse(Path::new("a.json"), class.to_string().as_bytes()).map_err(|e| e.reason)
        };
        assert!(class(|_| ()).is_ok());
        let other = class(|lists| lists["VIEW"] = serde_json::json!([]));
        assert!(other.is_err_and(|why| why.contains("the unknown kind \"VIEW\"")));
        for change in [
            |lists: &mut Value| *lists = serde_json::json!({}),
            |lists: &mut Value| lists["EXTERNAL"] = Value::Null,
        ] {
            assert!(class(change).is_err_and(|why| why.contains("has no list EXTERNAL")));
        }
    }

    #[test]
    fn a_class_before_sierra_1_5_is_outdated() {
        let of = |minor: u32| {
            let words: Vec<String> =
                [1, minor, 0, 2, 6, 0].iter().map(|n| format!("{n:#x}")).collect();
            outdated(&serde_json::json!({ "sierra_program": words })).expect("six numbers")
        };
        assert_eq!(of(4), Some(["1.4.0".to_owned(), "2.6.0".to_owned()]));
        assert_eq!((of(5), of(10)), (None, None));
        assert!(outdated(&serde_json::json!({ "sierra_program": ["0x1"] })).is_err());
    }

    #[test]
    fn an_abi_is_json_or_the_text_of_it() {
        let of = |value: Value| abi(&serde_json::json!({ "abi": value }));
        assert_eq!(of(serde_json::json!([{ "a": 1 }])), of("[{\"a\": 1}]".into()));
        assert_ne!(of("[broken".into()), abi(&serde_json::json!({})));
    }
}
