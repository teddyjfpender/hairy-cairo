//! Do the saved traces belong to the source as it is now?
//!
//! `hc gas --run` writes a digest of every source file next to the traces. Then only the content
//! counts, so a new checkout or a restored cache changes nothing. For traces that somebody else
//! saved there are no digests, and a file must not be newer than the gas report.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::time::SystemTime;

use anyhow::{Context, Result};
use hc_core::sha256_hex;
use serde_json::{Value, json};

use super::foundry::{REPORT, TRACES};
use super::source::Sources;
use crate::problem::{Code, Problem};

const FORMAT: &str = "hc-gas-sources/v1";
/// File with the digests, in the directory of the traces.
const DIGESTS: &str = "hc-sources.json";

/// Files that decide what the tests measure, by the name that a report gives them.
fn files(sources: &Sources) -> BTreeMap<String, PathBuf> {
    let packages = sources.packages();
    let mut homes: HashMap<&Path, bool> = HashMap::new();
    let mut found = BTreeMap::new();
    for file in sources.files.iter().filter(|file| !file.dependency) {
        let Some(directory) = file.path.parent() else { continue };
        // A package in a directory below can be one that these tests do not use.
        let used = *homes.entry(directory).or_insert_with(|| {
            let home = directory.ancestors().find(|dir| dir.join("Scarb.toml").is_file());
            home.is_none_or(|home| packages.contains(home))
        });
        if used {
            found.insert(file.name.clone(), file.path.clone());
        }
    }
    let workspaces = packages.iter().filter_map(|package| {
        package.ancestors().find(|dir| dir.join("Scarb.lock").is_file()).map(Path::to_path_buf)
    });
    let named = sources.workspaces().iter().chain(packages).cloned();
    for directory in named.chain(workspaces).collect::<BTreeSet<_>>() {
        for name in ["Scarb.toml", "Scarb.lock"] {
            let path = directory.join(name);
            if path.is_file() {
                found.insert(sources.name_of(&path), path);
            }
        }
    }
    found
}

fn time(path: &Path) -> Option<SystemTime> {
    path.metadata().and_then(|meta| meta.modified()).ok()
}

fn digest(path: &Path) -> Option<String> {
    std::fs::read(path).ok().map(|bytes| sha256_hex(&bytes))
}

/// Write the digests after a run that began at `start`.
pub(super) fn save(root: &Path, sources: &Sources, start: SystemTime) -> Result<()> {
    let (directory, end) = (root.join(TRACES), SystemTime::now());
    let digests: BTreeMap<String, Option<String>> = files(sources)
        .into_iter()
        .map(|(name, path)| {
            // The compiler can have read the text before the change. Scarb writes its lock file.
            let during = time(&path).is_some_and(|time| start < time && time <= end);
            (name, digest(&path).filter(|_| !during || path.ends_with("Scarb.lock")))
        })
        .collect();
    let report = digest(&directory.join(REPORT));
    let value = json!({"format": FORMAT, "report": report, "files": digests});
    std::fs::write(directory.join(DIGESTS), serde_json::to_vec(&value)?)
        .context("saving the digests of the source files")
}

/// Stops if a source file changed after the tests ran.
pub(super) fn check(root: &Path, sources: &Sources, given: &Path) -> Result<()> {
    let directory = root.join(TRACES);
    let report = directory.join(REPORT);
    let ran = time(&report).context("reading the time of the gas report")?;
    let saved: Value = std::fs::read(directory.join(DIGESTS))
        .ok()
        .and_then(|bytes| serde_json::from_slice(&bytes).ok())
        .unwrap_or_default();
    // Digests of an earlier run say nothing about these traces.
    let known = saved["format"] == FORMAT && saved["report"] == json!(digest(&report));
    let mut changed = Vec::new();
    let mut during = false;
    for (name, path) in files(sources) {
        let row = saved["files"].get(&name).filter(|_| known);
        let changed_later = || time(&path).is_some_and(|time| time > ran);
        if row.map_or_else(changed_later, |row| *row != json!(digest(&path))) {
            during |= row.is_some_and(Value::is_null);
            changed.push(name);
        }
    }
    let Some(first) = changed.first() else { return Ok(()) };
    let more = match changed.len() {
        1 => String::new(),
        2 => format!(" and {}", changed[1]),
        count => format!(" and {} more files", count - 1),
    };
    let when = if during { "while" } else { "after" };
    let reason = format!(
        "{first}{more} changed {when} the tests ran, so the saved traces belong to another source"
    );
    let next = format!("run `hc gas {} --run`", given.display());
    Err(Problem::new(Code::StaleTraces, reason, next).into())
}
