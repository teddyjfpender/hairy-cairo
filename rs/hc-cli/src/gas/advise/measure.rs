//! Try a suggestion on a copy of the project: build it, run the project's own tests, compare gas.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, ensure};

use super::patch;
use super::suggest::Edit;
use super::tree::Tree;
use crate::gas::foundry;
use crate::problem::Problem;
use crate::scratch::Scratch;

/// Directories that the tests do not need.
const LEFT_OUT: [&str; 5] =
    ["target", "snfoundry_trace", ".snfoundry_cache", ".git", "node_modules"];

/// The gas that Foundry prints for a passed test.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Gas {
    pub(super) l2: i64,
    /// Gas for the data that a node publishes, mostly for changed storage.
    pub(super) l1_data: i64,
}

#[derive(Debug, Default)]
struct Run {
    /// A fuzz test has a range of gas, which says nothing about one change.
    passed: BTreeMap<String, Option<Gas>>,
    failed: Vec<String>,
}

#[derive(Debug)]
pub(super) enum Outcome {
    /// Gas of each test before and after, and the number of tests that pass without such a number.
    Measured(BTreeMap<String, (Gas, Gas)>, usize),
    /// Tests that passed before and do not now.
    TestsFail(Vec<String>),
    /// The text is the first error.
    NoBuild(String),
}

/// A copy of the project.
pub(super) struct Bench {
    /// Removes the copy at the end.
    _scratch: Scratch,
    /// The copy of the directory that holds all source files.
    base: PathBuf,
    package: PathBuf,
    /// Arguments of Foundry: which tests, and the profile.
    arguments: Vec<String>,
    before: Run,
}

pub(in crate::gas) fn copy(from: &Path, to: &Path) -> Result<()> {
    std::fs::create_dir_all(to)?;
    for entry in std::fs::read_dir(from)? {
        let entry = entry?;
        let (name, kind) = (entry.file_name(), entry.file_type()?);
        if LEFT_OUT.iter().any(|left| name == *left) {
            continue;
        }
        if kind.is_dir() {
            copy(&entry.path(), &to.join(name))?;
        } else if kind.is_file() {
            std::fs::copy(entry.path(), to.join(name))?;
        } else if kind.is_symlink() && entry.path().is_file() {
            // The copy must not lead back to the project.
            std::fs::copy(entry.path(), to.join(name))?;
        }
    }
    Ok(())
}

fn number(line: &str, name: &str) -> Option<i64> {
    let (_, rest) = line.split_once(&format!("{name}: ~"))?;
    let end = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
    rest[..end].parse().ok()
}

fn read(output: &str) -> Run {
    let mut run = Run::default();
    for line in foundry::plain(output).lines() {
        let line = line.trim();
        if let Some(rest) = line.strip_prefix("[PASS] ") {
            let name = rest.split_whitespace().next().unwrap_or_default();
            let gas = number(rest, "l2_gas").zip(number(rest, "l1_data_gas"));
            let gas = gas.map(|(l2, l1_data)| Gas { l2, l1_data });
            run.passed.insert(name.to_owned(), gas);
        } else if let Some(rest) = line.strip_prefix("[FAIL] ") {
            run.failed.push(rest.split_whitespace().next().unwrap_or_default().to_owned());
        }
    }
    run
}

/// The run of all tests, or the reason why none ran.
fn test(package: &Path, arguments: &[String]) -> Result<Result<Run, Problem>> {
    let program = std::env::var_os("SNFORGE").unwrap_or_else(|| "snforge".into());
    let output = Command::new(program)
        .current_dir(package)
        .args(["test", "--tracked-resource", "sierra-gas", "--fuzzer-seed", "1"])
        .args(arguments)
        .output()
        .context("cannot run snforge (set SNFORGE)")?;
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    let run = read(&text);
    if run.passed.is_empty() && run.failed.is_empty() {
        return Ok(Err(foundry::failure(&output)));
    }
    Ok(Ok(run))
}

impl Bench {
    /// Copy the project and run its tests without a change. `only` is the text that the names of the
    /// tests must contain.
    pub(super) fn new(
        base: &Path,
        root: &Path,
        only: Option<&str>,
        profile: Option<String>,
    ) -> Result<Self> {
        let scratch = Scratch::new(&std::env::temp_dir())?;
        let copied = scratch.path("project");
        copy(base, &copied).with_context(|| format!("copying {}", base.display()))?;
        let package = copied.join(root.strip_prefix(base)?);
        let mut arguments: Vec<String> = only.map(str::to_owned).into_iter().collect();
        arguments.extend(profile.into_iter().flat_map(|name| ["--profile".to_owned(), name]));
        let before = test(&package, &arguments)?.context("in a copy of the project")?;
        ensure!(!before.passed.is_empty(), "no test passes in a copy of the project");
        Ok(Self { _scratch: scratch, base: copied, package, arguments, before })
    }

    /// `names` has the name of each file below the base.
    pub(super) fn run(
        &self,
        edits: &[Edit],
        names: &[Option<PathBuf>],
        trees: &[Tree],
    ) -> Result<Outcome> {
        let mut changed = Vec::new();
        for (file, edits) in patch::by_file(edits) {
            let name = names[file].as_ref().context("an edit is outside of the project")?;
            let path = self.base.join(name);
            std::fs::write(&path, patch::apply(&trees[file].text, &edits))?;
            changed.push((path, file));
        }
        let run = test(&self.package, &self.arguments);
        for (path, file) in changed {
            std::fs::write(path, &trees[file].text)?;
        }
        let run = match run? {
            Ok(run) => run,
            Err(error) => return Ok(Outcome::NoBuild(error.reason)),
        };
        let failed: Vec<String> = run
            .failed
            .iter()
            .filter(|test| self.before.passed.contains_key(*test))
            .cloned()
            .collect();
        let missing = self.before.passed.keys().filter(|test| !run.passed.contains_key(*test));
        let failed: Vec<String> =
            if failed.is_empty() { missing.cloned().collect() } else { failed };
        if !failed.is_empty() {
            return Ok(Outcome::TestsFail(failed));
        }
        let pair = |(test, old): (&String, &Option<Gas>)| {
            Some((test.clone(), (*old)?, (*run.passed.get(test)?)?))
        };
        let pairs = self.before.passed.iter().filter_map(pair);
        let pairs: BTreeMap<_, _> = pairs.map(|(test, old, new)| (test, (old, new))).collect();
        let without = self.before.passed.len() - pairs.len();
        Ok(Outcome::Measured(pairs, without))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_the_gas_of_tests() {
        let run = read(
            "\u{1b}[32m[PASS]\u{1b}[0m a::pays (l1_gas: ~0, l1_data_gas: ~96, l2_gas: ~526260)\n\
             [PASS] a::fuzz (runs: 256, gas: {max: ~1})\n[FAIL] a::breaks\n",
        );
        assert_eq!(run.passed["a::pays"], Some(Gas { l2: 526_260, l1_data: 96 }));
        // A change can break a fuzz test, so its name counts.
        assert_eq!(run.passed["a::fuzz"], None);
        assert_eq!((run.passed.len(), run.failed), (2, vec!["a::breaks".to_owned()]));
    }
}
