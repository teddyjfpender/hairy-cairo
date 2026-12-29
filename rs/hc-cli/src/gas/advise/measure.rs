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
use crate::process;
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

impl Outcome {
    /// Why nobody should apply the patch, or nothing if the tests pass.
    pub(super) fn fault(&self) -> Option<String> {
        match self {
            Self::Measured(..) => None,
            Self::TestsFail(tests) => Some(format!("breaks {} tests", tests.len())),
            Self::NoBuild(_) => Some("does not build".into()),
        }
    }
}

/// The answer for a common patch.
pub(super) enum Tried {
    /// It builds. If the tests ran too, they pass, and this is their gas.
    Good(Option<Outcome>),
    /// The reason, as the end of a sentence about the patch.
    Bad(String),
}

/// A copy of the project.
struct Copied {
    /// Removes the copy at the end.
    _scratch: Scratch,
    /// The copy of the directory that holds all source files.
    base: PathBuf,
    package: PathBuf,
}

impl Copied {
    fn new(base: &Path, root: &Path) -> Result<Self> {
        let scratch = Scratch::new(&std::env::temp_dir())?;
        let copied = scratch.path("project");
        copy(base, &copied).with_context(|| format!("copying {}", base.display()))?;
        let package = copied.join(root.strip_prefix(base)?);
        Ok(Self { _scratch: scratch, base: copied, package })
    }

    /// Run something on the copy with the edits. `names` has the name of each file below the base.
    fn with<T>(
        &self,
        edits: &[Edit],
        names: &[Option<PathBuf>],
        trees: &[Tree],
        run: impl FnOnce(&Path) -> Result<T>,
    ) -> Result<T> {
        let mut changed = Vec::new();
        for (file, edits) in patch::by_file(edits) {
            let name = names[file].as_ref().context("an edit is outside of the project")?;
            let path = self.base.join(name);
            std::fs::write(&path, patch::apply(&trees[file].text, &edits))?;
            changed.push((path, file));
        }
        let done = run(&self.package);
        for (path, file) in changed {
            std::fs::write(path, &trees[file].text)?;
        }
        done
    }
}

/// A copy where only the compiler runs.
pub(super) struct Checker(Copied);

impl Checker {
    /// Nothing, if the compiler does not accept the project as it is. Then its answer says nothing
    /// about a patch.
    pub(super) fn new(base: &Path, root: &Path) -> Result<Option<Self>> {
        let copied = Copied::new(base, root)?;
        Ok(accepts(&copied.package).then_some(Self(copied)))
    }

    pub(super) fn run(
        &self,
        edits: &[Edit],
        names: &[Option<PathBuf>],
        trees: &[Tree],
    ) -> Result<Tried> {
        let good = self.0.with(edits, names, trees, |package| Ok(accepts(package)))?;
        Ok(if good { Tried::Good(None) } else { Tried::Bad("does not build".into()) })
    }
}

/// `scarb check` finds all errors in the source and makes no class.
fn accepts(package: &Path) -> bool {
    let mut command = Command::new(crate::tool("HC_SCARB", "scarb"));
    let done = process::output(command.current_dir(package).args(["--offline", "check"]));
    done.is_ok_and(|done| done.status.success())
}

/// A copy of the project where its tests run.
pub(super) struct Bench {
    copied: Copied,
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
    let mut command = Command::new(program);
    command
        .current_dir(package)
        .args(["test", "--tracked-resource", "sierra-gas", "--fuzzer-seed", "1"])
        .args(arguments);
    let output = process::output(&mut command).context("cannot run snforge (set SNFORGE)")?;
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
        let copied = Copied::new(base, root)?;
        let mut arguments: Vec<String> = only.map(str::to_owned).into_iter().collect();
        arguments.extend(profile.into_iter().flat_map(|name| ["--profile".to_owned(), name]));
        let before = test(&copied.package, &arguments)?.context("in a copy of the project")?;
        ensure!(!before.passed.is_empty(), "no test passes in a copy of the project");
        Ok(Self { copied, arguments, before })
    }

    pub(super) fn run(
        &self,
        edits: &[Edit],
        names: &[Option<PathBuf>],
        trees: &[Tree],
    ) -> Result<Outcome> {
        let run = self.copied.with(edits, names, trees, |package| test(package, &self.arguments));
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
