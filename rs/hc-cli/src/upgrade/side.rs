//! One version of a project: its contracts, their storage and their classes.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use anyhow::{Context, Result, bail};
use serde::Deserialize;
use serde_json::Value;

use super::layout::Variable;
use super::space::Space;
use crate::problem::{Code, Problem};
use crate::project::Selection;
use crate::scratch::Scratch;
use crate::{process, tool};

const FORMAT: &str = "hc-meta/storage/v1";
/// The compiler takes seconds for the largest projects. A longer run is a fault.
const PATIENCE: Duration = Duration::from_secs(1800);

#[derive(Debug, Deserialize)]
pub(super) struct Contract {
    /// The path in the source, such as `app::vault::Vault`.
    pub(super) path: String,
    pub(super) variables: Option<Vec<Variable>>,
    pub(super) problem: Option<String>,
    /// The file of the class in the private directory.
    class: Option<PathBuf>,
    #[serde(default)]
    pub(super) class_problem: Option<String>,
    /// Build plugins that this command does not run. They can add storage.
    #[serde(skip)]
    pub(super) plugins: BTreeSet<String>,
    /// The package whose build this is.
    #[serde(skip)]
    package: String,
    /// The packages that build it, if they do not all build the same.
    #[serde(skip)]
    pub(super) others: BTreeSet<String>,
}

impl Contract {
    /// The class, if the compiler made one.
    pub(super) fn class(&self) -> Option<&Path> {
        self.class.as_deref()
    }

    pub(super) fn name(&self) -> &str {
        self.path.rsplit("::").next().unwrap_or(&self.path)
    }

    /// The storage and the package, for a finding about the whole contract.
    pub(super) fn print(&self) -> String {
        self.variables.as_deref().map_or_else(String::new, |list| Space::new(list).print())
    }

    /// Whether another build of the same source gives the same answers. Debug data does not count.
    fn is_same(&self, other: &Self) -> Result<bool> {
        let class = |one: &Self| -> Result<Option<Vec<Value>>> {
            let Some(path) = one.class() else { return Ok(None) };
            let mut class: Value = serde_json::from_slice(&std::fs::read(path)?)?;
            let parts = ["sierra_program", "contract_class_version", "entry_points_by_type", "abi"];
            Ok(Some(parts.map(|key| class[key].take()).into()))
        };
        Ok(format!("{:?}", self.variables) == format!("{:?}", other.variables)
            && self.problem == other.problem
            && self.class_problem == other.class_problem
            && self.plugins == other.plugins
            && class(self)? == class(other)?)
    }
}

#[derive(Debug, Deserialize)]
struct Answer {
    format: String,
    contracts: Vec<Contract>,
    /// The first errors of the compiler. With an error, a contract can be missing in the list.
    problem: Option<String>,
    /// The paths of all contracts in the source, also of those that the unit does not build. `a::*` stands for a module
    /// that the compiler does not read.
    known: Vec<String>,
}

/// The contracts of one version, by their package and path.
pub(super) struct Side {
    pub(super) root: PathBuf,
    pub(super) contracts: BTreeMap<String, Contract>,
    /// What the compiler says about a package that it refuses.
    pub(super) problem: Option<String>,
    /// Build plugins that this side has, and that the user trusts to add no storage.
    pub(super) trusted: BTreeSet<String>,
    /// The other build plugins that this side has.
    pub(super) plugins: BTreeSet<String>,
    /// All contracts in the source, also those that no selected target builds, as in the answer of hc-oracle.
    known: BTreeSet<String>,
    /// Packages of the project that no selected target uses. Nobody has read them.
    unread: BTreeSet<String>,
    /// Another version of Cairo that the manifest asks for.
    pub(super) asked: Option<String>,
    /// The classes are here as long as this lives.
    _scratch: Vec<Scratch>,
}

impl Side {
    /// Let the compiler read a project. Nothing is written into it.
    pub(super) fn read(
        path: &Path,
        package: &[String],
        profile: &str,
        trust: &[String],
    ) -> Result<Self> {
        let manifest = if path.is_dir() { path.join("Scarb.toml") } else { path.to_path_buf() };
        if !manifest.is_file() || manifest.extension().is_none_or(|end| end != "toml") {
            return Err(Problem::new(
                Code::Usage,
                format!("{} is not a Scarb project", path.display()),
                "give the directory with the Scarb.toml of each version. A class has no types of its storage",
            )
            .into());
        }
        let selection =
            Selection::contracts(manifest, package.to_vec(), profile.to_owned()).with_any_cairo();
        let workspace = selection.resolve()?;
        let mut kept = vec![];
        let mut contracts: BTreeMap<String, Contract> = BTreeMap::new();
        let (mut foreign, mut known_paths) = (BTreeSet::new(), BTreeSet::new());
        let mut refused = None;
        let mut trusted = BTreeSet::new();
        for (key, unit) in &workspace.units {
            let scratch = Scratch::new(&std::env::temp_dir())?;
            let project = scratch.path("project.json");
            std::fs::write(&project, serde_json::to_vec(&workspace.description(unit)?)?)?;
            let output = scratch.path("out");
            let mut command = Command::new(tool("HC_ORACLE", "hc-oracle"));
            command.arg("storage-layout").arg(&project).arg("-o").arg(&output);
            let run = process::bounded(&mut command, PATIENCE)
                .context("cannot run hc-oracle (set HC_ORACLE)")?;
            if !run.status.success() {
                let reason = String::from_utf8_lossy(&run.stderr);
                bail!("hc-oracle cannot read {key}: {}", reason.trim());
            }
            let text =
                std::fs::read(output.join("layout.json")).context("hc-oracle wrote no layout")?;
            let answer: Answer =
                serde_json::from_slice(&text).context("invalid layout from hc-oracle")?;
            if answer.format != FORMAT {
                bail!(
                    "hc-oracle wrote {} and not {FORMAT}. Build both programs together",
                    answer.format
                );
            }
            refused = refused.or(answer.problem);
            known_paths.extend(answer.known);
            let (known, plugins): (BTreeSet<String>, BTreeSet<String>) =
                workspace.foreign_plugins(unit)?.into_iter().partition(|name| trust.contains(name));
            trusted.extend(known);
            foreign.extend(plugins.iter().cloned());
            let package = key.split('.').next().unwrap_or(key);
            for mut contract in answer.contracts {
                contract.plugins.clone_from(&plugins);
                contract.class = contract.class.map(|name| output.join(name));
                package.clone_into(&mut contract.package);
                match contracts.get_mut(&contract.path) {
                    None => {
                        contracts.insert(contract.path.clone(), contract);
                    }
                    // Two packages can build one contract, and with other features it is another one.
                    Some(first) if !first.is_same(&contract)? => {
                        first.others.extend([first.package.clone(), contract.package]);
                    }
                    Some(_) => {}
                }
            }
            kept.push(scratch);
        }
        let root = workspace.root().to_path_buf();
        let asked = workspace.asked().map(str::to_owned);
        Ok(Self {
            root,
            asked,
            trusted,
            plugins: foreign,
            known: known_paths,
            unread: workspace.unread()?,
            contracts,
            problem: refused,
            _scratch: kept,
        })
    }

    /// Whether the source has or can have a contract with this path.
    pub(super) fn knows(&self, path: &str) -> bool {
        self.known.iter().any(|one| match one.strip_suffix('*') {
            Some(start) => path.starts_with(start),
            None => one == path,
        })
    }

    /// The contracts with this name that the source has and no selected target builds.
    pub(super) fn unbuilt(&self, name: &str) -> Vec<&str> {
        let known = self.known.iter().filter(|path| !self.contracts.contains_key(*path));
        known.filter(|path| path.rsplit("::").next() == Some(name)).map(String::as_str).collect()
    }

    /// The package of this path, if nobody has read it.
    pub(super) fn unread(&self, path: &str) -> Option<&str> {
        self.unread.get(path.split("::").next()?).map(String::as_str)
    }

    /// A place in the source from the root of the project.
    pub(super) fn place(&self, place: &Value) -> Option<String> {
        let file = Path::new(place["file"].as_str()?);
        let file = file.strip_prefix(&self.root).unwrap_or(file);
        let line = place["line"].as_u64();
        Some(line.map_or_else(|| file.display().to_string(), |n| format!("{}:{n}", file.display())))
    }
}
