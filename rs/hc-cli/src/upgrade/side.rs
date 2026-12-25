//! One version of a project: its contracts, their storage and their classes.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use anyhow::{Context, Result, bail};
use serde::Deserialize;
use serde_json::Value;

use super::layout::Variable;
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
    pub(super) plugins: Vec<String>,
}

impl Contract {
    /// The class, if the compiler made one.
    pub(super) fn class(&self) -> Option<&Path> {
        self.class.as_deref()
    }

    pub(super) fn name(&self) -> &str {
        self.path.rsplit("::").next().unwrap_or(&self.path)
    }
}

#[derive(Debug, Deserialize)]
struct Answer {
    format: String,
    contracts: Vec<Contract>,
    /// The first errors of the compiler. With an error, a contract can be missing in the list.
    problem: Option<String>,
}

/// The contracts of one version, by their package and path.
pub(super) struct Side {
    pub(super) root: PathBuf,
    pub(super) contracts: BTreeMap<String, Contract>,
    /// What the compiler says about a package that it refuses.
    pub(super) problem: Option<String>,
    /// Build plugins that this side has, and that the user trusts to add no storage.
    pub(super) trusted: BTreeSet<String>,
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
        let mut contracts = BTreeMap::new();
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
            let (known, plugins): (Vec<String>, Vec<String>) =
                workspace.foreign_plugins(unit)?.into_iter().partition(|name| trust.contains(name));
            trusted.extend(known);
            for mut contract in answer.contracts {
                contract.plugins.clone_from(&plugins);
                contract.class = contract.class.map(|name| output.join(name));
                // A contract of another package can be in two units. It is the same there.
                contracts.entry(contract.path.clone()).or_insert(contract);
            }
            kept.push(scratch);
        }
        let root = workspace.root().to_path_buf();
        let asked = workspace.asked().map(str::to_owned);
        Ok(Self { root, asked, trusted, contracts, problem: refused, _scratch: kept })
    }

    /// A place in the source from the root of the project.
    pub(super) fn place(&self, place: &Value) -> Option<String> {
        let file = Path::new(place["file"].as_str()?);
        let file = file.strip_prefix(&self.root).unwrap_or(file);
        let line = place["line"].as_u64();
        Some(line.map_or_else(|| file.display().to_string(), |n| format!("{}:{n}", file.display())))
    }
}
