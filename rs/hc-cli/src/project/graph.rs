//! Offline Scarb v1 graph selection. Path-bearing metadata stays in private
//! scratch space. Published source identities are workspace or package relative.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, bail, ensure};
use hc_core::{CairoTarget, sha256_hex};
use serde_json::{Value, json};

use crate::problem::{Code, Problem};
use crate::tool;

#[derive(Debug, clap::Args)]
#[expect(clippy::struct_excessive_bools, reason = "each flag is an option of its own")]
pub(crate) struct Selection {
    /// A workspace or member Scarb.toml.
    #[arg(long, default_value = "Scarb.toml")]
    manifest_path: PathBuf,
    /// Path to the Scarb metadata provider. Defaults to `HC_SCARB` or `scarb` on PATH.
    #[arg(long)]
    scarb: Option<PathBuf>,
    /// Version of both Cairo and the Scarb metadata provider.
    #[arg(long, value_name = "VERSION")]
    target_cairo: Option<CairoTarget>,
    /// Limit compilation to these workspace package names.
    #[arg(long, short = 'p', value_delimiter = ',')]
    package: Vec<String>,
    /// Select a target by name.
    #[arg(long)]
    target_name: Option<String>,
    /// Select a Scarb target kind.
    #[arg(long)]
    target_kind: Option<String>,
    /// Scarb compilation profile.
    #[arg(long, default_value = "dev")]
    profile: String,
    /// Enable these Scarb features.
    #[arg(long, value_delimiter = ',', conflicts_with = "all_features")]
    features: Vec<String>,
    #[arg(long, conflicts_with = "no_default_features")]
    all_features: bool,
    #[arg(long)]
    no_default_features: bool,
    /// Also read a package that asks for another version of Cairo.
    #[arg(skip)]
    any_cairo: bool,
    /// Require an up-to-date existing Scarb.lock.
    #[arg(long)]
    locked: bool,
}

pub(crate) struct Workspace {
    pub(super) metadata: Value,
    pub(crate) units: BTreeMap<String, Value>,
    pub(super) root: PathBuf,
    pub(super) profile: String,
    pub(super) target: CairoTarget,
}

/// The experimental features of the official compiler.
const EXPERIMENTAL: [&str; 5] = [
    "negative_impls",
    "associated_item_constraints",
    "coupons",
    "user_defined_inline_macros",
    "repr_ptrs",
];

const OTHER_CORE: &str = "HC_CORELIB names another core library than Scarb does. Run `unset HC_CORELIB` \
                          before you compile a Scarb project";

pub(super) fn string<'a>(obj: &'a Value, key: &str) -> Result<&'a str> {
    obj[key].as_str().with_context(|| format!("missing Scarb {key}"))
}

fn array<'a>(obj: &'a Value, key: &str) -> Result<&'a [Value]> {
    obj[key].as_array().map(Vec::as_slice).with_context(|| format!("missing Scarb {key}"))
}

pub(super) fn package<'a>(doc: &'a Value, id: &str) -> Result<&'a Value> {
    let mut matches = array(doc, "packages")?.iter().filter(|v| v["id"] == id);
    let found = matches.next().context("missing Scarb package")?;
    ensure!(matches.next().is_none(), "ambiguous Scarb package");
    Ok(found)
}

fn filename_part(name: &str) -> Result<()> {
    ensure!(
        !name.is_empty()
            && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == b'-'),
        "invalid package, component or target name {name:?}"
    );
    Ok(())
}

/// Each warning only one time. For a workspace, Scarb repeats some of them for every package.
fn once(warnings: &str) -> String {
    let mut seen = BTreeSet::new();
    let mut parts = warnings.split("warn: ");
    let first = parts.next().unwrap_or_default().to_owned();
    let new = parts.filter(|part| seen.insert(part.trim()));
    new.fold(first, |text, part| text + "warn: " + part.trim_end() + "\n")
}

/// The output without the lines that only warn or wait, if there are others.
fn errors(output: &str) -> String {
    let quiet = |line: &&str| {
        let line = line.trim_start();
        !line.starts_with("warn: ") && !line.starts_with("Blocking waiting for file lock")
    };
    let rest = output.lines().filter(quiet).collect::<Vec<_>>().join("\n");
    if rest.trim().is_empty() { output.to_owned() } else { rest.trim_start().to_owned() + "\n" }
}

/// The other version of Cairo that a package asks for, from the warnings.
fn asked(warnings: &str) -> Option<&str> {
    warnings.lines().find_map(|line| line.trim().strip_prefix("Cairo version required: "))
}

/// Scarb prints warnings about the manifest on standard output, before the JSON.
fn document(output: &str) -> Result<(&str, Value)> {
    let start = if output.starts_with('{') { Some(0) } else { output.find("\n{").map(|n| n + 1) };
    let start =
        start.with_context(|| format!("Scarb printed no metadata, but this: {}", output.trim()))?;
    let (warnings, json) = output.split_at(start);
    Ok((warnings, serde_json::from_str(json).context("invalid Scarb metadata")?))
}

impl Selection {
    /// The default targets of a manifest, or of some packages in its workspace.
    pub(crate) fn of(manifest_path: PathBuf, package: Vec<String>, profile: String) -> Self {
        Self {
            manifest_path,
            scarb: None,
            target_cairo: Some(CairoTarget::V2_22_0),
            package,
            target_name: None,
            target_kind: None,
            profile,
            features: Vec::new(),
            all_features: false,
            no_default_features: false,
            any_cairo: false,
            locked: false,
        }
    }

    /// The targets with contracts.
    pub(crate) fn contracts(manifest_path: PathBuf, package: Vec<String>, profile: String) -> Self {
        let target_kind = Some("starknet-contract".to_owned());
        Self { target_kind, ..Self::of(manifest_path, package, profile) }
    }

    /// The same with packages that ask for another version of Cairo. [`Workspace::asked`] has it.
    pub(crate) fn with_any_cairo(self) -> Self {
        Self { any_cairo: true, ..self }
    }

    fn metadata(&self, manifest: &Path, target: CairoTarget, local: bool) -> Result<Value> {
        let tool = self.scarb.clone().unwrap_or_else(|| tool("HC_SCARB", "scarb"));
        let release =
            crate::process::output(Command::new(&tool).arg("--version")).with_context(|| {
                format!(
                    "cannot run {}. A project needs Scarb {target}. Install it, or set HC_SCARB to its path",
                    tool.display()
                )
            })?;
        let version = std::str::from_utf8(&release.stdout)?;
        let mut lines = version.lines().map(|s| s.split(" (").next().unwrap_or(s));
        let sierra = match target {
            CairoTarget::V2_22_0 => "1.10.0",
        };
        let right = release.status.success()
            && lines.next() == Some(format!("scarb {target}").as_str())
            && lines.next() == Some(format!("cairo: {target}").as_str())
            && lines.next() == Some(format!("sierra: {sierra}").as_str());
        if !right {
            let reason = format!(
                "expected Scarb and Cairo {target} with Sierra {sierra} from {}, but it is {:?}",
                tool.display(),
                version.lines().next().unwrap_or_default()
            );
            let next = format!(
                "set HC_SCARB to the path of Scarb {target}. In the directory of hairy-cairo, this gets it \
                 and leaves your own scarb as it is: export HC_SCARB=\"$(python3 -I tools/fetch_scarb.py \
                 --target-cairo {target})\""
            );
            return Err(Problem::new(Code::WrongVersion, reason, next).into());
        }
        let mut command = Command::new(&tool);
        command
            .arg("--offline")
            .arg("--manifest-path")
            .arg(manifest)
            .arg("--profile")
            .arg(&self.profile);
        for name in ["SCARB_FEATURES", "SCARB_ALL_FEATURES", "SCARB_NO_DEFAULT_FEATURES"] {
            command.env_remove(name);
        }
        command.args(["metadata", "--format-version", "1"]);
        if local {
            command.arg("--no-deps");
        }
        command.env_remove("SCARB_IGNORE_CAIRO_VERSION");
        if self.any_cairo {
            command.arg("--ignore-cairo-version");
        }
        if !self.features.is_empty() {
            command.arg("--features").arg(self.features.join(","));
        }
        if self.all_features {
            command.arg("--all-features");
        }
        if self.no_default_features {
            command.arg("--no-default-features");
        }
        let output =
            crate::process::output(&mut command).context("running offline Scarb metadata")?;
        ensure!(
            output.status.success(),
            "Scarb metadata failed: {}{} (This command never downloads anything. If a dependency is \
             missing, run `scarb fetch` in the directory of the project first.)",
            errors(&String::from_utf8_lossy(&output.stderr)),
            errors(&String::from_utf8_lossy(&output.stdout))
        );
        let (warnings, mut doc) = document(std::str::from_utf8(&output.stdout)?)?;
        if self.any_cairo {
            doc["asked_cairo"] = json!(asked(warnings));
        }
        // With --locked, Scarb runs once more on a private copy, and would warn again.
        if local == self.locked {
            eprint!("{}", once(warnings));
        }
        ensure!(
            doc["version"] == 1
                && doc["current_profile"] == self.profile
                && doc["app_version_info"]["version"] == target.version()
                && doc["app_version_info"]["cairo"]["version"] == target.version(),
            "Scarb metadata profile or compiler mismatch"
        );
        Ok(doc)
    }

    pub(crate) fn resolve(&self) -> Result<Workspace> {
        let manifest = self.manifest_path.canonicalize().context("resolving Scarb manifest")?;
        let target = self.target_cairo.unwrap_or(CairoTarget::DEFAULT);
        let metadata = if self.locked {
            let local = self.metadata(&manifest, target, true)?;
            super::locked::resolve(&manifest, &local, |path| self.metadata(path, target, false))?
        } else {
            self.metadata(&manifest, target, false)?
        };
        let workspace = &metadata["workspace"];
        let root = Path::new(string(workspace, "root")?).canonicalize()?;
        let primary = Path::new(string(workspace, "manifest_path")?).canonicalize()?;
        ensure!(primary == root.join("Scarb.toml"), "invalid Scarb workspace manifest");
        let members = array(workspace, "members")?;
        let mut selected = BTreeSet::new();
        let mut known = primary == manifest;
        for id in members {
            let pkg = package(&metadata, id.as_str().context("invalid Scarb member id")?)?;
            let name = string(pkg, "name")?;
            let path = Path::new(string(pkg, "manifest_path")?).canonicalize()?;
            known |= path == manifest;
            if if self.package.is_empty() {
                manifest == primary || manifest == path
            } else {
                self.package.iter().any(|p| p == name)
            } {
                selected.insert(string(pkg, "id")?);
            }
        }
        ensure!(known, "Scarb metadata does not name the requested manifest");
        let mut units = BTreeMap::new();
        let mut built = BTreeSet::new();
        for unit in array(&metadata, "compilation_units")? {
            let id = string(unit, "package")?;
            if !selected.contains(id) {
                continue;
            }
            let name = string(package(&metadata, id)?, "name")?;
            let t = &unit["target"];
            let kind = string(t, "kind")?;
            let label = string(t, "name")?;
            if kind == "test"
                || self.target_kind.as_ref().is_some_and(|k| k != kind)
                || self.target_name.as_ref().is_some_and(|k| k != label)
            {
                continue;
            }
            for part in [name, kind, label] {
                filename_part(part)?;
            }
            let key = format!("{name}.{kind}.{label}");
            ensure!(
                units.insert(key.clone(), unit.clone()).is_none(),
                "duplicate Scarb target {key}"
            );
            built.insert(name);
        }
        for name in &self.package {
            ensure!(built.contains(name.as_str()), "missing requested package or target {name}");
        }
        ensure!(!units.is_empty(), "no matching Scarb compilation units");
        Ok(Workspace { metadata, units, root, profile: self.profile.clone(), target })
    }
}

/// Bind every module under the target directory, including conditionally
/// inactive files. A new module or edited dependency also invalidates replay.
#[derive(PartialEq, Eq, Default)]
pub(crate) struct Snapshot {
    pub(super) files: BTreeMap<String, String>,
    paths: BTreeMap<PathBuf, String>,
}

impl Snapshot {
    fn file(&mut self, path: &Path, name: String) -> Result<()> {
        ensure!(path.symlink_metadata()?.is_file(), "expected regular file {}", path.display());
        let digest = sha256_hex(&fs::read(path)?);
        ensure!(
            self.files.insert(name.clone(), digest).is_none(),
            "duplicate project input {name}"
        );
        self.paths.insert(path.canonicalize()?, name);
        Ok(())
    }

    fn sources(&mut self, root: &Path, label: &str) -> Result<()> {
        for item in fs::read_dir(root)? {
            let item = item?;
            let kind = item.file_type()?;
            let name = item
                .file_name()
                .into_string()
                .map_err(|_| anyhow::anyhow!("non-UTF-8 source path"))?;
            let key = format!("{label}/{name}");
            ensure!(!kind.is_symlink(), "unsupported source tree link {key}");
            if kind.is_dir() {
                self.sources(&item.path(), &key)?;
            } else if item.path().extension().is_some_and(|ext| ext == "cairo") {
                self.file(&item.path(), key)?;
            }
        }
        Ok(())
    }

    pub(super) fn loaded(&self, sources: &[PathBuf], metadata: &Path) -> Result<BTreeSet<String>> {
        let private = metadata.canonicalize()?;
        let mut files = BTreeSet::new();
        for source in sources {
            let path = source.canonicalize()?;
            if private == path {
                continue;
            }
            let Some(name) = self.paths.get(&path) else {
                ensure!(!crate::corelib(&path), OTHER_CORE);
                bail!("unbound native source {}", source.display());
            };
            files.insert(name.clone());
        }
        ensure!(!files.is_empty(), "no Scarb inputs loaded");
        Ok(files)
    }
}

/// A crate of a unit: what Scarb says about it, without its files.
pub(crate) struct Component {
    pub(crate) name: String,
    pub(crate) path: PathBuf,
    pub(crate) discriminator: Value,
    /// The settings of the official compiler.
    pub(crate) settings: Value,
}

impl Workspace {
    /// The crates of a unit without the core library of Scarb. The crate of the target comes first.
    pub(crate) fn components(&self, unit: &Value) -> Result<Vec<Component>> {
        let main = string(unit, "package")?;
        let entry = Path::new(string(&unit["target"], "source_path")?).canonicalize()?;
        let rows = array(unit, "components_data")?;
        let (mut target, mut others) = (Vec::new(), Vec::new());
        for item in rows {
            let id = string(item, "package")?;
            let name = string(item, "name")?.to_owned();
            let pkg = package(&self.metadata, id)?;
            if name == "core" && pkg["source"] == "std" {
                let set = std::env::var_os("HC_CORELIB").is_some();
                let path = Path::new(string(item, "source_path")?).canonicalize()?;
                ensure!(!set || crate::corelib(&path), OTHER_CORE);
                continue;
            }
            let mut dependencies = serde_json::Map::new();
            for dependency in array(item, "dependencies")? {
                // A plugin is a dependency too, and no component.
                if let Some(other) = rows.iter().find(|row| row["id"] == dependency["id"]) {
                    let fields = json!({"discriminator": other["discriminator"]});
                    dependencies.insert(string(other, "name")?.to_owned(), fields);
                }
            }
            let features: serde_json::Map<String, Value> = EXPERIMENTAL
                .iter()
                .map(|name| {
                    let on = pkg["experimental_features"]
                        .as_array()
                        .is_some_and(|names| names.iter().any(|given| given == name));
                    ((*name).to_owned(), json!(on))
                })
                .collect();
            let settings = json!({
                "name": name, "edition": pkg["edition"], "version": pkg["version"],
                "cfg_set": item["cfg"], "dependencies": dependencies,
                "experimental_features": features,
            });
            let path = Path::new(string(item, "source_path")?).canonicalize()?;
            let discriminator = item["discriminator"].clone();
            let component = Component { name, path, discriminator, settings };
            if id == main { &mut target } else { &mut others }.push(component);
        }
        ensure!(
            matches!(&target[..], [one] if one.path == entry),
            "the component of the Scarb target has another first file"
        );
        target.extend(others);
        Ok(target)
    }

    /// The directory of the workspace.
    pub(crate) fn root(&self) -> &Path {
        &self.root
    }

    /// A unit for `hc-oracle storage-layout` (`hc-meta/project/v1`).
    pub(crate) fn description(&self, unit: &Value) -> Result<Value> {
        let components = array(unit, "components_data")?;
        let known: BTreeSet<&str> = components.iter().filter_map(|c| c["id"].as_str()).collect();
        let packages = components.iter().map(|item| {
            let package = package(&self.metadata, string(item, "package")?)?;
            // What is not a component is a plugin.
            let dependencies: Vec<&str> = array(item, "dependencies")?
                .iter()
                .filter_map(|dependency| dependency["id"].as_str())
                .filter(|id| known.contains(id))
                .collect();
            Ok(json!({
                "id": item["id"], "name": item["name"], "file": item["source_path"],
                "edition": package["edition"], "cfg": item["cfg"],
                "features": package["experimental_features"], "dependencies": dependencies,
            }))
        });
        let packages = packages.collect::<Result<Vec<_>>>()?;
        let external = &unit["target"]["params"]["build-external-contracts"];
        Ok(json!({
            "format": "hc-meta/project/v1", "cfg": unit["cfg"], "main": unit["package"],
            "external": external.as_array().cloned().unwrap_or_default(), "packages": packages,
        }))
    }

    /// The names of all packages that no selected unit reads.
    pub(crate) fn unread(&self) -> Result<BTreeSet<String>> {
        let mut read = BTreeSet::new();
        for unit in self.units.values() {
            for item in array(unit, "components_data")? {
                read.insert(string(item, "package")?);
            }
        }
        let rest = array(&self.metadata, "packages")?.iter();
        let rest = rest.filter(|p| p["source"] != "std");
        let rest = rest.filter(|p| p["id"].as_str().is_none_or(|id| !read.contains(id)));
        rest.map(|package| Ok(string(package, "name")?.to_owned())).collect()
    }

    /// The build plugins of a unit that do not come with Scarb.
    pub(crate) fn foreign_plugins(&self, unit: &Value) -> Result<Vec<String>> {
        let mut out = vec![];
        for plugin in array(unit, "cairo_plugins")? {
            let package = package(&self.metadata, string(plugin, "package")?)?;
            if package["source"] != "std" {
                out.push(string(package, "name")?.to_owned());
            }
        }
        Ok(out)
    }

    /// Another version of Cairo that a package asks for.
    pub(crate) fn asked(&self) -> Option<&str> {
        self.metadata["asked_cairo"].as_str()
    }

    /// The edition that the manifest of a unit names.
    pub(crate) fn edition(&self, unit: &Value) -> Result<String> {
        let pkg = package(&self.metadata, string(unit, "package")?)?;
        Ok(string(pkg, "edition")?.to_owned())
    }

    /// The first file of each crate of a unit with the name of the crate, as in `components`.
    pub(crate) fn crates(&self, unit: &Value) -> Result<Vec<(String, PathBuf)>> {
        Ok(self.components(unit)?.into_iter().map(|one| (one.name, one.path)).collect())
    }

    pub(crate) fn snapshot(&self, unit: &Value) -> Result<(Snapshot, Value)> {
        let mut result = Snapshot::default();
        result.file(&self.root.join("Scarb.toml"), "workspace/Scarb.toml".into())?;
        let lock = self.root.join("Scarb.lock");
        if lock.try_exists()? {
            result.file(&lock, "workspace/Scarb.lock".into())?;
        }
        let mut labels = BTreeMap::new();
        let components = array(unit, "components_data")?;
        for item in components {
            let pkg = package(&self.metadata, string(item, "package")?)?;
            let name = string(pkg, "name")?;
            filename_part(name)?;
            let label = format!("{name}@{}", string(pkg, "version")?);
            ensure!(
                labels.insert(string(item, "id")?, label.clone()).is_none(),
                "duplicate component"
            );
            let source = Path::new(string(item, "source_path")?).canonicalize()?;
            let root = Path::new(string(pkg, "root")?).canonicalize()?;
            ensure!(source.starts_with(&root), "component root mismatch {name}");
            result.file(Path::new(string(pkg, "manifest_path")?), format!("{label}/Scarb.toml"))?;
            result.sources(
                source.parent().context("missing component directory")?,
                &format!("{label}/src"),
            )?;
        }
        let mut graph = BTreeMap::new();
        for item in components {
            let pkg = package(&self.metadata, string(item, "package")?)?;
            let label = &labels[string(item, "id")?];
            let mut deps = BTreeSet::new();
            for dependency in array(item, "dependencies")? {
                let id = string(dependency, "id")?;
                if let Some(name) = labels.get(id) {
                    deps.insert(name);
                } else if !array(unit, "cairo_plugins")?
                    .iter()
                    .any(|p| p["component_dependency_id"] == id)
                {
                    bail!("missing dependency edge for {label}");
                }
            }
            let origin = string(pkg, "source")?.split('+').next().context("empty source")?;
            let entry =
                Path::new(string(item, "source_path")?).strip_prefix(string(pkg, "root")?)?;
            let fields = json!({"origin":origin,"edition":pkg["edition"],"entry":entry,
                               "cfg":item["cfg"],"dependencies":deps});
            ensure!(graph.insert(label, fields).is_none(), "ambiguous project dependency {label}");
        }
        Ok((
            result,
            json!({"components":graph,"cfg":unit["cfg"],"compiler":unit["compiler_config"],
                           "params":unit["target"]["params"]}),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_error_has_no_warnings_in_front_of_it() {
        let text = "    Blocking waiting for file lock on package cache\nwarn: a\nerror: b\n  c\n";
        assert_eq!(errors(text), "error: b\n  c\n");
        assert_eq!(errors("warn: only this\n"), "warn: only this\n");
        assert_eq!(errors(""), "");
        let text = "warn: x\n\nCairo version required: =2.6.3\nCairo version of Scarb: 2.22.0\n";
        assert_eq!((asked(text), asked("warn: x\n")), (Some("=2.6.3"), None));
    }

    #[test]
    fn warnings_come_before_the_metadata() {
        let read = |text| document(text).expect("metadata");
        assert_eq!(read("{\"version\": 1}\n"), ("", json!({"version": 1})));
        let warnings = "warn: unknown manifest field `lib.path`\nwarn: {}\n";
        let text = format!("{warnings}{{\n  \"version\": 1\n}}\n");
        assert_eq!(read(&text), (warnings, json!({"version": 1})));
        for bad in ["", "warn: x\n", "warn: x\n{", "{} {}"] {
            assert!(document(bad).is_err(), "{bad:?}");
        }
        assert_eq!(once("warn: a\n\nwarn: b\nc\n\nwarn: a\n"), "warn: a\nwarn: b\nc\n");
        assert_eq!(once(""), "");
        assert!(format!("{:#}", document("warn: x\n").expect_err("no JSON")).contains("warn: x"));
    }
}
