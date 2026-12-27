//! Native offline workspace builds. Scarb resolves the graph, hc-hs produces
//! the placed program and Sierra, and the normal Rust driver performs lowering.
//! Replay reconstructs filenames and content from an independent workspace.

mod graph;
mod locked;

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

pub(crate) use self::graph::{Selection, Snapshot, Workspace};
use self::graph::{package, string};
use crate::engine::store::Store;
use crate::scratch::Scratch;
use crate::{
    Backend, ClaimsArg, Failure, FrontInput, Frontend, Reading, checked, compile, frontend_bytes,
    lir,
};

#[derive(Debug, clap::Args)]
pub(crate) struct Options {
    #[command(flatten)]
    selection: Selection,
    /// Fresh output directory, or an existing build to check with --verify.
    #[arg(short = 'o', long)]
    out: PathBuf,
    /// Rebuild from current inputs and require an exact match to all supplied files.
    #[arg(long)]
    verify: bool,
    #[command(flatten)]
    evidence: Evidence,
}

#[expect(
    clippy::struct_excessive_bools,
    reason = "Independent CLI switches for metering and the two proof stages"
)]
#[derive(Debug, clap::Args)]
struct Evidence {
    /// Disable automatic withdrawals even if the selected profile enables them.
    #[arg(long)]
    no_gas: bool,
    /// Directory of verifier-supplied <package>.<kind>.<target>.costs.json files.
    #[arg(long, requires = "require_complete", conflicts_with = "no_gas")]
    costs: Option<PathBuf>,
    /// Directory of <package>.<kind>.<target>.entries.json files.
    #[arg(long, conflicts_with = "no_gas")]
    entry_costs: Option<PathBuf>,
    /// Require dual production and the complete Lean lowering verdict for every unit.
    #[arg(long)]
    require_complete: bool,
    /// Require a matching placed Lowered receipt for every native compilation.
    #[arg(long, requires = "require_complete")]
    require_lir: bool,
    /// Disallow every external proof scope.
    #[arg(long, requires = "require_complete")]
    reject_external: bool,
}

impl Evidence {
    fn backend(
        &self,
        workspace: &Workspace,
        key: &str,
        unit: &Value,
        store: &mut Store,
    ) -> Result<Backend> {
        let gas =
            unit["compiler_config"]["enable_gas"].as_bool().context("missing Scarb enable_gas")?
                && !self.no_gas;
        ensure!(
            gas || (self.costs.is_none() && self.entry_costs.is_none()),
            "unexpected gas inputs for unmetered target {key}"
        );
        let costs = self.costs.as_ref().map(|dir| bind(store, dir, key, "costs")).transpose()?;
        let options = Backend {
            target_cairo: Some(workspace.target),
            no_gas: !gas,
            cert_v1: Some(format!("{key}.cert.json").into()),
            gas_meta: gas.then(|| format!("{key}.gas.json").into()),
            claims: Some(ClaimsArg::Registry),
            o2_ir: None,
            policy: checked::Policy::project(
                key,
                self.require_complete,
                costs,
                self.reject_external,
            ),
        };
        options.policy.validate(&options)?;
        Ok(options)
    }
}

fn bind(store: &mut Store, dir: &Path, key: &str, suffix: &str) -> Result<PathBuf> {
    let name = format!("{key}.{suffix}.json");
    let source = dir.join(&name);
    let bytes =
        fs::read(&source).with_context(|| format!("reading trusted input {}", source.display()))?;
    store.put(&name, bytes)?;
    Ok(store.path(&name))
}

pub(crate) const EXECUTABLE: &str = "executable";
/// `scarb new` makes such a project.
pub(crate) const EXECUTABLE_ADVICE: &str = "In Scarb.toml, write [lib] in place of [executable], and remove the line cairo_execute. In the \
     source, remove #[executable].";

pub(crate) fn supported(key: &str, unit: &Value) -> Result<(), Failure> {
    let plugins = unit["cairo_plugins"].as_array().context("missing plugin list")?;
    // This one has plugins too, but what to do about it is another matter.
    if unit["target"]["kind"] == EXECUTABLE {
        return Err(Failure::Unsupported(format!(
            "OBL-PROJECT-TARGET: {key} is an executable, and hc compiles only libraries. \
             {EXECUTABLE_ADVICE}"
        )));
    }
    if !plugins.is_empty() {
        let names = plugins.iter().map(plugin).collect::<Vec<_>>().join(", ");
        return Err(Failure::Unsupported(format!(
            "OBL-PROJECT-PLUGIN: unsupported Scarb plugins in {key}: {names}"
        )));
    }
    if unit["target"]["kind"] != "lib" {
        return Err(Failure::Unsupported(format!(
            "OBL-PROJECT-TARGET: packaging unavailable for {key}"
        )));
    }
    Ok(())
}

/// The name of a plugin, from `NAME VERSION (SOURCE)`.
fn plugin(plugin: &Value) -> &str {
    let id = plugin["package"].as_str().unwrap_or_default();
    id.split(' ').next().unwrap_or_default()
}

/// A target that has nothing except its source: a library or an executable. The plugin of Scarb for
/// executables adds a function around each one with `#[executable]`, and changes no other function.
pub(crate) fn plain(unit: &Value) -> bool {
    let known = |one: &Value| {
        plugin(one) == "cairo_execute"
            && one["package"].as_str().is_some_and(|id| id.ends_with(" (std)"))
    };
    matches!(unit["target"]["kind"].as_str(), Some("lib" | "executable"))
        && unit["cairo_plugins"].as_array().is_some_and(|plugins| plugins.iter().all(known))
}

/// The inputs of a unit, and the names of the ones that the front end read.
pub(crate) struct Loaded {
    snapshot: Snapshot,
    graph: Value,
    files: BTreeSet<String>,
}

impl Workspace {
    /// Run the front end on one unit. Every file that it read must be part of the snapshot.
    pub(crate) fn front(
        &self,
        unit: &Value,
        gas: bool,
        capture: Option<&lir::Capture<'_>>,
    ) -> Result<(FrontInput, Loaded), Failure> {
        let (snapshot, graph) = self.snapshot(unit)?;
        let pkg = package(&self.metadata, string(unit, "package")?)?;
        let source = Path::new(string(pkg, "manifest_path")?);
        let work = Scratch::new(&std::env::temp_dir())?;
        let metadata = work.path("metadata.json");
        let mut one = unit.clone();
        if plain(unit) {
            // For the front end, an executable is a library.
            one["target"]["kind"] = json!("lib");
        }
        let mut selected = self.metadata.clone();
        selected["compilation_units"] = json!([one]);
        fs::write(&metadata, serde_json::to_vec(&selected).context("encoding metadata")?)
            .context("staging selected compilation unit")?;
        let reading = Reading {
            allow_warnings: unit["compiler_config"]["allow_warnings"]
                .as_bool()
                .context("missing Scarb allow_warnings")?,
            metadata: Some(&metadata),
            ..Reading::strict(gas, self.target)
        };
        let input = frontend_bytes(source, Frontend::Native, &reading, capture)?;
        let files = snapshot.loaded(&input.sources, &metadata)?;
        Ok((input, Loaded { snapshot, graph, files }))
    }

    fn build_unit(
        &self,
        store: &mut Store,
        key: &str,
        unit: &Value,
        policy: &Evidence,
    ) -> Result<Value, Failure> {
        let pkg = package(&self.metadata, string(unit, "package")?)?;
        let options = policy.backend(self, key, unit, store)?;
        let gas = !options.no_gas;
        let proof = lir::Options::project(key, policy.require_lir);
        let capture = proof.capture(Frontend::Native, &options)?.context("missing project LIR")?;
        let (input, Loaded { snapshot, graph, files: loaded }) =
            self.front(unit, gas, Some(&capture))?;
        input.warn();
        let bytes = input.bytes;
        let program = hc_sierra::parse_json(&bytes).context("expected native Sierra")?;
        let entries =
            policy.entry_costs.as_ref().map(|dir| bind(store, dir, key, "entries")).transpose()?;
        let casm = format!("{key}.casm.json");
        let mut artifacts = compile(
            &bytes,
            &program,
            Path::new(&casm),
            &options,
            ClaimsArg::Registry,
            entries.as_deref(),
        )?;
        artifacts.extend(capture.collect(&bytes, &program, self.target, gas)?);
        store.put(&format!("{key}.sierra.json"), bytes)?;
        for (path, contents) in artifacts {
            store.put(path.to_str().context("expected UTF-8 artifact filename")?, contents)?;
        }
        Ok(json!({
            "name":pkg["name"],"version":pkg["version"],"name_in_profile":unit["target"]["name"],
            "kind":unit["target"]["kind"],"metered":gas,"graph":graph,
            "sources":snapshot.files,"loaded":loaded
        }))
    }
}

pub(crate) fn run(options: &Options) -> Result<(), Failure> {
    let workspace = options.selection.resolve()?;
    for (key, unit) in &workspace.units {
        supported(key, unit)?;
    }
    let mut store = Store::open(&options.out, options.verify)?;
    let mut units = serde_json::Map::new();
    for (key, unit) in &workspace.units {
        units.insert(key.clone(), workspace.build_unit(&mut store, key, unit, &options.evidence)?);
    }
    for (key, unit) in &workspace.units {
        let (snapshot, graph) = workspace.snapshot(unit)?;
        if units[key]["sources"] != json!(snapshot.files) || units[key]["graph"] != graph {
            return Err(anyhow::anyhow!("project inputs changed during build of {key}").into());
        }
    }
    let manifest = json!({
        "format":"hc-project/v1", "frontend":"native", "target":workspace.target.version(),
        "scarb":workspace.metadata["app_version_info"], "profile":workspace.profile,
        "require_complete":options.evidence.require_complete,
        "require_lir":options.evidence.require_lir,
        "reject_external":options.evidence.reject_external,
        "units":units,"sha256":store.hashes()
    });
    store.json("manifest.json", &manifest)?;
    store.finish(&options.out)?;
    let action = if options.verify { "verified" } else { "built" };
    println!("{action} {} native target(s) for Cairo {}", workspace.units.len(), workspace.target);
    Ok(())
}
