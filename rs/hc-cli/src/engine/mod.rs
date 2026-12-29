//! The optimizer engine. It has one rule library (`rules`), one search (`search`) and one
//! certificate (`certificate`). A build writes a bundle: the source, the output of each rule, its
//! witness and the certificate. A replay takes the same files from a bundle and needs the checker
//! and, for contracts, the official prices. It never runs a rule or a search.

mod body;
mod branches;
mod certificate;
mod contract;
mod deploy;
mod divisions;
mod emit;
mod front;
mod hash_cse;
mod inline;
mod joins;
mod keep;
pub(crate) mod lab;
mod narrow;
mod offchain;
mod pattern;
mod price;
mod products;
mod refund;
mod reuse;
mod rules;
mod search;
mod share;
pub(crate) mod store;
mod summary;
mod tail;
mod widths;

use std::fs;
use std::io::IsTerminal;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicBool, Ordering};

use anyhow::{Context, Result, anyhow, bail, ensure};
use hc_compile::{certificate as backend, ir};
use hc_core::CairoTarget;
use hc_sierra::SierraProgram;
use serde_json::{Value, json};

use crate::checked::Evidence;
use crate::exit::{ERROR, No};
use crate::problem::{self, Code, Problem};
use crate::report::Sink;
use crate::{Frontend, Reading, frontend_bytes, tool};
use store::Store;

const PRODUCER: &str = "hc 0.0.0";

#[derive(Debug, clap::Args)]
#[allow(clippy::struct_excessive_bools)] // Each flag is an independent CLI policy.
pub(crate) struct Options {
    /// Cairo lowering and metadata profile (2.22.0).
    #[arg(long, value_name = "VERSION")]
    target_cairo: Option<CairoTarget>,
    /// Compile without a gas counter. This is another program, and more checks can accept it.
    #[arg(long)]
    no_gas: bool,
    /// The source is a Starknet contract: a class file, a Cairo file or a project, or versioned
    /// Sierra JSON without debug annotations. The network compiles the result with the stock
    /// compiler, so it is ordinary Sierra, with a new class hash, new charges and new withdrawal
    /// thresholds.
    #[arg(long)]
    contract: bool,
    /// Preserve the original metered Sierra and charges. Enable checked
    /// stack and branch compaction. Requires complete lowering evidence.
    #[arg(long)]
    preserve_gas: bool,
    /// Enable a second checked lowering with a six-cell u128 product
    /// verifier. Changes range-check consumption. Off-chain only.
    #[arg(long, requires = "preserve_gas")]
    compact_products: bool,
    /// Check the short product verifier plus biased division by positive
    /// singleton bounded integers. Off-chain, using original Sierra gas.
    #[arg(long, requires = "preserve_gas", conflicts_with = "compact_products")]
    compact_arithmetic: bool,
    /// Trusted hc-oracle gas-costs table for the exact source, also required on replay.
    #[arg(long, value_name = "FILE", requires = "preserve_gas")]
    costs: Option<PathBuf>,
    /// The price of each Starknet entry point, by statement. For --contract, or for Sierra input
    /// with --preserve-gas and v2 trusted costs.
    #[arg(long, value_name = "FILE")]
    entry_costs: Option<PathBuf>,
    /// Supply versioned Sierra JSON directly, skipping the Cairo front end.
    #[arg(long, conflicts_with = "frontend")]
    sierra: bool,
    /// Select the Cairo front end. Compare requires native Sierra to agree with
    /// the selected Cairo version after renumbering declarations. Native is the default.
    #[arg(long, value_name = "NAME", value_enum)]
    frontend: Option<Frontend>,
    /// Refuse a partial Sierra-to-CASM certificate at any included lowering.
    #[arg(long)]
    require_complete: bool,
    /// Refuse a program whose proof uses an assumption named `external_*`.
    #[arg(long, requires = "require_complete")]
    reject_external: bool,
    /// Fail with exit code 1 if no change was accepted.
    #[arg(long)]
    require_rewrite: bool,
    /// Also show in a terminal what the search tried. A log has these lines without this option.
    #[arg(long)]
    details: bool,
    /// Use only these rules, or none. The order is fixed. On replay, refuse any other rule.
    #[arg(long, value_delimiter = ',', value_name = "RULE")]
    rules: Option<Vec<String>>,
    /// Also use the rules of this file (docs/optimization-lab.md). They run after the others, but
    /// for the refunds, and the comparison of gas decides about each use. Also needed on replay.
    #[arg(long, value_name = "FILE", requires = "contract", conflicts_with = "allow_dearer")]
    pattern: Vec<PathBuf>,
    /// Run each version of the code on these arguments (separated by commas) in the official VM,
    /// and keep the one with the fewest steps. May be repeated. Off-chain only.
    #[arg(long, value_name = "ARGS", requires = "no_gas")]
    sample: Vec<String>,
    /// Start from this structured CASM for the given Sierra. The report then says nothing about
    /// the lowering.
    #[arg(long, value_name = "FILE", requires = "sierra", conflicts_with = "require_complete")]
    ir: Option<PathBuf>,
    /// For contracts, skip the comparison of gas and keep all accepted rewrites. By default a site is refused if it can cost more
    /// gas on some path, up to the point where the old program runs out of gas. After that point
    /// the new one may run on and use more.
    #[arg(long, requires = "contract")]
    allow_dearer: bool,
    /// Leave out a refund site that saves less gas than this for each new statement, by an estimate,
    /// unless the others need it. If it only helps calls that panic, it has to save fifty times that.
    #[arg(long, value_name = "GAS", default_value_t = 100, requires = "contract")]
    refund_yield: u32,
    /// Print the full report as JSON.
    #[arg(long)]
    pub(crate) json: bool,
    /// Also write the JSON report to a file.
    #[arg(long, value_name = "FILE")]
    report: Option<PathBuf>,
}

impl Options {
    fn rules(&self) -> Option<&[String]> {
        self.rules.as_deref()
    }

    /// The three groups of rules exclude each other, and each has its own inputs.
    fn validate(&self) -> Result<()> {
        let groups = [self.no_gas, self.preserve_gas, self.contract];
        ensure!(
            groups.iter().filter(|on| **on).count() == 1,
            "say what the program is for, with exactly one of these options: --no-gas for a program \
             that you run without a gas counter, --preserve-gas with --costs FILE for one that keeps \
             its gas, or --contract for the Sierra of a Starknet contract"
        );
        ensure!(self.preserve_gas == self.costs.is_some(), "--preserve-gas needs --costs");
        if self.contract {
            ensure!(
                self.frontend.is_none() && !self.require_complete && self.ir.is_none(),
                "--contract rewrites Sierra and lowers nothing"
            );
        } else {
            ensure!(
                self.entry_costs.is_none() || (self.preserve_gas && self.sierra),
                "--entry-costs needs --contract, or --preserve-gas --sierra"
            );
        }
        Ok(())
    }
}

/// Whether the file would be in this directory, however the user writes the two paths.
fn inside(file: &Path, dir: &Path) -> bool {
    let real = |path: &Path| path.canonicalize().or_else(|_| std::path::absolute(path));
    let parent = file.parent().filter(|parent| !parent.as_os_str().is_empty());
    match (real(parent.unwrap_or(Path::new("."))), real(dir)) {
        (Ok(parent), Ok(dir)) => parent.starts_with(dir),
        _ => file.starts_with(dir),
    }
}

/// Whether to write a bundle or to check one, with the class file that will be declared.
#[derive(Clone, Copy)]
pub(crate) enum Mode<'a> {
    Build,
    Verify(Option<&'a Path>),
}

impl Mode<'_> {
    /// A bundle that does not pass is the answer no, and not a fault of `hc verify`.
    fn judged(self, error: anyhow::Error) -> anyhow::Error {
        if matches!(self, Self::Verify(_)) { No::from_check(error) } else { error }
    }
}

/// Whether `--details` was given.
static DETAILS: AtomicBool = AtomicBool::new(false);

/// A line about the search, for people who work on the rules. Most of them name something that was not
/// used, and in a terminal they would stand before the answer and look like errors.
fn detail(line: std::fmt::Arguments<'_>) {
    if DETAILS.load(Ordering::Relaxed) || !std::io::stderr().is_terminal() {
        eprintln!("{line}");
    }
}

/// `hc optimize`, or `hc verify` with the source that the user trusts.
pub(crate) fn run(source: &Path, dir: &Path, options: &Options, mode: Mode<'_>) -> ExitCode {
    let (command, class) = match mode {
        Mode::Build => ("optimize", None),
        Mode::Verify(class) => ("verify", class),
    };
    DETAILS.store(options.details, Ordering::Relaxed);
    let mut inputs = vec![source, dir];
    inputs.extend(class);
    inputs.extend(options.pattern.iter().map(PathBuf::as_path));
    let single = [&options.costs, &options.entry_costs, &options.ir];
    inputs.extend(single.into_iter().flatten().map(PathBuf::as_path));
    let sink = Sink {
        command,
        json: options.json,
        report: options.report.as_ref(),
        markdown: None,
        inputs,
    };
    let usage = |reason: String| {
        let next = format!("`hc {command} --help` lists the options");
        anyhow::Error::from(Problem::new(Code::Usage, reason, next))
    };
    let make = || {
        options.validate().map_err(|error| {
            let reason = format!("{error:#}");
            if [options.no_gas, options.preserve_gas, options.contract] != [false; 3] {
                return usage(reason);
            }
            let class = source.to_string_lossy().ends_with(crate::same::SUFFIX);
            let next = if class {
                "add --contract, because the source is a contract class".to_owned()
            } else {
                format!(
                    "add --contract for a Starknet contract, or --no-gas for a program that you run without a \
                     gas counter. `hc {command} --help` has examples"
                )
            };
            Problem::new(Code::Usage, reason, next).into()
        })?;
        readable(source, options)?;
        let store = Store::open(dir, matches!(mode, Mode::Verify(_)))?;
        let bundle = if options.contract {
            contract(store, source, dir, options, mode)
        } else {
            offchain(store, source, dir, options, mode)
        };
        let mut report = bundle.map_err(|error| mode.judged(error))?;
        report["result"] = json!(summary::result(&report));
        report["next"] = json!(summary::next(&report));
        Ok((report, 0))
    };
    // A bundle has only the files that `hc verify` checks.
    let done = if options.report.as_ref().is_some_and(|file| inside(file, dir)) {
        Err(usage(format!("--report cannot be a file in the bundle {}", dir.display())))
    } else {
        let text = |report: &Value| summary::text(report, dir, matches!(mode, Mode::Verify(_)));
        sink.run(make, text, |_| String::new())
    };
    done.unwrap_or_else(|error| problem::print(command, options.json, ERROR, &error))
}

/// The pipeline for contracts, which gives the manifest. `source` is a class, Sierra or Cairo.
fn contract(
    mut store: Store,
    source: &Path,
    dir: &Path,
    options: &Options,
    mode: Mode<'_>,
) -> Result<Value> {
    // Any other file is Sierra.
    let cairo = source.is_dir() || source.extension().is_some_and(|e| e == "cairo" || e == "toml");
    let mut original = None;
    let origin = if cairo && !options.sierra {
        front::origin(&store, source)?
    } else {
        let bytes = fs::read(source).with_context(|| format!("reading {}", source.display()))?;
        original = deploy::Original::read(&store, source, &bytes)?;
        let sierra = match &original {
            Some(class) => fs::read(&class.decoded.files[0])?,
            None => bytes,
        };
        front::Origin { path: source, sierra, facts: vec![] }
    };
    if original.is_some() && options.entry_costs.is_some() {
        let reason = "a contract class has the entry points itself";
        bail!(Problem::new(Code::Usage, reason, "remove --entry-costs"));
    }
    if matches!(mode, Mode::Verify(_)) {
        same_source(&store, source, &origin.sierra, options)?;
    }
    let written = lab::written(&options.pattern)?;
    let settings = contract::Options {
        written: &written,
        entry_costs: original
            .as_ref()
            .map(|class| &class.decoded.files[1])
            .or(options.entry_costs.as_ref()),
        source: (!origin.facts.is_empty()).then_some(source),
        rules: options.rules(),
        allow_dearer: options.allow_dearer,
        refund_yield: options.refund_yield,
        require_rewrite: options.require_rewrite,
        quiet: false,
        payer: contract::Payer::Host,
    };
    let mut report = contract::run(&mut store, &origin, &settings)?;
    store.json("manifest.json", &report)?;
    if let Mode::Verify(class) = mode {
        report["class"] = match (class, &original) {
            (Some(path), Some(original)) => original.declares(&store, path)?,
            (Some(_), None) => {
                let reason = "--class needs the original contract class in --against, because a \
                              Sierra program does not have the selectors and the ABI";
                bail!(Problem::new(Code::Usage, reason, "give the original class to --against"));
            }
            (None, _) => json!("not compared"),
        };
    }
    store.finish(dir)?;
    Ok(report)
}

/// The pipeline for off-chain programs, which gives the manifest.
fn offchain(
    mut store: Store,
    source: &Path,
    dir: &Path,
    options: &Options,
    mode: Mode<'_>,
) -> Result<Value> {
    let bytes = if options.sierra {
        fs::read(source).with_context(|| format!("reading {}", source.display()))?
    } else {
        front_end(source, options)?
    };
    if matches!(mode, Mode::Verify(_)) {
        same_source(&store, source, &bytes, options)?;
    }
    let report = pipeline(&mut store, &bytes, options)?;
    store.finish(dir)?;
    Ok(report)
}

/// The option that a manifest names by its format.
fn made_with(format: &str) -> &'static str {
    match format {
        "hc-offchain/v1" => "--no-gas",
        "hc-offchain/metered/v1" => "--preserve-gas --costs FILE",
        "hc-offchain/products/v1" => "--preserve-gas --costs FILE --compact-products",
        "hc-offchain/arithmetic/v1" => "--preserve-gas --costs FILE --compact-arithmetic",
        _ => "--contract",
    }
}

/// Before a replay, say why the source that the caller trusts does not belong to the bundle. The
/// replay would refuse it too, but only name a file. The manifest is not trusted. It only
/// helps to find the reason.
fn same_source(store: &Store, source: &Path, bytes: &[u8], options: &Options) -> Result<()> {
    const BASE: &str = "base.sierra.json";
    let kept = store.supplied(BASE);
    if kept == Some(bytes) {
        return Ok(());
    }
    let other = |reason: String, next: String| {
        let name = source.display();
        Err(Problem::new(
            Code::OtherInput,
            format!("the bundle does not belong to {name} with these options: {reason}"),
            next,
        )
        .into())
    };
    let Some(kept) = kept else {
        return other(format!("it has no {BASE}"), "make the bundle again with hc optimize".into());
    };
    let manifest: Option<Value> =
        store.supplied("manifest.json").and_then(|bytes| serde_json::from_slice(bytes).ok());
    let named = manifest.as_ref().and_then(|value| value["format"].as_str()).map(made_with);
    let now = [("--no-gas", options.no_gas), ("--contract", options.contract)];
    let now = now.iter().find(|(_, on)| *on).map_or("--preserve-gas", |(name, _)| name);
    if let Some(made) = named.filter(|made| made.split(' ').next() != Some(now)) {
        return other(
            format!("it was made with {made} and not with {now}"),
            format!("give hc verify the options of hc optimize: {made}"),
        );
    }
    let used = options.frontend.unwrap_or(Frontend::Native);
    let another = match used {
        Frontend::Native => Some((Frontend::Upstream, "native", "upstream")),
        Frontend::Upstream => Some((Frontend::Native, "upstream", "native")),
        Frontend::Compare => None,
    };
    if let Some((frontend, now, made)) = another.filter(|_| !options.sierra && !options.contract) {
        let target = options.target_cairo.unwrap_or(CairoTarget::DEFAULT);
        let gas = options.preserve_gas;
        // The same two ways as in `front_end`, because their bytes differ.
        let found = if matches!(frontend, Frontend::Upstream) && is_cairo(source) {
            crate::certify::official(source, gas).ok()
        } else {
            let input = frontend_bytes(source, frontend, &Reading::lenient(gas, target), None);
            input.ok().map(|input| input.bytes)
        };
        if found.is_some_and(|bytes| bytes == kept) {
            return other(
                format!("it was made with --frontend {made}, and this command used {now}"),
                format!("add --frontend {made}"),
            );
        }
    }
    other(
        "it compiles to another program than the one in the bundle".into(),
        "compare the source with the one that was optimized. If the change is right, make a new \
         bundle with hc optimize"
            .into(),
    )
}

/// Find a wrong path here. The messages of the front ends about it name their own files and codes.
fn readable(source: &Path, options: &Options) -> Result<()> {
    let name = source.display();
    let meta = source.metadata().with_context(|| format!("opening {name}"))?;
    let usage = |what: &str, next: &str| {
        Err(Problem::new(Code::Usage, format!("{name} {what}"), next.to_owned()).into())
    };
    if options.sierra {
        return Ok(());
    }
    if meta.is_dir() {
        let project = ["Scarb.toml", "cairo_project.toml"];
        if !project.iter().any(|file| source.join(file).is_file()) {
            return usage("has no Scarb.toml", "give a .cairo file or a Scarb project");
        }
    }
    if options.contract || source.extension().is_none_or(|x| x != "json") {
        return Ok(());
    }
    if name.to_string().ends_with(".contract_class.json") {
        return usage(
            "is a contract class",
            "add --contract, and no other option for the kind of program",
        );
    }
    usage("is not Cairo source", "if it is a Sierra program, add --sierra")
}

/// Whether the path is a Cairo file or a Scarb project, and not compiled Sierra.
fn is_cairo(source: &Path) -> bool {
    source.extension().is_some_and(|x| x == "cairo")
        || source.file_name().is_some_and(|name| name == "Scarb.toml")
        || source.join("Scarb.toml").is_file()
}

/// Compile Cairo source to Sierra. If only the official front end can do it, the error says how to use it.
fn front_end(source: &Path, options: &Options) -> Result<Vec<u8>> {
    let (gas, frontend) = (options.preserve_gas, options.frontend.unwrap_or(Frontend::Native));
    if matches!(frontend, Frontend::Upstream) && is_cairo(source) {
        return crate::certify::official(source, gas);
    }
    let target = options.target_cairo.unwrap_or(CairoTarget::DEFAULT);
    match frontend_bytes(source, frontend, &Reading::lenient(gas, target), None) {
        Ok(input) => {
            input.warn();
            Ok(input.bytes)
        }
        Err(e) if matches!(frontend, Frontend::Native) => {
            let command = crate::upstream::command(&["--frontend", "upstream"]);
            Err(crate::certify::advise(source, gas, e, Some(&command)))
        }
        Err(e) => Err(e.error()),
    }
}

struct Lowering {
    program: SierraProgram,
    casm: Value,
    ir: Option<Value>,
    scope: String,
}

// A successful exit without the precise stage verdict is not acceptance.
fn check_partial(store: &Store, files: [&str; 3]) -> Result<()> {
    let mut cmd = Command::new(tool("HC_CHECK", "hc-check"));
    cmd.arg("sierra-casm").args(files.map(|name| store.path(name))).arg("--no-gas");
    let out = crate::process::output(&mut cmd).context("cannot run hc-check (set HC_CHECK)")?;
    let prefix = format!("{}: accepted: sierra-casm v1 (partial),", store.path(files[2]).display());
    ensure!(
        out.status.success() && out.stdout.starts_with(prefix.as_bytes()),
        "hc-check sierra-casm did not accept ({}): {}{}",
        out.status,
        String::from_utf8_lossy(&out.stderr).trim(),
        String::from_utf8_lossy(&out.stdout).trim()
    );
    Ok(())
}

// Recover each digest from the in-memory snapshot to be published or
// compared. A path-prefixed success message cannot stand in for a receipt.
// Recreate this evidence on every replay, preserving existing v1 bundles.
fn check_complete(
    store: &mut Store,
    stage: &str,
    names: [&str; 3],
    reject_external: bool,
    costs: Option<&[u8]>,
) -> Result<()> {
    let [s, c, t] = names;
    let evidence = Evidence {
        sierra: store.bytes(s)?,
        casm: store.bytes(c)?,
        cert: store.bytes(t)?,
        meta: costs.map(|_| store.bytes("base.meta.json")).transpose()?,
        ir: None,
    };
    let mut cmd = Command::new(tool("HC_CHECK", "hc-check"));
    let compact = matches!(stage, "products" | "arithmetic");
    let mode = match stage {
        "products" => "sierra-casm-products",
        "arithmetic" => "sierra-casm-arithmetic",
        _ => "sierra-casm-complete",
    };
    cmd.arg(mode).args(names.map(|name| store.path(name)));
    if let Some(table) = costs {
        // Do not supply the cost table from the bundle. On replay a
        // fresh caller-selected table must agree with the bound receipt.
        let trusted = store.path("trusted.costs.json");
        fs::write(&trusted, table)?;
        cmd.arg("--meta").arg(store.path("base.meta.json")).arg("--costs").arg(trusted);
    } else {
        cmd.arg("--no-gas");
    }
    let output =
        crate::process::output(cmd.arg("--json")).context("cannot run hc-check (set HC_CHECK)")?;
    if !output.status.success() {
        let why = String::from_utf8_lossy(&output.stderr);
        let why = format!("hc-check rejected {stage} lowering ({}): {}", output.status, why.trim());
        // A status without a reason is a broken program and not an answer.
        let answer = output.status.code() == Some(1) && why.contains(": rejected: ");
        return Err(if answer { No::because(why) } else { anyhow!(why) });
    }
    let scopes = if compact {
        evidence.verify_compact_receipt(
            &output.stdout,
            costs.context("compact lowering needs trusted charges")?,
            reject_external,
            stage == "arithmetic",
        )?
    } else {
        evidence.verify_receipt(&output.stdout, costs, reject_external)?
    };
    if costs.is_some() {
        store.put(&format!("{stage}.receipt.json"), output.stdout)?;
    }
    detail(format_args!("{stage} Sierra-to-CASM proof scopes: {}", Value::Object(scopes)));
    Ok(())
}

fn lower(store: &mut Store, stage: &str, bytes: &[u8], options: &Options) -> Result<Lowering> {
    let program = hc_sierra::parse_json(bytes).map_err(|e| anyhow!("{e}"))?;
    let target = options.target_cairo.unwrap_or(CairoTarget::DEFAULT);
    let metered = options.preserve_gas;
    let compact = matches!(stage, "products" | "arithmetic");
    ensure!(!metered || stage == "base" || compact, "metered Sierra rewrite forbidden");
    if compact {
        ensure!(
            metered
                && (if stage == "arithmetic" {
                    options.compact_arithmetic
                } else {
                    options.compact_products
                }),
            "compact lowering not enabled"
        );
        ensure!(store.bytes("base.sierra.json")? == bytes, "metered Sierra changed");
    }
    let entries = options
        .entry_costs
        .as_ref()
        .map(|path| -> Result<_> {
            hc_core::entry::parse(&fs::read_to_string(path)?)
                .map_err(anyhow::Error::msg)
                .context("invalid --entry-costs")
        })
        .transpose()?;
    let costs = crate::checked::read_costs(options.costs.as_deref(), entries.as_ref(), target)?;
    let code = if compact {
        let receipt: Value = serde_json::from_slice(store.bytes("base.receipt.json")?)?;
        ensure!(
            receipt["costs_sha256"]
                == hc_core::sha256_hex(costs.as_deref().context("missing charge table")?),
            "different arithmetic charges"
        );
        if options.compact_arithmetic {
            hc_compile::compiler::compile_compact_arithmetic(&program, &entries.unwrap_or_default())
        } else {
            hc_compile::compiler::compile_compact_products(&program, &entries.unwrap_or_default())
        }
    } else if let Some(budgets) = &entries {
        hc_compile::compile_with_entry_costs(&program, budgets)
    } else {
        hc_compile::compile_with_gas(&program, metered)
    }
    .map_err(|e| anyhow!("{e}"))?;
    if metered {
        let meta = backend::gas_meta_for(target, &program, &code, bytes);
        if compact {
            ensure!(
                store.bytes("base.meta.json")? == crate::canonical(&meta)?,
                "different metering"
            );
        } else {
            store.put("base.meta.json", crate::canonical(&meta)?)?;
        }
    }
    let casm = backend::casm_artifact(&code, PRODUCER).map_err(anyhow::Error::msg)?;
    let cert = backend::v1_for(target, &program, &code, backend::Claims::Registry)
        .map_err(anyhow::Error::msg)?;
    let scope = cert["scope"].as_str().context("missing certificate scope")?.to_owned();
    ensure!(matches!(scope.as_str(), "complete" | "partial"), "unknown certificate scope");
    if options.require_complete || metered {
        crate::checked::require_complete(&program, &cert)
            .with_context(|| format!("checking {stage} lowering"))?;
    }
    let s = if compact { "base.sierra.json".to_owned() } else { format!("{stage}.sierra.json") };
    let c = format!("{stage}.casm.json");
    let t = format!("{stage}.cert.json");
    if !compact {
        store.put(&s, bytes.to_vec())?;
    }
    store.json(&c, &casm)?;
    store.json(&t, &cert)?;
    if scope == "complete" {
        check_complete(store, stage, [&s, &c, &t], options.reject_external, costs.as_deref())?;
    } else {
        check_partial(store, [&s, &c, &t])?;
    }
    let ir = match ir::o2_document(&program, &code, metered) {
        Ok(doc) => {
            ensure!(
                ir::assemble_o2(&doc, PRODUCER).map_err(anyhow::Error::msg)? == casm,
                "structured CASM round-trip differs from lowering"
            );
            store.json(&format!("{stage}.ir.json"), &doc)?;
            Some(doc)
        }
        Err(why) if why.starts_with("o2-casm/v0 cannot represent") => None,
        Err(why) => bail!(why),
    };
    Ok(Lowering { program, casm, ir, scope })
}

/// Lower Sierra that a rule wrote. It may add declarations but not change a signature.
fn relower(
    store: &mut Store,
    base: &SierraProgram,
    bytes: &[u8],
    options: &Options,
) -> Result<Lowering> {
    let rewritten = lower(store, "o1", bytes, options)?;
    ensure!(rewritten.ir.is_some(), "no structured CASM for O1");
    let program = &rewritten.program;
    ensure!(
        program.types.starts_with(&base.types) && program.libfuncs.starts_with(&base.libfuncs),
        "O1 changed existing Sierra declarations"
    );
    ensure!(
        program.functions.len() == base.functions.len()
            && program.function_names == base.function_names,
        "O1 changed the function list"
    );
    for (old, new) in base.functions.iter().zip(&program.functions) {
        ensure!(
            old.id == new.id
                && old.params == new.params
                && old.param_types == new.param_types
                && old.ret_types == new.ret_types,
            "O1 changed a function signature"
        );
    }
    Ok(rewritten)
}

fn compact_candidate(base: &Lowering, options: &Options) -> Result<bool> {
    Ok((options.compact_products || options.compact_arithmetic)
        && base.ir.is_some()
        && (base.program.statements.iter().any(|stmt| match stmt {
            hc_sierra::Statement::Invoke(inv) => base
                .program
                .libfunc(inv.libfunc)
                .is_some_and(|d| d.generic == "u128_mul_guarantee_verify"),
            hc_sierra::Statement::Return(_) => false,
        }) || (options.compact_arithmetic
            && hc_compile::compiler::has_constant_division(&base.program)
                .map_err(|e| anyhow!("{e}"))?)))
}

/// Code that the caller compiled, with the Sierra it came from. Nothing here checks that lowering.
fn given(store: &mut Store, bytes: &[u8], path: &Path, options: &Options) -> Result<Lowering> {
    let program = hc_sierra::parse_json(bytes).map_err(|e| anyhow!("{e}"))?;
    let doc: Value = serde_json::from_slice(
        &fs::read(path).with_context(|| format!("reading {}", path.display()))?,
    )?;
    ensure!((doc["gas"] == true) == options.preserve_gas, "the gas flag of --ir differs");
    let casm = ir::assemble_o2(&doc, PRODUCER).map_err(anyhow::Error::msg)?;
    store.put("base.sierra.json", bytes.to_vec())?;
    store.json("base.casm.json", &casm)?;
    store.json("base.ir.json", &doc)?;
    Ok(Lowering { program, casm, ir: Some(doc), scope: "given".into() })
}

fn pipeline(store: &mut Store, source: &[u8], options: &Options) -> Result<Value> {
    let base = match &options.ir {
        Some(path) => given(store, source, path, options)?,
        None => lower(store, "base", source, options)?,
    };
    let mut scopes = json!({"base":base.scope});
    let mut rewrites = Vec::new();
    let mut code = String::from("base.ir.json");
    let mut doc = base.ir.clone();
    if options.ir.is_none() && compact_candidate(&base, options)? {
        let stage = if options.compact_arithmetic { "arithmetic" } else { "products" };
        let short = lower(store, stage, source, options)?;
        ensure!(
            short.casm["bytecode"].as_array().context("missing compact bytecode")?.len()
                < base.casm["bytecode"].as_array().context("missing base bytecode")?.len(),
            "compact lowering did not shrink code"
        );
        scopes[stage] = json!(short.scope);
        rewrites.push(stage);
        code = format!("{stage}.ir.json");
        doc = Some(short.ir.context("missing structured compact lowering")?);
    }
    let mut casm = base.casm;
    let structured = doc.is_some();
    let mut checked = Value::Null;
    if let Some(doc) = doc {
        let target = options.target_cairo.unwrap_or(CairoTarget::DEFAULT);
        let start = code.clone();
        let state = offchain::State { sierra: "base.sierra.json".into(), code, doc, scope: None };
        let settings =
            offchain::Options { rules: options.rules(), target, samples: &options.sample };
        let program = &base.program;
        let (steps, end) =
            offchain::run(store, program, state, &settings, &|store: &mut Store, bytes: &[u8]| {
                relower(store, program, bytes, options)
            })?;
        if let Some(scope) = &end.scope {
            scopes["o1"] = json!(scope);
        }
        for step in &steps {
            rewrites.push(step.rule);
        }
        let group = if options.preserve_gas { "metered" } else { "offchain" };
        certificate::write(store, group, target, ["base.sierra.json", &start], &steps)?;
        checked = certificate::verify(store, steps.len(), None)?["steps"].take();
        casm = ir::assemble_o2(&end.doc, PRODUCER).map_err(anyhow::Error::msg)?;
        store.json("output.ir.json", &end.doc)?;
    }
    if options.require_rewrite && rewrites.is_empty() {
        return Err(No::because("no checked rewrite available"));
    }
    store.json("output.casm.json", &casm)?;
    let report = json!({
        "format": if options.compact_arithmetic {"hc-offchain/arithmetic/v1"} else if options.compact_products {"hc-offchain/products/v1"} else if options.preserve_gas {"hc-offchain/metered/v1"} else {"hc-offchain/v1"},
        "gas":options.preserve_gas,"lowering":scopes,"rewrites":rewrites,"steps":checked,
        "structured":structured,"sierra_sha256":hc_core::sha256_hex(source),
        "output_words":casm["bytecode"].as_array().context("missing bytecode")?.len(),
    });
    let mut manifest = report.clone();
    manifest["sha256"] = json!(store.hashes());
    store.json("manifest.json", &manifest)?;
    Ok(report)
}
