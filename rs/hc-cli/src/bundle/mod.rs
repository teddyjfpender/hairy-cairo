//! An off-chain build and its independent replay. Replay only
//! needs the lowering backend and checker (plus the source front end for
//! Cairo). Optimizer binaries and paths mentioned by certificates are never
//! used when verifying a bundle.

mod branches;
mod divisions;
mod emit;
mod hash_cse;
mod improve;
mod inline;
mod narrow;
mod products;
mod propose;
mod refund;
mod reuse;
mod share;
pub(crate) mod store;
mod tail;
pub(crate) mod traces;
mod widths;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, anyhow, bail, ensure};
use hc_compile::{certificate, ir};
use hc_core::CairoTarget;
use hc_sierra::SierraProgram;
use serde_json::{Value, json};

use crate::checked::Evidence;
use crate::{Failure, Frontend, frontend_bytes, tool};
use store::Store;

const PRODUCER: &str = "hc 0.0.0";

/// A ceiling for independent portfolio candidates. Replay still checks every supplied file.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, clap::ValueEnum)]
enum Through {
    Base,
    O1,
    O2,
    Power,
    Unroll,
    Fold,
    Product,
    Superopt,
}

#[derive(Debug, clap::Args)]
#[allow(clippy::struct_excessive_bools)] // Each flag is an independent CLI policy.
pub(crate) struct Options {
    /// Cairo lowering and metadata profile (2.22.0 or 2.19.6).
    #[arg(long, value_name = "VERSION")]
    target_cairo: Option<CairoTarget>,
    /// Select the off-chain, unmetered execution model explicitly.
    #[arg(long, required_unless_present = "preserve_gas", conflicts_with = "preserve_gas")]
    no_gas: bool,
    /// Preserve the original metered Sierra and charges. Enable checked
    /// stack and branch compaction. Requires complete lowering evidence.
    #[arg(long, requires = "costs")]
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
    #[arg(long, requires = "preserve_gas")]
    costs: Option<PathBuf>,
    /// Optional Starknet entry budgets for Sierra input. Requires v2 trusted costs.
    #[arg(long, requires_all = ["preserve_gas", "sierra"])]
    entry_costs: Option<PathBuf>,
    /// Supply versioned Sierra JSON directly, skipping the Cairo front end.
    #[arg(long, conflicts_with = "frontend")]
    sierra: bool,
    /// Select the Cairo front end. Compare requires native Sierra to agree with
    /// the selected Cairo version after renumbering declarations. Native is the default.
    #[arg(long, value_enum)]
    frontend: Option<Frontend>,
    /// Refuse a partial Sierra-to-CASM certificate at any included lowering.
    #[arg(long)]
    require_complete: bool,
    /// Refuse any external_* proof scope in a complete lowering.
    #[arg(long, requires = "require_complete")]
    reject_external: bool,
    /// Refuse a build with no accepted optimization.
    #[arg(long)]
    require_rewrite: bool,
    /// Limit the allowed rewrites. The default also considers unmetered
    /// guarded folds, narrow products and final CASM compaction.
    #[arg(long, value_enum, default_value = "superopt")]
    through: Through,
}

pub(crate) fn run(
    source: &Path,
    dir: &Path,
    options: &Options,
    verify: bool,
) -> Result<(), Failure> {
    if options.no_gas == options.preserve_gas || options.preserve_gas != options.costs.is_some() {
        return Err(anyhow!("choose --no-gas or --preserve-gas --costs <file>").into());
    }
    let mut store = Store::open(dir, verify)?;
    let bytes = if options.sierra {
        fs::read(source).with_context(|| format!("reading {}", source.display()))?
    } else {
        frontend_bytes(
            source,
            options.frontend.unwrap_or(Frontend::Native),
            options.preserve_gas,
            options.target_cairo.unwrap_or(CairoTarget::DEFAULT),
            None,
        )?
        .bytes
    };
    let report = pipeline(&mut store, &bytes, options)?;
    store.finish(dir)?;
    println!("{report}");
    Ok(())
}

struct Lowering {
    program: SierraProgram,
    casm: Value,
    ir: Option<Value>,
    scope: String,
}

// The proposer already limits its own replay. Give independent cyclic
// verification a separate deadline, including replay of supplied bundles.
// Use private files so a full output pipe cannot stall the child.
fn replay_cyclic(store: &Store, cmd: &mut Command) -> Result<std::process::Output> {
    use std::time::{Duration, Instant};

    let out = store.path("cyclic.stdout");
    let err = store.path("cyclic.stderr");
    let mut child = cmd
        .stdin(std::process::Stdio::null())
        .stdout(fs::File::create(&out)?)
        .stderr(fs::File::create(&err)?)
        .spawn()?;
    let start = Instant::now();
    loop {
        if let Some(status) = child.try_wait()? {
            return Ok(std::process::Output {
                status,
                stdout: fs::read(out)?,
                stderr: fs::read(err)?,
            });
        }
        if start.elapsed() > Duration::from_secs(30) {
            let _ = child.kill();
            child.wait()?;
            bail!("cyclic replay timed out");
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}

// A successful exit without the precise stage verdict is not acceptance.
fn check(store: &Store, stage: &str, files: &[&str], verdict: &str) -> Result<()> {
    check_profile(store, stage, files, verdict, None)
}

fn check_profile(
    store: &Store,
    stage: &str,
    files: &[&str],
    verdict: &str,
    target: Option<CairoTarget>,
) -> Result<()> {
    let mut cmd = Command::new(tool("HC_CHECK", "hc-check"));
    cmd.arg(stage);
    for name in files {
        cmd.arg(store.path(name));
    }
    if let Some(profile) = target {
        cmd.args(["--target-cairo", profile.version()]);
    }
    if stage == "sierra-casm" {
        cmd.arg("--no-gas");
    }
    let out = if target.is_some() {
        replay_cyclic(store, &mut cmd)?
    } else {
        cmd.output().context("cannot run hc-check (set HC_CHECK)")?
    };
    let last = store.path(files.last().context("empty checker invocation")?);
    let prefix = format!("{}: accepted: {verdict}", last.display());
    ensure!(
        out.status.success() && out.stdout.starts_with(prefix.as_bytes()),
        "hc-check {stage} did not accept ({}): {}{}",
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
    let output = cmd.arg("--json").output().context("cannot run hc-check (set HC_CHECK)")?;
    ensure!(
        output.status.success(),
        "hc-check rejected {stage} lowering ({}): {}",
        output.status,
        String::from_utf8_lossy(&output.stderr).trim()
    );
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
    eprintln!("{stage} Sierra-to-CASM proof scopes: {}", Value::Object(scopes));
    Ok(())
}

fn lower(store: &mut Store, stage: &str, bytes: &[u8], options: &Options) -> Result<Lowering> {
    let program = hc_sierra::parse_json(bytes).map_err(|e| anyhow!("{e}"))?;
    let target =
        crate::program_target(&program, options.target_cairo).map_err(|err| match err {
            Failure::Unsupported(why) => anyhow!("{why}"),
            Failure::Other(err) => err,
        })?;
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
        let meta = certificate::gas_meta_for(target, &program, &code, bytes);
        if compact {
            ensure!(
                store.bytes("base.meta.json")? == crate::canonical(&meta)?,
                "different metering"
            );
        } else {
            store.put("base.meta.json", crate::canonical(&meta)?)?;
        }
    }
    let casm = certificate::casm_artifact(&code, PRODUCER).map_err(anyhow::Error::msg)?;
    let cert = certificate::v1_for(target, &program, &code, certificate::Claims::Registry)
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
        check(store, "sierra-casm", &[&s, &c, &t], "sierra-casm v1 (partial),")?;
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

fn o1(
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
    check(store, "o1-loop", &["base.ir.json", "o1.ir.json"], "o1-loop, ")?;
    Ok(rewritten)
}

fn rewrite(
    store: &mut Store,
    sierra: &str,
    old: &str,
    doc: &Value,
    stage: &str,
    target: CairoTarget,
) -> Result<Option<Value>> {
    let metered = doc["gas"] == true;
    ensure!(!metered || stage == "superopt", "unavailable metered stage");
    let Some((ir, cert)) = propose::casm(store, sierra, old, stage, metered)? else {
        return Ok(None);
    };
    let new = format!("{stage}.ir.json");
    let proof = format!("{stage}.cert.json");
    ensure!(ir.get("constant_words") == doc.get("constant_words"), "changed constant segment");
    ensure!(ir["instructions"] != doc["instructions"], "empty {stage} rewrite");
    ensure!(ir.get("statements").is_none(), "stale statement map on rewrite");
    if metered {
        ensure!(
            ir["gas"] == true
                && matches!(
                    cert["format"].as_str(),
                    Some(
                        "hc-cert/casm-metered-pack/v1"
                            | "hc-cert/casm-metered-pack/v2"
                            | "hc-cert/casm-metered-pack/v3"
                            | "hc-cert/casm-metered-pack/v4"
                            | "hc-cert/casm-metered-pack/v5"
                    )
                ),
            "missing gas-preserving evidence"
        );
    } else {
        ensure!(ir.get("gas").is_none(), "unexpected gas metadata on rewrite");
    }
    if stage == "superopt" {
        let size = ir["code_size"].as_u64().context("missing superoptimizer size")?;
        ensure!(
            size <= doc["code_size"].as_u64().context("missing old size")?,
            "superoptimizer increased bytecode size"
        );
    }
    ir::assemble_o2(&ir, PRODUCER).map_err(anyhow::Error::msg)?;
    for (a, b) in doc["functions"]
        .as_array()
        .context("old functions")?
        .iter()
        .zip(ir["functions"].as_array().context("new functions")?)
    {
        ensure!(a["entry_statement"] == b["entry_statement"], "{stage} changed a Sierra entry");
    }
    store.json(&new, &ir)?;
    // Bind cyclic rewrites after canonical serialization. Replay receives its
    // target from the caller and reconstructs the lowered source independently.
    let cyclic = stage == "power"
        && (cert["format"] == "hc-cert/algebra/v1"
            || cert["loops"].as_array().is_some_and(|xs| xs.iter().any(|x| x["kind"] == "cyclic")));
    let cert = if cyclic && !store.verifying() {
        json!({
            "format": "hc-cert/algebra/v1", "field": "felt252", "gas": false,
            "target": target.version(), "source": hc_core::sha256_hex(store.bytes(sierra)?),
            "old": hc_core::sha256_hex(store.bytes(old)?),
            "new": hc_core::sha256_hex(store.bytes(&new)?), "witness": cert,
        })
    } else {
        cert
    };
    store.json(&proof, &cert)?;
    let mut args = vec![old, new.as_str(), proof.as_str()];
    if stage != "o2" {
        args.insert(0, sierra);
    }
    let replay = check_profile(
        store,
        &format!("casm-{stage}"),
        &args,
        &format!("casm-{stage}, "),
        cyclic.then_some(target),
    );
    if cyclic && !store.verifying() {
        if let Err(error) = replay {
            eprintln!("cyclic rewrite refused, retaining checked input: {error}");
            store.remove_stage(stage);
            return Ok(None);
        }
        let region = &cert["witness"]["loops"][0];
        eprintln!(
            "cyclic n={} selected {}: {}",
            region["n"], region["algorithm"], region["search"]
        );
    } else {
        replay?;
    }
    Ok(Some(ir))
}

fn specialize(
    store: &mut Store,
    base: &Lowering,
    options: &Options,
    passes: &mut Vec<&'static str>,
) -> Result<Option<Value>> {
    // Specialized checks use the original statement map. A whole-entry
    // fold consumes that map, so never specialize its output a second time.
    if !options.preserve_gas
        && let Some(doc) = &base.ir
    {
        // This cheap filter controls proposal cost only. Both building
        // and replay re-derive the full recurrence from the source.
        let scalar =
            base.program.functions.iter().any(|f| f.params.len() == 1 && f.ret_types.len() == 1);
        for (level, stage, marker) in [
            (Through::Fold, "fold", "int_range_pop_front"),
            (Through::Product, "product", "u128_guarantee_mul"),
        ] {
            if options.through >= level
                && base.program.libfuncs.iter().any(|d| {
                    d.long.generic == marker
                        || (stage == "fold" && scalar && d.long.generic == "felt252_is_zero")
                        || (stage == "fold"
                            && matches!(
                                d.long.generic.as_str(),
                                "array_slice" | "felt252_dict_squash"
                            ))
                })
                && let Some(ir) = rewrite(
                    store,
                    "base.sierra.json",
                    "base.ir.json",
                    doc,
                    stage,
                    options.target_cairo.unwrap_or(CairoTarget::DEFAULT),
                )?
            {
                passes.push(stage);
                return Ok(Some(ir));
            }
        }
    }
    Ok(None)
}

fn compact_candidate(base: &Lowering, options: &Options) -> Result<bool> {
    Ok((options.compact_products || options.compact_arithmetic)
        && options.through >= Through::Product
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

fn pipeline(store: &mut Store, source: &[u8], options: &Options) -> Result<Value> {
    let base = lower(store, "base", source, options)?;
    let mut scopes = json!({"base":base.scope});
    let mut passes = Vec::new();
    let mut specialized = specialize(store, &base, options, &mut passes)?;
    let mut chosen = None;
    if !options.preserve_gas
        && specialized.is_none()
        && options.through >= Through::O1
        && base.ir.is_some()
        && let Some(candidate) = propose::o1(store)?
    {
        match o1(store, &base.program, &candidate, options) {
            Ok(result) => {
                ensure!(
                    result.ir.as_ref().map(|d| &d["instructions"])
                        != base.ir.as_ref().map(|d| &d["instructions"]),
                    "empty O1 change"
                );
                scopes["o1"] = json!(result.scope);
                passes.push("o1-loop");
                chosen = Some(result);
            }
            Err(e) if !store.verifying() => {
                eprintln!("O1 declined, retaining base lowering: {e}");
                store.remove_stage("o1");
            }
            Err(e) => return Err(e),
        }
    }
    let short_stage = if options.compact_arithmetic { "arithmetic" } else { "products" };
    if compact_candidate(&base, options)? {
        let short = lower(store, short_stage, source, options)?;
        ensure!(
            short.casm["bytecode"].as_array().context("missing compact bytecode")?.len()
                < base.casm["bytecode"].as_array().context("missing base bytecode")?.len(),
            "compact lowering did not shrink code"
        );
        scopes[short_stage] = json!(short.scope);
        passes.push(short_stage);
        specialized = Some(short.ir.context("missing structured compact lowering")?);
    }
    let (sierra, mut current) = if options.preserve_gas && specialized.is_some() {
        ("base.sierra.json", format!("{short_stage}.ir.json"))
    } else if chosen.is_some() {
        ("o1.sierra.json", "o1.ir.json".to_owned())
    } else {
        ("base.sierra.json", "base.ir.json".to_owned())
    };
    let mut casm = base.casm;
    let mut structured = false;
    let stages: &[(Through, &str)] = if options.preserve_gas {
        &[(Through::Superopt, "superopt")]
    } else if specialized.is_some() {
        &[]
    } else {
        &[
            (Through::O2, "o2"),
            (Through::Power, "power"),
            (Through::Unroll, "unroll"),
            (Through::Superopt, "superopt"),
        ]
    };
    if let Some(mut doc) = specialized.or_else(|| chosen.and_then(|l| l.ir)).or(base.ir) {
        for &(level, stage) in stages {
            if level > options.through {
                break;
            }
            if let Some(next) = rewrite(
                store,
                sierra,
                &current,
                &doc,
                stage,
                options.target_cairo.unwrap_or(CairoTarget::DEFAULT),
            )? {
                passes.push(stage);
                current = format!("{stage}.ir.json");
                doc = next;
            }
        }
        casm = ir::assemble_o2(&doc, PRODUCER).map_err(anyhow::Error::msg)?;
        store.json("output.ir.json", &doc)?;
        structured = true;
    }
    ensure!(!options.require_rewrite || !passes.is_empty(), "no checked rewrite available");
    store.json("output.casm.json", &casm)?;
    let report = json!({
        "format": if options.compact_arithmetic {"hc-offchain/arithmetic/v1"} else if options.compact_products {"hc-offchain/products/v1"} else if options.preserve_gas {"hc-offchain/metered/v1"} else {"hc-offchain/v1"},
        "gas":options.preserve_gas,"lowering":scopes,"rewrites":passes,
        "structured":structured,"sierra_sha256":hc_core::sha256_hex(source),
        "output_words":casm["bytecode"].as_array().context("missing bytecode")?.len(),
    });
    let mut manifest = report.clone();
    manifest["sha256"] = json!(store.hashes());
    store.json("manifest.json", &manifest)?;
    Ok(report)
}
