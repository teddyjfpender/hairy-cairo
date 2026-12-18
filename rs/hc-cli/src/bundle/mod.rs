//! An unmetered off-chain build and its independent replay. Replay only
//! needs the lowering backend and checker (plus the source front end for
//! Cairo). Optimizer binaries and paths mentioned by certificates are never
//! used when verifying a bundle.

mod propose;
mod store;

use std::fs;
use std::path::Path;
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
    #[arg(long, required = true)]
    no_gas: bool,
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
    if !options.no_gas {
        return Err(anyhow!("optimization bundles require --no-gas").into());
    }
    let mut store = Store::open(dir, verify)?;
    let bytes = if options.sierra {
        fs::read(source).with_context(|| format!("reading {}", source.display()))?
    } else {
        frontend_bytes(
            source,
            options.frontend.unwrap_or(Frontend::Native),
            false,
            options.target_cairo.unwrap_or(CairoTarget::DEFAULT),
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

// A successful exit without the precise stage verdict is not acceptance.
fn check(store: &Store, stage: &str, files: &[&str], verdict: &str) -> Result<()> {
    let mut cmd = Command::new(tool("HC_CHECK", "hc-check"));
    cmd.arg(stage);
    for name in files {
        cmd.arg(store.path(name));
    }
    if stage == "sierra-casm" {
        cmd.arg("--no-gas");
    }
    let out = cmd.output().context("cannot run hc-check (set HC_CHECK)")?;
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
    store: &Store,
    stage: &str,
    names: [&str; 3],
    reject_external: bool,
) -> Result<()> {
    let [s, c, t] = names;
    let evidence = Evidence {
        sierra: store.bytes(s)?,
        casm: store.bytes(c)?,
        cert: store.bytes(t)?,
        meta: None,
        ir: None,
    };
    let output = Command::new(tool("HC_CHECK", "hc-check"))
        .arg("sierra-casm-complete")
        .args(names.map(|name| store.path(name)))
        .args(["--no-gas", "--json"])
        .output()
        .context("cannot run hc-check (set HC_CHECK)")?;
    ensure!(
        output.status.success(),
        "hc-check rejected {stage} lowering ({}): {}",
        output.status,
        String::from_utf8_lossy(&output.stderr).trim()
    );
    let scopes = evidence.verify_receipt(&output.stdout, None, reject_external)?;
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
    let code = hc_compile::compile_with_gas(&program, false).map_err(|e| anyhow!("{e}"))?;
    let casm = certificate::casm_artifact(&code, PRODUCER).map_err(anyhow::Error::msg)?;
    let cert = certificate::v1_for(target, &program, &code, certificate::Claims::Registry)
        .map_err(anyhow::Error::msg)?;
    let scope = cert["scope"].as_str().context("missing certificate scope")?.to_owned();
    ensure!(matches!(scope.as_str(), "complete" | "partial"), "unknown certificate scope");
    if options.require_complete {
        crate::checked::require_complete(&program, &cert)
            .with_context(|| format!("checking {stage} lowering"))?;
    }
    let s = format!("{stage}.sierra.json");
    let c = format!("{stage}.casm.json");
    let t = format!("{stage}.cert.json");
    store.put(&s, bytes.to_vec())?;
    store.json(&c, &casm)?;
    store.json(&t, &cert)?;
    if scope == "complete" {
        check_complete(store, stage, [&s, &c, &t], options.reject_external)?;
    } else {
        check(store, "sierra-casm", &[&s, &c, &t], "sierra-casm v1 (partial),")?;
    }
    let ir = match ir::o2_document(&program, &code, false) {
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
) -> Result<Option<Value>> {
    let Some((ir, cert)) = propose::casm(store, sierra, old, stage)? else { return Ok(None) };
    let new = format!("{stage}.ir.json");
    let proof = format!("{stage}.cert.json");
    ensure!(ir["instructions"] != doc["instructions"], "empty {stage} rewrite");
    ensure!(
        ir.get("gas").is_none() && ir.get("statements").is_none(),
        "unexpected base metadata on rewrite"
    );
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
    store.json(&proof, &cert)?;
    let mut args = vec![old, new.as_str(), proof.as_str()];
    if stage != "o2" {
        args.insert(0, sierra);
    }
    check(store, &format!("casm-{stage}"), &args, &format!("casm-{stage}, "))?;
    Ok(Some(ir))
}

fn pipeline(store: &mut Store, source: &[u8], options: &Options) -> Result<Value> {
    let base = lower(store, "base", source, options)?;
    let mut scopes = json!({"base":base.scope});
    let mut passes = Vec::new();
    // Specialized checks use the original statement map. A whole-entry
    // fold consumes that map, so never specialize its output a second time.
    let mut specialized = None;
    if let Some(doc) = &base.ir {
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
                && let Some(ir) = rewrite(store, "base.sierra.json", "base.ir.json", doc, stage)?
            {
                passes.push(stage);
                specialized = Some(ir);
                break;
            }
        }
    }
    let mut chosen = None;
    if specialized.is_none()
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
    let (sierra, mut current) = if chosen.is_some() {
        ("o1.sierra.json", "o1.ir.json".to_owned())
    } else {
        ("base.sierra.json", "base.ir.json".to_owned())
    };
    let mut casm = base.casm;
    let mut structured = false;
    let stages: &[(Through, &str)] = if specialized.is_some() {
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
            if let Some(next) = rewrite(store, sierra, &current, &doc, stage)? {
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
        "format":"hc-offchain/v1","gas":false,"lowering":scopes,"rewrites":passes,
        "structured":structured,"sierra_sha256":hc_core::sha256_hex(source),
        "output_words":casm["bytecode"].as_array().context("missing bytecode")?.len(),
    });
    let mut manifest = report.clone();
    manifest["sha256"] = json!(store.hashes());
    store.json("manifest.json", &manifest)?;
    Ok(report)
}
