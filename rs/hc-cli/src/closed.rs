//! Source validation for the unmetered closed comparison language.
//! Candidate artifacts are inert data. Replay executes only the selected checker.

use std::fs;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, ensure};
use hc_core::{CairoTarget, sha256_hex};
use serde_json::{Value, json};

use crate::engine::store::Store;
use crate::{Backend, ClaimsArg, Failure, Frontend, SourceOptions, canonical, checked, lir, tool};

const SIERRA: &str = "program.sierra.json";
const CASM: &str = "program.casm.json";
const CERT: &str = "program.cert.json";
const LIR: &str = "program.lir.json";
const LIR_CERT: &str = "program.lir-cert.json";
const EXECUTION: &str = "execution.json";
const RECEIPT: &str = "source-receipt.json";

#[derive(Debug, Clone, Copy, clap::ValueEnum, PartialEq, Eq)]
pub(crate) enum Pipeline {
    /// Haskell frontend, both native backends, and mandatory placed LIR.
    Native,
    /// Upstream Cairo frontend, Sierra lowering and registry witness.
    Upstream,
}

fn invoke(cmd: &mut Command, name: &str) -> Result<Vec<u8>> {
    let program = cmd.get_program().to_owned();
    let output = cmd
        .output()
        .with_context(|| format!("cannot run {} for {name}", Path::new(&program).display()))?;
    ensure!(
        output.status.success(),
        "{name} rejected ({}): {}",
        output.status,
        String::from_utf8_lossy(&output.stderr).trim()
    );
    Ok(output.stdout)
}

fn native(store: &Store, src: &Path, target: CairoTarget) -> Result<(), Failure> {
    let prefix = store.path("program");
    let key = prefix.to_str().context("invalid working directory name")?;
    let options = SourceOptions {
        proof: crate::derive::Options::default(),
        text: None,
        allow_warnings: false,
        edition: None,
        casm: Some(store.path(CASM)),
        entry_costs: None,
        lir: lir::Options::project(key, true),
    };
    let backend = Backend {
        target_cairo: Some(target),
        no_gas: true,
        cert_v1: Some(store.path(CERT)),
        o2_ir: None,
        gas_meta: None,
        claims: Some(ClaimsArg::Registry),
        policy: checked::Policy::project(key, true, None, true),
    };
    crate::compile_cairo(src, &store.path(SIERRA), Frontend::Native, &options, &backend)
}

fn upstream(store: &Store, src: &Path, target: CairoTarget) -> Result<(), Failure> {
    let frontend = crate::frontend_bytes(
        src,
        Frontend::Upstream,
        &crate::Reading::strict(false, target),
        None,
    )?;
    fs::write(store.path(SIERRA), frontend.bytes).context("staging upstream Sierra")?;
    for (kind, args, name) in
        [("casm", &["--no-gas"][..], CASM), ("cert", &["--claims", "registry"][..], CERT)]
    {
        invoke(
            Command::new(crate::oracle())
                .arg(kind)
                .arg(store.path(SIERRA))
                .args(args)
                .arg("-o")
                .arg(store.path(name)),
            "hc-oracle",
        )?;
    }
    Ok(())
}

fn expected(
    store: &Store,
    target: CairoTarget,
    pipeline: Pipeline,
    source: &[u8],
    result: &Value,
) -> Result<Vec<u8>> {
    let witness: Value = serde_json::from_slice(store.bytes(EXECUTION)?)?;
    let steps = witness["steps"].as_u64().context("missing execution length")?;
    ensure!(steps <= 4096, "closed execution exceeds the replay limit");
    let hash = |name| store.bytes(name).map(sha256_hex);
    let mut receipt = json!({
        "format":"hc-check/source-closed/v1", "scope":"closed-comparisons",
        "source_sha256":sha256_hex(source), "upstream":target.upstream(),
        "execution_sha256":hash(EXECUTION)?, "steps_including_ret":steps + 1,
        "execution":"closed-vm-with-ret", "universal_scope":"Automatic.Run",
        "compatibility":"not-assessed", "producer_provenance":"not-attested",
        "production":false, "result":result,
        "backend":{
            "format":"hc-check/sierra-casm/v1", "scope":"complete", "kernel":true,
            "mode":"unmetered", "proof_scopes":{}, "sierra_sha256":hash(SIERRA)?,
            "casm_sha256":hash(CASM)?, "certificate_sha256":hash(CERT)?,
        },
    });
    if pipeline == Pipeline::Native {
        receipt["lir_sha256"] = json!(hash(LIR)?);
        receipt["lir_certificate_sha256"] = json!(hash(LIR_CERT)?);
    }
    canonical(&receipt)
}

pub(crate) fn process(
    source: &Path,
    dir: &Path,
    target: CairoTarget,
    pipeline: Pipeline,
    replay: bool,
) -> Result<(), Failure> {
    let mut store = Store::open(dir, replay)?;
    let bytes = fs::read(source).context("reading the independent source")?;
    let src = store.path("program.cairo");
    fs::write(&src, &bytes).context("staging source")?;
    let checker = tool("HC_CHECK", "hc-check");
    let evaluation = invoke(
        Command::new(&checker).arg("source-eval").arg(target.version()).arg(&src),
        "source-eval",
    )?;
    let doc: Value = serde_json::from_slice(&evaluation).context("invalid source-eval response")?;
    let result = &doc["expected"];
    ensure_checked(
        result.as_array().is_some_and(|a| !a.is_empty() && a.iter().all(Value::is_boolean))
            && evaluation
                == canonical(&json!({
                    "format":"hc-check/source-eval/v1", "target":target.version(),
                    "source_sha256":sha256_hex(&bytes), "production":false, "expected":result,
                }))?,
        "wrong evaluator response or source binding",
    )?;
    if !replay {
        match pipeline {
            Pipeline::Native => native(&store, &src, target)?,
            Pipeline::Upstream => upstream(&store, &src, target)?,
        }
    }
    let mut files = vec![SIERRA, CASM, CERT];
    if pipeline == Pipeline::Native {
        files.extend([LIR, LIR_CERT]);
    }
    for file in files {
        let data = if replay {
            store.supplied(file).with_context(|| format!("missing {file}"))?.to_vec()
        } else {
            fs::read(store.path(file)).with_context(|| format!("compiler omitted {file}"))?
        };
        store.put(file, data)?;
    }
    let witness = if replay {
        store.supplied(EXECUTION).context("missing closed execution")?.to_vec()
    } else {
        canonical(&hc_compile::execution::closed(store.bytes(CASM)?).map_err(anyhow::Error::msg)?)?
    };
    store.put(EXECUTION, witness)?;
    ensure_checked(fs::read(&src).context("rereading private source")? == bytes, "source changed")?;
    let mut cmd = Command::new(checker);
    cmd.arg("source-check")
        .arg(target.version())
        .arg(&src)
        .arg(store.path(SIERRA))
        .arg(store.path(CASM))
        .arg(store.path(CERT))
        .arg(store.path(EXECUTION));
    if pipeline == Pipeline::Native {
        cmd.arg("--lir").arg(store.path(LIR)).arg(store.path(LIR_CERT));
    }
    let verdict = invoke(cmd.args(["--no-gas", "--json"]), "source-check")?;
    ensure_checked(
        verdict == expected(&store, target, pipeline, &bytes, result)?,
        "closed receipt does not match the requested evidence",
    )?;
    store.put(RECEIPT, verdict)?;
    store.finish(dir)?;
    eprintln!("Verified closed comparisons for Cairo {target} (unmetered, production withheld)");
    Ok(())
}

fn ensure_checked(ok: bool, reason: &str) -> Result<()> {
    ensure!(ok, "OBL-SRC-BIND: {reason}");
    Ok(())
}
