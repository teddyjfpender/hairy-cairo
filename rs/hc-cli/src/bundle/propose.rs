//! Obtain candidates from local tools for a build, or read the same inputs
//! from a bundle for replay. Candidate selection conveys no trust.

use std::fs;
use std::process::Command;

use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};

use super::store::{Store, encode};
use crate::tool;

fn run(mut cmd: Command) -> Result<Option<Value>> {
    let name = cmd.get_program().to_string_lossy().into_owned();
    let output = cmd.output().with_context(|| format!("cannot run optimizer {name}"))?;
    match output.status.code() {
        Some(0) => Ok(Some(
            serde_json::from_slice(&output.stdout)
                .with_context(|| format!("{name} returned invalid JSON"))?,
        )),
        Some(3) => {
            if output.stderr.starts_with(b"cyclic:") {
                eprint!("{}", String::from_utf8_lossy(&output.stderr));
            }
            Ok(None)
        }
        _ => bail!(
            "{name} failed ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        ),
    }
}

pub(super) fn o1(store: &Store) -> Result<Option<Vec<u8>>> {
    let raw = if store.verifying() {
        let Some(bytes) = store.supplied("o1.sierra.json") else { return Ok(None) };
        bytes.to_vec()
    } else {
        let path = store.path("candidate.sierra.json");
        let mut cmd = Command::new(tool("HC_OPT", "hc-opt"));
        cmd.arg(store.path("base.sierra.json"))
            .arg("-o")
            .arg(&path)
            .arg("--cert")
            .arg(store.path("o1.trace"))
            .args(["--loop", "stores", "--range", "off", "--no-gas"]);
        let Some(status) = run(cmd)? else { return Ok(None) };
        if !status["loops"]
            .as_array()
            .context("missing O1 report")?
            .iter()
            .any(|x| x["applied"] == true)
        {
            return Ok(None);
        }
        fs::read(path)?
    };
    Ok(Some(encode(&serde_json::from_slice(&raw)?)?))
}

pub(super) fn casm(
    store: &Store,
    sierra: &str,
    old: &str,
    stage: &str,
    metered: bool,
) -> Result<Option<(Value, Value)>> {
    let (doc, proof) = if store.verifying() {
        let Some(ir) = store.supplied(&format!("{stage}.ir.json")) else { return Ok(None) };
        let cert =
            store.supplied(&format!("{stage}.cert.json")).context("missing rewrite evidence")?;
        (ir.to_vec(), cert.to_vec())
    } else {
        let path = store.path(&format!("candidate.{stage}"));
        let cert = store.path(&format!("proof.{stage}"));
        let mut cmd = Command::new(tool(
            &format!("HC_{}", stage.to_ascii_uppercase()),
            &format!("hc-{stage}"),
        ));
        if stage == "o2" {
            cmd.arg(store.path(old));
        } else {
            cmd.arg(store.path(sierra)).arg(store.path(old));
        }
        cmd.arg("-o")
            .arg(&path)
            .arg("--cert")
            .arg(&cert)
            .arg("--checker")
            .arg(tool("HC_CHECK", "hc-check"));
        if metered {
            cmd.arg("--preserve-gas");
        }
        if stage == "o2" {
            cmd.arg("--sierra").arg(store.path(sierra));
        }
        let Some(status) = run(cmd)? else { return Ok(None) };
        if stage == "o2" {
            ensure!(status["status"] == "ACCEPTED", "hc-o2 produced unchecked output");
            if status["accepted"].as_array().context("missing O2 report")?.is_empty() {
                return Ok(None);
            }
        } else {
            ensure!(status["checked"] == true, "hc-{stage} produced unchecked output");
        }
        (fs::read(path)?, fs::read(cert)?)
    };
    let mut ir: Value = serde_json::from_slice(&doc)?;
    ensure!(ir.is_object(), "malformed proposed CASM");
    ir["producer"] = json!(format!("hc-{stage} 1"));
    let mut cert: Value = serde_json::from_slice(&proof)?;
    if stage == "o2" {
        // Project out diagnostic logs and the proposing machine's file paths.
        // This is the complete set of fields consumed by Opt.checkO2.
        cert = json!({"format":cert["format"],"loops":cert["loops"],"pc_map":cert["pc_map"]});
    }
    Ok(Some((ir, cert)))
}
