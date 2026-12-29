//! The one certificate of the engine, `hc-cert/optimization/v1`, and the calls to its checker.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use anyhow::{Context, Result, bail, ensure};
use hc_core::CairoTarget;
use serde_json::{Value, json};

use super::store::Store;
use crate::tool;

pub(super) const FILE: &str = "optimization.cert.json";
/// The claim of the comparison, as `hc-check` words it.
const CLAIM: &str =
    "never costs more in value-level Sierra up to where the old program runs out of gas (";
/// The checker of a rule that only the comparison of gas covers.
pub(super) const COMPARISON: &str = "comparison";

/// One accepted rewrite, by file names in the bundle.
#[derive(Clone, Debug)]
pub(super) struct Step {
    pub(super) rule: &'static str,
    /// The start of the names of its files.
    pub(super) file: &'static str,
    pub(super) checker: &'static str,
    /// The Sierra of the new program if that changed.
    pub(super) sierra: Option<String>,
    pub(super) old: String,
    pub(super) new: String,
}

impl Step {
    pub(super) fn witness(&self) -> String {
        format!("{}.cert.json", self.file)
    }
}

/// Write the certificate for the steps from `program` (compiled from `sierra`) to the result.
pub(super) fn write(
    store: &mut Store,
    group: &str,
    target: CairoTarget,
    [sierra, program]: [&str; 2],
    steps: &[Step],
) -> Result<()> {
    let named = |name: &str| -> Result<Value> {
        Ok(json!({"file": name, "sha256": hc_core::sha256_hex(store.bytes(name)?)}))
    };
    let rows = steps
        .iter()
        .map(|step| {
            let mut row = json!({
                "rule": step.rule, "checker": step.checker, "old": named(&step.old)?,
                "new": named(&step.new)?, "witness": named(&step.witness())?,
            });
            if let Some(sierra) = &step.sierra {
                row["sierra"] = named(sierra)?;
            }
            Ok(row)
        })
        .collect::<Result<Vec<_>>>()?;
    let result = steps.last().map_or(program, |step| step.new.as_str());
    let cert = json!({
        "format": "hc-cert/optimization/v1", "group": group, "target": target.version(),
        "source": {"sierra": named(sierra)?, "program": named(program)?},
        "steps": rows, "result": named(result)?,
    });
    store.json(FILE, &cert)
}

fn run(args: impl FnOnce(&mut Command)) -> Result<Output> {
    let mut cmd = Command::new(tool("HC_CHECK", "hc-check"));
    args(&mut cmd);
    crate::process::output(&mut cmd).context("cannot run hc-check (set HC_CHECK)")
}

/// The reason for a refusal, or nothing for acceptance. Exit status 0 without the exact verdict
/// about this file, or a failure without a reason, is an error and not an answer.
fn answer(output: &Output, subject: &Path, verdict: &str) -> Result<Option<String>> {
    let accepted = format!("{}: {verdict}", subject.display());
    if output.status.success() && output.stdout.starts_with(accepted.as_bytes()) {
        return Ok(None);
    }
    let text = String::from_utf8_lossy(&output.stderr);
    let rejected = format!("{}: rejected: ", subject.display());
    match text.trim().strip_prefix(&rejected) {
        Some(reason) if output.status.code() == Some(1) => Ok(Some(reason.to_owned())),
        _ => bail!(
            "unexpected answer from hc-check ({}): {}{}",
            output.status,
            text.trim(),
            String::from_utf8_lossy(&output.stdout).trim()
        ),
    }
}

/// Ask the checker of one rule. The verdict names the last file.
pub(super) fn step(
    checker: &str,
    files: &[PathBuf],
    target: Option<CairoTarget>,
) -> Result<Option<String>> {
    let output = run(|cmd| {
        cmd.arg(checker).args(files);
        if let Some(target) = target {
            cmd.args(["--target-cairo", target.version()]);
        }
    })?;
    answer(&output, files.last().context("empty checker call")?, &format!("accepted: {checker}, "))
}

/// Whether `new` never costs more gas than `old`, with a table of charges for each.
pub(super) fn improves([old, new]: [&Path; 2], charges: [&Path; 2]) -> Result<Option<String>> {
    let output = run(|cmd| {
        cmd.arg("sierra-improves").args([old, new]).args(charges);
    })?;
    answer(&output, new, CLAIM)
}

/// Check the whole certificate. With charges the last program is also compared with the first one.
/// The result says which theorem stands behind each part, in the words of the checker.
pub(super) fn verify(store: &Store, steps: usize, charges: Option<[&Path; 2]>) -> Result<Value> {
    let cert = store.path(FILE);
    let output = run(|cmd| {
        cmd.arg("optimization").arg(&cert);
        if let Some(charges) = charges {
            cmd.arg("--costs").args(charges);
        }
    })?;
    let more = if charges.is_some() { format!(", {CLAIM}") } else { "\n".into() };
    let reason = answer(&output, &cert, &format!("accepted: optimization, {steps} steps{more}"))?;
    ensure!(reason.is_none(), "hc-check refuses the optimization: {}", reason.unwrap_or_default());
    let basis = output.stdout.split(|&b| b == b'\n').nth(1).context("no second line")?;
    let basis: Value = serde_json::from_slice(basis).context("the basis of the verdict")?;
    ensure!(
        basis["steps"].as_array().is_some_and(|rows| rows.len() == steps)
            && basis["comparison"].is_object() == charges.is_some(),
        "the basis of the verdict does not fit the certificate"
    );
    Ok(basis)
}
