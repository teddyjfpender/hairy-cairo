//! Ask `hc-check` whether the limits of `caps` hold, and read its receipt.

use std::fs;
use std::process::Command;

use anyhow::{Context, Result, ensure};
use hc_core::sha256_hex;
use serde_json::{Value, json};

use super::caps::Caps;
use super::program::{COSTS, Program, SIERRA};
use crate::process;

const LIMITS: &str = "limits.json";
const FORMAT: &str = "hc-check/gas-limit/v1";

/// What the checker said about the class.
pub(super) enum Proof {
    /// The receipt.
    Accepted(Value),
    /// The reason, and the place of the statement in it.
    Refused(String, Value),
    /// The check did not run.
    Missing(String),
}

impl Proof {
    pub(super) fn accepted(&self) -> bool {
        matches!(self, Self::Accepted(_))
    }

    pub(super) fn report(&self) -> Value {
        match self {
            Self::Accepted(receipt) => json!({
                "status": "proved", "theorem": receipt["theorem"],
                "statement": receipt["statement"], "assumptions": receipt["assumptions"],
                "receipt": receipt, "reason": null,
            }),
            Self::Refused(why, at) => {
                json!({"status": "refused", "reason": why, "refused_at": at})
            }
            Self::Missing(why) => json!({"status": "not_run", "reason": why}),
        }
    }
}

/// The statement that a refusal names, for a reader of the source.
fn place(program: &Program, reason: &str) -> Result<Value> {
    let number = reason.split_once("statement ").map(|(_, rest)| rest);
    let digits = number.and_then(|rest| rest.split(|c: char| !c.is_ascii_digit()).next());
    let Some(at) = digits.and_then(|digits| digits.parse::<usize>().ok()) else {
        return Ok(Value::Null);
    };
    let Some(function) = program.functions.iter().position(|f| f.order.contains(&at)) else {
        return Ok(Value::Null);
    };
    let mut entries = Vec::new();
    for entry in &program.entries {
        let start = program.by_entry.get(&entry.statement);
        let start = *start.context("an entry point is not a function")?;
        if program.reached(start).contains(&function) {
            entries.push(entry.name.as_ref().unwrap_or(&entry.selector));
        }
    }
    let f = &program.functions[function];
    let name = f.name.clone().unwrap_or_else(|| format!("function-{}", f.entry));
    Ok(json!({"statement": at, "function": name, "place": program.place(at), "entries": entries}))
}

pub(super) fn check(program: &Program, caps: &Caps) -> Result<Proof> {
    let path = |name: &str| program.work.path(name);
    let digest = |name: &str| -> Result<String> { Ok(sha256_hex(&fs::read(path(name))?)) };
    let (sierra, costs) = (digest(SIERRA)?, digest(COSTS)?);
    let proposal = serde_json::to_vec(&caps.proposal(program, &sierra, &costs)?)?;
    fs::write(path(LIMITS), &proposal)?;
    let mut command = Command::new(crate::tool("HC_CHECK", "hc-check"));
    command.arg("gas-limit").args([path(SIERRA), path(COSTS), path(LIMITS)]).arg("--json");
    let output = match process::output(&mut command) {
        Ok(output) => output,
        Err(error) => return Ok(Proof::Missing(format!("hc-check (set HC_CHECK): {error}"))),
    };
    let error = String::from_utf8_lossy(&output.stderr).trim().to_owned();
    if !output.status.success() {
        let reason = error.split_once("rejected: ").map(|(_, reason)| reason.to_owned());
        return Ok(match (output.status.code(), reason) {
            (Some(1), Some(reason)) => {
                let at = place(program, &reason)?;
                Proof::Refused(reason, at)
            }
            _ => Proof::Missing(format!("hc-check gave no answer ({}): {error}", output.status)),
        });
    }
    // Lean programs report a broken internal rule on standard error and go on.
    ensure!(error.is_empty(), "hc-check accepted the limits, but also printed: {error}");
    let receipt: Value =
        serde_json::from_slice(&output.stdout).context("hc-check wrote no receipt")?;
    let limits: Vec<Value> =
        program.functions.iter().map(|f| json!([f.entry, caps.cap[f.entry]])).collect();
    ensure!(
        receipt["format"] == FORMAT
            && receipt["sierra_sha256"] == json!(sierra)
            && receipt["costs_sha256"] == json!(costs)
            && receipt["proposal_sha256"] == json!(sha256_hex(&proposal))
            && receipt["limits"] == json!(limits)
            && receipt["counted"] == json!(caps.counted(program)),
        "the receipt of hc-check belongs to other limits"
    );
    Ok(Proof::Accepted(receipt))
}
