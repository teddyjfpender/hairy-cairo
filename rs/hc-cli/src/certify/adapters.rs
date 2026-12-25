//! The checks `source-sierra` and `source-casm`. They have receipts in a format of their own.

use std::process::Command;

use anyhow::{Context, Result, ensure};
use hc_sierra::Statement;
use serde_json::{Value, json};

use super::checks::{Answer, Check, Session, Status, merge, read};
use super::claims::{self, Grant};
use super::unit::{CASM, CERT, COSTS, GAS, SIERRA, SOURCE, Unit};
use crate::process;

/// The last part of the claim name, the policy, whether the program has a gas counter, and what the claim gives.
type Row = (&'static str, &'static str, bool, Grant);

const TO_SIERRA: &[Row] = &[
    ("Validated", "exact", false, claims::SIERRA_EXACT),
    ("Validated", "panic-results", false, claims::SIERRA_PANIC),
    ("ValidatedMetered", "sound-only", true, claims::SIERRA_SOUND),
];

const TO_CASM: &[Row] = &[
    ("Whole.exact", "exact", false, claims::CASM_EXACT),
    ("Whole.exactWords", "exact-words", false, claims::CASM_WORDS),
    ("Whole.upToPanicData", "panic-results", false, claims::CASM_PANIC),
    ("EveryRun.exact", "every-run-exact", false, claims::CASM_EXACT_OPEN),
    ("EveryRun.exactWords", "every-run-exact-words", false, claims::CASM_WORDS_OPEN),
    ("EveryRun.upToPanicData", "every-run-panic-results", false, claims::CASM_PANIC_OPEN),
    ("WholeMetered.wordsSoundOnly", "sound-only-words", true, claims::CASM_SOUND_WORDS),
    ("WholeMetered.soundOnly", "sound-only", true, claims::CASM_SOUND),
];

pub(super) fn source_sierra(session: &mut Session<'_>) -> Check {
    let check = Check::new("source-sierra", claims::SIERRA_EXACT.claims);
    if let Some((status, why)) = blocked(session, check.id) {
        return check.says(status, why);
    }
    let unit = &*session.unit;
    let mut command = session.checker.run(check.id);
    command.arg(unit.path(SOURCE)).arg(unit.path(SIERRA));
    if unit.metered {
        command.arg("--costs").arg(unit.path(COSTS));
    } else {
        command.arg("--no-gas");
    }
    let digests = json!({
        "source_sha256": unit.digest(SOURCE), "sierra_sha256": unit.digest(SIERRA),
    });
    finish(unit, check, &mut command, &digests, TO_SIERRA)
}

pub(super) fn source_casm(session: &mut Session<'_>) -> Check {
    let check = Check::new("source-casm", claims::SOURCE_CASM);
    if let Some((status, why)) = blocked(session, check.id) {
        return check.says(status, why);
    }
    // This command wants a cost table for every program, also for one without gas.
    if let Err(e) = session.unit.costs() {
        let why = format!("{e:#}");
        // The words of the official compiler. Nothing withdraws gas in a program without a counter.
        if !session.unit.metered && why.contains("found an unexpected cycle") {
            return check.says(
                Status::NotApplicable,
                "the program has a loop or a recursion and no gas counter, so it has no table of \
                 costs, and this check needs one",
            );
        }
        return check.says(Status::Failed, why);
    }
    let unit = &*session.unit;
    let mut command = session.checker.run(check.id);
    for name in [SOURCE, SIERRA, CASM, CERT, COSTS] {
        command.arg(unit.path(name));
    }
    if !unit.metered {
        command.arg("--no-gas");
    }
    let digests = json!({
        "source_sha256": unit.digest(SOURCE), "sierra_sha256": unit.digest(SIERRA),
        "casm_sha256": unit.digest(CASM),
    });
    finish(unit, check, &mut command, &digests, TO_CASM)
}

fn blocked(session: &Session<'_>, id: &str) -> Option<(Status, String)> {
    let more = "this check reads one source file, and the program has more";
    session.checker.missing(id).or_else(|| {
        session.unit.bytes(SOURCE).is_none().then(|| (Status::NotApplicable, more.to_owned()))
    })
}

/// These commands print their refusals as JSON too, with the digests of what they read.
fn finish(
    unit: &Unit,
    check: Check,
    command: &mut Command,
    digests: &Value,
    rows: &[Row],
) -> Check {
    let answer = match process::output(command.arg("--json")) {
        Ok(output) if output.status.code() == Some(1) && !output.stdout.is_empty() => {
            match refused(&output.stdout, &output.stderr, digests) {
                Ok(reason) => Answer::Refused(reason),
                Err(e) => Answer::Failed(format!("{e:#}")),
            }
        }
        Ok(output) => read(output),
        Err(e) => Answer::Failed(e.to_string()),
    };
    check.judge(unit, answer, |verdict| bind(unit, verdict, digests, rows))
}

fn refused(stdout: &[u8], stderr: &[u8], digests: &Value) -> Result<String> {
    ensure!(stderr.is_empty(), "the check failed: {}", String::from_utf8_lossy(stderr).trim());
    let verdict: Value = serde_json::from_slice(stdout).context("the refusal is not JSON")?;
    let mut expected = json!({"result": "refused", "reason": verdict["reason"]});
    merge(&mut expected, digests.clone());
    ensure!(verdict == expected, "the refusal belongs to other files");
    verdict["reason"].as_str().map(str::to_owned).context("the refusal has no reason")
}

/// The most that one `withdraw_gas` takes, and at least 1: `priceOf` in the checker. The report prints this number,
/// so an answer with another one does not count.
fn dearest(unit: &Unit) -> Result<u64> {
    let program = &unit.program;
    let gas: Value =
        serde_json::from_slice(unit.bytes(GAS).context("the program has no gas file")?)?;
    let mut most = 1;
    for row in gas["gas"].as_array().context("the gas file has no amounts")? {
        let at = row["statement"]
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .context("no statement")?;
        let Some(Statement::Invoke(call)) = program.statements.get(at) else { continue };
        let libfunc =
            program.libfuncs.iter().find(|f| f.id == call.libfunc).context("an unknown libfunc")?;
        if libfunc.long.generic == "withdraw_gas" {
            most = most.max(row["amount"].as_u64().context("a negative amount")?);
        }
    }
    Ok(most)
}

fn bind(unit: &Unit, verdict: &Value, digests: &Value, rows: &[Row]) -> Result<(Grant, Value)> {
    let grant = rows
        .iter()
        .find(|(claim, policy, counter, _)| {
            verdict["claim"].as_str().is_some_and(|name| name.ends_with(&format!(".{claim}")))
                && verdict["policy"] == *policy
                && *counter == unit.counter()
        })
        .map(|(_, _, _, grant)| *grant)
        .context("the answer names a claim that this version of hc does not know")?;
    // `names::bound` compares the table.
    let mut expected = json!({
        "result": "accepted", "claim": verdict["claim"], "policy": verdict["policy"],
        "table": verdict["table"],
    });
    merge(&mut expected, digests.clone());
    if digests.get("casm_sha256").is_none() {
        ensure!(
            matches!(verdict["runs"].as_str(), Some("every run stops" | "only runs that end")),
            "the answer does not say which runs it covers"
        );
        expected["runs"] = verdict["runs"].clone();
    }
    if unit.counter() {
        expected["gas_per_site"] = json!(dearest(unit)?);
    }
    if digests.get("casm_sha256").is_none() {
        return Ok((grant, expected));
    }
    if unit.counter() {
        let room = verdict["headroom"].as_object().context("the answer has no headroom")?;
        ensure!(room.values().all(Value::is_u64), "the answer has a wrong headroom");
        expected["headroom"] = verdict["headroom"].clone();
    } else if grant.strength.ends_with("no run shown") {
        let why = verdict["no_run"].as_str().unwrap_or_default();
        ensure!(why.starts_with("OBL-TARGET: "), "the answer does not say why it shows no run");
        expected["no_run"] = verdict["no_run"].clone();
    }
    Ok((grant, expected))
}
