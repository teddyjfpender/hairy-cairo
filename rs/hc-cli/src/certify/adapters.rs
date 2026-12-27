//! Checks with receipts in a format of their own.
//!
//! The source commands of `hc-check` read the Cairo source and Sierra together. A prover of whole
//! classes is a separate program selected by
//! `HC_CLASS_CHECK`, or `hc-class-check` next to `hc`. A `.py` file runs with `python3 -I`. The check
//! `finished-calls` of `hc-check` is another one, in `calls.rs`.

use std::path::PathBuf;
use std::process::Command;

use anyhow::{Context, Result, ensure};
use hc_sierra::Statement;
use num_bigint::BigUint;
use serde_json::{Value, json};

use super::checks::{Answer, Check, Session, Status, merge, read};
use super::claims::{self, Assumption, Grant};
use super::unit::{CASM, CERT, CLASS, COSTS, GAS, SIERRA, SOURCE, Unit};
use crate::{oracle, process, tool};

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

/// A requested claim fixes both the command and the wire representation of the policy.
struct Payment {
    command: &'static str,
    grant: Grant,
    fee: Option<[&'static str; 4]>,
}

const PAYMENTS: [Payment; 3] = [
    Payment { command: "source-sierra-transfer", grant: claims::TRANSFER, fee: None },
    Payment {
        command: "source-sierra-split",
        grant: claims::SPLIT,
        fee: Some(["payer-amount", "amount-fee", "recipient+net", "collector+fee"]),
    },
    Payment {
        command: "source-sierra-surcharge",
        grant: claims::SURCHARGE,
        fee: Some(["amount+fee", "payer-gross", "recipient+amount", "collector+fee"]),
    },
];

/// These checks are opt-in, even for a program with the right signature.
pub(super) fn payments(session: &Session<'_>) -> Vec<Check> {
    PAYMENTS
        .iter()
        .filter(|p| p.grant.claims.iter().any(|c| session.required.contains(c)))
        .map(|p| payment(session, p))
        .collect()
}

/// Reconstruct all fields, including both input digests and every arithmetic operation.
fn payment(session: &Session<'_>, profile: &Payment) -> Check {
    let check = Check::new(profile.command, profile.grant.claims);
    if session.unit.metered {
        return check.says(Status::NotApplicable, "this u128 transfer check requires --no-gas");
    }
    if let Some((status, why)) = blocked(session, check.id) {
        return check.says(status, why);
    }
    let unit = &*session.unit;
    let mut command = session.checker.run(check.id);
    command.arg(unit.path(SOURCE)).arg(unit.path(SIERRA)).arg("--no-gas");
    let digests = json!({
        "source_sha256": unit.digest(SOURCE), "sierra_sha256": unit.digest(SIERRA),
    });
    let answer = answer(&mut command, &digests);
    check.judge(unit, answer, |verdict| {
        let theorem = if profile.fee.is_some() {
            ".V1.SourceSierra.Fees.Exact"
        } else {
            ".V1.SourceSierra.Transfer.Exact"
        };
        ensure!(
            verdict["claim"].as_str().is_some_and(|name| name.ends_with(theorem)),
            "the answer names a different source theorem"
        );
        let mut expected = json!({
            "result": "accepted", "table": [[0, 0]], "policy": profile.grant.strength,
            "runs": "a recorded run exists for every input and all recorded returns agree",
            "debit_panic": [BigUint::from_bytes_be(b"u128_sub Overflow").to_string()],
            "credit_panic": [BigUint::from_bytes_be(b"u128_add Overflow").to_string()],
        });
        if let Some(ops) = profile.fee {
            expected["inputs"] = json!(["payer", "recipient", "collector", "amount", "fee"]);
            expected["outputs"] = json!(["payer", "recipient", "collector"]);
            expected["operations"] = json!(ops);
            expected["first_failure"] = json!(true);
        } else {
            expected["debit_first"] = json!(true);
        }
        merge(&mut expected, digests);
        Ok((profile.grant, super::checks::named(verdict, &["claim"], expected)?))
    })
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
    check.judge(unit, answer(command, digests), |verdict| bind(unit, verdict, digests, rows))
}

fn answer(command: &mut Command, digests: &Value) -> Answer {
    match process::output(command.arg("--json")) {
        Ok(output) if output.status.code() == Some(1) && !output.stdout.is_empty() => {
            match refused(&output.stdout, &output.stderr, digests) {
                Ok(reason) => Answer::Refused(reason),
                Err(e) => Answer::Failed(format!("{e:#}")),
            }
        }
        Ok(output) => read(output),
        Err(e) => Answer::Failed(e.to_string()),
    }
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

fn class_program() -> Option<Command> {
    let program: PathBuf = if let Some(path) = std::env::var_os("HC_CLASS_CHECK") {
        path.into()
    } else {
        let sibling = std::env::current_exe().ok()?.with_file_name("hc-class-check");
        sibling.is_file().then_some(sibling)?
    };
    if program.extension().is_some_and(|x| x == "py") {
        let mut command = Command::new("python3");
        command.arg("-I").arg(program);
        return Some(command);
    }
    Some(Command::new(program))
}

/// The name of the check, and of its claim.
pub(super) const CLASS_ID: &str = "contract-class";

/// Only the trusted external prover can attest a whole call. Tie its answer to the
/// actual metered inputs, including the method table, before propagating the claim.
pub(super) fn contract_class(unit: &Unit) -> Check {
    let check = Check::new(CLASS_ID, claims::CLASS.claims);
    let Some(mut command) = class_program() else {
        return check.says(Status::NotAvailable, "this build has no check for contract classes");
    };
    let Ok(hc) = std::env::current_exe() else {
        return check.says(Status::Failed, "cannot find the path of hc");
    };
    command.arg("--hs").arg(tool("HC_HS", "hc-hs")).arg("--hc").arg(hc);
    command.arg("--oracle").arg(oracle());
    command.arg("--runner").arg(tool("HC_HOST_RUN", "host-run"));
    command.arg("--class").arg(unit.path(CLASS));
    for (flag, file) in [
        ("--sierra", SIERRA),
        ("--casm", CASM),
        ("--certificate", CERT),
        ("--gas", GAS),
        ("--costs", COSTS),
    ] {
        command.arg(flag).arg(unit.path(file));
    }
    let output = match process::output(&mut command) {
        Ok(output) => output,
        Err(e) => return check.says(Status::Failed, format!("the class check: {e}")),
    };
    let error = String::from_utf8_lossy(&output.stderr);
    if !matches!(output.status.code(), Some(0 | 1)) || error.contains("PANIC") {
        let last = error.trim().lines().last().unwrap_or_default().to_owned();
        return check.says(Status::Failed, format!("{} {last}", output.status));
    }
    match class_answer(unit, &output.stdout) {
        Err(e) => check.says(Status::Untrusted, format!("{e:#}")),
        Ok((_, None)) if !error.trim().is_empty() => {
            check.says(Status::Untrusted, "the class check accepted but also wrote to stderr")
        }
        Ok((verdict, None)) if output.status.success() => check.accepts(claims::CLASS, verdict),
        Ok((_, None)) => {
            check.says(Status::Untrusted, "the check accepted the class but ended with an error")
        }
        Ok((verdict, Some(_)))
            if verdict["ok"] == true
                && (!error.trim().is_empty() || !output.status.success())
                && verdict["entries"].as_array().is_some_and(|rows| accepted(rows) > 0) =>
        {
            check.says(Status::Untrusted, "the check accepted entries but did not finish cleanly")
        }
        Ok((verdict, Some(why))) => {
            Check { receipt: Some(verdict), ..check.says(Status::Refused, why) }
        }
    }
}

pub(super) fn entry_target(value: &str) -> Result<String, &'static str> {
    let why = "expected external, constructor or l1-handler, then : and a canonical hex selector";
    let (kind, hex) = value.split_once(':').ok_or(why)?;
    if !crate::class::ENTRY_KINDS.iter().any(|(_, name)| *name == kind) || hex.len() > 65 {
        return Err(why);
    }
    let n = super::compiled::field(hex).ok_or(why)?;
    (hex == format!("{n:#x}")).then(|| value.to_owned()).ok_or(why)
}

/// Project just one explicitly offered theorem. An ordinary refusal (ok=false)
/// never passed the v2 digest and dispatch checks. Ignore any rows in it.
pub(super) fn contract_entry(checks: &[Check], target: &str, image: &Check) -> Check {
    let check = Check::new("contract-entry", claims::ENTRY.claims);
    if image.status != Status::Accepted {
        return check.says(Status::Refused, "the supplied image does not match the checked class");
    }
    let Some(class) = checks.iter().find(|c| c.id == "contract-class") else {
        return check.says(Status::NotRun, "no class result");
    };
    let Some(receipt) = class.receipt.as_ref().filter(|r| r["ok"] == true) else {
        return check.says(class.status, "no checked class dispatch");
    };
    let offered = receipt["entries"].as_array().into_iter().flatten().find(|row| {
        let Some(kind) = row["kind"].as_str() else { return false };
        let Some(n) = row["selector"].as_str().and_then(selector) else { return false };
        format!("{kind}:{n:#x}") == target
    });
    let Some(row) = offered else {
        return check.says(Status::Refused, format!("no checked entry for {target}"));
    };
    if let Some(reason) = row["reason"].as_str().filter(|s| !s.is_empty()) {
        return check.says(Status::Refused, format!("{target}: {reason}"));
    }
    let describes = |key: &str| row[key].as_str().is_some_and(|text| !text.trim().is_empty());
    if row["claim"] != "contract-entry" || !describes("theorem") || !describes("domain") {
        return check.says(Status::Refused, "the class prover did not offer an entry theorem");
    }
    let entry = json!({
        "format": "hc-entry-check/v1", "entry": target, "entries": [row],
        "theorem": row["theorem"], "always": receipt["always"],
        "sha256": receipt["sha256"], "image_sha256": image.receipt.as_ref().map(|r| &r["file_sha256"]),
    });
    check.accepts(claims::ENTRY, entry)
}

fn selector(text: &str) -> Option<BigUint> {
    let (digits, radix) = text.strip_prefix("0x").map_or((text, 10), |hex| (hex, 16));
    if digits.len() > 80 || !digits.chars().all(|c| c.is_digit(radix)) {
        return None;
    }
    BigUint::parse_bytes(digits.as_bytes(), radix)
}

/// The verdict, and the reason if it is a refusal.
fn class_answer(unit: &Unit, stdout: &[u8]) -> Result<(Value, Option<String>)> {
    let text = std::str::from_utf8(stdout).context("the answer is not text")?;
    let mut lines = text.lines().map(str::trim_start).filter(|line| line.starts_with('{'));
    let line = lines.next().context("the check gave no answer")?;
    ensure!(lines.next().is_none(), "the check gave more than one answer");
    let mut verdict = crate::unique_json::parse(line.as_bytes())
        .context("expected a class verdict with unique keys")?;
    if let Some(answer) = verdict.as_object_mut() {
        // This is the path of a private copy.
        answer.remove("name");
    }
    match verdict["ok"].as_bool() {
        Some(true) => {}
        Some(false) => {
            let why = verdict["reason"].as_str().context("the refusal has no reason")?.to_owned();
            return Ok((verdict, Some(why)));
        }
        None => anyhow::bail!("the answer has no verdict"),
    }
    let mut expected = serde_json::Map::new();
    for file in [CLASS, SIERRA, CASM, CERT, GAS, COSTS] {
        let digest = unit.digest(file);
        ensure!(digest.is_string(), "missing class proof input {file}");
        expected.insert(file.to_owned(), digest);
    }
    ensure!(
        verdict["format"] == "hc-class-check/v2"
            && verdict["charged"] == true
            && verdict["sha256"] == Value::Object(expected),
        "expected a metered class proof for this exact class and backend"
    );
    let valid = |value: &Value| {
        value.as_array().is_some_and(|xs| {
            xs.iter()
                .all(|x| x.as_str().is_some_and(|name| !name.is_empty() && name == name.trim()))
        })
    };
    ensure!(valid(&verdict["always"]), "malformed class premises");
    ensure!(
        verdict["statements"].as_u64() == Some(unit.program.statements.len() as u64),
        "the answer is about a program of another size"
    );
    let rows = verdict["entries"].as_array().context("the answer has no entry points")?;
    let mut wanted: Vec<(&str, BigUint, &super::unit::Entry)> = Vec::new();
    for entry in &unit.entries {
        let number = selector(&entry.selector).context("the class has a wrong selector")?;
        ensure!(
            !wanted.iter().any(|(k, n, _)| *k == entry.kind && *n == number),
            "the class repeats a selector within a kind"
        );
        wanted.push((entry.kind, number, entry));
    }
    let mut refused = Vec::new();
    for row in rows {
        let number = row["selector"].as_str().and_then(selector);
        let found = wanted
            .iter()
            .position(|(kind, id, _)| row["kind"] == *kind && number.as_ref() == Some(id))
            .context(
                "the answer names an entry point that is not in the class, or names it twice",
            )?;
        let (kind, _, entry) = wanted.swap_remove(found);
        ensure!(valid(&row["premises"]), "malformed entry point premises");
        let f = &unit.program.functions[entry.function];
        ensure!(
            row["function_id"] == f.id.0
                && row["statement"] == f.entry
                && row["offset"] == unit.starts[entry.function],
            "the class check used a different entry point binding"
        );
        let why = row["reason"].as_str().context("an entry point has no verdict")?;
        if !why.is_empty() {
            let name = entry.name.as_deref().unwrap_or(&entry.selector);
            refused.push(format!("{kind} {name}: {why}"));
        }
    }
    for (kind, _, entry) in &wanted {
        let name = entry.name.as_deref().unwrap_or(&entry.selector);
        refused.push(format!("{kind} {name}: not covered by this check"));
    }
    let together =
        verdict["together"].as_str().context("the answer has no verdict for the class")?;
    if !together.is_empty() {
        refused.push(format!("all entry points together: {together}"));
    }
    if refused.is_empty() {
        ensure!(!rows.is_empty(), "the answer covers no entry point");
        return Ok((verdict, None));
    }
    let count = unit.entries.len();
    let why =
        format!("{} of {count} entry points accepted. {}", accepted(rows), refused.join("; "));
    Ok((verdict, Some(why)))
}

fn accepted(rows: &[Value]) -> usize {
    rows.iter().filter(|row| row["reason"] == "").count()
}

/// The premises that the class check names. They are strings of that check.
pub(super) fn premise_names(receipt: &Value) -> std::collections::BTreeSet<&str> {
    let entries = receipt["entries"].as_array().into_iter().flatten();
    let lists = entries.map(|row| &row["premises"]).chain([&receipt["always"]]);
    lists.filter_map(Value::as_array).flatten().filter_map(Value::as_str).collect()
}

pub(super) fn premises(receipt: &Value) -> Vec<Assumption> {
    premise_names(receipt).into_iter().map(Assumption::premise).collect()
}
