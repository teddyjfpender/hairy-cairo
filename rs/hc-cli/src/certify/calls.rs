//! The check `finished-calls`: which entry points of a class follow their Sierra in a Starknet call that ends.
//! It runs only if the user requires one of its claims. It never gives the claim `contract-class`, which needs
//! another prover (`adapters.rs`).
//!
//! The checker prints one row for each entry point. `hc` rebuilds that answer from the class, so
//! only the verdict and the premises of a row come from the checker. If it refuses some rows, the
//! class gets the weaker claim, and the report names both groups.

use std::fmt::Write;

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

use super::checks::{Answer, Check, Session, Status, read};
use super::claims;
use super::unit::{CASM, CERT, COSTS, ENTRIES, Entry, SIERRA, TARGET, Unit};
use crate::{canonical, process};

pub(super) const ID: &str = "finished-calls";

/// The kind of entry point that the model of a call does not have.
const HANDLER: &str = "l1-handler";
const NO_HANDLERS: &str = "the model of a call has no messages from L1";

pub(super) fn check(session: &Session<'_>) -> Check {
    let check = Check::new(ID, claims::FINISHED.claims);
    let unit = &*session.unit;
    if modelled(unit).next().is_none() {
        let why = "the class has no constructor and no external entry point";
        return check.says(Status::NotApplicable, why);
    }
    if let Some((status, why)) = session.checker.missing(ID) {
        return check.says(status, why);
    }
    let mut command = session.checker.run(ID);
    for name in [SIERRA, CASM, CERT, COSTS, ENTRIES] {
        command.arg(unit.path(name));
    }
    let answer = match process::output(command.arg("--json")) {
        // A refusal has the same form, because it gives a reason for each entry point.
        Ok(output) if output.status.code() == Some(1) && !output.stdout.is_empty() => {
            return match refusal(unit, &output.stdout, &output.stderr) {
                Ok(verdict) => {
                    let why = verdict["reason"].as_str().unwrap_or_default();
                    let why = reasons(unit, &verdict).unwrap_or_else(|| why.to_owned());
                    Check { receipt: Some(verdict), ..check.says(Status::Refused, why) }
                }
                Err(e) => check.says(Status::Failed, format!("{e:#}")),
            };
        }
        Ok(output) => read(output),
        Err(e) => Answer::Failed(e.to_string()),
    };
    let done = check.judge(unit, answer, |verdict| {
        let every = verdict["scope"] == EVERY && modelled(unit).count() == unit.entries.len();
        let grant = if every { claims::FINISHED } else { claims::LISTED };
        Ok((grant, expected(unit, verdict, "accepted")?))
    });
    let reason = done.receipt.as_ref().and_then(|verdict| reasons(unit, verdict));
    Check { reason: done.reason.or(reason), ..done }
}

fn refusal(unit: &Unit, stdout: &[u8], stderr: &[u8]) -> Result<Value> {
    ensure!(stderr.is_empty(), "the check failed: {}", String::from_utf8_lossy(stderr).trim());
    let verdict: Value = serde_json::from_slice(stdout).context("the refusal is not JSON")?;
    let expected = expected(unit, &verdict, "refused")?;
    ensure!(canonical(&expected)? == stdout, "the refusal belongs to other files");
    Ok(expected)
}

/// The entry points that the checker gets, in its order.
fn modelled(unit: &Unit) -> impl Iterator<Item = &Entry> {
    unit.entries.iter().filter(|entry| entry.kind != HANDLER)
}

const EVERY: &str = "every-entry-point";
/// The end of the name of the theorem. The rest is the name of a module of the checker.
const THEOREM: &str = ".Starknet.Certified.within";

/// The only answer that fits this class and these verdicts.
fn expected(unit: &Unit, verdict: &Value, result: &str) -> Result<Value> {
    let answers = verdict["entries"].as_array().context("the answer has no entry points")?;
    let mut rows = Vec::new();
    // A refusal of the class as a whole has no rows.
    if result == "accepted" || !answers.is_empty() {
        ensure!(
            answers.len() == modelled(unit).count(),
            "the answer has another number of entry points than the class"
        );
        for (entry, answer) in modelled(unit).zip(answers) {
            rows.push(row(entry, answer)?);
        }
    }
    let accepted = rows.iter().filter(|row| row.get("reason").is_none()).count();
    ensure!((accepted > 0) == (result == "accepted"), "the verdict does not fit the entry points");
    let every = accepted > 0 && accepted == rows.len() && verdict["scope"] == EVERY;
    let theorem = verdict["theorem"].as_str().filter(|name| name.ends_with(THEOREM));
    let theorem =
        theorem.context("the answer names a theorem that this version of hc does not know")?;
    let mut receipt = json!({
        "format": "hc-check/finished-calls/v1", "upstream": TARGET.upstream(), "result": result,
        "scope": if every { EVERY } else { "accepted-entry-points" }, "production": false,
        "entries": rows, "theorem": theorem,
        "sierra_sha256": unit.digest(SIERRA), "casm_sha256": unit.digest(CASM),
        "certificate_sha256": unit.digest(CERT), "costs_sha256": unit.digest(COSTS),
        "entries_sha256": unit.digest(ENTRIES),
    });
    if accepted == 0 {
        receipt["reason"] = if rows.is_empty() {
            json!(text(&verdict["reason"]).context("a refusal without a reason")?)
        } else {
            json!("no entry point is accepted")
        };
    }
    Ok(receipt)
}

fn text(value: &Value) -> Option<&str> {
    value.as_str().filter(|text| !text.is_empty())
}

/// An accepted entry point has premises, and a refused one has a reason.
fn row(entry: &Entry, answer: &Value) -> Result<Value> {
    let mut row = json!({
        "kind": entry.kind, "selector": entry.number.to_string(), "function": entry.function,
        "offset": entry.offset,
    });
    if let Some(reason) = text(&answer["reason"]) {
        row["reason"] = json!(reason);
        return Ok(row);
    }
    let named = answer["premises"].as_array().context("an entry point has no verdict")?;
    // An unknown premise is not in this list, and then the answer differs from the expected one.
    let given = claims::PREMISES.iter().map(|(name, _)| *name);
    let given: Vec<&str> = given.filter(|name| named.iter().any(|x| x == name)).collect();
    ensure!(
        given.starts_with(&claims::ALWAYS),
        "an accepted entry point lacks a premise that every one has"
    );
    row["premises"] = json!(given);
    Ok(row)
}

/// The entry point in the words of the report.
fn label(entry: &Entry) -> String {
    format!("{} {}", entry.kind, entry.name.as_deref().unwrap_or(&entry.selector))
}

/// Each entry point of the class with its verdict. The last part is a reason, if it is refused.
fn verdicts<'a>(unit: &'a Unit, verdict: &'a Value) -> Vec<(&'a Entry, Option<&'a str>)> {
    let mut rows = verdict["entries"].as_array().into_iter().flatten();
    let one = |entry: &'a Entry| {
        if entry.kind == HANDLER {
            return (entry, Some(NO_HANDLERS));
        }
        let class = verdict["reason"].as_str();
        (entry, rows.next().map_or(class, |row| row["reason"].as_str()))
    };
    unit.entries.iter().map(one).collect()
}

/// Name the refused entry points. Those with the same reason stand together, whatever the statement.
fn reasons(unit: &Unit, verdict: &Value) -> Option<String> {
    if verdict["entries"].as_array().is_none_or(Vec::is_empty) {
        return None;
    }
    let rows = verdicts(unit, verdict);
    let mut groups: Vec<(String, Vec<String>)> = Vec::new();
    for (entry, why) in rows.iter().filter_map(|(entry, why)| Some((*entry, (*why)?))) {
        let why = general(why);
        match groups.iter_mut().find(|(known, _)| *known == why) {
            Some((_, names)) => names.push(label(entry)),
            None => groups.push((why, vec![label(entry)])),
        }
    }
    let refused: usize = groups.iter().map(|(_, names)| names.len()).sum();
    let mut text = format!("{} of {} entry points accepted", rows.len() - refused, rows.len());
    if groups.is_empty() {
        if verdict["scope"] == EVERY {
            return None;
        }
        text.push_str(", each one alone, but not all in one certificate");
    }
    for (why, names) in groups {
        let _ = write!(text, ". Refused: {}: {why}", names.join(", "));
    }
    Some(text)
}

/// Drop the number of the statement, which only the report in JSON gives.
fn general(why: &str) -> String {
    let Some((head, tail)) = why.split_once("statement ") else { return why.to_owned() };
    let rest = tail.trim_start_matches(|c: char| c.is_ascii_digit());
    match rest.strip_prefix(": ") {
        _ if rest.len() == tail.len() => why.to_owned(),
        Some(rest) => format!("{head}{rest}"),
        None => format!("{head}a statement{rest}"),
    }
}

/// The accepted entry points, for the text under the claim.
pub(super) fn covered(unit: &Unit, check: &Check) -> Option<Vec<String>> {
    let verdict = check.receipt.as_ref().filter(|_| check.id == ID && check.grant.is_some())?;
    let rows = verdicts(unit, verdict).into_iter();
    Some(rows.filter(|(_, why)| why.is_none()).map(|(entry, _)| label(entry)).collect())
}

/// The premises of an accepted class, in the order of `claims::PREMISES`.
pub(super) fn premises(check: &Check) -> Vec<&'static str> {
    let receipt = check.receipt.as_ref().filter(|_| check.id == ID).map(|x| &x["entries"]);
    let rows = receipt.and_then(Value::as_array).map(Vec::as_slice).unwrap_or_default();
    let has = |name: &str| {
        rows.iter()
            .any(|row| row["premises"].as_array().is_some_and(|x| x.iter().any(|x| x == name)))
    };
    claims::PREMISES.iter().map(|(name, _)| *name).filter(|name| has(name)).collect()
}

/// The entry points for the report. `finished_calls` is null if nobody asked for the check, or if it gave no
/// usable answer.
pub(super) fn entries(unit: &Unit, checks: &[Check]) -> Vec<Value> {
    let verdict = checks.iter().find(|c| c.id == ID).and_then(|c| c.receipt.as_ref());
    let known = verdict.map(|verdict| verdicts(unit, verdict));
    let storage = checks.iter().any(|check| {
        check.grant.is_some_and(|grant| grant.claims.contains(&claims::Claim::StorageSafe))
    });
    let one = |(k, entry): (usize, &Entry)| {
        let why = known.as_ref().map(|rows| rows[k].1);
        let function = &unit.program.functions[entry.function];
        let mut row = json!({
            "kind": entry.kind, "selector": entry.selector, "name": entry.name,
            "false_name": entry.false_name, "function": entry.function,
            "function_id": function.id.0, "statement": function.entry, "offset": entry.offset,
            "finished_calls": why.map(|why| why.is_none()), "reason": why.flatten(),
            // premises.rs fills this in if the checker gives the places.
            "open_assumptions": null,
        });
        if storage {
            row["claim"] = json!(claims::Claim::StorageSafe.name());
        }
        row
    };
    unit.entries.iter().enumerate().map(one).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_reason_loses_only_the_number_of_its_statement() {
        for (text, expected) in [
            ("HOST-TYPE: statement 12: no", "HOST-TYPE: no"),
            ("HOST-CLASS: results open at statement 7", "HOST-CLASS: results open at a statement"),
            ("HOST-TYPE: statement x", "HOST-TYPE: statement x"),
            ("no statement here", "no statement here"),
            ("x", "x"),
        ] {
            assert_eq!(general(text), expected);
        }
    }
}
