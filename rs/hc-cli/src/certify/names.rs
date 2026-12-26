//! Pair the functions of the source with the functions of the Sierra program, by name.
//!
//! The theorems about a source file count its functions and know no names. So a front end that
//! exchanges two functions could get a true theorem about the wrong names. The checker therefore
//! reads the declarations in the source and the names in the Sierra program itself, and answers
//! with the pairs. No claim about the source counts without that answer, or against it.
//!
//! One part stays here: `hc` says which module the file holds.

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

use super::checks::{Check, Session, Status, ask};
use super::unit::{SIERRA, SOURCE, Unit};

pub(super) const ID: &str = "source-names";

/// The Sierra function at a position, by its full name.
fn name(unit: &Unit, k: usize) -> Option<&str> {
    unit.program.function_names.get(&unit.program.functions.get(k)?.id).map(String::as_str)
}

fn position(value: &Value) -> Option<usize> {
    usize::try_from(value.as_u64()?).ok()
}

/// Each function of the source with the position of its Sierra function, in the order of the file.
fn pairs(receipt: &Value) -> Option<Vec<(&str, usize)>> {
    let rows = receipt["functions"].as_array()?.iter();
    rows.map(|row| match row.as_array().map(Vec::as_slice) {
        Some([name, k]) => Some((name.as_str()?, position(k)?)),
        _ => None,
    })
    .collect()
}

pub(super) fn check(session: &Session<'_>) -> Check {
    let unit = &*session.unit;
    let check = Check::new(ID, &[]);
    let (Some(_), [file]) = (unit.bytes(SOURCE), unit.map.files.as_slice()) else {
        return check.says(
            Status::NotApplicable,
            "this check reads one source file, and the program has more",
        );
    };
    if let Some((status, why)) = session.checker.missing(ID) {
        return check.says(status, why);
    }
    let mut command = session.checker.run(ID);
    command.arg(unit.path(SOURCE)).arg(unit.path(SIERRA)).arg("--module").arg(&file.module);
    let answer = ask(command.arg("--json"));
    check.judge(unit, answer, |verdict| Ok((None, expected(unit, &file.module, verdict)?)))
}

/// The only answer that fits these files, if the checker found the right functions in the source.
fn expected(unit: &Unit, module: &str, verdict: &Value) -> Result<Value> {
    let pairs = pairs(verdict).context("the receipt has no list of functions")?;
    ensure!(!pairs.is_empty(), "the receipt pairs no function");
    for (short, k) in &pairs {
        let full = format!("{module}::{short}");
        ensure!(name(unit, *k) == Some(&full), "the receipt gives {full} to another function");
    }
    let parts: Vec<usize> =
        (0..unit.program.functions.len()).filter(|k| pairs.iter().all(|(_, n)| n != k)).collect();
    ensure!(
        parts.len() + pairs.len() == unit.program.functions.len(),
        "the receipt names one function twice"
    );
    Ok(json!({
        "format": "hc-check/source-names/v1", "scope": "names-only", "module": module,
        "functions": verdict["functions"], "parts": parts, "production": false,
        "source_sha256": unit.digest(SOURCE), "sierra_sha256": unit.digest(SIERRA),
    }))
}

/// Whether an accepted check about the source speaks about exactly these pairs.
fn agrees(unit: &Unit, pairs: &[(&str, usize)], check: &Check) -> bool {
    let receipt = check.receipt.as_ref().unwrap_or(&Value::Null);
    match check.id {
        "source-sierra"
        | "source-sierra-transfer"
        | "source-sierra-split"
        | "source-sierra-surcharge"
        | "source-casm" => {
            let rows: Vec<_> = pairs.iter().enumerate().map(|(j, (_, k))| json!([j, k])).collect();
            receipt["table"] == Value::Array(rows)
        }
        "source-prove" => {
            let proofs = receipt.as_array().map(Vec::as_slice).unwrap_or_default();
            let proved = |(short, k): &(&str, usize)| {
                let id = unit.program.functions[*k].id.0;
                proofs.iter().any(|row| row["entry"] == *short && row["function_id"] == id)
            };
            proofs.len() == pairs.len() && pairs.iter().all(proved)
        }
        // The other theorems are about all functions of the Sierra program, in the order of the file.
        _ => pairs.iter().map(|(_, k)| *k).eq(0..unit.program.functions.len()),
    }
}

/// Withhold the claim of a check about the source if its functions are not paired.
pub(super) fn bound(unit: &Unit, names: &Check, check: Check) -> Check {
    if check.status != Status::Accepted {
        return check;
    }
    let withheld = |check: Check, status, why: String| Check {
        grant: None,
        receipt: None,
        ..check.says(status, why)
    };
    if names.status != Status::Accepted {
        let why = names.reason.as_deref().unwrap_or("no reason given");
        let why = format!(
            "the claim is withheld, because {ID} did not pair the functions of the source with the \
             compiled ones: {why}"
        );
        return withheld(check, names.status, why);
    }
    let pairs = names.receipt.as_ref().and_then(pairs).unwrap_or_default();
    if agrees(unit, &pairs, &check) {
        return check;
    }
    withheld(check, Status::Untrusted, format!("the receipt has other functions than {ID}"))
}

/// The full names of the functions that a claim about the source covers, and of the others.
pub(super) fn listed(unit: &Unit, checks: &[Check]) -> Option<(Vec<String>, Vec<String>)> {
    let receipt = checks.iter().find(|c| c.id == ID)?.receipt.as_ref()?;
    let full = |k| name(unit, k).map(str::to_owned);
    let functions = pairs(receipt)?.into_iter().filter_map(|(_, k)| full(k)).collect();
    let parts = receipt["parts"].as_array()?.iter().filter_map(|k| full(position(k)?)).collect();
    Some((functions, parts))
}
