//! Compare the CASM of a new contract class with the Sierra of the original class.
//!
//! The option `--original` names a class that the user trusts. The claim joins two results of the
//! checker, so it has a check, a strength and premises of its own.

use std::process::Command;

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

use super::checks::{Check, Session, Status, ask, named};
use super::claims::{self, Assumption};
use super::unit::{
    CASM, CERT, CLASS, COSTS, ORIGINAL, ORIGINAL_COSTS, ORIGINAL_SIERRA, SIERRA, SIGNATURES,
    TARGET, Unit,
};
use crate::{oracle, process};

pub(super) const ID: &str = "optimized-casm";

/// The types of the operations of the new program. `hc-oracle` prints them.
fn signatures(unit: &mut Unit) -> Result<()> {
    let mut command = Command::new(oracle());
    let output = process::output(command.arg("signatures").arg(unit.path(SIERRA)))
        .context("cannot run hc-oracle (set HC_ORACLE)")?;
    ensure!(
        output.status.success() && output.stderr.is_empty(),
        "hc-oracle gave no types of the operations ({}): {}",
        output.status,
        String::from_utf8_lossy(&output.stderr).trim()
    );
    unit.put(SIGNATURES, output.stdout)
}

/// The checker sees functions and no selectors, so `hc` compares the lists that connect the two.
fn same_entries(unit: &Unit) -> Result<bool> {
    let read = |name: &str| -> Result<Value> {
        let class: Value = serde_json::from_slice(unit.bytes(name).context("missing class")?)?;
        Ok(class["entry_points_by_type"].clone())
    };
    Ok(read(ORIGINAL)? == read(CLASS)?)
}

/// Whether a statement of the new program uses this operation.
fn uses(unit: &Unit, generic: &str) -> bool {
    let program = &unit.program;
    let ids: Vec<_> =
        program.libfuncs.iter().filter(|f| f.long.generic == generic).map(|f| f.id).collect();
    program.statements.iter().any(|statement| {
        matches!(statement, hc_sierra::Statement::Invoke(call) if ids.contains(&call.libfunc))
    })
}

/// Runs after `sierra-casm-complete` accepted the same files.
pub(super) fn check(session: &mut Session<'_>) -> Check {
    let check = Check::new(ID, claims::OPTIMIZED.claims);
    if let Some((status, why)) = session.checker.missing(ID) {
        return check.says(status, why);
    }
    match same_entries(session.unit) {
        Ok(true) => {}
        Ok(false) => {
            return check.says(
                Status::Refused,
                "the entry points of the two classes differ: a selector, its kind or its function",
            );
        }
        Err(e) => return check.says(Status::Failed, format!("{e:#}")),
    }
    if let Err(e) = signatures(session.unit) {
        return check.says(Status::Failed, format!("{e:#}"));
    }
    let unit = &*session.unit;
    let mut command = session.checker.run(ID);
    for name in [ORIGINAL_SIERRA, SIERRA, CASM, CERT, ORIGINAL_COSTS, COSTS, SIGNATURES] {
        command.arg(unit.path(name));
    }
    let answer = ask(command.arg("--json"));
    check.judge(unit, answer, |verdict| {
        let types = verdict["types"].as_object().context("the receipt has no list of types")?;
        ensure!(
            types.values().all(|n| n.as_u64().is_some_and(|n| n > 0)),
            "the receipt has a wrong number of open types"
        );
        ensure!(verdict["range_segment"].is_boolean(), "the receipt does not say how ranges hold");
        let budgets = unit.budgets.as_ref().context("missing entry points")?;
        let entries: Vec<_> = unit
            .program
            .functions
            .iter()
            .filter(|f| budgets.contains_key(&f.entry))
            .map(|f| f.id.0)
            .collect();
        let fields = json!({
            "format": "hc-check/optimized-casm/v1", "upstream": TARGET.upstream(),
            "production": false, "semantics": "CASM against value-level Sierra",
            "claim": "the CASM does what the original Sierra does and never costs more, up to \
                      where the original runs out of gas",
            "until": "the original program runs out of gas", "builtin_use": "not compared",
            "entries": entries, "types": types,
            "range_segment": verdict["range_segment"],
            "curve": uses(unit, "ec_state_add_mul"), "squashes": uses(unit, "felt252_dict_squash"),
            "original_sierra_sha256": unit.digest(ORIGINAL_SIERRA),
            "original_costs_sha256": unit.digest(ORIGINAL_COSTS),
            "sierra_sha256": unit.digest(SIERRA), "costs_sha256": unit.digest(COSTS),
            "casm_sha256": unit.digest(CASM), "certificate_sha256": unit.digest(CERT),
            "signatures_sha256": unit.digest(SIGNATURES),
        });
        Ok((claims::OPTIMIZED, named(verdict, &["theorem", "premises"], fields)?))
    })
}

/// The premises of this claim only. Each one has a reason in the receipt, or always holds a place.
pub(super) fn premises(receipt: &Value) -> Vec<Assumption> {
    let types = receipt["types"].as_object();
    let open: u64 = types.into_iter().flat_map(|t| t.values()).filter_map(Value::as_u64).sum();
    [
        ("same_network", true, None),
        ("typed_caller", true, None),
        ("operation_types", true, None),
        ("open_types", open > 0, Some(open)),
        ("range_bounds", receipt["range_segment"] != true, None),
        ("curve_points", receipt["curve"] == true, None),
        ("dictionary_refund", receipt["squashes"] == true, None),
    ]
    .into_iter()
    .filter(|(_, needed, _)| *needed)
    .map(|(name, _, count)| claims::special(name, count))
    .collect()
}
