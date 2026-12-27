//! Compare the CASM of a new contract class with the Sierra of the original class.
//!
//! The option `--original` names a class that the user trusts. The claim joins two results of the
//! checker, so it has a check, a strength and premises of its own.

use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

use super::checks::{Check, Session, Status, ask, named};
use super::claims::{self, Assumption};
use super::premises::{Site, sites};
use super::unit::{
    CASM, CERT, CLASS, COSTS, ORIGINAL, ORIGINAL_COSTS, ORIGINAL_SIERRA, SIERRA, SIGNATURES,
    TARGET, Unit,
};
use crate::{class, oracle, process};

pub(super) const ID: &str = "optimized-casm";
/// The premise about statements without a rule for their types.
const OPEN: &str = "open_types";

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

/// Why the claim cannot be about this original. The comparison uses the charges of the current version, and
/// the network gives an old class others.
fn outdated(unit: &Unit) -> Result<Option<String>> {
    let original = serde_json::from_slice(unit.bytes(ORIGINAL).context("missing class")?)?;
    Ok(class::outdated(&original)?.map(|[sierra, cairo]| {
        let [major, minor] = class::OLDEST;
        format!(
            "the original has Sierra {sierra} from Cairo {cairo}. The network compiles a class before \
             Sierra {major}.{minor} with other settings than the ones that are checked here"
        )
    }))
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
    match outdated(session.unit) {
        Ok(None) => {}
        Ok(Some(why)) => return check.says(Status::Refused, why),
        Err(e) => return check.says(Status::Failed, format!("{e:#}")),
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
        let types = &verdict["types"];
        let places = sites(&verdict["places"], &unit.program)?;
        let mut counts: BTreeMap<&str, u64> = BTreeMap::new();
        for (_, what) in &places {
            *counts.entry(what).or_default() += 1;
        }
        ensure!(*types == json!(counts), "the open types do not agree with their places");
        ensure!(
            places.iter().collect::<BTreeSet<_>>().len() == places.len(),
            "the receipt names an open type twice"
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
            "entries": entries, "types": types, "places": places,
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

/// The statements with an open type. One statement can have several.
pub(super) fn places(unit: &Unit, receipt: &Value) -> Vec<Site> {
    let rows = sites(&receipt["places"], &unit.program).unwrap_or_default();
    let at: BTreeSet<usize> = rows.into_iter().map(|(at, _)| at).collect();
    at.into_iter().map(|at| (at, OPEN.to_owned())).collect()
}

/// Open types by operation, the most frequent first. The receipt lists all of them.
fn open_types(receipt: &Value) -> Option<String> {
    const SHOWN: usize = 6;
    let types = receipt["types"].as_object()?;
    let mut rows: Vec<_> = types.iter().filter_map(|(name, n)| Some((n.as_u64()?, name))).collect();
    rows.sort_by_key(|(n, _)| std::cmp::Reverse(*n));
    let shown: Vec<_> = rows.iter().take(SHOWN).map(|(n, name)| format!("{name} {n}x")).collect();
    let more = match rows.len().saturating_sub(SHOWN) {
        0 => String::new(),
        n => format!(" and {n} more"),
    };
    (!rows.is_empty()).then(|| format!(" Open here: {}{more}.", shown.join(", ")))
}

/// The premises of this claim only. Each one has a reason in the receipt, or always holds a place.
pub(super) fn premises(receipt: &Value) -> Vec<Assumption> {
    let open = open_types(receipt);
    let rows = receipt["places"].as_array().into_iter().flatten();
    let statements = rows.filter_map(|row| row[0].as_u64()).collect::<BTreeSet<_>>().len() as u64;
    [
        ("same_network", true),
        ("typed_caller", true),
        ("field_addresses", true),
        ("operation_types", true),
        (OPEN, open.is_some()),
        ("range_bounds", receipt["range_segment"] != true),
        ("curve_points", receipt["curve"] == true),
        ("dictionary_refund", receipt["squashes"] == true),
    ]
    .into_iter()
    .filter(|(_, needed)| *needed)
    .map(|(name, _)| match open.as_deref() {
        Some(open) if name == OPEN => claims::special(name, open).counted(statements),
        _ => claims::special(name, ""),
    })
    .collect()
}
