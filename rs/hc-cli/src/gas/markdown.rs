//! Summaries of the gas reports for a pull request. Like the text, they come only from the JSON.

use std::fmt::Write;

use serde_json::Value;

use super::diff::{SAVED, percent, signed};
use super::report::{count, int, list, not_measured, number, place, profiles};
use super::walk::Kind;
use crate::summary::{code, plain, table};

fn text_of(value: &Value) -> &str {
    value.as_str().unwrap_or_default()
}

/// Where the numbers come from, and what is missing.
fn foot(report: &Value, profile: &str, unknown: usize) -> String {
    let mut out = String::new();
    if unknown > 0 {
        let _ = writeln!(
            out,
            "**{} could not be measured.** The full report says why.\n",
            if unknown == 1 {
                "1 call or test".into()
            } else {
                format!("{unknown} calls or tests")
            }
        );
    }
    for warning in list(report, "warnings") {
        let _ = writeln!(out, "Warning: {}.\n", plain(text_of(warning)));
    }
    if let Some(line) = not_measured(report) {
        let _ = writeln!(out, "{line}.\n");
    }
    let _ = writeln!(
        out,
        "Measured in Starknet Foundry tests, Scarb profile {profile}, prices of Starknet {}. The number \
         of calls and their least, greatest and mean gas agree with its gas report.",
        text_of(&report["prices"]["starknet"])
    );
    out
}

fn unknown(report: &Value) -> usize {
    let calls = list(report, "entries").iter().flat_map(|entry| list(entry, "calls"));
    calls.filter(|call| !call["unknown"].is_null()).count() + list(report, "untraced").len()
}

pub(super) fn report(report: &Value) -> String {
    let rows: Vec<Vec<String>> = list(report, "entries")
        .iter()
        .map(|entry| {
            let known = int(&entry["measured_calls"]);
            let all: i64 = Kind::ALL.iter().map(|kind| int(&entry["gas"][kind.name()])).sum();
            let line = list(entry, "lines").first().map(place);
            vec![
                code(text_of(&entry["entry"])),
                list(entry, "calls").len().to_string(),
                if known > 0 { number(all.div_euclid(known)) } else { "unknown".into() },
                line.map_or_else(String::new, |line| plain(&line)),
            ]
        })
        .collect();
    format!(
        "### Gas of {}\n\n{}\n{}",
        count(rows.len(), "entry point"),
        table(&["Entry point", "Calls", "Gas for one call (mean)", "Dearest line"], &rows),
        foot(report, &profiles(&report["profiles"]), unknown(report))
    )
}

/// The largest cause of a change, followed into the called contract.
fn cause(entry: &Value) -> String {
    let Some(cause) = list(entry, "causes").first() else { return String::new() };
    let cause = if cause["through"].is_object() { &cause["through"] } else { cause };
    let edit = &cause["edit"];
    let edited = if edit["new"].is_null() { &edit["old"] } else { &edit["new"] };
    let at = if edited.is_object() { edited } else { &cause["line"] };
    let mut out = String::new();
    if at.is_object() {
        let _ = write!(out, "{} {}, ", plain(&place(at)), code(text_of(&at["text"])));
    }
    out + &plain(text_of(&cause["basis"]))
}

pub(super) fn diff(report: &Value) -> String {
    let mut rows = Vec::new();
    let mut same = 0;
    for entry in list(report, "entries") {
        let calls = list(entry, "calls");
        let differ: Vec<&Value> = calls.iter().filter(|call| int(&call["change"]) != 0).collect();
        let size = |call: &&&Value| (call["over_limit"] == true, int(&call["change"]).abs());
        // The first of equal calls, as in the text.
        let Some(most) = differ.iter().rev().max_by_key(size) else {
            same += 1;
            continue;
        };
        let (old, new, over) = (int(&most["old"]), int(&most["new"]), most["over_limit"] == true);
        let limit = entry["limit"].as_str();
        let limit =
            limit.map(|limit| if over { format!("{limit} **over**") } else { limit.into() });
        let order = (!over, -(new - old).abs());
        rows.push((
            order,
            vec![
                code(text_of(&entry["entry"])),
                format!("{} of {}", differ.len(), calls.len()),
                format!("{} -> {}", number(old), number(new)),
                format!("{} ({})", signed(new - old), percent(old, new)),
                limit.unwrap_or_else(|| "none".into()),
                cause(entry),
            ],
        ));
    }
    rows.sort_by_key(|(order, _)| *order);
    let saved = report["saved_report"] == true;
    // A saved report has no causes.
    let columns = if saved { 5 } else { 6 };
    let rows: Vec<Vec<String>> =
        rows.into_iter().map(|(_, cells)| cells.into_iter().take(columns).collect()).collect();
    let over = usize::try_from(int(&report["calls_over_limit"])).unwrap_or(0);
    let mut out = format!(
        "### Gas: {}, {}\n\n",
        if rows.is_empty() {
            "no change".into()
        } else {
            format!("{} changed", count(rows.len(), "entry point"))
        },
        if over > 0 {
            format!("{} over the limit", count(over, "call"))
        } else {
            "no call over a limit".into()
        }
    );
    if !rows.is_empty() {
        let head = ["Entry point", "Calls changed", "Largest change", "", "Limit", "Largest cause"];
        out += &table(&head[..columns], &rows);
        out.push('\n');
    }
    if same > 0 && !rows.is_empty() {
        let _ = writeln!(out, "{} did not change.\n", count(same, "other entry point"));
    }
    let moved = ["new_calls", "removed_calls"].map(|key| list(report, key).len());
    if moved != [0, 0] {
        let _ = writeln!(out, "Not compared: {} new and {} removed calls.\n", moved[0], moved[1]);
    }
    if saved {
        let _ = writeln!(out, "{SAVED}.\n");
    }
    let [old, new] = ["old", "new"].map(|side| profiles(&report["profiles"][side]));
    let profile = if old == new { new } else { format!("{old} before and {new} after") };
    out + &foot(report, &profile, unknown(report))
}
