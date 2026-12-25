//! Summaries of the gas reports for a pull request. Like the text, they come only from the JSON.

use std::fmt::Write;

use serde_json::Value;

use super::diff::{SAVED, panics, percent, signed};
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

/// Whether the row is over the limit, whether its calls panic, and the size of the change.
type Order = (bool, bool, i64);

/// The largest change among some calls of an entry point. Calls that end with a panic have a row of
/// their own, because they say little about what a call costs.
fn changed(entry: &Value, calls: &[&Value], ended: bool) -> Option<(Order, Vec<String>)> {
    let differ: Vec<&&Value> = calls.iter().filter(|call| int(&call["change"]) != 0).collect();
    let size = |call: &&&&Value| (call["over_limit"] == true, int(&call["change"]).abs());
    // The first of equal calls, as in the text.
    let most = differ.iter().rev().max_by_key(size)?;
    let (old, new, over) = (int(&most["old"]), int(&most["new"]), most["over_limit"] == true);
    let limit = entry[if ended { "limit_of_panics" } else { "limit" }].as_str();
    let limit = limit.map(|limit| if over { format!("{limit} **over**") } else { limit.into() });
    let name = code(text_of(&entry["entry"]));
    let columns = vec![
        if ended { format!("{name}, calls that end with a panic") } else { name },
        format!("{} of {}", differ.len(), calls.len()),
        format!("{} -> {}", number(old), number(new)),
        format!("{} ({})", signed(new - old), percent(old, new)),
        limit.unwrap_or_else(|| "none".into()),
        // The causes are added up over all calls, and most of them are of calls that succeed.
        if ended { String::new() } else { cause(entry) },
    ];
    Some(((!over, ended, -(new - old).abs()), columns))
}

pub(super) fn diff(report: &Value) -> String {
    let entries = list(report, "entries").len();
    let mut rows = Vec::new();
    let mut same = 0;
    for entry in list(report, "entries") {
        let (ended, fine): (Vec<&Value>, Vec<&Value>) =
            list(entry, "calls").iter().partition(|call| panics(call));
        let found = [changed(entry, &fine, false), changed(entry, &ended, true)];
        same += usize::from(found.iter().all(Option::is_none));
        rows.extend(found.into_iter().flatten());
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
            format!("{} changed", count(entries - same, "entry point"))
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

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    #[test]
    fn calls_that_end_with_a_panic_have_a_row_of_their_own() {
        let call = |old: i64, new: i64, failed: bool, over: bool| {
            json!({"old": old, "new": new, "change": new - old, "over_limit": over, "unknown": null,
                   "failed": {"old": failed, "new": failed}})
        };
        let calls =
            [call(3000, 2950, false, false), call(1000, 1002, true, true), call(9, 9, true, false)];
        let mut report = json!({"calls_over_limit": 1, "entries": [
            {"entry": "Market.borrow", "limit": "1%", "limit_of_panics": "0", "calls": calls, "causes": []}]});
        let text = diff(&report);
        let rows: Vec<&str> = text.lines().filter(|line| line.starts_with("| `")).collect();
        let ended = "| `Market.borrow`, calls that end with a panic | 1 of 2 | 1 000 -> 1 002 | \
                     +2 (+0.20%) | 0 **over** |  |";
        let fine = "| `Market.borrow` | 1 of 1 | 3 000 -> 2 950 | -50 (-1.66%) | 1% |  |";
        assert_eq!(rows, [ended, fine]);
        assert!(
            text.starts_with("### Gas: 1 entry point changed, 1 call over the limit"),
            "{text}"
        );
        // Without a change among the calls that succeed there is only the other row.
        report["entries"][0]["calls"][0] = call(5, 5, false, false);
        let text = diff(&report);
        assert_eq!(text.lines().filter(|line| line.starts_with("| `")).count(), 1);
        assert!(
            text.contains("1 entry point changed") && !text.contains("did not change"),
            "{text}"
        );
    }
}
