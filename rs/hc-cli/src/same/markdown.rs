//! A summary of the report for a pull request, and what the report says about expected changes.

use std::fmt::Write;

use serde_json::Value;

use super::claim::{MEANINGS, Scope};
use super::report::{
    apart, class_warnings, code_changes, entry_warnings, list, ranges, same, text_of,
};
use super::{callbacks, moved, shown};
use crate::summary::{code, plain, table};
use crate::{diff, identity};

/// `Contract.entry_point`, or only the contract.
fn name(row: &Value) -> String {
    let class = text_of(&row["class"]);
    row["name"].as_str().map_or_else(|| class.to_owned(), |name| format!("{class}.{name}"))
}

/// The lines about `--expect` below the report.
pub(super) fn expected(report: &Value) -> String {
    let judged = &report["expected"];
    let mut out = String::new();
    if judged.is_null() {
        return out;
    }
    let accepted = list(&judged["accepted"]).count();
    let changes = accepted + list(&judged["unexpected"]).count();
    let _ = writeln!(
        out,
        "{} expects {accepted} of the {changes} answers that are not `same`.",
        text_of(&judged["file"])
    );
    for row in list(&judged["unexpected"]) {
        let _ = writeln!(out, "  NOT EXPECTED: {} ({})", name(row), text_of(&row["result"]));
    }
    for line in list(&judged["unused"]) {
        let _ = writeln!(
            out,
            "  not used: line {}, `{}`. No answer that is not `same` fits it.",
            line["line"],
            text_of(&line["text"])
        );
    }
    out
}

/// Where the proof stopped, or what differs.
pub(crate) fn reason(row: &Value) -> String {
    let answer = said(row);
    match moved::note(row) {
        Some(note) => format!("{answer}. {note}"),
        None => answer,
    }
}

fn said(row: &Value) -> String {
    match text_of(&row["result"]) {
        "different" => {
            let difference = &row["difference"];
            let apart = "if two different calls of other contracts get different answers";
            let when = if shown::apart(difference) { apart } else { "on the input in the report" };
            let kinds = shown::kinds(difference).map(|kinds| format!(". {kinds}"));
            format!("{} ({when}){}", shown::what(difference), kinds.unwrap_or_default())
        }
        "no counterpart" => format!("only in the {} version", text_of(&row["only_in"])),
        _ if let Some(scope) = Scope::of(row) => scope.differs(),
        _ if super::is_empty(row) => "no version has an entry point".into(),
        _ => {
            let obstacle = &row["obstacle"];
            let new = &obstacle["new"];
            let place = new["file"].as_str().map(|file| format!(" at {file}:{}", new["line"]));
            let place = place.unwrap_or_default();
            let stopped = format!("the proof stopped{place}: {}", text_of(&obstacle["reason"]));
            let changes = code_changes(row);
            let edits = if changes.is_empty() {
                String::new()
            } else {
                format!(". What changed in the code: {}", changes.join("; "))
            };
            stopped + &edits + &searched(&row["search"])
        }
    }
}

/// What a search without a difference did, so that nobody takes it for more.
fn searched(search: &Value) -> String {
    let Some(inputs) = search["inputs"].as_u64() else { return String::new() };
    let missed = &search["statements"]["new"]["lines_not_run"];
    let missed = if list(missed).next().is_some() {
        format!(". No input ran {}", ranges(missed))
    } else {
        String::new()
    };
    format!(". No difference on {inputs} inputs, which is no evidence of equal behaviour{missed}")
}

/// The warnings of the full report, each one with its class or entry point.
fn warnings(report: &Value) -> String {
    let mut out = String::new();
    let mut warn = |name: &str, warnings: Vec<String>| {
        for warning in warnings {
            let _ = writeln!(out, "- **Warning** for {}: {}.", code(name), plain(&warning));
        }
    };
    for class in list(&report["classes"]) {
        let title = text_of(&class["name"]);
        warn(title, class_warnings(class));
        for row in list(&class["entry_points"]) {
            warn(&format!("{title}.{}", text_of(&row["name"])), entry_warnings(row));
        }
    }
    if !out.is_empty() {
        out.push('\n');
    }
    out
}

pub(super) fn markdown(report: &Value) -> String {
    let count = |key: &str| report["counts"][key].as_u64().unwrap_or(0);
    let judged = &report["expected"];
    let missed = |class: &str, row: &Value| {
        let mut misses = list(&judged["unexpected"]);
        misses.any(|miss| {
            miss["class"] == class && ["kind", "selector"].iter().all(|key| miss[key] == row[key])
        })
    };
    let mut rows = Vec::new();
    for class in list(&report["classes"]) {
        let title = text_of(&class["name"]);
        let short = code(title);
        let mut push = |row: &Value, name: String| {
            let missed = missed(title, row);
            let mut cells = vec![name, text_of(&row["result"]).to_owned(), plain(&reason(row))];
            if !judged.is_null() {
                cells.push(if missed { "**no**".into() } else { "yes".into() });
            }
            rows.push((!missed, cells));
        };
        if class["result"] == "no counterpart" || super::is_empty(class) {
            push(class, short);
            continue;
        }
        for row in list(&class["entry_points"]).filter(|row| row["result"] != "same") {
            push(row, code(&format!("{title}.{}", text_of(&row["name"]))));
        }
    }
    // Entry points that nobody expected come first.
    rows.sort_by_key(|(expected, _)| *expected);
    let rows: Vec<Vec<String>> = rows.into_iter().map(|(_, cells)| cells).collect();
    let mut out = format!(
        "### Behaviour: {}{}{} different (measured), {} not decided, {} without a counterpart\n\n",
        same(report),
        apart(report),
        count("different"),
        count("not decided"),
        count("no counterpart")
    );
    if !rows.is_empty() {
        let mut head = vec!["Entry point", "Answer", "What"];
        if !judged.is_null() {
            head.push("Expected");
        }
        out += &table(&head, &rows);
        out.push('\n');
    }
    out += &warnings(report);
    for class in list(&report["classes"]) {
        if !matches!(text_of(&class["abi"]["result"]), "" | "equal") {
            let _ = writeln!(out, "#### {}\n", plain(text_of(&class["name"])));
            diff::abi_markdown(&mut out, &class["abi"]);
        }
    }
    for line in list(&judged["unused"]) {
        let _ = writeln!(
            out,
            "Line {} of {} is not used, because no answer fits it: {}\n",
            line["line"],
            code(text_of(&judged["file"])),
            code(text_of(&line["text"]))
        );
    }
    out += &callbacks::markdown(report);
    if count("not decided") > 0 {
        out += "Not decided says nothing about the behaviour. ";
    }
    out += text_of(&report["claim"]);
    for claim in
        ["claim_compared"].iter().chain(&MEANINGS).filter_map(|field| report[*field].as_str())
    {
        let _ = write!(out, " {claim}");
    }
    let _ = writeln!(out, " {}\n", text_of(&report["gas"]));
    out + &identity::files(&report["classes"]) + &identity::line(&report["programs"])
}
