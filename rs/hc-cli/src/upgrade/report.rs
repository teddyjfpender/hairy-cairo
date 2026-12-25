//! The report as text and as Markdown. Everything comes from the JSON form.

use std::fmt::Write;

use serde_json::Value;

use crate::summary::{plain, table};

const WIDTH: usize = 100;

fn text_of(value: &Value) -> &str {
    value.as_str().unwrap_or_default()
}

fn list(value: &Value) -> impl Iterator<Item = &Value> {
    value.as_array().into_iter().flatten()
}

fn wrapped(out: &mut String, first: &str, indent: usize, words: &str) {
    let mut line = first.to_owned();
    let mut empty = true;
    for word in words.split_whitespace() {
        if !empty && line.chars().count() + 1 + word.chars().count() > WIDTH {
            let _ = writeln!(out, "{line}");
            line = " ".repeat(indent);
            empty = true;
        }
        if !empty {
            line.push(' ');
        }
        line += word;
        empty = false;
    }
    let _ = writeln!(out, "{line}");
}

/// What the layouts say about one variable, in a sentence.
pub(super) fn reason(row: &Value) -> String {
    let side = |key: &str| {
        let types: Vec<&str> = list(&row[key]).map(|slot| text_of(&slot["type"])).collect();
        types.join(" and ")
    };
    let mut parts = vec![];
    match text_of(&row["result"]) {
        "new" => {}
        "removed" => {
            parts.push(format!(
                "the new version has no variable at this address. It was {}",
                side("old")
            ));
            let hints: Vec<&str> = list(&row["possible_new_names"]).map(text_of).collect();
            if !hints.is_empty() {
                let old = list(&row["variable"]).map(text_of).next().unwrap_or_default();
                parts.push(format!(
                    "Is it {} now? #[rename(\"{old}\")] keeps the old address",
                    hints.join(" or ")
                ));
            }
        }
        _ if side("old").is_empty() || side("old") == side("new") => {}
        _ => parts.push(format!("{} is {} now", side("old"), side("new"))),
    }
    let worst = text_of(&row["result"]);
    parts.extend(
        list(&row["reasons"])
            .filter(|why| worst == "new" || why["result"] == worst)
            .map(|why| text_of(&why["text"]).to_owned()),
    );
    parts.join(". ")
}

fn place(row: &Value) -> String {
    let side = |key: &str| list(&row[key]).find_map(|slot| slot["place"].as_str());
    match (side("old"), side("new")) {
        (_, Some(place)) => format!(" ({place})"),
        (Some(place), None) => format!(" (old {place})"),
        _ => String::new(),
    }
}

/// `1 changed, 2 new`
fn tally(contract: &Value) -> String {
    let words = ["same", "compatible", "changed", "removed", "unknown", "new"];
    let count = |word: &str| contract["counts"][word].as_u64().filter(|n| *n > 0);
    let parts: Vec<String> =
        words.iter().filter_map(|word| Some(format!("{} {word}", count(word)?))).collect();
    if parts.is_empty() { "no variables".into() } else { parts.join(", ") }
}

fn variable<'a>(contract: &'a Value, finding: &Value) -> Option<&'a Value> {
    list(&contract["variables"])
        .filter(|_| finding["kind"] == "storage")
        .find(|row| row["name"] == finding["name"] && row["result"] == finding["result"])
}

fn title(finding: &Value) -> String {
    format!("{} {}", text_of(&finding["kind"]), text_of(&finding["name"])).trim_end().to_owned()
}

/// Names to print for entry points with the same finding.
const NAMES: usize = 4;

/// Findings with the same text are one row with all names.
fn grouped<'a>(findings: impl Iterator<Item = &'a Value>) -> Vec<(String, &'a Value)> {
    let mut groups: Vec<(Vec<&str>, &Value)> = vec![];
    for finding in findings {
        let like = |other: &Value| {
            finding["kind"] != "storage"
                && ["kind", "result", "text"].iter().all(|key| finding[*key] == other[*key])
        };
        let name = text_of(&finding["name"]);
        match groups.iter_mut().find(|(_, other)| like(other)) {
            Some((names, _)) => names.push(name),
            None => groups.push((vec![name], finding)),
        }
    }
    let line = |(names, finding): (Vec<&str>, &'a Value)| {
        let mut shown = names[..names.len().min(NAMES)].join(", ");
        if names.len() > NAMES {
            shown = format!("{shown} and {} more", names.len() - NAMES);
        }
        (format!("{} {shown}", text_of(&finding["kind"])).trim_end().to_owned(), finding)
    };
    groups.into_iter().map(line).collect()
}

/// Lines to print for the file of `--accept`.
const LINES: usize = 12;

/// The lines for the file of `--accept`. They have no reason, so the command takes them only after somebody wrote one.
fn lines(out: &mut String, report: &Value) {
    let findings = list(&report["contracts"]).flat_map(|row| list(&row["findings"]));
    let open = findings.filter(|finding| finding["accepted"].is_null());
    let lines: Vec<&str> = open.filter_map(|finding| finding["accept_line"].as_str()).collect();
    if lines.is_empty() {
        return;
    }
    let _ = writeln!(
        out,
        "If you have reviewed a finding, put its line with a reason into the file of --accept:"
    );
    for line in lines.iter().take(LINES) {
        let _ = writeln!(out, "  {line} #");
    }
    if lines.len() > LINES {
        let _ = writeln!(out, "  and {} more, in accept_line of --json", lines.len() - LINES);
    }
}

/// Who can start the next upgrade.
fn upgrades(contract: &Value) -> Option<String> {
    let rows: Vec<String> = list(&contract["classes"]["upgrade"]["new"])
        .map(|row| {
            let checks: Vec<&str> = list(&row["checks"]).map(text_of).collect();
            let name = text_of(&row["entry_point"]);
            if checks.is_empty() || row["open"] == true {
                format!("{name}, without a known check of the caller")
            } else {
                format!("{name}, only if {}", checks.join(" and "))
            }
        })
        .collect();
    (!rows.is_empty()).then(|| rows.join("; "))
}

fn contract(out: &mut String, row: &Value, others: &[&str]) {
    let (old, new) = (text_of(&row["path"]["old"]), text_of(&row["path"]["new"]));
    let path = if old == new || new.is_empty() {
        if new.is_empty() { old.to_owned() } else { new.to_owned() }
    } else {
        format!("{old} is {new} now")
    };
    let _ = writeln!(out, "{path}: {}", text_of(&row["result"]));
    if !others.is_empty() {
        wrapped(out, "  the same for: ", 4, &others.join(", "));
    } else if !new.is_empty() {
        let _ = writeln!(out, "  storage: {}", tally(row));
    }
    let open = |finding: &&Value| finding["accepted"].is_null();
    for (names, finding) in grouped(list(&row["findings"]).filter(open)) {
        let at = variable(row, finding).map(place).unwrap_or_default();
        let _ = writeln!(out, "  {:<10} {}{at}", text_of(&finding["result"]), names);
        wrapped(out, &" ".repeat(13), 13, text_of(&finding["text"]));
    }
    for finding in list(&row["findings"]).filter(|finding| !open(finding)) {
        let first = format!("  accepted   {}: ", title(finding));
        wrapped(out, &first, 13, text_of(&finding["accepted"]["reason"]));
    }
    for word in ["compatible", "new"] {
        for row in list(&row["variables"]).filter(|row| row["result"] == word) {
            let _ = writeln!(out, "  {word:<10} {}{}", text_of(&row["name"]), place(row));
            if !reason(row).is_empty() {
                wrapped(out, &" ".repeat(13), 13, &reason(row));
            }
        }
    }
    if let Some(ways) = upgrades(row) {
        wrapped(out, "  next upgrade: ", 13, &ways);
    }
    if row["classes"]["equal"] == true {
        let _ = writeln!(out, "  The two classes are equal.");
    }
    out.push('\n');
}

/// What the answer rests on besides the two sources.
pub(crate) fn notes(report: &Value) -> Vec<String> {
    let trusted = list(&report["trusted_plugins"]).map(text_of);
    let trusted = trusted.map(|name| {
        format!("{name} did not run. The answer rests on your word that it adds no storage")
    });
    let sides = ["old", "new"].into_iter().filter_map(|side| {
        let asked = report["asked_cairo"][side].as_str()?;
        Some(format!(
            "the {side} source asks for Cairo {asked}, and the command read it with Cairo {}",
            text_of(&report["cairo"])
        ))
    });
    trusted.chain(sides).collect()
}

pub(super) fn text(report: &Value) -> String {
    let mut out = String::new();
    let silent = |row: &Value| list(&row["findings"]).next().is_none();
    let added = |row: &&Value| row["path"]["old"].is_null() && silent(row);
    let quiet = |row: &&Value| {
        !added(row)
            && silent(row)
            && row["result"] == "fits"
            && list(&row["variables"]).all(|v| v["result"] == "same")
    };
    let rows: Vec<&Value> = list(&report["contracts"]).collect();
    // An error in a source stops the answer for all of its contracts.
    let mut groups: Vec<(&Value, Vec<&str>)> = vec![];
    for row in rows.iter().copied().filter(|row| !added(row) && (!quiet(row) || rows.len() == 1)) {
        let alone = |other: &Value| list(&other["variables"]).next().is_some();
        let like = |other: &Value| {
            !alone(row)
                && !alone(other)
                && row["findings"] == other["findings"]
                && row["result"] == "unknown"
        };
        match groups.iter_mut().find(|(first, _)| like(first)) {
            Some((_, others)) => others.push(text_of(&row["name"])),
            None => groups.push((row, vec![])),
        }
    }
    for (row, others) in groups {
        contract(&mut out, row, &others);
    }
    let same: Vec<&str> = rows
        .iter()
        .filter(|row| quiet(row) && rows.len() > 1)
        .map(|row| text_of(&row["name"]))
        .collect();
    if !same.is_empty() {
        wrapped(&mut out, "All variables are the same: ", 2, &same.join(", "));
    }
    let added: Vec<&str> =
        rows.iter().filter(|row| added(row)).map(|row| text_of(&row["name"])).collect();
    if !added.is_empty() {
        wrapped(&mut out, "New contracts, with nothing to compare: ", 2, &added.join(", "));
    }
    for line in list(&report["unused_lines"]) {
        let file = text_of(&report["expected"]);
        let _ = if line["changed"] == true {
            writeln!(
                out,
                "note: line {} of {file} is about another finding of this name. Review it again",
                line["line"]
            )
        } else {
            writeln!(out, "note: no finding needs line {} of {file}", line["line"])
        };
    }
    lines(&mut out, report);
    for note in notes(report) {
        wrapped(&mut out, "", 0, &format!("note: {note}"));
    }
    let _ = writeln!(out, "result: {}", text_of(&report["result"]));
    wrapped(&mut out, "", 0, text_of(&report["claim"]));
    out
}

pub(super) fn markdown(report: &Value) -> String {
    let mut out = format!("### hc upgrade-check: {}\n\n", text_of(&report["result"]));
    for contract in list(&report["contracts"]) {
        let _ = writeln!(
            out,
            "#### {}: {}\n\nStorage: {}.\n",
            plain(text_of(&contract["name"])),
            text_of(&contract["result"]),
            tally(contract)
        );
        let mut rows: Vec<Vec<String>> = list(&contract["findings"])
            .map(|finding| {
                let result = match finding["accepted"]["reason"].as_str() {
                    Some(reason) => format!("accepted: {reason}"),
                    None => text_of(&finding["result"]).to_owned(),
                };
                let at = variable(contract, finding).map(place).unwrap_or_default();
                vec![
                    plain(&(title(finding) + &at)),
                    plain(&result),
                    plain(text_of(&finding["text"])),
                ]
            })
            .collect();
        for word in ["compatible", "new"] {
            let list = list(&contract["variables"]).filter(|row| row["result"] == word);
            rows.extend(list.map(|row| {
                let why = reason(row);
                let name = format!("storage {}{}", text_of(&row["name"]), place(row));
                vec![plain(&name), word.to_owned(), plain(&why)]
            }));
        }
        if !rows.is_empty() {
            out += &table(&["What", "Result", "Why"], &rows);
            out.push('\n');
        }
        if let Some(ways) = upgrades(contract) {
            let _ = writeln!(out, "Next upgrade: {}.\n", plain(&ways));
        }
    }
    out + text_of(&report["claim"]) + "\n"
}
