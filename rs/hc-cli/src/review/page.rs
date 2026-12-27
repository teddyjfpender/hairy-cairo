//! The page for a pull request, and the same as text. Everything comes from the JSON form.

use std::fmt::Write;

use serde_json::Value;

use super::lines::{BASES, list, text as text_of};
use crate::summary::{code, plain, table};

/// GitHub takes a comment of 65,536 characters.
const LONGEST: usize = 60_000;
/// Characters of a reason in a table.
const REASON: usize = 400;
/// Lines to print for the file of `--accept`.
const LINES: usize = 100;

/// The start of a long reason. The full report has all of it.
fn short(text: &str) -> String {
    if text.chars().count() <= REASON {
        return text.to_owned();
    }
    text.chars().take(REASON).collect::<String>() + " … (more in the full report)"
}

fn open(report: &Value) -> impl Iterator<Item = &Value> {
    let mut lines: Vec<&Value> =
        list(&report["lines"]).filter(|line| line["accepted"].is_null()).collect();
    let rank = |line: &&Value| match text_of(&line["weight"]) {
        "finding" => 0,
        "failed" => 1,
        _ => 2,
    };
    lines.sort_by_key(rank);
    lines.into_iter()
}

fn accepted(report: &Value) -> impl Iterator<Item = &Value> {
    list(&report["lines"]).filter(|line| !line["accepted"].is_null())
}

/// `measured: 1 different. compared: 2 breaking`. No sum, because the words do not say the same.
fn numbers(report: &Value) -> String {
    let groups = BASES.iter().filter_map(|basis| {
        let words = report["open_by_basis"][*basis].as_object()?;
        let words: Vec<String> = words.iter().map(|(word, n)| format!("{n} {word}")).collect();
        Some(format!("{basis}: {}", words.join(", ")))
    });
    groups.collect::<Vec<_>>().join(". ")
}

/// The sentence below the title.
fn headline(report: &Value) -> String {
    let mut out = match numbers(report) {
        numbers if numbers.is_empty() => "Nothing is open.".to_owned(),
        numbers => format!("Open answers by the way in which they are known. {numbers}."),
    };
    let some = accepted(report).count();
    if some > 0 {
        let _ = write!(out, " Accepted by --accept: {some}.");
    }
    let left: Vec<&str> = list(&report["left_out"]).map(text_of).collect();
    if !left.is_empty() {
        let _ = write!(out, " Left out and not known: {}.", left.join(", "));
    }
    out
}

/// `vault_Vault storage total`
fn title(line: &Value) -> String {
    let words = ["contract", "kind", "name"].map(|key| text_of(&line[key]));
    let words = words.into_iter().filter(|word| !word.is_empty() && *word != "-");
    words.collect::<Vec<_>>().join(" ")
}

/// Every part with its facts: how it is known, and what it says.
fn overview(report: &Value) -> Vec<[String; 3]> {
    let mut out = vec![];
    for part in list(&report["parts"]) {
        let name = format!("{} ({})", text_of(&part["part"]), text_of(&part["command"]));
        if part["state"] != "complete" {
            let state = format!("{}: {}", text_of(&part["state"]), text_of(&part["reason"]));
            out.push([name, "unknown".into(), state]);
            continue;
        }
        let facts: Vec<&Value> = list(&part["facts"]).collect();
        if facts.is_empty() {
            out.push([name, "unknown".into(), "there was nothing to compare".into()]);
            continue;
        }
        for (at, fact) in facts.into_iter().enumerate() {
            let name = if at == 0 { name.clone() } else { String::new() };
            out.push([name, text_of(&fact["basis"]).into(), text_of(&fact["text"]).into()]);
        }
    }
    out
}

fn accept_lines(report: &Value) -> Vec<&str> {
    open(report).filter_map(|line| line["accept_line"].as_str()).collect()
}

fn unused(report: &Value) -> Vec<String> {
    let file = text_of(&report["expected"]);
    let row = |line: &Value| {
        if line["changed"] == true {
            format!(
                "line {} of {file} is about another answer of this name. Review it again",
                line["line"]
            )
        } else {
            format!("no answer needs line {} of {file}", line["line"])
        }
    };
    list(&report["unused_lines"]).map(row).collect()
}

fn notes(report: &Value) -> Vec<String> {
    let notes = list(&report["parts"]).flat_map(|part| list(&part["notes"])).map(text_of);
    unused(report).into_iter().chain(notes.map(str::to_owned)).collect()
}

pub(super) fn text(report: &Value) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "result: {}\n{}\n", text_of(&report["result"]), headline(report));
    for [name, basis, what] in overview(report) {
        if !name.is_empty() {
            let _ = writeln!(out, "{name}");
        }
        let _ = writeln!(out, "  {basis:<10} {what}");
    }
    out.push('\n');
    for line in open(report) {
        let _ = writeln!(
            out,
            "{}: {} ({})\n  {}",
            title(line),
            text_of(&line["result"]),
            text_of(&line["basis"]),
            text_of(&line["text"])
        );
    }
    for line in accepted(report) {
        let reason = text_of(&line["accepted"]["reason"]);
        let _ = writeln!(out, "{}: {}, accepted: {reason}", title(line), text_of(&line["result"]));
    }
    for note in notes(report) {
        let _ = writeln!(out, "note: {note}");
    }
    let lines = accept_lines(report);
    if !lines.is_empty() {
        out += "\nIf you have reviewed an answer, put its line with a reason into the file of --accept:\n";
        for line in lines.iter().take(LINES) {
            let _ = writeln!(out, "  {line} #");
        }
        if lines.len() > LINES {
            let _ = writeln!(out, "  and {} more, in accept_line of --json", lines.len() - LINES);
        }
    }
    let _ = writeln!(out, "\n{}", text_of(&report["claim"]));
    out
}

pub(super) fn markdown(report: &Value) -> String {
    let mut out =
        format!("## hc review: {}\n\n{}\n\n", text_of(&report["result"]), plain(&headline(report)));
    let rows: Vec<Vec<String>> = overview(report)
        .into_iter()
        .map(|row| row.iter().map(|cell| plain(cell)).collect())
        .collect();
    out += &table(&["Part", "How it is known", "What it says"], &rows);
    let rows: Vec<Vec<String>> = open(report)
        .map(|line| {
            vec![
                plain(&title(line)),
                format!("**{}**", plain(text_of(&line["result"]))),
                text_of(&line["basis"]).to_owned(),
                plain(&short(text_of(&line["text"]))),
            ]
        })
        .collect();
    if !rows.is_empty() {
        out += "\n### Open answers\n\n";
        out += &table(&["What", "Answer", "How it is known", "Why"], &rows);
    }
    let rows: Vec<Vec<String>> = accepted(report)
        .map(|line| {
            let reason = plain(text_of(&line["accepted"]["reason"]));
            vec![
                plain(&title(line)),
                plain(text_of(&line["result"])),
                text_of(&line["basis"]).into(),
                reason,
            ]
        })
        .collect();
    if !rows.is_empty() {
        out += "\n### Accepted answers\n\n";
        out += &table(&["What", "Answer", "How it is known", "Reason of the reviewer"], &rows);
    }
    let notes = notes(report);
    if !notes.is_empty() {
        out += "\n### Notes\n\n";
        for note in notes {
            let _ = writeln!(out, "- {}", plain(&note));
        }
    }
    let lines = accept_lines(report);
    if !lines.is_empty() {
        out += "\n<details><summary>Lines for the file of --accept</summary>\n\n\
                Each one needs a reason after the #.\n\n```text\n";
        for line in lines.iter().take(LINES) {
            // A name in a class file is the text of somebody else.
            let _ = writeln!(out, "{} #", line.replace('`', "'").replace(char::is_control, " "));
        }
        out += "```\n";
        if lines.len() > LINES {
            let _ = writeln!(out, "\n{} more are only in the full report.", lines.len() - LINES);
        }
        out += "\n</details>\n";
    }
    let _ = writeln!(out, "\n{}", plain(text_of(&report["claim"])));
    for part in list(&report["parts"]).filter(|part| part["state"] == "complete") {
        let name = text_of(&part["command"]);
        let page = text_of(&part["markdown"]);
        if out.len() + page.len() > LONGEST {
            let _ = writeln!(
                out,
                "\nThe page of {} is too long for here. Run it alone to read it.",
                code(name)
            );
            continue;
        }
        let _ = write!(
            out,
            "\n<details><summary>The page of {name}</summary>\n\n{}\n\n</details>\n",
            page.trim()
        );
    }
    out
}
