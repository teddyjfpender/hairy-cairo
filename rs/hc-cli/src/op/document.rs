//! The files that `hc op -o` writes: a page and a Lean goal for every operation, and
//! `report.json`.

use std::fmt::Write as _;
use std::path::Path;

use anyhow::Result;
use hc_compile::gas::Token;
use serde_json::{Value, json};

use super::Bench;
use super::check::Report;

/// A file name from the name of a specialisation.
pub(super) fn stem(name: &str) -> String {
    let mut out = String::new();
    for c in name.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            out.push(c);
        } else if !out.ends_with('-') {
            out.push('-');
        }
    }
    out.trim_end_matches('-').to_owned()
}

/// The block of a file that starts at a line, up to the next line without a space.
fn block(source: &str, line: usize) -> String {
    let mut lines = source.lines().skip(line.saturating_sub(1));
    let mut out: Vec<&str> = lines.next().into_iter().collect();
    for l in lines {
        let starts = l.starts_with(|c: char| !c.is_whitespace() && c != '#');
        if starts && l != "code" && !l.starts_with("code ") {
            break;
        }
        out.push(l);
    }
    // Comments at the end belong to the next block.
    while out.last().is_some_and(|l| l.is_empty() || l.starts_with('#')) {
        out.pop();
    }
    out.join("\n")
}

fn page(bench: &Bench, report: &Report, lean: Option<&str>) -> String {
    let mut out = format!("# `{}`\n\n", report.name);
    let _ = writeln!(out, "Written by `hc op` from `{}`, line {}.", bench.name(), report.line);
    let _ = writeln!(out, "\n{}\n", bench.origin(&report.operation).sentence());
    let source = if bench.own.contains(&report.operation) {
        &bench.source
    } else {
        hc_compile::describe::TEXT
    };
    let _ = writeln!(out, "## Description\n\n```text\n{}\n```\n", block(source, report.line));
    if let Some(m) = bench.extra.meanings.get(report.operation.as_str()) {
        let _ = writeln!(out, "## Meaning\n\n```text\n{}\n```\n", block(&bench.source, m.line));
    }
    let _ = writeln!(
        out,
        "## Cost\n\nThe price is what the description says. The other columns are calculated from the \
         paths of the emitted code.\n\n\
         | Branch | Price in gas | Steps | Range checks | Memory holes | `ap` |\n\
         | --- | ---: | ---: | ---: | ---: | ---: |"
    );
    for b in &report.branches {
        let price = b.price.as_ref().map_or_else(
            || "at compile time".to_owned(),
            |(p, tokens)| {
                let mut more = String::new();
                for (t, n) in tokens.iter().filter(|(t, n)| **t != Token::Const && **n != 0) {
                    let _ = write!(more, " + {n} {t:?}");
                }
                format!("{}{more}", p.value())
            },
        );
        let [low, high] = b.steps;
        let steps = if low == high { high.to_string() } else { format!("{low} to {high}") };
        let ap = b.ap.map_or_else(|| "varies".to_owned(), |n| n.to_string());
        let _ = writeln!(
            out,
            "| {} | {price} | {steps} | {} | {} | {ap} |",
            b.name(),
            b.checks,
            b.holes
        );
    }
    let _ = writeln!(out, "\n## Checks\n\n| Basis | Check | Result |\n| --- | --- | --- |");
    for (basis, what, text) in &report.checks {
        let _ = writeln!(out, "| {basis} | {what} | {text} |");
    }
    let _ = writeln!(out, "| proved | meaning | {} |", report.proved());
    for f in &report.failures {
        let line = f.line.unwrap_or(report.line);
        let _ = writeln!(out, "| **failed** | line {line} | {} |", f.why.replace('|', "\\|"));
    }
    if !report.notes.is_empty() {
        let _ = writeln!(out, "\n## Notes\n");
        for n in &report.notes {
            let _ = writeln!(out, "- Line {}: {}.", n.line.unwrap_or(report.line), n.why);
        }
    }
    if let Some(lean) = lean {
        let _ = writeln!(out, "\n## Lean\n\n`{lean}` has the code, the meaning and the goal.");
        if let Some((left, _)) = &report.left {
            let _ = writeln!(
                out,
                "\nThe automatic proof does not get through. Lean says:\n\n```text\n{left}\n```"
            );
        }
    }
    if let Some(h) = &report.harness {
        let _ = writeln!(
            out,
            "\n## Code\n\nWith the arguments in the parameter cells of a function.\n\n```text"
        );
        for (pc, i) in h.code() {
            let _ = writeln!(out, "{pc:>4}  {i}");
        }
        let _ = writeln!(out, "```");
    }
    out
}

/// The operations in the report.
pub(super) fn rows(bench: &Bench, reports: &[Report]) -> Vec<Value> {
    let row = |r: &Report| {
        let mut row = r.json();
        row["origin"] = json!(bench.origin(&r.operation).word());
        row
    };
    reports.iter().map(row).collect()
}

pub(super) fn write(dir: &Path, bench: &Bench, reports: &[Report], report: &Value) -> Result<()> {
    std::fs::create_dir_all(dir)?;
    for r in reports {
        let stem = stem(&r.name);
        let lean = r.goal.as_ref().map(|_| format!("{stem}.lean"));
        if let (Some(goal), Some(file)) = (&r.goal, &lean) {
            std::fs::write(dir.join(file), goal.file(&r.name, r.proof.as_deref()))?;
        }
        std::fs::write(dir.join(format!("{stem}.md")), page(bench, r, lean.as_deref()))?;
    }
    std::fs::write(dir.join("report.json"), serde_json::to_string_pretty(report)? + "\n")?;
    Ok(())
}
