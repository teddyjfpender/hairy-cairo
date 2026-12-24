//! The report for a reader. Everything comes from the JSON form.

use std::fmt::Write;
use std::path::Path;

use serde_json::Value;

use crate::fresh;
use crate::places::setting;

fn text_of(value: &Value) -> &str {
    value.as_str().unwrap_or_default()
}

/// Felts in one line. A short string is shown as text too.
fn felts(value: &Value) -> String {
    let list: Vec<&str> = value.as_array().into_iter().flatten().map(text_of).collect();
    let shown = list.iter().take(24).map(|felt| match readable(felt) {
        Some(text) => format!("{felt} ('{text}')"),
        None => (*felt).to_owned(),
    });
    let mut line = shown.collect::<Vec<_>>().join(" ");
    if list.len() > 24 {
        let _ = write!(line, " and {} more", list.len() - 24);
    }
    if line.is_empty() { "nothing".into() } else { line }
}

/// The text of a felt that looks like a short string.
fn readable(felt: &str) -> Option<String> {
    let digits = felt.strip_prefix("0x")?;
    if digits.len() < 8 || digits.len() % 2 == 1 {
        return None;
    }
    let byte = |i| u8::from_str_radix(digits.get(i..i + 2)?, 16).ok();
    let bytes: Option<Vec<u8>> = (0..digits.len()).step_by(2).map(byte).collect();
    let text = String::from_utf8(bytes?).ok()?;
    text.chars().all(|c| c == ' ' || c.is_ascii_graphic()).then_some(text)
}

fn place(value: &Value) -> String {
    let statement = &value["statement"];
    match (value["file"].as_str(), value["function"].as_str()) {
        (Some(file), _) => format!("{file}:{} (statement {statement})", value["line"]),
        (None, Some(function)) => format!("{function} (statement {statement})"),
        (None, None) => format!("statement {statement}"),
    }
}

/// What a run showed.
fn ending(value: &Value) -> String {
    if value["ending"] == "panic" {
        return format!("panics with {}", felts(&value["data"]));
    }
    let count = |key: &str| value[key].as_array().map_or(0, Vec::len);
    let mut line = format!("returns {}", felts(&value["data"]));
    let (writes, effects) = (count("storage"), count("effects"));
    if writes > 0 {
        let _ = write!(line, ", changes {writes} storage value{}", plural(writes));
    }
    if effects > 0 {
        let _ = write!(line, ", {effects} event{} or call{}", plural(effects), plural(effects));
    }
    line
}

fn plural(n: usize) -> &'static str {
    if n == 1 { "" } else { "s" }
}

fn difference(out: &mut String, value: &Value) {
    let input = &value["input"];
    let _ = writeln!(out, "      What differs: {}. The input:", text_of(&value["what"]));
    for argument in input["arguments"].as_array().into_iter().flatten() {
        let name = argument["name"].as_str().unwrap_or("(more calldata)");
        let _ = writeln!(out, "        {name} = {}", felts(&argument["felts"]));
    }
    let _ = writeln!(out, "        caller = {}", text_of(&input["caller"]));
    if input["signature"].as_array().is_some_and(|list| !list.is_empty()) {
        let _ = writeln!(out, "        signature = {}", felts(&input["signature"]));
    }
    for pair in input["storage"].as_array().into_iter().flatten() {
        let _ = writeln!(out, "        storage at {} = {}", text_of(&pair[0]), text_of(&pair[1]));
    }
    for answer in input["answers"].as_array().into_iter().flatten() {
        let verb = if answer["fails"] == true { "fails with" } else { "returns" };
        let (kind, target) = (text_of(&answer["kind"]), text_of(&answer["target"]));
        let _ = writeln!(out, "        {kind} of {target} {verb} {}", felts(&answer["data"]));
    }
    for side in ["old", "new"] {
        let _ = writeln!(out, "      {side}: {}", ending(&value[side]));
    }
    if input["storage"].as_array().is_some_and(|list| !list.is_empty()) {
        let _ = writeln!(
            out,
            "      The search chose the storage. Check that the contract can come into this state."
        );
    }
}

fn entry(out: &mut String, row: &Value) {
    let evidence = row["evidence"].as_str().unwrap_or("-");
    let (result, kind) = (text_of(&row["result"]), text_of(&row["kind"]));
    let _ = writeln!(out, "  {result:<14} {evidence:<9} {kind:<11} {}", text_of(&row["name"]));
    if result == "no counterpart" {
        let _ = writeln!(out, "      only in the {} class", text_of(&row["only_in"]));
    }
    if result == "different" {
        difference(out, &row["difference"]);
    }
    if result == "not decided" {
        let obstacle = &row["obstacle"];
        let _ = writeln!(out, "      The proof stopped: {}", text_of(&obstacle["reason"]));
        for side in ["old", "new"] {
            if !obstacle[side].is_null() {
                let _ = writeln!(out, "      {side}: {}", place(&obstacle[side]));
            }
        }
        if let Some(search) = row.get("search") {
            let (agreed, inputs) = (&search["agreed"], &search["inputs"]);
            let _ = writeln!(
                out,
                "      measured: no difference on {agreed} of {inputs} inputs (official runner)"
            );
            let _ = writeln!(
                out,
                "      This is not evidence of equal behaviour: many inputs can end before the new code."
            );
            if search["ended_by"] == "time" {
                let _ = writeln!(
                    out,
                    "      The time limit ended this search, so another run can try another number of \
                     inputs\n      (--inputs, --seconds)."
                );
            }
        }
    }
}

pub(super) fn text(report: &Value) -> String {
    let mut out = String::new();
    let mut without_places = None;
    for class in report["classes"].as_array().into_iter().flatten() {
        let _ = writeln!(out, "{}", text_of(&class["name"]));
        if class["result"] == "no counterpart" {
            let _ = writeln!(
                out,
                "  no counterpart: only in the {} version",
                text_of(&class["only_in"])
            );
        }
        for side in ["old", "new"] {
            let file = text_of(&class[side]);
            if let Some(warning) = fresh::warning(file, &class["source_check"][side]) {
                let _ = writeln!(out, "  warning: {warning}");
            }
        }
        if class["abi"]["result"] == "not equal" {
            let _ = writeln!(out, "  The ABIs are not equal (compared).");
        }
        for row in class["entry_points"].as_array().into_iter().flatten() {
            entry(&mut out, row);
            if row["result"] == "not decided"
                && class["source_places"]["old"] != Value::Bool(true)
                && class["source_places"]["new"] != Value::Bool(true)
            {
                without_places.get_or_insert_with(|| setting(Path::new(text_of(&class["new"]))));
            }
        }
        out.push('\n');
    }
    let count = |key: &str| report["counts"][key].as_u64().unwrap_or(0);
    let _ = writeln!(
        out,
        "{} same (proved), {} different (measured), {} not decided, {} without a counterpart",
        count("same"),
        count("different"),
        count("not decided"),
        count("no counterpart")
    );
    if count("not decided") > 0 {
        let _ = writeln!(out, "Not decided says nothing about the behaviour.");
    }
    let _ = writeln!(out, "{}\n{}", text_of(&report["claim"]), text_of(&report["gas"]));
    if let Some(setting) = without_places {
        let _ = writeln!(
            out,
            "To see source lines, add this to Scarb.toml and build again:\n{setting}"
        );
    }
    if let Some(next) = report["next"].as_str() {
        let _ = writeln!(out, "next: {next}");
    }
    out
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    #[test]
    fn felts_that_are_text_are_readable() {
        assert_eq!(felts(&json!(["0x1", "0x656d707479"])), "0x1 0x656d707479 ('empty')");
        assert_eq!(felts(&json!([])), "nothing");
        assert_eq!(readable("0xca11"), None);
    }

    #[test]
    fn an_undecided_row_never_says_changed() {
        let row = json!({ "result": "not decided", "evidence": null, "kind": "external", "name": "f",
            "obstacle": { "reason": "other operands of storage_write_syscall",
                "old": { "statement": 4, "function": "a::f", "file": "src/lib.cairo", "line": 9 },
                "new": { "statement": 5, "function": "a::f", "file": null, "line": null } },
            "search": { "inputs": 10, "agreed": 9 } });
        let mut out = String::new();
        entry(&mut out, &row);
        assert!(out.contains("not decided    -         external    f\n"));
        assert!(out.contains("old: src/lib.cairo:9 (statement 4)"));
        assert!(out.contains("new: a::f (statement 5)"));
        assert!(out.contains("measured: no difference on 9 of 10 inputs"));
        assert!(!out.contains("changed") && !out.contains("same"));
    }
}
