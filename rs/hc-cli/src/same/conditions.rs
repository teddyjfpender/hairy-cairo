//! Conditions that somebody wrote and that always went the same way in a search.
//!
//! Most branches of a program are checks that the compiler adds: an overflow, or a stored value that does not
//! fit its type. An input that takes them says little. A condition in the source that no input fulfils can be
//! a door, so the report has it apart from the others, and first if only the new version has it.

use std::collections::BTreeSet;
use std::fmt::Write;

use hc_sierra::{SierraProgram, Statement};
use serde_json::{Value, json};

use super::class::Class;
use super::report::{list, text_of};

/// Conditions of one version in the text report.
const SHOWN: usize = 6;

/// A line of the source with a condition.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Condition {
    pub(super) file: String,
    pub(super) line: u64,
    pub(super) text: String,
}

/// The statements that a comparison or a match in the source can become. A subtraction is one of them, because
/// the core library compares numbers with it.
pub(super) fn choices(program: &SierraProgram) -> BTreeSet<usize> {
    let compares = |name: &str| {
        name == "enum_match"
            || [
                "_is_zero",
                "_eq",
                "_lt",
                "_le",
                "_overflowing_sub",
                "_overflowing_sub_impl",
                "_diff",
            ]
            .iter()
            .any(|end| name.ends_with(end))
    };
    let libfuncs: BTreeSet<_> = program
        .libfuncs
        .iter()
        .filter(|row| compares(&row.long.generic))
        .map(|row| row.id)
        .collect();
    let all = program.statements.iter().enumerate();
    all.filter(|(_, statement)| match statement {
        Statement::Invoke(call) => call.branches.len() > 1 && libfuncs.contains(&call.libfunc),
        Statement::Return(_) => false,
    })
    .map(|(at, _)| at)
    .collect()
}

/// Does this line of Cairo have a condition?
pub(super) fn written(line: &str) -> bool {
    let code = line.split("//").next().unwrap_or_default();
    let mut words = code.split(|c: char| !c.is_alphanumeric() && c != '_');
    words.any(|word| ["if", "while", "match", "assert", "assert_eq", "assert_ne"].contains(&word))
        || ["==", "!=", "<=", ">=", " < ", " > ", "&&", "||"].iter().any(|sign| code.contains(sign))
}

/// The conditions of a version at which no input took one of the ways, for the JSON report. Those that the
/// other version does not have come first.
pub(super) fn one_way(class: &Class, other: &Class, branches: &[usize]) -> Value {
    let Some(found) = class.conditions(branches) else { return Value::Null };
    let mut rows: Vec<(Option<bool>, Condition)> =
        found.into_iter().map(|row| (other.has_line(&row.text), row)).collect();
    rows.sort_by_key(|(both, _)| *both != Some(false));
    let row = |(both, row): (Option<bool>, Condition)| json!({ "file": row.file, "line": row.line, "text": row.text, "in_other_version": both });
    rows.into_iter().map(row).collect()
}

/// The rows of `one_way` in the new version that may be new. It is not known for all, because the source of the
/// old version is often gone.
pub(super) fn added(search: &Value) -> impl Iterator<Item = &Value> {
    let rows = list(&search["statements"]["new"]["conditions_one_way"]);
    rows.filter(|row| row["in_other_version"] != true)
}

/// A condition with its place.
pub(super) fn place(row: &Value) -> String {
    format!("{}:{} `{}`", text_of(&row["file"]), row["line"], text_of(&row["text"]))
}

/// What the text report says about one version.
pub(super) fn text(out: &mut String, side: &str, search: &Value) {
    let rows: Vec<&Value> = list(&search["statements"][side]["conditions_one_way"]).collect();
    if rows.is_empty() {
        return;
    }
    let _ = writeln!(
        out,
        "      These conditions of the {side} version went the same way for all inputs:"
    );
    for row in rows.iter().take(SHOWN) {
        let mark = if row["in_other_version"] == false { "  (only in this version)" } else { "" };
        let _ = writeln!(out, "        {}{mark}", place(row));
    }
    if rows.len() > SHOWN {
        let _ = writeln!(out, "        and {} more (see --json)", rows.len() - SHOWN);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_condition_has_a_word_or_a_sign() {
        for line in [
            "if door {",
            "} else if a {",
            "assert(ok, 'no');",
            "&& who == owner",
            "match x {",
            "let b = a < 5;",
        ] {
            assert!(written(line), "{line}");
        }
        for line in [
            "let x: Span<felt252> = a - b;",
            "total += amount; // if any",
            "iffy(a);",
            "fn f() -> u8 {",
        ] {
            assert!(!written(line), "{line}");
        }
    }

    #[test]
    fn a_new_condition_has_a_mark() {
        let row = |line: u64, both: Value| json!({ "file": "a.cairo", "line": line, "text": "if a {", "in_other_version": both });
        let rows = json!([row(9, json!(false)), row(3, json!(true)), row(4, Value::Null)]);
        let search = json!({ "statements": { "new": { "conditions_one_way": rows } } });
        let mut out = String::new();
        text(&mut out, "new", &search);
        assert!(
            out.contains(
                "a.cairo:9 `if a {`  (only in this version)\n        a.cairo:3 `if a {`\n"
            ),
            "{out}"
        );
        assert_eq!(
            added(&search).map(|row| row["line"].as_u64()).collect::<Vec<_>>(),
            [Some(9), Some(4)]
        );
    }
}
