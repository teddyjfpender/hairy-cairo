//! The report for a reader. Everything comes from the JSON form.

use std::collections::BTreeMap;
use std::fmt::Write;
use std::path::Path;

use serde_json::Value;

use super::abi::simple;
use super::room;
use crate::fresh;
use crate::places::setting;

pub(super) fn text_of(value: &Value) -> &str {
    value.as_str().unwrap_or_default()
}

pub(super) fn list(value: &Value) -> impl DoubleEndedIterator<Item = &Value> + Clone {
    value.as_array().into_iter().flatten()
}

pub(super) fn count(value: &Value) -> usize {
    value.as_array().map_or(0, Vec::len)
}

pub(super) fn plural(n: usize, one: &str, many: &str) -> String {
    format!("{n} {}", if n == 1 { one } else { many })
}

/// `function (file:line)`, as well as the class knows it. A release build has no names of functions.
fn place(side: &Value) -> String {
    let line = side["file"].as_str().map(|file| format!("{file}:{}", side["line"]));
    match (side["function"].as_str().map(simple), line) {
        (Some(function), Some(line)) => format!("{function} ({line})"),
        (None, Some(line)) => line,
        (Some(function), None) => format!("{function} (statement {})", side["statement"]),
        (None, None) => format!("statement {}", side["statement"]),
    }
}

/// A difference in one line. Both sides are there only if they are not the same.
pub(super) fn difference(found: &Value) -> String {
    let (old, new) = (&found["old"], &found["new"]);
    let (a, b) = (text_of(&old["text"]), text_of(&new["text"]));
    let change = match text_of(&found["what"]) {
        "flow" => "the paths come together in another way".to_owned(),
        "operands" => format!("{a} takes other values"),
        // Two functions can have one name, or none in a class without debug data.
        "call" if a == b => "calls another function than before".to_owned(),
        "call" => format!("calls {b} and not {a}"),
        "constant" => format!("the constant {a} is now {b}"),
        "signature" => format!("the signature was {a} and is now {b}"),
        _ => format!("{a} is now {b}"),
    };
    let mut callers = list(&found["calls"]).rev().filter(|call| !call["file"].is_null());
    let caller = callers.next().filter(|_| new["file"].is_null());
    let caller =
        caller.map(|call| format!(", called at {}:{}", text_of(&call["file"]), call["line"]));
    format!("{}{}: {change}", place(new), caller.unwrap_or_default())
}

/// The answer for one entry point without its name, so that equal ones share a line.
pub(crate) fn reasons(row: &Value) -> Vec<String> {
    if row["result"] == "changed" {
        let found: Vec<String> = list(&row["differences"]).map(difference).collect();
        if found.is_empty() {
            let types: Vec<&str> = list(&row["definitions"]).map(text_of).collect();
            return vec![format!("only types with other parts: {}", types.join(", "))];
        }
        return found;
    }
    let names = |key: &str| -> Vec<String> {
        let rows = list(&row["renamed"][key]);
        rows.map(|r| format!("{} is now {}", text_of(&r["old"]), text_of(&r["new"]))).collect()
    };
    let (operations, types) = (names("operations"), names("types"));
    let mut parts = vec![];
    if !operations.is_empty() {
        parts.push(format!("the compiler renamed operations: {}", operations.join(", ")));
    }
    if !types.is_empty() {
        let more = types.len().saturating_sub(3);
        let more = if more > 0 { format!(" and {more} more") } else { String::new() };
        let shown = types.iter().take(3).cloned().collect::<Vec<_>>().join(", ");
        parts.push(format!("types have other names: {shown}{more}"));
    }
    parts
}

/// An answer, its reasons, and the entry points that have both.
type Group<'a> = (&'a str, Vec<String>, Vec<&'a Value>);

/// Entry points with the same answer for the same reasons, in the order of the first one.
pub(super) fn groups(class: &Value) -> Vec<Group<'_>> {
    let mut out: Vec<Group<'_>> = vec![];
    let mut known: BTreeMap<(&str, Vec<String>), usize> = BTreeMap::new();
    for result in ["changed", "added", "removed", "renamed"] {
        for row in list(&class["entry_points"]).filter(|row| row["result"] == result) {
            let reasons = reasons(row);
            let at = *known.entry((result, reasons.clone())).or_insert_with(|| {
                out.push((result, reasons, vec![]));
                out.len() - 1
            });
            out[at].2.push(row);
        }
    }
    out
}

/// A name with its kind, if this is not an external function.
pub(super) fn title(row: &Value) -> String {
    match text_of(&row["kind"]) {
        "external" => text_of(&row["name"]).to_owned(),
        "constructor" => "constructor".to_owned(),
        kind => format!("{} ({kind})", text_of(&row["name"])),
    }
}

/// Text in lines of up to 100 characters, with `indent` spaces in front.
fn wrapped(out: &mut String, indent: usize, words: &str) {
    let mut line = " ".repeat(indent);
    let mut empty = true;
    for word in words.split(' ') {
        if !empty && line.chars().count() + 1 + word.chars().count() > 100 {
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

fn more(out: &mut String, all: usize, limit: usize) {
    if all > limit {
        let _ = writeln!(out, "    and {} more, see --limit and --json", all - limit);
    }
}

/// Differences to print for one group of entry points.
pub(super) const PLACES: usize = 6;

/// How many entry points have each answer.
pub(super) fn tally(class: &Value) -> String {
    let of =
        |result: &str| list(&class["entry_points"]).filter(|row| row["result"] == result).count();
    let words = [
        ("equal", "equal"),
        ("renamed", "equal after renaming"),
        ("changed", "changed"),
        ("added", "added"),
        ("removed", "removed"),
    ];
    let parts: Vec<String> = words
        .iter()
        .filter(|(key, _)| of(key) > 0 || ["equal", "changed"].contains(key))
        .map(|(key, word)| format!("{} {word}", of(key)))
        .collect();
    format!(
        "{}: {}",
        plural(count(&class["entry_points"]), "entry point", "entry points"),
        parts.join(", ")
    )
}

fn entry_points(out: &mut String, class: &Value, limit: usize) {
    let _ = writeln!(out, "  {}", tally(class));
    let groups = groups(class);
    // The places say little if another compiler made them all.
    let places = if count(&class["causes"]) > 0 { 1 } else { PLACES };
    for (result, reasons, rows) in groups.iter().take(limit) {
        let names = rows.iter().map(|row| title(row)).collect::<Vec<_>>().join(", ");
        wrapped(out, 4, &format!("{result}: {names}"));
        reasons.iter().take(places).for_each(|reason| wrapped(out, 8, reason));
        if reasons.len() > places {
            let more = plural(reasons.len() - places, "other place", "other places");
            let _ = writeln!(out, "        and {more}, see --json");
        }
    }
    more(out, groups.len(), limit);
    for row in list(&class["entry_points"]).filter(|row| row["false_name"].is_string()).take(limit)
    {
        let (name, selector) = (text_of(&row["false_name"]), text_of(&row["selector"]));
        let words = "has another name than the debug data says. It is not";
        wrapped(out, 4, &format!("warning: {selector} {words} {name}"));
    }
}

/// The number of changes to the ABI for each effect, the worst first.
pub(super) fn effects(abi: &Value) -> String {
    let of = |effect: &str| list(&abi["changes"]).filter(|row| row["effect"] == effect).count();
    let words = ["breaking", "unknown", "renamed", "compatible"];
    let parts: Vec<String> =
        words.iter().filter(|w| of(w) > 0).map(|w| format!("{} {w}", of(w))).collect();
    if parts.is_empty() { "no change for callers".into() } else { parts.join(", ") }
}

/// The changes to the ABI, the worst first. The order of equal ones stays.
pub(super) fn ranked(abi: &Value) -> Vec<&Value> {
    let words = ["breaking", "unknown", "renamed", "compatible"];
    let mut rows: Vec<&Value> = list(&abi["changes"]).collect();
    rows.sort_by_key(|row| words.iter().position(|word| row["effect"] == *word));
    rows
}

pub(super) fn change(row: &Value) -> String {
    let what = text_of(&row["what"]);
    let verb = if what == "added" || what == "removed" {
        what.to_owned()
    } else {
        format!("{what} changed")
    };
    format!("{} {} {verb}", text_of(&row["item"]), text_of(&row["name"]))
}

/// One changed member or variant.
pub(super) fn part(row: &Value) -> String {
    let name = text_of(&row["name"]);
    match (row["old"].as_str(), row["new"].as_str()) {
        (Some(old), Some(new)) => format!("{name}: {old} is now {new}"),
        (Some(old), None) => format!("{name}: {old} removed"),
        (_, new) => format!("{name}: {} added", new.unwrap_or_default()),
    }
}

/// What changed in an ABI, with up to `limit` rows of each list.
pub(crate) fn interface(out: &mut String, abi: &Value, limit: usize) {
    match text_of(&abi["result"]) {
        "equal" if abi["present"] == false => {
            let _ = writeln!(out, "  ABI: neither class has one");
            return;
        }
        "equal" => {
            let _ = writeln!(out, "  ABI: equal");
            return;
        }
        "unknown" => {
            let _ = writeln!(out, "  ABI: unknown, because {}", text_of(&abi["reason"]));
            return;
        }
        _ => {}
    }
    let _ = writeln!(out, "  ABI, for users of the old one: {}", effects(abi));
    let rows = ranked(abi);
    for row in rows.iter().take(limit) {
        wrapped(out, 4, &format!("{}: {}", text_of(&row["effect"]), change(row)));
        for side in ["old", "new"] {
            if let Some(text) = row[side].as_str() {
                wrapped(out, 8, &format!("{side}: {text}"));
            }
        }
        if !matches!(text_of(&row["what"]), "added" | "removed")
            || row["item"] == "event" && row["what"] == "removed"
        {
            wrapped(out, 8, &format!("{}: {}", text_of(&row["affects"]), text_of(&row["why"])));
        }
    }
    more(out, rows.len(), limit);
    for row in list(&abi["types"]).take(limit) {
        let parts = list(&row["parts"]).map(part).collect::<Vec<_>>().join("; ");
        wrapped(out, 4, &format!("{} {}: {parts}", text_of(&row["kind"]), text_of(&row["name"])));
        let used: Vec<String> = list(&row["used_by"]).map(|name| simple(text_of(name))).collect();
        if !used.is_empty() {
            wrapped(out, 8, &format!("used by {}", used.join(", ")));
        }
        if row["stored"] == true {
            wrapped(out, 8, STORED);
        }
    }
    more(out, count(&abi["types"]), limit);
    for (key, word) in [("only_old", "removed"), ("only_new", "added")] {
        let names: Vec<&str> = list(&abi["interfaces"][key]).map(text_of).collect();
        if !names.is_empty() {
            wrapped(out, 4, &format!("interfaces {word}: {}", names.join(", ")));
        }
    }
}

pub(super) const STORED: &str =
    "The debug data names it in storage. Data that the old class wrote may not fit.";

/// `1,234`
pub(super) fn thousands(n: u64) -> String {
    let digits = n.to_string();
    let mut out = String::new();
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

/// `1,234 (+12)`
pub(super) fn growth(sizes: &Value) -> Option<String> {
    let (old, new) = (sizes["old"].as_u64()?, sizes["new"].as_u64()?);
    let sign = if new >= old { "+" } else { "-" };
    Some(format!("{} ({sign}{})", thousands(new), thousands(new.abs_diff(old))))
}

/// The size of the program and of its machine code.
pub(super) fn size(value: &Value) -> String {
    let sierra = growth(&value["sierra_felts"]).unwrap_or_default();
    let limit = &value["casm_limit"];
    let casm = growth(&value["casm_felts"]).map_or_else(
        || {
            let reason = text_of(&value["casm_felts"]["reason"]);
            format!("the size of the CASM is unknown ({reason})")
        },
        |text| {
            format!(
                "CASM of Cairo 2.22.0 {text}, which is {} of what Starknet {} takes ({})",
                room::share(value).unwrap_or_default(),
                text_of(&limit["starknet"]),
                thousands(limit["felts"].as_u64().unwrap_or(0))
            )
        },
    );
    format!("Size in felts: Sierra {sierra}, {casm}")
}

fn functions(out: &mut String, value: &Value, limit: usize) {
    if value.is_null() {
        let _ = writeln!(out, "  Functions: a class has no names in its debug data");
        return;
    }
    let of = |key: &str| count(&value[key]);
    let (changed, added, removed) = (of("changed"), of("only_new"), of("only_old"));
    if changed + added + removed == 0 {
        return;
    }
    let _ = writeln!(
        out,
        "  Functions by name: {} of {} changed, {added} added, {removed} removed",
        changed, value["common"]
    );
    let used = |row: &Value| {
        let n = row["entry_points"].as_u64().and_then(|n| usize::try_from(n).ok()).unwrap_or(0);
        plural(n, "entry point", "entry points")
    };
    for row in list(&value["changed"]).take(limit) {
        let text = difference(row);
        wrapped(out, 4, &format!("{}, in {}", text_of(&row["name"]), used(row)));
        wrapped(out, 8, &text);
    }
    more(out, changed, limit);
}

/// One class. `last` is the next step of the whole report, which stands at the end of it.
fn class(out: &mut String, class: &Value, limit: usize, last: &str) {
    let _ = writeln!(out, "{}", text_of(&class["name"]));
    if matches!(text_of(&class["result"]), "added" | "removed") {
        let side = if class["result"] == "added" { "new" } else { "old" };
        let _ = writeln!(out, "  {}: only in the {side} version", text_of(&class["result"]));
        return;
    }
    // The old version is often a copy that was kept, so only the new one should be the source.
    let check = |side: &str| (text_of(&class[side]), &class["source_check"][side]);
    let ((old, old_check), (new, new_check)) = (check("old"), check("new"));
    for warning in
        [fresh::warning(old, old_check), fresh::unproved(new, new_check)].iter().flatten()
    {
        wrapped(out, 2, &format!("warning: {warning}"));
    }
    if class["identical"] == true {
        let _ = writeln!(out, "  equal: both files have the same program, entry points and ABI");
        return;
    }
    for side in ["old", "new"] {
        if let Some(hash) = class["identity"][side]["class_hash"].as_str() {
            let _ = writeln!(out, "  {side}: class hash {hash}");
        }
    }
    let versions = |side: &str| text_of(&class["versions"][side]["cairo"]);
    if versions("old") != versions("new") {
        let text = "The classes name Cairo";
        let _ = writeln!(out, "  {text} {} and {}", versions("old"), versions("new"));
    }
    entry_points(out, class, limit);
    if count(&class["causes"]) > 0 {
        let _ = writeln!(out, "  Most entry points changed. Likely causes (estimated):");
        for row in list(&class["causes"]) {
            wrapped(out, 4, &format!("{}: {}", text_of(&row["cause"]), text_of(&row["evidence"])));
            wrapped(out, 8, &format!("next: {}", text_of(&row["next"])));
        }
    }
    interface(out, &class["abi"], limit);
    // If nothing is equal, a list of all functions says less than the causes above.
    if list(&class["entry_points"]).any(|row| row["result"] == "changed") {
        functions(out, &class["functions"], if count(&class["causes"]) > 0 { 0 } else { limit });
    }
    wrapped(out, 2, &size(&class["size"]));
    if let Some(warning) = room::warning(&class["size"]) {
        wrapped(out, 2, &format!("WARNING: {warning}."));
    }
    if let Some(next) = class["next"].as_str().filter(|next| !last.ends_with(next)) {
        let _ = writeln!(out, "  To test the behaviour of the changed entry points:\n    {next}");
    }
}

/// The report without control characters in names. They could change what a terminal shows.
fn printable(value: &Value) -> Value {
    match value {
        Value::String(text) => text.replace(char::is_control, " ").into(),
        Value::Array(rows) => rows.iter().map(printable).collect(),
        Value::Object(map) => map.iter().map(|(k, v)| (k.clone(), printable(v))).collect(),
        other => other.clone(),
    }
}

pub(super) fn text(report: &Value, limit: usize) -> String {
    let report = &printable(report);
    let mut out = String::new();
    // Classes without a change share one line, so that a reader finds the others.
    let quiet = |row: &&Value| {
        row["identical"] == true && row["source_check"]["new"]["result"] == "current"
    };
    let all: Vec<&Value> = list(&report["classes"]).collect();
    let equal: Vec<&str> = if all.len() > 1 {
        all.iter().copied().filter(quiet).map(|row| text_of(&row["name"])).collect()
    } else {
        vec![]
    };
    for row in all.iter().filter(|row| !equal.contains(&text_of(&row["name"]))) {
        class(&mut out, row, limit, text_of(&report["next"]));
        out.push('\n');
    }
    if !equal.is_empty() {
        wrapped(&mut out, 0, &format!("equal files: {}", equal.join(", ")));
        out.push('\n');
    }
    if all.len() > 1 {
        let of = |result: &str| all.iter().filter(|row| row["result"] == result).count();
        let words = ["equal", "renamed", "changed", "added", "removed", "unknown"];
        let parts: Vec<String> =
            words.iter().filter(|w| of(w) > 0).map(|w| format!("{} {w}", of(w))).collect();
        let _ = writeln!(out, "{} classes: {}", all.len(), parts.join(", "));
    }
    out += &room::text(report).unwrap_or_default();
    wrapped(&mut out, 0, text_of(&report["claim"]));
    let blind = |row: &&Value| {
        row["result"] == "changed"
            && row["source_places"]["new"] == false
            && count(&row["entry_points"]) > 0
    };
    if let Some(row) = all.iter().copied().find(blind) {
        let setting = setting(Path::new(text_of(&row["new"])));
        let _ = writeln!(
            out,
            "To see source lines, add this to Scarb.toml and build again:\n{setting}"
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    #[test]
    fn entry_points_with_one_reason_share_a_row() {
        let row = |name: &str, text: &str| {
            json!({ "name": name, "kind": "external", "result": "changed", "differences": [{
                "what": "constant", "old": { "text": "1" },
                "new": { "text": text, "function": "a::f", "file": "src/lib.cairo", "line": 9 } }] })
        };
        let class = json!({ "entry_points": [row("x", "2"), row("y", "3"), row("z", "2")] });
        let groups = groups(&class);
        assert_eq!(groups.len(), 2);
        assert_eq!(groups[0].1, ["f (src/lib.cairo:9): the constant 1 is now 2"]);
        assert_eq!(groups[0].2.len(), 2);
    }

    #[test]
    fn sizes_are_readable() {
        assert_eq!(thousands(1_234_567), "1,234,567");
        assert_eq!(growth(&json!({ "old": 1500, "new": 300 })).as_deref(), Some("300 (-1,200)"));
        assert_eq!(growth(&json!({ "old": null, "new": 300 })), None);
    }

    #[test]
    fn long_lines_are_wrapped() {
        let mut out = String::new();
        wrapped(&mut out, 4, &"word ".repeat(40));
        assert!(out.lines().count() == 3 && out.lines().all(|line| line.len() <= 100));
        assert!(out.lines().all(|line| line.starts_with("    ")));
    }
}
