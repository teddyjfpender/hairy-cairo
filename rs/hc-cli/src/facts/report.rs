//! The two reports for a reader. Everything comes from the JSON form.

use std::collections::BTreeSet;
use std::fmt::Write;

use serde_json::Value;

use crate::fresh;
use crate::report::Basis;
use crate::summary::{plain, table};

/// Lines of the source in one row.
const PLACES: usize = 3;
const WIDTH: usize = 100;
const NOT_READ: &str = "Not read: the contracts that it calls. One of them can call this contract back, and then \
    the rows of the other entry points count too.";

fn list(value: &Value) -> impl Iterator<Item = &Value> + Clone {
    value.as_array().into_iter().flatten()
}

fn text(value: &Value) -> &str {
    value.as_str().unwrap_or_default()
}

/// Text with the middle of each long number left out. The JSON report has all digits.
fn short(text: &str) -> String {
    let mut parts = text.split("0x");
    let mut out = parts.next().unwrap_or_default().to_owned();
    for part in parts {
        let end = part.find(|c: char| !c.is_ascii_hexdigit()).unwrap_or(part.len());
        let (digits, rest) = part.split_at(end);
        out += "0x";
        if digits.len() > 20 {
            let _ = write!(out, "{}..{}", &digits[..8], &digits[digits.len() - 6..]);
        } else {
            out += digits;
        }
        out += rest;
    }
    out
}

/// Text in lines, with the first word in a column of its own.
fn wrapped(out: &mut String, head: &str, words: &str) {
    let words = short(words);
    let indent = 14;
    let mut line = format!("  {head:<width$}", width = indent - 2);
    let mut empty = true;
    for word in words.split(' ') {
        if !empty && line.chars().count() + 1 + word.chars().count() > WIDTH {
            let _ = writeln!(out, "{}", line.trim_end());
            line = " ".repeat(indent + 2);
            empty = true;
        }
        if !empty {
            line.push(' ');
        }
        line += word;
        empty = false;
    }
    let _ = writeln!(out, "{}", line.trim_end());
}

/// Where it stands: lines if the class has them, and else statements. A file is named once.
fn places(row: &Value) -> String {
    let one = |place: &Value| match place["file"].as_str() {
        Some(file) => (format!("{file}:"), place["line"].as_u64()),
        None => match place["function"].as_str() {
            Some(name) => (format!("{name}, statement "), place["statement"].as_u64()),
            None => ("statement ".into(), place["statement"].as_u64()),
        },
    };
    let all: BTreeSet<(String, Option<u64>)> = list(&row["places"]).map(one).collect();
    let mut out = String::new();
    let mut last = "";
    for (at, (of, number)) in all.iter().take(PLACES).enumerate() {
        let _ = write!(out, "{}", if at > 0 { ", " } else { "" });
        let _ = write!(out, "{}{}", if of == last { "" } else { of }, number.unwrap_or_default());
        last = of;
    }
    if all.len() > PLACES {
        let _ = write!(out, " and {} more", all.len() - PLACES);
    }
    out
}

/// The conditions on the caller that hold on every path to a row.
fn callers(row: &Value) -> String {
    let caller: Vec<&Value> =
        list(&row["conditions"]).filter(|fact| fact["caller"] == true).collect();
    let alone = caller.len() == 1;
    let one = |fact: &&Value| {
        let text = text(&fact["text"]);
        let own = if fact["own_write"] == true { " (which this call can write first)" } else { "" };
        if alone || !text.contains(" or ") {
            format!("{text}{own}")
        } else {
            format!("({text}{own})")
        }
    };
    caller.iter().map(one).collect::<Vec<_>>().join(" and ")
}

/// An effect with what is known about its circumstances.
fn sentence(what: &str, row: &Value) -> String {
    let mut out = what.to_owned();
    let conditions = callers(row);
    if !conditions.is_empty() {
        let _ = write!(out, ", only if {conditions}");
    }
    if row["after_call"] == true {
        out += ", can be after a call to another contract";
    }
    let places = places(row);
    if places.is_empty() { out } else { format!("{out} ({places})") }
}

fn call(row: &Value) -> String {
    let (target, entry) = (text(&row["target"]), text(&row["entry_point"]));
    match text(&row["kind"]) {
        "library call" => format!("{entry} in the code of class {target}"),
        "deployment" => format!("deploys class {target}"),
        "meta transaction" => format!("{entry} of {target} as a transaction of its own"),
        _ => format!("{entry} of {target}"),
    }
}

/// A name with its kind, if this is not an external function.
fn title(row: &Value) -> String {
    match text(&row["kind"]) {
        "external" => text(&row["name"]).to_owned(),
        "constructor" => "constructor".to_owned(),
        kind => format!("{} ({kind})", text(&row["name"])),
    }
}

/// The rows of an entry point as pairs of a word and a sentence.
fn lines(row: &Value) -> Vec<(&'static str, String)> {
    let mut out = vec![];
    if row["view"] == true && list(&row["writes"]).next().is_some() {
        out.push(("note", "the ABI calls this a view, and it writes".to_owned()));
    }
    if let Some(name) = row["false_name"].as_str() {
        out.push((
            "note",
            format!("the debug data calls it {name}, but its selector is another one"),
        ));
    }
    let place = |row: &Value| {
        let computed = if row["address"].is_null() { "computed address " } else { "" };
        format!("{computed}{}", text(&row["place"]))
    };
    for item in list(&row["writes"]) {
        out.push(("writes", sentence(&place(item), item)));
    }
    let reads: BTreeSet<String> = list(&row["reads"]).map(place).collect();
    if !reads.is_empty() {
        out.push(("reads", reads.into_iter().collect::<Vec<_>>().join(", ")));
    }
    for item in list(&row["calls"]) {
        out.push(("calls", sentence(&call(item), item)));
    }
    for item in list(&row["replaces_class"]) {
        let open =
            if callers(item).is_empty() { ", without a known check of the caller" } else { "" };
        let what = format!("the class by {}{open}", text(&item["class"]));
        out.push(("replaces", sentence(&what, item)));
    }
    for item in list(&row["events"]) {
        let name = item["event"].as_str().unwrap_or("an event with a computed name");
        out.push(("emits", sentence(name, item)));
    }
    for item in list(&row["messages"]) {
        out.push(("messages", sentence(&format!("to {} on L1", text(&item["to"])), item)));
    }
    let words = |key: &str| list(&row[key]).map(text).collect::<Vec<_>>().join(", ");
    let uses =
        [words("uses").replace('_', " ").replace("contract", "own address"), words("questions")];
    let mut uses: Vec<String> = uses.into_iter().filter(|text| !text.is_empty()).collect();
    if row["reads_gas"] == true {
        uses.push("the gas that is left".into());
    }
    if !uses.is_empty() {
        out.push(("uses", uses.join(", ")));
    }
    for item in list(&row["unknown"]).filter(|item| item["computed_address"] != true) {
        let places = places(item);
        out.push(("unknown", format!("{} ({places})", text(&item["text"]))));
    }
    let own = if row["own_code_only"] == true { "in its own code: " } else { "" };
    for basis in [Basis::Proved, Basis::Estimated] {
        let never = list(&row["never"]).filter(|item| item["basis"] == basis.word());
        let never: Vec<&str> = never.map(|item| text(&item["effect"])).collect();
        if !never.is_empty() {
            out.push(("never", format!("{own}{} ({})", never.join(", "), basis.word())));
        }
    }
    out
}

fn head(out: &mut String, class: &Value) {
    let _ = writeln!(out, "{}", text(&class["name"]));
    if let Some(warning) = fresh::warning(text(&class["file"]), &class["source_check"]) {
        let _ = writeln!(out, "  {warning}");
    }
}

pub(super) fn facts(report: &Value) -> String {
    let mut out = String::new();
    for class in list(&report["classes"]) {
        head(&mut out, class);
        for row in list(&class["entry_points"]) {
            let _ = writeln!(out, "\n{}", title(row));
            for (word, sentence) in lines(row) {
                wrapped(&mut out, word, &sentence);
            }
            let ways = list(&row["panics"]).count();
            if ways > 0 {
                wrapped(&mut out, "panics", &format!("in {ways} ways, listed by hc panics"));
            }
        }
        out.push('\n');
    }
    out.push_str("Estimated: read from Sierra without a proof. ");
    let _ = writeln!(out, "{}", text(&report["claim"]));
    let _ = writeln!(out, "{NOT_READ}");
    out
}

/// A panic in words.
fn reason(row: &Value) -> String {
    if let Some(kind) = row["failed_call"].as_str() {
        return match kind {
            "call_contract" | "library_call" | "deploy" | "meta_tx_v0" => {
                format!("the error of the other code in {kind}")
            }
            _ => format!("the error of the system call {kind}"),
        };
    }
    match (row["text"].as_str(), row["data"].as_str()) {
        (Some(""), _) => "no data".into(),
        (Some(text), _) => format!("'{text}'"),
        (None, Some(data)) => format!("computed data: {data}"),
        (None, None) => "computed data".into(),
    }
}

pub(super) fn panics(report: &Value) -> String {
    let mut out = String::new();
    for class in list(&report["classes"]) {
        head(&mut out, class);
        for row in list(&class["entry_points"]) {
            let _ = writeln!(out, "\n{}", title(row));
            if row["panics_known"] != true {
                wrapped(&mut out, "unknown", "its result does not have the form of a contract");
            }
            for item in list(&row["panics"]) {
                let _ = writeln!(out, "  {} ({})", reason(item), places(item));
            }
        }
        out.push('\n');
    }
    out
}

pub(super) fn facts_markdown(report: &Value) -> String {
    let mut out = format!("### hc facts: {}\n\n", text(&report["result"]));
    for class in list(&report["classes"]) {
        let _ = writeln!(out, "#### {}\n", plain(text(&class["name"])));
        let rows: Vec<Vec<String>> = list(&class["entry_points"])
            .map(|row| {
                let of = |words: &[&str]| {
                    let all = lines(row).into_iter().filter(|(word, _)| words.contains(word));
                    // A column with several kinds of rows needs their words.
                    let one = |(word, text): (&str, String)| {
                        if words.len() > 1 { format!("{word} {text}") } else { text }
                    };
                    all.map(|row| plain(&one(row))).collect::<Vec<_>>().join("<br>")
                };
                vec![
                    plain(&title(row)),
                    of(&["writes"]),
                    of(&["calls", "replaces", "messages", "unknown", "note"]),
                    of(&["emits"]),
                ]
            })
            .collect();
        out += &table(&["Entry point", "Writes", "Calls and more", "Events"], &rows);
        out.push('\n');
    }
    let _ =
        writeln!(out, "Estimated: read from Sierra without a proof. {}", text(&report["claim"]));
    out
}

pub(super) fn panics_markdown(report: &Value) -> String {
    let mut out = String::from("### hc panics\n\n");
    for class in list(&report["classes"]) {
        let _ = writeln!(out, "#### {}\n", plain(text(&class["name"])));
        let rows: Vec<Vec<String>> = list(&class["entry_points"])
            .map(|row| {
                let all = list(&row["panics"]).map(|item| plain(&reason(item)));
                vec![plain(&title(row)), all.collect::<Vec<_>>().join("<br>")]
            })
            .collect();
        out += &table(&["Entry point", "Panics"], &rows);
        out.push('\n');
    }
    out
}
