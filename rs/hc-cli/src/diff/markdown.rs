//! A short summary for a pull request. Everything comes from the JSON form.

use std::fmt::Write;

use serde_json::Value;

use crate::identity;
use crate::summary::{plain, table};

use super::report::{
    PLACES, STORED, change, count, effects, groups, list, part, plural, ranked, size, tally,
    text_of, title,
};
use super::room;

fn class(out: &mut String, class: &Value) {
    let _ = writeln!(out, "#### {}\n\n{}.\n", plain(text_of(&class["name"])), tally(class));
    for row in list(&class["causes"]) {
        let _ = writeln!(
            out,
            "Likely cause (estimated): {}, because {}.\n",
            text_of(&row["cause"]),
            plain(text_of(&row["evidence"]))
        );
    }
    let rows: Vec<Vec<String>> = groups(class)
        .into_iter()
        .map(|(result, reasons, rows)| {
            let names = rows.iter().map(|row| plain(&title(row))).collect::<Vec<_>>().join(", ");
            let shown = reasons.iter().take(PLACES).map(|text| plain(text)).collect::<Vec<_>>();
            let more = reasons.len().saturating_sub(PLACES);
            let more = match more {
                0 => String::new(),
                n => format!("<br>and {}", plural(n, "other place", "other places")),
            };
            vec![names, result.to_owned(), shown.join("<br>") + &more]
        })
        .collect();
    if !rows.is_empty() {
        *out += &table(&["Entry points", "Sierra", "What"], &rows);
        out.push('\n');
    }
    abi(out, &class["abi"]);
    let _ = writeln!(out, "{}.\n", plain(&size(&class["size"])));
    if let Some(warning) = room::warning(&class["size"]) {
        let _ = writeln!(out, "**Warning:** {warning}.\n");
    }
}

/// What changed in an ABI.
pub(crate) fn abi(out: &mut String, abi: &Value) {
    match text_of(&abi["result"]) {
        "changed" => {
            let _ = writeln!(out, "ABI, for users of the old one: {}.\n", effects(abi));
        }
        "unknown" => {
            let _ = writeln!(out, "ABI: unknown, because {}.\n", plain(text_of(&abi["reason"])));
        }
        _ => out.push_str("ABI: equal.\n\n"),
    }
    let mut rows: Vec<Vec<String>> = ranked(abi)
        .into_iter()
        .map(|row| {
            let texts = match (row["old"].as_str(), row["new"].as_str()) {
                (Some(old), Some(new)) => format!("{old} is now {new}"),
                (one, other) => one.or(other).unwrap_or_default().to_owned(),
            };
            let why = match text_of(&row["why"]) {
                "" => texts,
                why => format!("{texts}. {why}"),
            };
            vec![plain(&change(row)), text_of(&row["effect"]).to_owned(), plain(&why)]
        })
        .collect();
    rows.extend(list(&abi["types"]).map(|row| {
        let parts = list(&row["parts"]).map(part).collect::<Vec<_>>().join("; ");
        let stored = if row["stored"] == true { format!(". {STORED}") } else { String::new() };
        let name = format!("{} {}", text_of(&row["kind"]), text_of(&row["name"]));
        vec![plain(&name), String::new(), plain(&(parts + &stored))]
    }));
    if !rows.is_empty() {
        *out += &table(&["ABI", "For old users", "What"], &rows);
        out.push('\n');
    }
}

pub(super) fn markdown(report: &Value) -> String {
    let mut out = format!("### hc diff: {}\n\n", text_of(&report["result"]));
    let mut equal = vec![];
    for row in list(&report["classes"]) {
        match text_of(&row["result"]) {
            "added" | "removed" => {
                let (name, result) = (plain(text_of(&row["name"])), text_of(&row["result"]));
                let _ = writeln!(out, "#### {name}\n\nThe class is {result}.\n");
            }
            "equal" => equal.push(plain(text_of(&row["name"]))),
            _ => class(&mut out, row),
        }
    }
    if !equal.is_empty() {
        let _ = writeln!(out, "Equal: {}.\n", equal.join(", "));
    }
    if count(&report["classes"]) == 0 {
        out.push_str("No class was compared.\n\n");
    }
    if let Some(judged) = room::text(report) {
        for line in judged.lines() {
            let _ = writeln!(out, "**{}**\n", plain(line));
        }
    }
    out + text_of(&report["claim"]) + "\n\n" + &identity::files(&report["classes"])
}
