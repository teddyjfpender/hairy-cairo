//! A short summary for a pull request. Everything comes from the JSON form.

use std::fmt::Write;

use serde_json::Value;

use super::report::{
    PLACES, STORED, change, count, effects, groups, list, part, plural, ranked, size, tally,
    text_of, title,
};

/// Rows of a table. A comment on GitHub has a limit.
const ROWS: usize = 50;

/// Text in a cell of a table.
fn plain(text: &str) -> String {
    let mut out = String::new();
    for c in text.chars() {
        match c {
            '|' | '*' | '_' | '`' | '<' | '>' | '[' | ']' | '\\' => out.extend(['\\', c]),
            c if c.is_control() => out.push(' '),
            // A name after this sign would notify its owner on GitHub.
            '@' => out.push_str("&#64;"),
            c => out.push(c),
        }
    }
    out
}

fn table(out: &mut String, head: [&str; 3], rows: &[[String; 3]]) {
    if rows.is_empty() {
        return;
    }
    let _ = writeln!(out, "| {} |\n| --- | --- | --- |", head.join(" | "));
    for row in rows.iter().take(ROWS) {
        let _ = writeln!(out, "| {} |", row.join(" | "));
    }
    if rows.len() > ROWS {
        let _ = writeln!(out, "\n{} more rows are only in the full report.", rows.len() - ROWS);
    }
    out.push('\n');
}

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
    let rows: Vec<[String; 3]> = groups(class)
        .into_iter()
        .map(|(result, reasons, rows)| {
            let names = rows.iter().map(|row| plain(&title(row))).collect::<Vec<_>>().join(", ");
            let shown = reasons.iter().take(PLACES).map(|text| plain(text)).collect::<Vec<_>>();
            let more = reasons.len().saturating_sub(PLACES);
            let more = match more {
                0 => String::new(),
                n => format!("<br>and {}", plural(n, "other place", "other places")),
            };
            [names, result.to_owned(), shown.join("<br>") + &more]
        })
        .collect();
    table(out, ["Entry points", "Sierra", "What"], &rows);
    let abi = &class["abi"];
    match text_of(&abi["result"]) {
        "changed" => {
            let _ = writeln!(out, "ABI, for users of the old one: {}.\n", effects(abi));
        }
        "unknown" => {
            let _ = writeln!(out, "ABI: unknown, because {}.\n", plain(text_of(&abi["reason"])));
        }
        _ => out.push_str("ABI: equal.\n\n"),
    }
    let mut rows: Vec<[String; 3]> = ranked(abi)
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
            [plain(&change(row)), text_of(&row["effect"]).to_owned(), plain(&why)]
        })
        .collect();
    rows.extend(list(&abi["types"]).map(|row| {
        let parts = list(&row["parts"]).map(part).collect::<Vec<_>>().join("; ");
        let stored = if row["stored"] == true { format!(". {STORED}") } else { String::new() };
        let name = format!("{} {}", text_of(&row["kind"]), text_of(&row["name"]));
        [plain(&name), String::new(), plain(&(parts + &stored))]
    }));
    table(out, ["ABI", "For old users", "What"], &rows);
    let _ = writeln!(out, "{}.\n", plain(&size(&class["size"])));
}

pub(super) fn markdown(report: &Value) -> String {
    let mut out = format!("### Contract classes: {}\n\n", text_of(&report["result"]));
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
    out + text_of(&report["claim"]) + "\n"
}

#[cfg(test)]
mod tests {
    use super::plain;

    #[test]
    fn names_from_a_class_cannot_break_the_table() {
        assert_eq!(plain("a|b <img> @me\n[x](y)"), "a\\|b \\<img\\> &#64;me \\[x\\](y)");
    }
}
