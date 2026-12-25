//! The parts of a short summary in Markdown for a pull request, which `--markdown` writes.

use std::fmt::Write as _;

use serde_json::Value;

/// Rows of a table in a pull request. A comment on GitHub has a limit.
const ROWS: usize = 100;

/// The summary of an error, so a pull request shows it.
pub(crate) fn failed(error: &Value) -> String {
    let text = |key: &str| plain(error[key].as_str().unwrap_or_default());
    let next = error["next"].as_str().map(|next| format!("\nNext: {}\n", plain(next)));
    format!(
        "### hc {}: no report\n\n{}\n{}",
        text("command"),
        text("reason"),
        next.unwrap_or_default()
    )
}

/// Text in a cell of a table.
pub(crate) fn plain(text: &str) -> String {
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

/// A name in a cell of a table.
pub(crate) fn code(name: &str) -> String {
    let name: String = name.chars().filter(|c| !c.is_control() && *c != '`').collect();
    format!("`{}`", name.replace('|', "\\|"))
}

/// A table with at most `ROWS` rows. The caller sorts the important ones to the top.
pub(crate) fn table(head: &[&str], rows: &[Vec<String>]) -> String {
    let mut out = format!("| {} |\n|{}\n", head.join(" | "), " --- |".repeat(head.len()));
    for row in rows.iter().take(ROWS) {
        let _ = writeln!(out, "| {} |", row.join(" | "));
    }
    if rows.len() > ROWS {
        let _ = writeln!(out, "\n{} more rows are only in the full report.", rows.len() - ROWS);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{ROWS, code, plain, table};

    #[test]
    fn a_cell_stays_in_its_place() {
        assert_eq!(plain("a|b\n<img> @team"), "a\\|b \\<img\\> &#64;team");
        assert_eq!(code("`x`|y"), "`x\\|y`");
    }

    #[test]
    fn a_long_table_says_what_is_missing() {
        let rows = vec![vec!["x".to_owned()]; ROWS + 2];
        let text = table(&["name"], &rows);
        assert!(text.ends_with("\n2 more rows are only in the full report.\n"));
        assert_eq!(text.matches("| x |").count(), ROWS);
    }
}
