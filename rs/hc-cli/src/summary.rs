//! Files that a command writes next to its text: the JSON report, and a short summary in Markdown
//! for a pull request. One run gives all three, so they cannot disagree.

use std::fmt::Write as _;
use std::fs::File;
use std::io::Write as _;
use std::path::PathBuf;
use std::process::ExitCode;

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

/// Rows of a table in a pull request. A comment on GitHub has a limit.
const ROWS: usize = 100;

#[derive(Clone, Debug, Default, clap::Args)]
// The commands that use it have a group with this name already.
#[group(skip)]
pub(crate) struct Options {
    /// Also write the JSON report to a file.
    #[arg(long, value_name = "FILE")]
    report: Option<PathBuf>,
    /// Also write a short summary in Markdown to this file, for a pull request.
    #[arg(long, value_name = "FILE")]
    markdown: Option<PathBuf>,
}

/// The files, empty until the report is complete.
pub(crate) struct Files {
    report: Option<File>,
    markdown: Option<File>,
}

impl Options {
    /// Make both files before the work starts. So a wrong path is an error at once, and after an
    /// error nobody can take the file of an earlier run for this one. A result never replaces an
    /// input file, or the source of an input directory.
    pub(crate) fn open(&self, inputs: &[PathBuf]) -> Result<Files> {
        let inputs: Vec<PathBuf> =
            inputs.iter().filter_map(|path| path.canonicalize().ok()).collect();
        let make = |path: &Option<PathBuf>| {
            let Some(path) = path else { return Ok(None) };
            let input = path.canonicalize().is_ok_and(|old| {
                inputs
                    .iter()
                    .any(|input| *input == old || crate::output::project_input(input, &old))
            });
            ensure!(
                !input,
                "{} is an input of this command, so it cannot be a result",
                path.display()
            );
            File::create(path).map(Some).with_context(|| format!("writing {}", path.display()))
        };
        ensure!(
            self.report.is_none() || self.report != self.markdown,
            "--report and --markdown need two files"
        );
        Ok(Files { report: make(&self.report)?, markdown: make(&self.markdown)? })
    }
}

impl Files {
    /// Pass a result on. An error goes to the files first, so a pull request shows it.
    pub(crate) fn or_failed<T>(
        &self,
        made: Result<T>,
        described: impl FnOnce(&anyhow::Error) -> Value,
    ) -> Result<T> {
        made.inspect_err(|error| {
            let value = described(error);
            let text = |key: &str| plain(value[key].as_str().unwrap_or_default());
            let next = value["next"].as_str().map(|next| format!("\nNext: {}\n", plain(next)));
            let next = next.unwrap_or_default();
            // The error itself is what the user has to see, also if the disk is full.
            if let Some(mut file) = self.report.as_ref() {
                let _ = writeln!(file, "{value}");
            }
            if let Some(mut file) = self.markdown.as_ref() {
                let command = text("command");
                let _ = write!(file, "### hc {command}: no report\n\n{}\n{next}", text("reason"));
            }
        })
    }

    /// Write the report to the files, print it, and end with its exit code, which it has too.
    pub(crate) fn finish(
        self,
        mut report: Value,
        code: u8,
        json: bool,
        text: impl FnOnce(&Value) -> String,
        markdown: impl FnOnce(&Value) -> String,
    ) -> Result<ExitCode> {
        report["exit_code"] = json!(code);
        self.save(&report, || markdown(&report))?;
        crate::report::print(&report, json, text)?;
        Ok(ExitCode::from(code))
    }

    fn save(self, report: &Value, markdown: impl FnOnce() -> String) -> Result<()> {
        if let Some(mut file) = self.report {
            writeln!(file, "{report}").context("writing the report")?;
        }
        if let Some(mut file) = self.markdown {
            file.write_all(markdown().as_bytes()).context("writing the summary")?;
        }
        Ok(())
    }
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
