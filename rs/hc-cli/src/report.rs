//! What the reports of all commands have in common (`docs/reference/conventions.md`).

use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::atomic::{AtomicBool, Ordering};

use anyhow::{Context, Result};
use serde_json::{Value, json};

use crate::exit::ERROR;
use crate::{problem, summary};

/// How a part of a report is known. Only the checker and Lean can make something `Proved`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Basis {
    /// The checker or Lean accepted it, for all inputs that the report names.
    Proved,
    /// A run or a saved trace gave it, for exactly these inputs.
    Measured,
    /// Two files, programs or numbers were compared.
    Compared,
    /// Calculated without a proof, or suggested by a rule. It can be wrong.
    Estimated,
    /// Copied from the input, another program or the protocol, and not checked here.
    Reported,
}

impl Basis {
    pub(crate) const fn word(self) -> &'static str {
        match self {
            Self::Proved => "proved",
            Self::Measured => "measured",
            Self::Compared => "compared",
            Self::Estimated => "estimated",
            Self::Reported => "reported",
        }
    }
}

/// Text without control characters. A name from a file could change with them what a terminal shows.
/// `lines` keeps the ends of lines and tabs, for a text that has several lines of its own.
pub(crate) fn printable(text: &str, lines: bool) -> String {
    text.replace(|c: char| c.is_control() && !(lines && matches!(c, '\n' | '\t')), " ")
}

/// The report with every text and every key like that.
fn readable(value: &Value, lines: bool) -> Value {
    match value {
        Value::String(text) => printable(text, lines).into(),
        Value::Array(rows) => rows.iter().map(|row| readable(row, lines)).collect(),
        Value::Object(map) => {
            map.iter().map(|(k, v)| (printable(k, lines), readable(v, lines))).collect()
        }
        other => other.clone(),
    }
}

/// Where a report goes: standard output, and the files of `--report` and `--markdown`. One run gives
/// all of them, so they cannot disagree.
pub(crate) struct Sink<'a> {
    pub(crate) command: &'static str,
    pub(crate) json: bool,
    pub(crate) report: Option<&'a PathBuf>,
    pub(crate) markdown: Option<&'a PathBuf>,
    /// Files and directories that the command reads. No report replaces one of them.
    pub(crate) inputs: Vec<&'a Path>,
}

impl Sink<'_> {
    /// Make a report with its exit code and give it in all forms. The report has the code too. `next`
    /// is what the user can do now, and each report has to say it or `null`.
    pub(crate) fn run(
        &self,
        make: impl FnOnce() -> Result<(Value, u8)>,
        text: impl FnOnce(&Value) -> String,
        markdown: impl FnOnce(&Value) -> String,
    ) -> Result<ExitCode> {
        // Before the work starts, a wrong path is an error at once. And after an error nobody can
        // take the file of an earlier run for this one.
        self.save("", "")?;
        let (mut report, code) = make().inspect_err(|error| {
            let value = problem::json(self.command, ERROR, error);
            // The error itself is what the user has to see, also if the disk is full.
            let _ = self.save(&format!("{value}\n"), &summary::failed(&value));
        })?;
        report["exit_code"] = json!(code);
        let data = format!("{report}\n");
        let short = if self.markdown.is_some() { markdown(&report) } else { String::new() };
        self.save(&data, &short)?;
        let data = if self.json {
            data
        } else {
            // Names in the report come from files that anybody can write. In other reports than that of
            // `hc advise`, which has patches, a line break in a name could make a line of its own.
            let shown = readable(&report, self.command == "advise");
            let next = shown["next"].as_str().map(|next| format!("next: {next}\n"));
            text(&shown) + &next.unwrap_or_default()
        };
        show(&data).context("writing the report")?;
        Ok(ExitCode::from(code))
    }

    /// Give the file of `--report` the finished parts of a long run, without an answer.
    pub(crate) fn partial(&self, report: &Value) -> Result<()> {
        self.save(&format!("{report}\n"), "")
    }

    fn save(&self, report: &str, markdown: &str) -> Result<()> {
        let files = [(self.report, report), (self.markdown, markdown)];
        let files: Vec<_> = files
            .into_iter()
            .filter_map(|(path, data)| Some((path?.clone(), data.as_bytes().to_vec())))
            .collect();
        if files.is_empty() {
            return Ok(());
        }
        let read = self.inputs.iter().filter(|path| path.is_file());
        let read: Vec<PathBuf> = read.map(|path| path.to_path_buf()).collect();
        crate::output::reports(&read, files).context("writing the report")
    }
}

/// The files in a directory that a command reads, for `Sink::inputs`. A directory that is not there has none, and
/// the command itself says so.
pub(crate) fn files(directory: &Path) -> Vec<PathBuf> {
    let entries = std::fs::read_dir(directory).into_iter().flatten().flatten();
    entries.map(|entry| entry.path()).filter(|path| path.is_file()).collect()
}

/// The classes that Scarb has built for a project, with its lists of them and the mark of its directory. Those of a member of a workspace are next to the
/// manifest of the workspace.
pub(crate) fn built(project: &Path) -> Vec<PathBuf> {
    let full = std::path::absolute(project).unwrap_or_else(|_| project.to_path_buf());
    let roots = full.ancestors().filter(|root| root.join("Scarb.toml").is_file());
    let targets: Vec<_> = roots.map(|root| root.join("target")).collect();
    let profiles = targets.iter().flat_map(|target| std::fs::read_dir(target).into_iter());
    let below = profiles.flatten().flatten().flat_map(|profile| files(&profile.path()));
    let all = targets.iter().flat_map(|target| files(target)).chain(below);
    let kept = |path: &PathBuf| {
        let name = path.file_name().map(|name| name.to_string_lossy().into_owned());
        name.is_some_and(|name| {
            ["contract_class.json", "starknet_artifacts.json", "CACHEDIR.TAG"]
                .iter()
                .any(|end| name.ends_with(end))
        })
    };
    all.filter(kept).collect()
}

/// Whether a command that works for minutes prints its text on the way.
static LIVE: AtomicBool = AtomicBool::new(true);

/// With `--json`, standard output has nothing but the JSON.
pub(crate) fn live(text: bool) {
    LIVE.store(text, Ordering::Relaxed);
}

/// A line of text on the way.
pub(crate) fn say(line: impl std::fmt::Display) {
    if LIVE.load(Ordering::Relaxed)
        && let Err(error) = show(&format!("{line}\n"))
    {
        eprintln!("warning: cannot write to standard output: {error}");
    }
}

/// Print text. A reader such as `head` that has enough is no error.
pub(crate) fn show(text: &str) -> std::io::Result<()> {
    match std::io::stdout().lock().write_all(text.as_bytes()) {
        Err(error) if error.kind() == ErrorKind::BrokenPipe => Ok(()),
        other => other,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_name_cannot_write_to_the_terminal() {
        let report = json!({ "rows": [{ "a\u{1b}[2K": "b\u{1b}[1A\nNothing can fail.\r\u{9b}2K", "n": 1 }] });
        let shown = json!({ "rows": [{ "a [2K": "b [1A Nothing can fail.  2K", "n": 1 }] });
        assert_eq!(readable(&report, false), shown);
        let patch = json!({ "patch": "-a\n+\tb\u{1b}\n" });
        assert_eq!(readable(&patch, true)["patch"], "-a\n+\tb \n");
    }
}
