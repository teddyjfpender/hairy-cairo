//! What the reports of all commands have in common (`docs/reference/conventions.md`).

use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::atomic::{AtomicBool, Ordering};

use anyhow::{Context, Result};
use serde_json::{Value, json};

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

/// Where a report goes: `--json` and `--report FILE`.
pub(crate) struct Sink<'a> {
    pub(crate) json: bool,
    pub(crate) file: Option<&'a PathBuf>,
    /// Files and directories that the command read. The report never replaces one of them.
    pub(crate) inputs: &'a [&'a Path],
}

impl Sink<'_> {
    /// Print a report and end with its exit code. The report has the code too. `next` is what the
    /// user can do now, and each report has to say it or `null`.
    pub(crate) fn finish(
        &self,
        mut report: Value,
        code: u8,
        text: impl FnOnce(&Value) -> String,
    ) -> Result<ExitCode> {
        report["exit_code"] = json!(code);
        if let Some(path) = self.file {
            let files = self.inputs.iter().filter(|path| path.is_file());
            let files: Vec<PathBuf> = files.map(|path| path.to_path_buf()).collect();
            let root = self.inputs.iter().find(|path| path.is_dir()).copied();
            crate::output::write(
                &files,
                vec![(path.clone(), format!("{report}\n").into_bytes())],
                root,
            )
            .context("writing the report")?;
        }
        print(&report, self.json, text)?;
        Ok(ExitCode::from(code))
    }
}

/// Print a complete report as JSON, or as text with the next step below it.
pub(crate) fn print(report: &Value, json: bool, text: impl FnOnce(&Value) -> String) -> Result<()> {
    let data = if json {
        format!("{report}\n")
    } else {
        let next = report["next"].as_str().map(|next| format!("next: {next}\n"));
        text(report) + &next.unwrap_or_default()
    };
    show(&data).context("writing the report")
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
