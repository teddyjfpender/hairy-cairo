//! Run one of the commands and take its JSON report. Only a whole report with the right exit code counts.

use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result};
use serde_json::{Value, json};

use super::lines::Fact;
use super::{lines, shown};
use crate::exit::{FINDING, UNKNOWN};
use crate::process;
use crate::scratch::Scratch;

/// How far a part came.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum State {
    Complete,
    /// It has no report. It can be an error of the input, of a program or of the computer.
    Failed,
    /// It was wanted, and there is nothing that it could read.
    NotRun,
    /// The user did not want it.
    LeftOut,
}

impl State {
    pub(super) const fn word(self) -> &'static str {
        match self {
            Self::Complete => "complete",
            Self::Failed => "failed",
            Self::NotRun => "not run",
            Self::LeftOut => "left out",
        }
    }
}

#[derive(Debug)]
pub(super) struct Part {
    /// The command, such as `gas diff`.
    pub(super) command: &'static str,
    pub(super) state: State,
    /// The command line, so that somebody can run this part alone.
    line: Option<String>,
    /// The report of the command. Null without one.
    pub(super) report: Value,
    /// The summary that the command writes for a pull request.
    markdown: String,
    /// Why there is no report.
    pub(super) reason: Option<String>,
    pub(super) next: Option<String>,
    /// The error says that the command does not support the input, and not that something is broken.
    pub(super) unsupported: bool,
}

impl Part {
    fn empty(command: &'static str, state: State, reason: &str, next: Option<&str>) -> Self {
        Self {
            command,
            state,
            line: None,
            report: Value::Null,
            markdown: String::new(),
            reason: Some(reason.to_owned()),
            next: next.map(str::to_owned),
            unsupported: false,
        }
    }

    pub(super) fn failed(command: &'static str, reason: &str, next: Option<&str>) -> Self {
        Self::empty(command, State::Failed, reason, next)
    }

    pub(super) fn not_run(command: &'static str, reason: &str, next: &str) -> Self {
        Self::empty(command, State::NotRun, reason, Some(next))
    }

    pub(super) fn left_out(command: &'static str, reason: &str) -> Self {
        Self::empty(command, State::LeftOut, reason, None)
    }

    pub(super) fn asked(&self) -> bool {
        self.state != State::LeftOut
    }

    /// What this part is about, for a reader.
    pub(super) fn title(&self) -> &'static str {
        match self.command {
            "same" => "behaviour",
            "diff" => "interface and size",
            "upgrade-check" => "storage",
            _ => "gas",
        }
    }

    /// Run `hc COMMAND`, so a crash of it is a failure of this part only.
    pub(super) fn run(
        command: &'static str,
        mut arguments: Vec<String>,
        paths: &[&Path; 2],
    ) -> Result<Self> {
        let scratch = Scratch::new(&std::env::temp_dir())?;
        let page = scratch.path("page.md");
        eprintln!("note: hc {command} runs now");
        let program = std::env::current_exe().context("cannot find the program hc itself")?;
        let mut run = Command::new(program);
        run.args(command.split(' ')).args(&arguments).args(["--json", "--markdown"]).arg(&page);
        run.arg("--").args(paths);
        arguments.extend(paths.iter().map(|path| path.display().to_string()));
        let line = shown(command, &arguments);
        let done = process::watched(&mut run).with_context(|| format!("cannot run {line}"))?;
        let last = String::from_utf8_lossy(&done.stderr);
        let last = last.lines().rev().find(|line| !line.trim().is_empty()).unwrap_or_default();
        let page = std::fs::read_to_string(page).unwrap_or_default();
        let mut part = Self::read(command, done.status.code(), &done.stdout, last, page);
        part.line = Some(line);
        Ok(part)
    }

    /// `code` is `None` if a signal ended the program.
    fn read(
        command: &'static str,
        code: Option<i32>,
        printed: &[u8],
        last: &str,
        markdown: String,
    ) -> Self {
        let report: Value = serde_json::from_slice(printed).unwrap_or_default();
        let agrees = code.is_some_and(|code| report["exit_code"] == code);
        let format = format!("hc-{}/v1", command.replace(' ', "-"));
        if agrees && report["format"] == "hc-error/v1" {
            let reason = report["reason"].as_str().unwrap_or("the command gave no reason");
            let mut part = Self::failed(command, reason, report["next"].as_str());
            part.unsupported = code == Some(UNKNOWN.into());
            return part;
        }
        let answer = [0, FINDING, UNKNOWN].map(|code| Some(i32::from(code))).contains(&code);
        if !agrees || !answer || report["format"] != *format || !report["result"].is_string() {
            let end =
                code.map_or_else(|| "a signal".to_owned(), |code| format!("exit code {code}"));
            let last =
                if last.is_empty() { String::new() } else { format!(". Its last words: {last}") };
            let reason = format!("hc {command} ended with {end} and without a whole report{last}");
            return Self::failed(
                command,
                &reason,
                Some("run the command of this part alone, and read its messages"),
            );
        }
        Self {
            command,
            state: State::Complete,
            line: None,
            report,
            markdown,
            reason: None,
            next: None,
            unsupported: false,
        }
    }

    pub(super) fn json(&self) -> Value {
        let facts = lines::facts(self);
        let facts: Vec<Value> = facts.iter().map(Fact::json).collect();
        json!({
            "part": self.title(), "command": format!("hc {}", self.command), "state": self.state.word(),
            "command_line": self.line, "reason": self.reason, "next": self.next, "facts": facts,
            "notes": lines::notes(self), "report": self.report, "markdown": self.markdown,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_whole_report_counts() {
        let state = |code: Option<i32>, printed: &str| {
            Part::read("gas diff", code, printed.as_bytes(), "", String::new()).state
        };
        let good = r#"{"format":"hc-gas-diff/v1","result":"complete","exit_code":0}"#;
        assert_eq!(state(Some(0), good), State::Complete);
        for (code, printed) in [
            (None, good),
            (Some(1), good),
            (Some(0), ""),
            (Some(0), &good[..30]),
            (Some(0), &good.replace("gas-diff", "gas")),
            (Some(0), &good.replace("complete", "").replace("\"\"", "null")),
            (Some(2), &good.replace(":0", ":2")),
            (Some(101), &good.replace(":0", ":101")),
        ] {
            assert_eq!(state(code, printed), State::Failed, "{code:?} {printed}");
        }
    }

    #[test]
    fn an_error_keeps_its_reason() {
        let error = r#"{"format":"hc-error/v1","result":"error","exit_code":2,"reason":"old","next":"build"}"#;
        let part = Part::read("same", Some(2), error.as_bytes(), "", String::new());
        assert_eq!((part.reason.as_deref(), part.next.as_deref()), (Some("old"), Some("build")));
        assert!(part.state == State::Failed && !part.unsupported);
        let part =
            Part::read("same", Some(3), error.replace(":2", ":3").as_bytes(), "", String::new());
        assert!(part.state == State::Failed && part.unsupported);
        let part = Part::read("same", None, b"", "thread panicked", String::new());
        let reason = part.reason.unwrap_or_default();
        assert!(reason.contains("a signal") && reason.contains("thread panicked"), "{reason}");
    }
}
