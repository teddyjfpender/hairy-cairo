//! Errors that a program can act on. Each has a code that does not change, a reason and, if there is
//! one, the next step. With `--json` a command prints them on stdout like its reports, so a caller
//! never has to read two forms. `docs/errors.md` explains the codes.

use std::io::{ErrorKind, Write};
use std::path::Path;
use std::process::ExitCode;

use anyhow::Error;
use serde_json::{Value, json};

use crate::exit::{FINDING, No, UNKNOWN};
use crate::report::printable;
use crate::{explain, near, process, same};

/// Changes when a field is removed or gets another meaning. New fields can appear without that.
pub(crate) const FORMAT: &str = "hc-error/v1";

/// What went wrong, in one word for programs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Code {
    /// The command line is not valid.
    Usage,
    /// A file that was built is older than its source, and a new build gives something else.
    StaleClass,
    /// The source changed after the tests ran, so their traces belong to another program.
    StaleTraces,
    /// No test run is saved, or the saved one is not whole.
    MissingTraces,
    /// The class has no entry point with this name.
    UnknownEntryPoint,
    /// No test has a name with this text in it.
    UnknownTest,
    /// The report has no parameter with this name.
    UnknownParameter,
    /// A bundle was made from another source or with other options.
    OtherInput,
    /// The project of the user does not build.
    BuildFailed,
    /// Starknet Foundry ran no test, or stopped before the last one, and the source is not to blame.
    FoundryFailed,
    /// A check of `hc certify` crashed, ran out of time, or gave an answer that does not fit.
    CheckFailed,
    /// A program that this command starts is not there.
    MissingProgram,
    /// A program that this command starts is there in another version than it needs.
    WrongVersion,
    /// A file or a directory is not there. Most often the command line has a wrong path.
    MissingFile,
    /// The place for the results is taken, and nothing replaces what is there.
    OutputExists,
    /// A check refused the bundle or the program. This is an answer and not a fault.
    Refused,
    /// The input is well formed, and this command does not support it.
    Unsupported,
    /// Everything else.
    Other,
}

impl Code {
    /// Every code, for the tests of `docs/errors.md`.
    #[cfg(test)]
    pub(crate) const ALL: [Self; 18] = [
        Self::Usage,
        Self::StaleClass,
        Self::StaleTraces,
        Self::MissingTraces,
        Self::UnknownEntryPoint,
        Self::UnknownTest,
        Self::UnknownParameter,
        Self::OtherInput,
        Self::BuildFailed,
        Self::FoundryFailed,
        Self::CheckFailed,
        Self::MissingProgram,
        Self::WrongVersion,
        Self::MissingFile,
        Self::OutputExists,
        Self::Refused,
        Self::Unsupported,
        Self::Other,
    ];

    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Usage => "usage",
            Self::StaleClass => "stale-class",
            Self::StaleTraces => "stale-traces",
            Self::MissingTraces => "missing-traces",
            Self::UnknownEntryPoint => "unknown-entry-point",
            Self::UnknownTest => "unknown-test",
            Self::UnknownParameter => "unknown-parameter",
            Self::OtherInput => "other-input",
            Self::BuildFailed => "build-failed",
            Self::FoundryFailed => "foundry-failed",
            Self::CheckFailed => "check-failed",
            Self::MissingProgram => "missing-program",
            Self::WrongVersion => "wrong-version",
            Self::MissingFile => "missing-file",
            Self::OutputExists => "output-exists",
            Self::Refused => "refused",
            Self::Unsupported => "unsupported",
            Self::Other => "other",
        }
    }
}

/// An error with a code of its own.
#[derive(Debug)]
pub(crate) struct Problem {
    pub(crate) code: Code,
    pub(crate) reason: String,
    pub(crate) next: Option<String>,
}

impl Problem {
    pub(crate) fn new(code: Code, reason: impl Into<String>, next: impl Into<String>) -> Self {
        Self { code, reason: reason.into(), next: Some(next.into()) }
    }
}

impl std::fmt::Display for Problem {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.reason)
    }
}

impl std::error::Error for Problem {}

/// The context that says that a program could not be started begins like this.
const START: &str = "cannot run ";
const INSTALL: &str = "install all programs of hairy-cairo in one directory with `make install`";
/// The end of the reason if the program of a check is not there. The path before it is the program.
const GONE: &str = ": No such file or directory (os error 2)";
const UNSET: &str = "unset the variable that starts with HC_ and names this path, or install all programs of \
                     hairy-cairo in one directory with `make install`";
/// Programs of others, by the variable in the message, with the step that gets them.
const OTHERS: [(&str, &str); 2] = [
    (
        "SNFORGE",
        "install Starknet Foundry 0.53.0 or newer, or set SNFORGE to the path of its snforge",
    ),
    ("HC_SCARB", "install Scarb, or set HC_SCARB to the path of scarb"),
];

/// How to get the program that this message says is not there.
fn install(message: &str) -> &'static str {
    let other = OTHERS.iter().find(|(name, _)| message.contains(&format!("(set {name})")));
    other.map_or(INSTALL, |(_, step)| step)
}

/// The context of an error about a file begins with one of these, and the path follows.
const FILES: [&str; 2] = ["opening ", "reading "];
/// The error for a directory that cannot be made because it is there contains this.
const TAKEN: &str = "destination already exists";
const ANOTHER: &str =
    "name a new directory, or remove this one if you do not need it. Nothing in it was changed";

/// What to do about a class, or a directory of classes, that is not there.
const BUILD: &str =
    "run `scarb build`, which writes *.contract_class.json into target/dev, and check the path";

/// What to do about a path that is not there. A path with a slip of the hand gets the right one.
fn find(path: &Path) -> String {
    if let Some(near) = near::path(path) {
        return format!("use {}, if you mean this one", process::word(&near.to_string_lossy()));
    }
    if path.to_string_lossy().ends_with(same::SUFFIX) {
        return BUILD.into();
    }
    match std::env::current_dir() {
        Ok(here) if path.is_relative() => {
            format!("check the path. It starts at the current directory, {}", here.display())
        }
        _ => "check the path".into(),
    }
}

/// The error for a path on the command line that is not there.
pub(crate) fn missing(path: &Path) -> Problem {
    Problem::new(Code::MissingFile, format!("{} does not exist", path.display()), find(path))
}

/// The same for a class or a directory of classes. Most often it is not built yet.
pub(crate) fn missing_class(path: &Path) -> Problem {
    let problem = missing(path);
    if near::path(path).is_some() {
        problem
    } else {
        Problem { next: Some(BUILD.into()), ..problem }
    }
}

/// The error for a directory for results that is there already.
pub(crate) fn taken(path: &Path) -> Problem {
    Problem::new(Code::OutputExists, format!("{TAKEN}: {}", path.display()), ANOTHER)
}

/// How many names an error lists.
const MOST_NAMES: usize = 20;

/// The error for a name of `--entry` that no class has.
pub(crate) fn unknown_entry(wanted: &str, known: &[String]) -> Problem {
    let all = "leave out --entry to see all entry points";
    let list = match known.len() {
        0 => String::new(),
        n if n <= MOST_NAMES => format!(". The names are: {}", known.join(", ")),
        n => format!(". The first of {n} names are: {}", known[..MOST_NAMES].join(", ")),
    };
    let next = near::nearest(wanted, known.iter().map(String::as_str)).map_or_else(
        || format!("correct the name, or {all}"),
        |near| format!("use --entry {}, if you mean this one, or {all}", process::word(near)),
    );
    let reason = format!("no class has an entry point {wanted}{list}");
    Problem::new(Code::UnknownEntryPoint, reason, next)
}

/// The code and the next step for a failed check of `hc certify`, of which only the text is left.
pub(crate) fn check(reasons: &[String]) -> (Code, &'static str) {
    let has = |text: &str| reasons.iter().any(|reason| reason.contains(text));
    if let Some(reason) = reasons.iter().find(|reason| reason.contains(START)) {
        (Code::MissingProgram, install(reason))
    } else if reasons.iter().any(|reason| reason.contains(" failed: /") && reason.ends_with(GONE)) {
        (Code::CheckFailed, UNSET)
    } else if has(process::LATE) {
        (Code::CheckFailed, "give more time with --timeout SECONDS")
    } else {
        (Code::CheckFailed, "the table on docs/guide/troubleshooting.md explains `reasons`")
    }
}

/// The code and the next step of any error.
pub(crate) fn code(error: &Error) -> (Code, Option<String>) {
    if let Some(problem) = error.downcast_ref::<Problem>() {
        return (problem.code, problem.next.clone());
    }
    if let Some(no) = error.downcast_ref::<No>() {
        return (no.code, no.next.clone());
    }
    let missing = error.downcast_ref::<std::io::Error>().map(std::io::Error::kind)
        == Some(ErrorKind::NotFound);
    let causes: Vec<String> = error.chain().map(ToString::to_string).collect();
    let program = causes.iter().find(|cause| cause.starts_with(START));
    if let Some(program) = program.filter(|_| missing) {
        return (Code::MissingProgram, Some(install(program).into()));
    }
    let file = |cause: &String| {
        FILES.iter().find_map(|start| Some(find(cause.strip_prefix(start)?.as_ref())))
    };
    if let Some(next) = causes.iter().find_map(file).filter(|_| missing) {
        return (Code::MissingFile, Some(next));
    }
    if causes.iter().any(|cause| cause.contains(TAKEN)) {
        return (Code::OutputExists, Some(ANOTHER.into()));
    }
    (Code::Other, None)
}

/// The word for an exit code without a report.
const fn word(exit: u8) -> &'static str {
    match exit {
        UNKNOWN => "unknown",
        FINDING => "refused",
        _ => "error",
    }
}

/// The exit code of an error, which is `other` unless the error is an answer: no, or not known
/// because the command does not support the input.
fn exit_of(error: &Error, other: u8) -> u8 {
    let unsupported = |problem: &Problem| problem.code == Code::Unsupported;
    if error.is::<No>() {
        FINDING
    } else if error.downcast_ref::<Problem>().is_some_and(unsupported) {
        UNKNOWN
    } else {
        other
    }
}

/// The error as JSON. `exit` is the code for an error that is no answer.
pub(crate) fn json(command: &str, exit: u8, error: &Error) -> Value {
    let exit = exit_of(error, exit);
    let (code, next) = code(error);
    json!({
        "format": FORMAT, "command": command, "result": word(exit), "exit_code": exit,
        "code": code.name(), "reason": format!("{error:#}"), "next": next,
    })
}

/// Print an error of `hc COMMAND` in the form that the caller asked for, and give its exit code.
pub(crate) fn print(command: &str, as_json: bool, exit: u8, error: &Error) -> ExitCode {
    let no = error.is::<No>();
    let exit = exit_of(error, exit);
    let (code, next) = code(error);
    if as_json {
        let text = format!("{}\n", json(command, exit, error));
        if std::io::stdout().lock().write_all(text.as_bytes()).is_ok() {
            return ExitCode::from(exit);
        }
    }
    // A single step has 1 for every error.
    // A reason can quote a file or another program, and it can have several lines.
    let reason = printable(&format!("{error:#}"), true);
    eprintln!("{}: {reason}", if exit == FINDING && !no { "error" } else { word(exit) });
    if let Some(next) = next {
        eprintln!("next: {}", printable(&next, true));
    }
    let known = !matches!(code, Code::Other | Code::Refused);
    if known {
        eprintln!("code: {}", code.name());
    }
    // A code of a check says more than ours. After a wrong command line, `next` says it all.
    let ours = (known && code != Code::Usage).then(|| code.name());
    if let Some(word) = explain::code_in(&reason).or(ours) {
        eprintln!("help: hc explain {word}");
    }
    ExitCode::from(exit)
}

#[cfg(test)]
mod tests {
    use anyhow::{Context, anyhow};

    use super::*;

    #[test]
    fn an_error_keeps_its_code_below_other_context() {
        let problem = Problem::new(Code::StaleClass, "a is older than b", "run scarb build");
        let value = json("same", 2, &Error::new(problem).context("reading a"));
        assert_eq!(value["code"], "stale-class");
        assert_eq!(value["reason"], "reading a: a is older than b");
        assert_eq!(value["next"], "run scarb build");
        assert_eq!(value["exit_code"], 2);
        assert_eq!(value["result"], "error");
        assert_eq!(json("gas", 3, &anyhow!("x"))["result"], "unknown");
        assert_eq!(json("same", 2, &anyhow!("x"))["code"], "other");
        assert_eq!(json("same", 2, &anyhow!("x"))["next"], Value::Null);
    }

    #[test]
    fn a_program_that_is_not_there_is_not_a_missing_file() {
        let gone = || Err::<(), _>(std::io::Error::from(ErrorKind::NotFound));
        let program = gone().context("cannot run hc-check (set HC_CHECK)").expect_err("gone");
        assert_eq!(code(&program), (Code::MissingProgram, Some(INSTALL.into())));
        // Our own installation has no Foundry.
        let program = gone().context("cannot run snforge (set SNFORGE)").expect_err("gone");
        let (word, next) = code(&program);
        assert!(
            word == Code::MissingProgram && next.is_some_and(|n| n.contains("Starknet Foundry"))
        );
        let reasons = ["cannot run /x/scarb (set HC_SCARB): no such file".to_owned()];
        assert!(check(&reasons).1.contains("install Scarb"));
        let reasons =
            ["a.cairo: sierra-casm failed: /no/hc-check: No such file or directory (os error 2)"
                .to_owned()];
        assert_eq!(check(&reasons), (Code::CheckFailed, UNSET));
        let file = gone().context("reading a.json").expect_err("gone");
        assert_eq!(code(&file).0, Code::MissingFile);
        let other = Err::<(), _>(std::io::Error::from(ErrorKind::PermissionDenied));
        assert_eq!(code(&other.context("reading a.json").expect_err("denied")).0, Code::Other);
        assert_eq!(code(&anyhow!("writing x: destination already exists")).0, Code::OutputExists);
    }
}
