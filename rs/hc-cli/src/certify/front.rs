//! Read what the front end `hc-hs` says about a program that it refuses.

use std::fs;
use std::path::Path;

use super::place::{Place, declaration, position};
use super::unit::{Refusal, Stop, Warning, display};
use crate::{Failure, Rejected};

pub(super) const STAGE: &str = "Cairo to Sierra";
pub(super) const NOTHING: &str = "There is nothing to compile. The compiler starts from the functions outside of traits and impls \
     that have no generic parameters. It compiles any other function only where one of them calls it. \
     Add a function that calls your code with concrete types.";
/// What the front end says about a program without a function to start from.
const EMPTY: &str = "no non-generic free function";

/// A message without a place of its own gives bytes, but not the file. `file` is only the input.
/// Use it if it is the whole program. Otherwise the text must start with the name of a function,
/// and the file that holds its module must declare that function before the bytes.
fn outer(file: &Path, text: &str, start: usize, typed: &Path) -> Option<Place> {
    let cairo = file.extension().is_some_and(|x| x == "cairo");
    let main = if cairo { file.to_path_buf() } else { file.parent()?.join("src/lib.cairo") };
    let source = fs::read_to_string(&main).ok()?;
    let modules = source.lines().any(|line| line.contains("mod ") && line.contains(';'));
    let at = |path: &Path, source: &str, function: Option<&str>| {
        let (line, column) = position(source, start)?;
        let function = function.map(str::to_owned);
        Some(Place { file: Some(display(path, typed)), line, column, function, inside: None })
    };
    // The line `mod NAME;` with a missing file.
    let line = source.get(start..).and_then(|rest| rest.split_once(';')).map_or("", |x| x.0);
    let missing =
        line.rsplit_once("mod ").is_some_and(|(_, name)| text.contains(&format!("/{name}.cairo")));
    if cairo && (!modules || missing) {
        return at(&main, &source, None);
    }
    let function = text.split_once(": ")?.0;
    let names: Vec<&str> = function.split("::").skip(if cairo { 2 } else { 1 }).collect();
    let mut path = main.with_file_name("");
    let mut found = main.clone();
    for name in names.iter().take(names.len().checked_sub(1)?) {
        path.push(name);
        if path.with_extension("cairo").is_file() {
            found = path.with_extension("cairo");
        }
    }
    let source = fs::read_to_string(&found).ok()?;
    let declared = declaration(&source, function).is_some_and(|n| n <= start);
    declared.then(|| at(&found, &source, Some(function))).flatten()
}

/// Whether the front end has no rule for this part of Cairo, as opposed to a fault in the program.
pub(super) fn unsupported(reason: &str) -> bool {
    let text = reason.strip_prefix("FE-SEM-0").or_else(|| reason.strip_prefix("FE-LOW-0"));
    text.is_some_and(|text| !text.trim_start_matches(": ").starts_with(EMPTY))
}

/// The file that a line `mod NAME;` asks for, if the message says that it does not exist.
fn missing_file(text: &str) -> Option<&str> {
    let (path, why) = text.split_once(": ")?;
    let cairo = Path::new(path).extension().is_some_and(|x| x == "cairo");
    (cairo && why.contains("does not exist")).then_some(path)
}

/// Read `FILE: CODE (bytes S-E): FILE:LINE:COLUMN: TEXT`. The inner place can be absent.
fn message<'a>(message: &'a str, typed: &Path) -> Option<(&'a str, &'a str, Option<Place>)> {
    let (head, rest) = message.split_once(" (bytes ")?;
    let (file, code) = head.rsplit_once(": ")?;
    let (span, text) = rest.split_once("): ")?;
    let (start, stop) = span.split_once('-')?;
    let (start, stop) = (start.parse::<usize>().ok()?, stop.parse::<usize>().ok()?);
    if code == "FE-SYN-6" && start == stop {
        // A file is missing that no line of the program asked for. This is the installation.
        return None;
    }
    let inner = text.split_once(": ").and_then(|(at, text)| {
        let mut parts = at.rsplitn(3, ':');
        let (column, line) = (parts.next()?.parse().ok()?, parts.next()?.parse().ok()?);
        Some((display(Path::new(parts.next()?), typed), line, column, text))
    });
    let (place, text) = if let Some((file, line, column, text)) = inner {
        (Some(Place { file: Some(file), line, column, ..Place::default() }), text)
    } else {
        // An empty span means that the message has no place.
        let place = (start < stop).then(|| outer(Path::new(file), text, start, typed)).flatten();
        (place, text)
    };
    Some((code, text, place))
}

/// Read a refusal, and say what the user can do.
fn diagnostic(output: &str, typed: &Path) -> Option<Refusal> {
    let (code, text, place) = message(output, typed)?;
    let refusal = |text: &str, ask, help: &str| Refusal {
        stage: STAGE,
        reason: format!("{code}: {text}"),
        place,
        help: Some(help.to_owned()),
        edition: None,
        ask,
    };
    if let Some(path) = missing_file(text).filter(|_| code == "FE-SYN-6") {
        // The directory exists, and the file does not. So `display` can shorten only the directory.
        let path = Path::new(path);
        let dir = path.parent().map(|dir| Path::new(&display(dir, typed)).to_path_buf());
        let short = dir.unwrap_or_default().join(path.file_name()?);
        return Some(refusal(
            &format!("the file {} does not exist", short.display()),
            false,
            "This line asks for that file. Give this command the first file of the program, which is \
             often src/lib.cairo, or the directory of the Scarb project.",
        ));
    }
    if text.starts_with(EMPTY) {
        return Some(refusal(text, false, NOTHING));
    }
    if text.ends_with("--allow-warnings)") {
        // The official front end would accept it, but the project asks for a refusal.
        let help = "This is only a warning, but Scarb.toml has allow-warnings = false.";
        return Some(refusal(text, false, help));
    }
    if text.starts_with("select a workspace member") {
        let help = "This command takes one package. Give its directory, and not the workspace.";
        return Some(refusal(text, false, help));
    }
    Some(if !unsupported(code) {
        refusal(
            text,
            true,
            "Look at this place first. If it is right, the fault can also be in the front end of hc, \
             which does not know all of Cairo. The official compiler decides: run scarb build in a \
             Scarb project, or hc-oracle compile FILE.cairo -o FILE.sierra.json for one file.",
        )
    } else {
        refusal(
            text,
            true,
            "The front end of hc does not support this part of Cairo yet. Your program can still be \
             right, and the official compiler may accept it.",
        )
    })
}

/// Separate a refusal of the program from a failure of the tool.
pub(super) fn stop(failure: Failure, typed: &Path) -> Stop {
    let (message, e) = match failure {
        Failure::Unsupported(message) => (Some(message.clone()), anyhow::anyhow!(message)),
        Failure::Other(e) => {
            let rejected = e.downcast_ref::<Rejected>().filter(|r| r.status.code() == Some(1));
            (rejected.map(|r| r.message.clone()), e)
        }
    };
    // An exit code alone is no refusal. The front end must say what is wrong with the program.
    match message.and_then(|message| diagnostic(&message, typed)) {
        Some(why) => Stop::Refused(Box::new(why)),
        None => {
            Stop::Error(e.context("the front end hc-hs gave no usable answer about the program"))
        }
    }
}

/// A warning in the same form. One of another form is shown as it is.
pub(super) fn warning(line: &str, typed: &Path) -> Warning {
    let line = line.trim_start_matches("warning: ");
    let read = message(line, typed);
    let (text, place) = read.map_or((line, None), |(_, text, place)| (text, place));
    Warning { text: text.to_owned(), place }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn read_front_end_messages() {
        let message = "a.cairo: FE-SEM-1 (bytes 36-45): /x/type.cairo:2:18: expected a, found b: c";
        let refusal = diagnostic(message, Path::new("")).expect("a diagnostic");
        assert_eq!(refusal.reason, "FE-SEM-1: expected a, found b: c");
        let place = refusal.place.expect("a place");
        assert_eq!(
            (place.file.as_deref(), place.line, place.column),
            (Some("/x/type.cairo"), 2, 18)
        );
        let refusal =
            diagnostic("e.cairo: FE-SEM-0 (bytes 0-0): no function", Path::new("")).expect("one");
        assert_eq!((refusal.reason.as_str(), refusal.place), ("FE-SEM-0: no function", None));
        assert!(diagnostic("hc-hs: internal error", Path::new("")).is_none());
        let message =
            "a.cairo: FE-SYN-6 (bytes 0-9): /x/y.cairo: withBinaryFile: does not exist (No such)";
        let refusal = diagnostic(message, Path::new("")).expect("one");
        assert_eq!(refusal.reason, "FE-SYN-6: the file /x/y.cairo does not exist");
        assert!(!refusal.ask);
    }
}
