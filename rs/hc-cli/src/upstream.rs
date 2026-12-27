//! The official Cairo front end in `hc-oracle`.
//!
//! `hc` gives it the text of every file, so it compiles what `hc` read. The answer is a Sierra
//! program or a list of messages. Nothing checks that this Sierra fits the source, so nothing that
//! starts here may support a claim about the source.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, ensure};
use hc_core::CairoTarget;
use serde_json::{Map, Value, json};

use crate::scratch::Scratch;
use crate::{oracle, process};

/// Where the crates are mounted. The same words are in `hc-oracle compile`, so equal programs give equal
/// Sierra.
const ROOT: &str = "/hc-oracle";

/// A file as the module system sees it.
pub(crate) struct Mounted {
    /// Below the directory of the first file, which is `lib.cairo`.
    pub(crate) path: PathBuf,
    pub(crate) text: String,
    /// The name for messages.
    pub(crate) name: String,
}

pub(crate) struct Crate {
    pub(crate) name: String,
    pub(crate) discriminator: Value,
    pub(crate) settings: Value,
    /// The directory of the first file, for messages about a file that does not exist.
    pub(crate) dir: String,
    pub(crate) files: Vec<Mounted>,
}

/// An error or a warning of the official compiler.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Message {
    pub(crate) error: bool,
    /// The severity with the code, and the text without the lines that show the place.
    pub(crate) summary: String,
    /// The file as the user names it, with line and column.
    pub(crate) place: Option<(String, usize, usize)>,
    /// All of it, for the terminal.
    pub(crate) text: String,
}

pub(crate) enum Answer {
    /// The Sierra, and warnings only.
    Program(Vec<u8>, Vec<Message>),
    /// The messages, and at least one of them is an error.
    Refused(Vec<Message>),
}

/// Print the messages as Scarb does.
pub(crate) fn print(messages: &[Message]) {
    for message in messages {
        eprintln!("{}\n", message.text);
    }
}

/// The settings of a file without a package.
pub(crate) fn plain(edition: &str) -> Value {
    json!({"name": null, "edition": edition, "version": null, "cfg_set": null})
}

/// How the user names the mounted files, and the directories in which a file can be missing.
#[derive(Default)]
struct Names {
    files: Vec<(PathBuf, String)>,
    dirs: Vec<(String, String)>,
}

fn message(row: &Value, names: &Names) -> Result<Message> {
    let field = |key: &str| row[key].as_str().with_context(|| format!("a message without {key}"));
    let (severity, body) = (field("severity")?, field("text")?);
    let code = row["code"].as_str().map_or(String::new(), |code| format!("[{code}]"));
    let mut place = None;
    let mut lines = Vec::new();
    for line in body.lines() {
        let Some(at) = line.strip_prefix(" --> ") else {
            lines.push(line.to_owned());
            continue;
        };
        let mut parts = at.rsplitn(3, ':');
        let (column, row, path) = (parts.next(), parts.next(), parts.next().unwrap_or_default());
        let number = |text: Option<&str>| text.and_then(|text| text.parse::<usize>().ok());
        let name = names.files.iter().find(|(mounted, _)| mounted == Path::new(path));
        if let (Some((_, name)), Some(row), Some(column)) = (name, number(row), number(column)) {
            lines.push(format!(" --> {name}:{row}:{column}"));
            place = place.or_else(|| Some((name.clone(), row, column)));
        } else {
            lines.push(line.to_owned());
        }
    }
    for line in &mut lines {
        for (mounted, name) in &names.dirs {
            *line = line.replace(mounted, name);
        }
    }
    let summary: Vec<&str> =
        lines.iter().map(String::as_str).take_while(|line| !line.starts_with(" --> ")).collect();
    Ok(Message {
        error: severity == "error",
        summary: format!("{severity}{code}: {}", summary.join(" ")),
        place,
        text: format!("{severity}{code}: {}", lines.join("\n")),
    })
}

/// Compile the first crate. `cfg` has the options for `#[cfg(...)]`. An error of this function says
/// nothing about the program.
pub(crate) fn compile(crates: &[Crate], cfg: &Value, gas: bool) -> Result<Answer> {
    let target = CairoTarget::V2_22_0;
    let exe = oracle();
    let missing = || format!("cannot run {} (set HC_ORACLE)", exe.display());
    let version = process::output(Command::new(&exe).arg("version")).with_context(missing)?;
    ensure!(
        version.status.success()
            && version.stdout.trim_ascii() == format!("cairo-lang {target}").as_bytes(),
        "expected cairo-lang {target} from hc-oracle"
    );
    let mut names = Names::default();
    let mut rows = Vec::new();
    for (n, one) in crates.iter().enumerate() {
        let root = if n == 0 { PathBuf::from(ROOT) } else { PathBuf::from(format!("{ROOT}.{n}")) };
        let mut files = Map::new();
        for file in &one.files {
            let path = file.path.to_str().context("a file name is not UTF-8")?;
            files.insert(path.to_owned(), json!(file.text));
            names.files.push((root.join(&file.path), file.name.clone()));
        }
        let dir = if one.dir.is_empty() { String::new() } else { format!("{}/", one.dir) };
        names.dirs.push((format!("{}/", root.display()), dir));
        rows.push(json!({
            "name": one.name, "discriminator": one.discriminator, "settings": one.settings,
            "root": root, "files": files,
        }));
    }
    let work = Scratch::new(&std::env::temp_dir())?;
    let [input, sierra, messages] =
        ["crates.json", "sierra.json", "messages.json"].map(|name| work.path(name));
    let bytes = serde_json::to_vec(&json!({"format": "hc-crates/v1", "cfg": cfg, "crates": rows}))?;
    fs::write(&input, bytes).context("staging the source")?;
    let mut command = Command::new(&exe);
    command.arg("compile-crates").arg(&input).arg("-o").arg(&sierra);
    command.arg("--messages").arg(&messages);
    if !gas {
        command.arg("--no-gas");
    }
    let output = process::output(&mut command).with_context(missing)?;
    let failed = || {
        let error = String::from_utf8_lossy(&output.stderr).trim().to_owned();
        format!("the official front end in hc-oracle failed ({}): {error}", output.status)
    };
    let found = fs::read(&messages).with_context(failed)?;
    let found: Vec<Value> = serde_json::from_slice(&found).with_context(failed)?;
    let found = found.iter().map(|row| message(row, &names)).collect::<Result<Vec<_>>>()?;
    let refused = found.iter().any(|message| message.error);
    if output.status.success() && !refused {
        return Ok(Answer::Program(fs::read(&sierra).with_context(failed)?, found));
    }
    ensure!(output.status.code() == Some(1) && refused, failed());
    Ok(Answer::Refused(found))
}

/// The command that the user typed, with another option.
pub(crate) fn command(more: &[&str]) -> String {
    let mut words: Vec<String> =
        std::env::args_os().map(|word| word.to_string_lossy().into_owned()).collect();
    if let Some(n) = words.iter().position(|word| word == "--frontend") {
        words.drain(n..words.len().min(n + 2));
    }
    words.retain(|word| !word.starts_with("--frontend="));
    words.extend(more.iter().map(|word| (*word).to_owned()));
    words.iter().map(|word| quoted(word)).collect::<Vec<_>>().join(" ")
}

/// A word that a shell reads as it is.
fn quoted(word: &str) -> String {
    let plain = |c: char| c.is_ascii_alphanumeric() || "_./:=,+@%-".contains(c);
    if !word.is_empty() && word.chars().all(plain) {
        return word.to_owned();
    }
    format!("'{}'", word.replace('\'', r"'\''"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_message_names_the_file_of_the_user() {
        let names = Names {
            files: vec![(PathBuf::from("/hc-oracle/lib.cairo"), "a b/x:y.cairo".to_owned())],
            dirs: vec![("/hc-oracle/".to_owned(), "a b/".to_owned())],
        };
        let row = |text: &str| json!({"severity": "error", "code": "E0006", "text": text});
        let found =
            message(&row("Not found.\n --> /hc-oracle/lib.cairo:8:31\nx\n^"), &names).expect("one");
        assert_eq!(found.summary, "error[E0006]: Not found.");
        assert_eq!(found.place, Some(("a b/x:y.cairo".to_owned(), 8, 31)));
        assert_eq!(found.text, "error[E0006]: Not found.\n --> a b/x:y.cairo:8:31\nx\n^");
        let other = message(&row("No.\n --> /hc-oracle/z.cairo:1:1"), &names).expect("one");
        assert_eq!((other.summary.as_str(), other.place), ("error[E0006]: No.", None));
        let missing = message(&row("No file. Expected path: /hc-oracle/m.cairo"), &names);
        assert_eq!(
            missing.expect("one").summary,
            "error[E0006]: No file. Expected path: a b/m.cairo"
        );
        assert!(message(&json!({"severity": "error"}), &names).is_err());
    }

    #[test]
    fn a_shell_reads_a_quoted_word_as_it_is() {
        for (word, text) in
            [("a/b-c.cairo", "a/b-c.cairo"), ("", "''"), ("a b", "'a b'"), ("a'b$", r"'a'\''b$'")]
        {
            assert_eq!(quoted(word), text);
        }
    }
}
