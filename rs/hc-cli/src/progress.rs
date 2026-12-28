//! Signs of life. A command can work for minutes without a line of text, and a person cannot tell this
//! from one that hangs. So `hc` says after some seconds that it works, and on what.
//!
//! Only a terminal gets these lines. A log and a program that reads the error output stay as they are.

use std::io::{IsTerminal, Write};
use std::process::Command;
use std::sync::{Mutex, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

/// The programs that run now, the oldest first, by a number of their own.
static RUNNING: Mutex<(u64, Vec<(u64, Job)>)> = Mutex::new((0, Vec::new()));

struct Job {
    name: String,
    start: Instant,
    /// It writes to the terminal itself.
    speaks: bool,
}

/// A program that runs until this is dropped.
pub(crate) struct Running(u64);

impl Running {
    pub(crate) fn new(command: &Command, speaks: bool) -> Self {
        let job = Job { name: name(command), start: Instant::now(), speaks };
        let mut running = RUNNING.lock().unwrap_or_else(PoisonError::into_inner);
        running.0 += 1;
        let number = running.0;
        running.1.push((number, job));
        Self(number)
    }
}

impl Drop for Running {
    fn drop(&mut self) {
        let mut running = RUNNING.lock().unwrap_or_else(PoisonError::into_inner);
        running.1.retain(|(number, _)| *number != self.0);
    }
}

/// The name of a program with its first argument, if that is a word and no path: `hc-check sierra-same`.
fn name(command: &Command) -> String {
    let program = command.get_program().to_string_lossy();
    let program = program.rsplit('/').next().unwrap_or_default().to_owned();
    let word = |text: &&std::ffi::OsStr| {
        let word = |c: char| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-';
        text.to_str().is_some_and(|text| !text.starts_with('-') && text.chars().all(word))
    };
    let first = command.get_args().next().filter(word);
    first.map_or(program.clone(), |first| format!("{program} {}", first.to_string_lossy()))
}

/// Seconds until the next line, after this many lines.
const fn pause(lines: u32) -> u64 {
    match lines {
        0 => 10,
        1 => 20,
        2 => 30,
        _ => 60,
    }
}

fn line(command: &str, seconds: u64, job: Option<(&str, u64)>) -> String {
    let time = |s: u64| {
        if s < 120 { format!("{s} s") } else { format!("{} min {} s", s / 60, s % 60) }
    };
    let now = job
        .map_or(String::new(), |(name, seconds)| format!(". Now: {name}, for {}", time(seconds)));
    format!("note: hc {command} still works, {} so far{now}\n", time(seconds))
}

/// Say from time to time that the command still works, until the program ends.
pub(crate) fn watch(command: &'static str) {
    if !std::io::stderr().is_terminal() {
        return;
    }
    // Without a thread the command works as well.
    let _ = thread::Builder::new().spawn(move || {
        let start = Instant::now();
        for lines in 0.. {
            thread::sleep(Duration::from_secs(pause(lines)));
            let running = RUNNING.lock().unwrap_or_else(PoisonError::into_inner);
            if running.1.iter().any(|(_, job)| job.speaks) {
                continue;
            }
            let job = running.1.first();
            let job = job.map(|(_, job)| (job.name.as_str(), job.start.elapsed().as_secs()));
            let text = line(command, start.elapsed().as_secs(), job);
            drop(running);
            let _ = std::io::stderr().write_all(text.as_bytes());
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_line_names_the_program_and_no_path() {
        let mut command = Command::new("/x/bin/hc-check");
        command.args(["sierra-same", "/tmp/a.json"]);
        assert_eq!(name(&command), "hc-check sierra-same");
        let mut command = Command::new("scarb");
        command.args(["--offline", "build"]);
        assert_eq!(name(&command), "scarb");
        assert_eq!(
            line("same", 130, Some(("hc-check sierra-same", 7))),
            "note: hc same still works, 2 min 10 s so far. Now: hc-check sierra-same, for 7 s\n"
        );
        assert_eq!(line("facts", 10, None), "note: hc facts still works, 10 s so far\n");
    }
}
