//! Start the other programs of the toolchain. `hc certify` sets a time limit for each one.

use std::io::{self, BufRead, BufReader, ErrorKind, IsTerminal, Read, Write};
use std::process::{Child, Command, Output, Stdio};
use std::sync::OnceLock;
use std::sync::mpsc::{Sender, channel};
use std::thread;
use std::time::{Duration, Instant};

use anyhow::{Context, ensure};

use crate::progress::Running;

static LIMIT: OnceLock<Duration> = OnceLock::new();

/// Stop every child process that runs longer than this. Only the first call has an effect.
pub(crate) fn set_limit(limit: Duration) {
    let _ = LIMIT.set(limit);
}

/// Run a program without input and collect its output. A program over the limit is killed,
/// and the error has the kind `TimedOut`.
pub(crate) fn output(command: &mut Command) -> io::Result<Output> {
    let _running = Running::new(command, false);
    match LIMIT.get() {
        Some(&limit) => bounded(command, limit),
        None => command.output(),
    }
}

/// Run a program of the toolchain that has no good reason to refuse.
pub(crate) fn tool(command: &mut Command, name: &str) -> anyhow::Result<()> {
    let done = output(command).with_context(|| format!("cannot run {name}"))?;
    ensure!(
        done.status.success(),
        "{name} failed ({}): {}",
        done.status,
        String::from_utf8_lossy(&done.stderr).trim()
    );
    Ok(())
}

/// A word of a command line that a message shows, so that a shell reads it as it is.
pub(crate) fn word(text: &str) -> String {
    let plain = |c: char| c.is_ascii_alphanumeric() || "-_./=:@%+,~".contains(c);
    if !text.is_empty() && text.chars().all(plain) {
        return text.to_owned();
    }
    format!("'{}'", text.replace('\'', "'\\''"))
}

/// Run a program that takes long, and show what it says on the error output while it runs. The answer has
/// that text too, unless a person sees it in a terminal, where the program can show its progress.
pub(crate) fn watched(command: &mut Command) -> io::Result<Output> {
    let _running = Running::new(command, true);
    if io::stderr().is_terminal() {
        return command.stderr(Stdio::inherit()).output();
    }
    let mut child =
        command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()?;
    let (sender, receiver) = channel();
    drain(0, child.stdout.take(), sender);
    let mut stderr = Vec::new();
    let mut lines = child.stderr.take().map(BufReader::new);
    while let Some(lines) = &mut lines {
        let from = stderr.len();
        if lines.read_until(b'\n', &mut stderr)? == 0 {
            break;
        }
        // Nobody may read our error output. The program goes on.
        let _ = io::stderr().write_all(&stderr[from..]);
    }
    let stdout = receiver.recv().map_or_else(|_| Ok(Vec::new()), |(_, bytes)| bytes)?;
    Ok(Output { status: child.wait()?, stdout, stderr })
}

type Stream = (usize, io::Result<Vec<u8>>);

fn drain(index: usize, stream: Option<impl Read + Send + 'static>, done: Sender<Stream>) {
    thread::spawn(move || {
        let mut bytes = Vec::new();
        let result = stream.map_or(Ok(0), |mut stream| stream.read_to_end(&mut bytes));
        // The receiver is gone after a time limit, and then nobody needs the bytes.
        let _ = done.send((index, result.map(|_| bytes)));
    });
}

/// The same with a time limit for this program.
pub(crate) fn bounded(command: &mut Command, limit: Duration) -> io::Result<Output> {
    let mut child =
        command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()?;
    let (sender, receiver) = channel();
    drain(0, child.stdout.take(), sender.clone());
    drain(1, child.stderr.take(), sender);
    let start = Instant::now();
    let mut streams = [None, None];
    // A program that ends closes its streams. Another process that it left behind can keep them
    // open, and the limit covers that case too.
    while streams.iter().any(Option::is_none) {
        match receiver.recv_timeout(limit.saturating_sub(start.elapsed())) {
            Ok((index, bytes)) => streams[index] = Some(bytes?),
            Err(_) => return stop(&mut child, limit),
        }
    }
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if start.elapsed() >= limit {
            return stop(&mut child, limit);
        }
        thread::sleep(Duration::from_millis(1));
    };
    let [stdout, stderr] = streams.map(Option::unwrap_or_default);
    Ok(Output { status, stdout, stderr })
}

/// The error of a program that took too long begins like this.
pub(crate) const LATE: &str = "stopped after the time limit";

fn stop(child: &mut Child, limit: Duration) -> io::Result<Output> {
    // `kill` succeeds for a child that has ended but was not waited for.
    child.kill()?;
    child.wait()?;
    let text = format!("{LATE} of {} s", limit.as_secs());
    Err(io::Error::new(ErrorKind::TimedOut, text))
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    fn shell(script: &str) -> Command {
        let mut command = Command::new("/bin/sh");
        command.args(["-c", script]);
        command
    }

    #[test]
    fn collects_both_streams_and_the_status() -> io::Result<()> {
        let done = bounded(&mut shell("echo out; echo err >&2; exit 7"), Duration::from_secs(20))?;
        assert_eq!((done.stdout, done.stderr), (b"out\n".to_vec(), b"err\n".to_vec()));
        assert_eq!(done.status.code(), Some(7));
        Ok(())
    }

    #[test]
    fn stops_a_program_over_the_limit() {
        // The last script ends at once, but the program that it started keeps the streams open.
        for script in ["exec sleep 30", "exec >&- 2>&-; exec sleep 30", "sleep 30 & exit 0"] {
            let start = Instant::now();
            let error =
                bounded(&mut shell(script), Duration::from_millis(50)).expect_err("a time limit");
            assert_eq!(error.kind(), ErrorKind::TimedOut);
            assert!(start.elapsed() < Duration::from_secs(20));
        }
    }
}
