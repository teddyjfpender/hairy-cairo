//! Lean checks files that the workbench and the lab write.

use std::path::{Path, PathBuf};
use std::process::Command as Process;

use anyhow::{Context, Result, bail};

const AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// A Lean project and a file for it.
pub(crate) struct Lean {
    spec: PathBuf,
    /// The file that Lean reads.
    pub(super) file: PathBuf,
}

impl Lean {
    pub(crate) fn new(spec: &Path, dir: &Path) -> Result<Self> {
        let file = std::path::absolute(dir.join("Goal.lean"))?;
        let spec = std::fs::canonicalize(spec)
            .with_context(|| format!("no Lean project at {}", spec.display()))?;
        Ok(Self { spec, file })
    }

    /// Whether Lean accepts the text, and what it says.
    pub(crate) fn check(&self, text: &str) -> Result<(bool, String)> {
        std::fs::write(&self.file, text)?;
        let mut lake = Process::new("lake");
        lake.current_dir(&self.spec).args(["env", "lean"]).arg(&self.file);
        let done = lake.output().context("cannot run lake, the build tool of Lean")?;
        let out = String::from_utf8_lossy(&done.stdout).into_owned();
        if out.contains("object file") && out.contains("does not exist") {
            bail!(
                "the Lean project at {0} is not built. Run `lake build` in {0}",
                self.spec.display()
            );
        }
        Ok((done.status.success(), out))
    }

    /// Gives the messages of Lean the places that the engineer knows: up to line `head` in the file
    /// called `first`, and behind it in `rest`.
    pub(crate) fn located(&self, messages: &str, head: usize, first: &str, rest: &str) -> String {
        located(messages, &self.file.display().to_string(), head, first, rest)
    }
}

/// What `#print axioms` says names no axiom but those of Lean. `sorryAx` is one.
pub(crate) fn trusted(messages: &str) -> bool {
    let list = messages.split_once("depends on axioms: [").and_then(|(_, l)| l.split_once(']'));
    match list {
        Some((axioms, _)) => axioms.split(',').all(|a| AXIOMS.contains(&a.trim())),
        None => messages.contains("does not depend on any axioms"),
    }
}

fn located(messages: &str, file: &str, head: usize, first: &str, rest: &str) -> String {
    let mut out = Vec::new();
    for line in messages.lines() {
        let place = line.strip_prefix(file).and_then(|tail| {
            let (at, tail) = tail.strip_prefix(':')?.split_once(':')?;
            Some((at.parse::<usize>().ok()?, tail))
        });
        out.push(match place {
            Some((at, tail)) if at > head => format!("{rest}:{}:{tail}", at - head),
            Some((at, tail)) => format!("{first}:{at}:{tail}"),
            None => line.to_owned(),
        });
    }
    out.join("\n")
}

#[cfg(test)]
mod tests {
    use super::{located, trusted};

    #[test]
    fn messages_have_the_lines_of_the_proof() {
        let out = "/tmp/Goal.lean:9:2: error: unknown\n  more\n/tmp/Goal.lean:3:0: here";
        assert_eq!(
            located(out, "/tmp/Goal.lean", 5, "Goal.lean", "proofs/x.lean"),
            "proofs/x.lean:4:2: error: unknown\n  more\nGoal.lean:3:0: here"
        );
    }

    #[test]
    fn an_open_proof_is_not_trusted() {
        assert!(trusted("'p' depends on axioms: [propext, Quot.sound]"));
        assert!(trusted("'p' does not depend on any axioms"));
        assert!(!trusted("'p' depends on axioms: [propext, sorryAx]"));
        assert!(!trusted(""));
    }
}
