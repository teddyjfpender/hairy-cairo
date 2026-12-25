//! Lean checks files that the workbench and the lab write.

use std::path::{Path, PathBuf};
use std::process::Command as Process;

use anyhow::{Context, Result, bail};

use crate::scratch::Scratch;

/// Takes a compiled proof and gives a verdict that does not depend on what the proof prints.
const JUDGE: &str = include_str!("judge.lean");

/// The module with the statement. A name that no other module has.
pub(crate) const STATEMENT: &str = "HcStatement";

/// A Lean project and a directory for modules that use it.
pub(crate) struct Lean {
    spec: PathBuf,
    dir: PathBuf,
}

impl Lean {
    pub(crate) fn new(spec: &Path, dir: &Path) -> Result<Self> {
        let spec = std::fs::canonicalize(spec)
            .with_context(|| format!("no Lean project at {}", spec.display()))?;
        Ok(Self { spec, dir: std::path::absolute(dir)? })
    }

    fn file(&self, module: &str, kind: &str) -> PathBuf {
        self.dir.join(format!("{module}.{kind}"))
    }

    /// Lean with the modules of the project and those in `dir`.
    fn lean(&self, dir: &Path) -> Process {
        let mut lake = Process::new("lake");
        lake.current_dir(&self.spec).env("LEAN_PATH", dir).args(["env", "lean"]);
        lake
    }

    /// Compiles a module. Returns whether Lean accepts it, and what it says.
    pub(crate) fn compile(&self, module: &str, text: &str) -> Result<(bool, String)> {
        std::fs::write(self.file(module, "lean"), text)?;
        let mut root = std::ffi::OsString::from("--root=");
        root.push(&self.dir);
        let mut lean = self.lean(&self.dir);
        lean.arg(root).arg("-o").arg(self.file(module, "olean")).arg(self.file(module, "lean"));
        let done = lean.output().context("cannot run lake, the build tool of Lean")?;
        let out = String::from_utf8_lossy(&done.stdout).into_owned();
        if out.contains("object file") && out.contains("does not exist") {
            bail!(
                "the Lean project at {0} is not built. Run `lake build` in {0}",
                self.spec.display()
            );
        }
        Ok((done.status.success(), out))
    }

    /// Compiles `text` as the module `module`. Returns why its `theorem` is no proof of `goal`, which the
    /// compiled module `STATEMENT` defines, or nothing if it is one.
    ///
    /// Code in the proof runs while Lean reads it, so the verdict comes from a second program. That one reads
    /// only the constants, in a new directory with the statement as it was before. It finds nothing that the
    /// proof left in its own directory, and it refuses imports from elsewhere.
    pub(crate) fn refusal(
        &self,
        module: &str,
        text: &str,
        goal: &str,
        theorem: &str,
    ) -> Result<Option<String>> {
        let statement = self.file(STATEMENT, "olean");
        let kept = std::fs::read(&statement)?;
        let (accepted, out) = self.compile(module, text)?;
        if !accepted {
            return Ok(Some(out));
        }
        let court = Scratch::new(&std::env::temp_dir().canonicalize()?)?;
        std::fs::write(court.path(&format!("{STATEMENT}.olean")), kept)?;
        let (judge, proof) = (court.path("HcJudge.lean"), court.path("given.olean"));
        std::fs::write(&judge, JUDGE)?;
        std::fs::copy(self.file(module, "olean"), &proof)?;
        let mut lean = self.lean(&court.path(""));
        let done = lean
            .arg("--run")
            .arg(judge)
            .args([STATEMENT, goal])
            .arg(proof)
            .arg(theorem)
            .output()?;
        let said = String::from_utf8_lossy(&done.stdout).trim().to_owned();
        match done.status.code() {
            Some(0) if said == "proved" => Ok(None),
            Some(1) if !said.is_empty() => Ok(Some(format!("{out}{said}"))),
            _ => bail!(
                "the check of the proof failed: {said}{}",
                String::from_utf8_lossy(&done.stderr)
            ),
        }
    }

    /// Gives the messages of Lean about a module the places that the engineer knows: up to line `head`
    /// in the file called `first`, and behind it in `rest`.
    pub(crate) fn located(
        &self,
        messages: &str,
        module: &str,
        head: usize,
        first: &str,
        rest: &str,
    ) -> String {
        located(messages, &self.file(module, "lean").display().to_string(), head, first, rest)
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
    use super::located;

    #[test]
    fn messages_have_the_lines_of_the_proof() {
        let out = "work/Goal.lean:9:2: error: unknown\n  more\nwork/Goal.lean:3:0: here";
        assert_eq!(
            located(out, "work/Goal.lean", 5, "Goal.lean", "proofs/x.lean"),
            "proofs/x.lean:4:2: error: unknown\n  more\nGoal.lean:3:0: here"
        );
    }
}
