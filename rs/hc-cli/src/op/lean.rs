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
    pub(super) fn check(&self, text: &str) -> Result<(bool, String)> {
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

    /// Whether `theorem` in this text is a proof of `goal` without other axioms, and what Lean says.
    /// `sorry` is an axiom too.
    pub(crate) fn proves(&self, text: &str, goal: &str, theorem: &str) -> Result<(bool, String)> {
        let answer = unused(text);
        let end = format!("\ntheorem {answer} : {goal} := {theorem}\n#print axioms {answer}\n");
        let (holds, out) = self.check(&(text.to_owned() + &end))?;
        Ok((holds && trusted(&out, &answer), out))
    }

    /// Gives the messages of Lean the places that the engineer knows: up to line `head` in the file
    /// called `first`, and behind it in `rest`.
    pub(crate) fn located(&self, messages: &str, head: usize, first: &str, rest: &str) -> String {
        located(messages, &self.file.display().to_string(), head, first, rest)
    }
}

/// A name that is not in the text.
fn unused(text: &str) -> String {
    let mut name = "answer".to_owned();
    while text.contains(&name) {
        name.push('_');
    }
    name
}

/// Whether Lean says that this theorem needs no axiom but those of Lean. A proof can print the axioms
/// of its lemmas too, and these say nothing about the theorem.
fn trusted(said: &str, theorem: &str) -> bool {
    let Some((_, says)) = said.split_once(&format!("'{theorem}' ")) else { return false };
    if says.starts_with("does not depend on any axioms") {
        return true;
    }
    let list = says.strip_prefix("depends on axioms: [").and_then(|list| list.split_once(']'));
    list.is_some_and(|(axioms, _)| axioms.split(',').all(|a| AXIOMS.contains(&a.trim())))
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
    use super::{located, trusted, unused};

    #[test]
    fn messages_have_the_lines_of_the_proof() {
        let out = "work/Goal.lean:9:2: error: unknown\n  more\nwork/Goal.lean:3:0: here";
        assert_eq!(
            located(out, "work/Goal.lean", 5, "Goal.lean", "proofs/x.lean"),
            "proofs/x.lean:4:2: error: unknown\n  more\nGoal.lean:3:0: here"
        );
    }

    #[test]
    fn only_the_axioms_of_the_proof_count() {
        let lemma = "'lemma' depends on axioms: [propext]\n'other' does not depend on any axioms\n";
        assert!(trusted(
            &format!("{lemma}'answer' depends on axioms: [propext,\n Quot.sound]"),
            "answer"
        ));
        assert!(trusted("'answer' does not depend on any axioms", "answer"));
        assert!(!trusted(
            &format!("{lemma}'answer' depends on axioms: [propext, sorryAx]"),
            "answer"
        ));
        // A file that ends early gets no answer.
        assert!(!trusted(lemma, "answer"));
        assert_eq!(unused("theorem answer : True"), "answer_");
    }
}
