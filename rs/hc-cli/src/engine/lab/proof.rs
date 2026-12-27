//! `hc rule --lean`: lets Lean prove the equation behind a rule.
//!
//! The improvement checker replaces an operation with a known outcome where its library has a
//! proved equation for it (`spec/HairyCairoSpec/Improve/Rules.lean`). This writes the equation of a
//! rule and tries the tactic `equation`, or checks a proof by hand.

use std::fs;
use std::path::Path;

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

use super::super::pattern::{Equation, Rule};
use super::{Basis, Notes, Scratch};
use crate::op::lean::{Lean, STATEMENT};
use crate::report::say;

/// What came of it, for a reader and as JSON.
pub(super) struct Proof {
    pub(super) notes: Notes,
    /// Text for the library of the checker.
    pub(super) entry: Option<String>,
    pub(super) json: Value,
    /// Lean refuses the proof by hand.
    pub(super) refused: bool,
}

/// The equation of `rule` with the proof in the file `by_hand`, or with the automatic one. If there
/// is no such file yet, it gets the start of a proof.
/// `ran` says whether a run got past the lines of `given`.
pub(super) fn prove(rule: &Rule, spec: &Path, by_hand: Option<&Path>, ran: bool) -> Result<Proof> {
    let mut notes = Notes::default();
    let equation = match Equation::of(rule) {
        Ok(equation) => equation,
        Err(why) => {
            notes.say("not run", format!("the rule has no form as an equation: {why:#}"));
            let json = json!({"equation": null, "proved": false, "notes": notes.json()});
            return Ok(Proof { notes, entry: None, json, refused: false });
        }
    };
    let supplied = by_hand.filter(|p| p.exists());
    let text = match supplied {
        Some(p) => fs::read_to_string(p).with_context(|| format!("reading {}", p.display()))?,
        None => equation.file("equation"),
    };
    let scratch = Scratch::new(&std::env::temp_dir().canonicalize()?)?;
    let lean = Lean::new(spec, &scratch.path(""))?;
    let statement = format!(
        "import HairyCairoSpec.Improve.Rules\nopen HairyCairoSpec.Improve HairyCairoSpec.Improve.Rules\n\
         def {STATEMENT}.Goal : Prop := {}\n",
        equation.statement()
    );
    let (stated, said) = lean.compile(STATEMENT, &statement)?;
    ensure!(stated, "Lean refuses the statement of the rule: {said}");
    let goal = format!("{STATEMENT}.Goal");
    let theorem = "HairyCairoSpec.Improve.Rules.proof";
    let refusal = lean.refusal("HcProof", &text, &goal, theorem)?;
    let proved = refusal.is_none();
    if proved {
        let who =
            supplied.map_or_else(|| "by Lean".into(), |p| format!("by Lean, with {}", p.display()));
        let after = if rule.given.is_empty() { "" } else { " after the lines of `given`" };
        notes.add(
            Basis::Proved,
            format!(
                "the equation, {who}: `find`{after} always takes the branch and gives the results \
                 of `then`. This says nothing about gas"
            ),
        );
        if !ran && !rule.given.is_empty() {
            notes.say(
                "unknown",
                "no run got past the lines of `given`. If none can, the equation is about no input",
            );
        }
    } else {
        let name =
            supplied.map_or_else(|| "the automatic proof".into(), |p| p.display().to_string());
        let said = refusal.unwrap_or_default();
        let said = lean.located(&said, "HcProof", usize::MAX, &name, &name);
        if supplied.is_some() {
            notes.say("refused", "Lean refuses the supplied proof");
        } else {
            notes.say(
                "open",
                "the automatic proof does not get through. These are the numbers that are left. The \
                 equation takes any value for an operand, whatever its type. So a goal can be false \
                 for a right rule that needs the range of a type",
            );
        }
        for line in said.lines() {
            // Nobody has the file of the automatic proof, so its lines say nothing.
            let line = line
                .strip_prefix("the automatic proof:")
                .map_or(line, |rest| rest.split_once(": error: ").map_or(rest, |(_, what)| what));
            notes.say("", line);
        }
        if supplied.is_some() {
            notes.say("", equation.statement());
        } else if let Some(path) = by_hand {
            fs::write(path, equation.file("equation_numbers"))
                .with_context(|| format!("writing {}", path.display()))?;
            notes.say("next", format!(
                "{} is new and has the start of a proof. `lake env lean FILE` in {} shows what is left",
                path.display(), spec.display()
            ));
        } else {
            notes.say("next", "--proof FILE writes a file with the start of a proof");
        }
    }
    let entry = proved.then(|| equation.entry(supplied.is_none()));
    let json = json!({"equation": equation.statement(), "proved": proved, "name": equation.name(),
        "entry": entry, "notes": notes.json()});
    Ok(Proof { notes, entry, json, refused: supplied.is_some() && !proved })
}

/// How the checker gets to know the equation.
pub(super) fn next(entry: &str) {
    say(
        "  next      add this to spec/HairyCairoSpec/Improve/Rules.lean, name it in `library` and \
         build hc-check:",
    );
    for line in entry.lines() {
        say(format!("     | {line}"));
    }
}
