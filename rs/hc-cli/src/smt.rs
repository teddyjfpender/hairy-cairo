//! Ask an SMT solver that is installed (`--solver` of `hc op` and `hc rule`).
//!
//! The questions are texts in SMT-LIB 2. An answer with numbers is a counterexample only after the VM
//! confirms it. The answer that there is none is the word of the solver, and no proof.

use std::collections::BTreeMap;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use anyhow::{Context, Result, bail};
use num_bigint::{BigInt, Sign};

use crate::process::bounded;

/// For one question.
const PATIENCE: Duration = Duration::from_secs(20);

pub(crate) struct Solver<'a> {
    /// The program to run. It gets the name of a file.
    pub(crate) program: &'a Path,
    /// A directory for the file.
    pub(crate) dir: PathBuf,
}

pub(crate) enum Answer {
    /// No numbers meet the conditions.
    Nothing,
    Found(BTreeMap<String, BigInt>),
    /// No answer, with the reason.
    Open(String),
}

/// A number as the solver reads it.
pub(crate) fn number(n: &BigInt) -> String {
    if n.sign() == Sign::Minus { format!("(- {})", n.magnitude()) } else { n.to_string() }
}

/// `(op a b ..)`. Without operands it is `none`, and one operand stands for itself.
pub(crate) fn all(op: &str, none: &str, parts: &[String]) -> String {
    match parts {
        [] => none.to_owned(),
        [one] => one.clone(),
        _ => format!("({op} {})", parts.join(" ")),
    }
}

impl Solver<'_> {
    /// The name of the solver, for a report.
    pub(crate) fn name(&self) -> String {
        let name = self.program.file_name().unwrap_or(self.program.as_os_str());
        name.to_string_lossy().into_owned()
    }

    /// Numbers for `names` that meet the conditions. The text declares the names.
    pub(crate) fn ask(&self, conditions: &str, names: &[String]) -> Result<Answer> {
        let file = self.dir.join("question.smt2");
        let wanted = if names.is_empty() {
            String::new()
        } else {
            format!("(get-value ({}))\n", names.join(" "))
        };
        let text = format!(
            "(set-option :produce-models true)\n(set-logic QF_NIA)\n{conditions}(check-sat)\n{wanted}"
        );
        std::fs::write(&file, text)?;
        let done = match bounded(Command::new(self.program).arg(&file), PATIENCE) {
            Ok(done) => done,
            Err(why) if why.kind() == ErrorKind::TimedOut => {
                return Ok(Answer::Open(format!("no answer after {} s", PATIENCE.as_secs())));
            }
            Err(why) => {
                let program = self.program.display();
                return Err(why).with_context(|| format!("cannot run the solver {program}"));
            }
        };
        read(&String::from_utf8_lossy(&done.stdout))
            .with_context(|| format!("the solver {}", self.program.display()))
    }
}

fn read(said: &str) -> Result<Answer> {
    let (verdict, rest) = said.trim_start().split_once('\n').unwrap_or((said.trim(), ""));
    match verdict.trim() {
        "unsat" => Ok(Answer::Nothing),
        "sat" => Ok(Answer::Found(values(rest)?)),
        "unknown" | "timeout" => Ok(Answer::Open("it does not know".into())),
        other => bail!("said something else than sat, unsat or unknown: {other}"),
    }
}

/// Reads `((x 1) (y (- 2)))`.
fn values(text: &str) -> Result<BTreeMap<String, BigInt>> {
    let spaced = text.replace('(', " ").replace(')', " ) ");
    let mut out = BTreeMap::new();
    let mut words = spaced.split_whitespace().filter(|w| *w != ")");
    while let Some(name) = words.next() {
        let word = words.next().context("a name without a value")?;
        let value: BigInt = if word == "-" {
            -words.next().context("a sign without a number")?.parse::<BigInt>()?
        } else {
            word.parse()?
        };
        out.insert(name.to_owned(), value);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::{Answer, all, number, read};

    #[test]
    fn answers_are_read() {
        assert!(matches!(read("unsat\n(error \"no model\")").unwrap(), Answer::Nothing));
        assert!(matches!(read("unknown\n").unwrap(), Answer::Open(_)));
        let Answer::Found(all) = read("sat\n((x0 5)\n (y (- 12)))\n").unwrap() else { panic!() };
        assert_eq!((all["x0"].clone(), all["y"].clone()), (5.into(), (-12).into()));
        assert!(read("segmentation fault").is_err());
    }

    #[test]
    fn numbers_have_no_sign_in_front() {
        assert_eq!(number(&(-3).into()), "(- 3)");
        assert_eq!(all("and", "true", &[]), "true");
        assert_eq!(all("and", "true", &["p".into(), "q".into()]), "(and p q)");
    }
}
