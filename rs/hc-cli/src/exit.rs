//! The exit codes of the commands for users. `docs/reference/conventions.md` explains them.
//!
//! The single steps, such as `hc compile`, keep the codes of their twin `hc-hs`: 0, 1 for every
//! error, and 3 for a program outside the supported subset.

use crate::Rejected;
use crate::problem::{Code, Problem};

/// The answer is no: not certified, above a limit, a shown difference, a failed check.
pub(crate) const FINDING: u8 = 1;
/// The command gave no answer. This is also the code for a wrong option.
pub(crate) const ERROR: u8 = 2;
/// Something was not measured, not decided or is not supported. This says neither yes nor no.
pub(crate) const UNKNOWN: u8 = 3;

/// The answer no of a command that has no report for it. It is not a fault of the command.
#[derive(Debug)]
pub(crate) struct No {
    reason: String,
    pub(crate) code: Code,
    pub(crate) next: Option<String>,
}

impl No {
    pub(crate) fn because(reason: impl Into<String>) -> anyhow::Error {
        anyhow::Error::new(Self { reason: reason.into(), code: Code::Refused, next: None })
    }

    /// Read an error of a check as the answer no, unless a file, a program or an option could not
    /// be used, or a front end refuses or does not support the source. Then nothing was checked.
    pub(crate) fn from_check(error: anyhow::Error) -> anyhow::Error {
        let unusable = |p: &Problem| {
            use Code::{
                MissingFile, MissingProgram, OutputExists, Unsupported, Usage, WrongVersion,
            };
            matches!(
                p.code,
                Usage | Unsupported | MissingFile | MissingProgram | OutputExists | WrongVersion
            )
        };
        let asked = |cause: &(dyn std::error::Error + 'static)| {
            !cause.is::<std::io::Error>() && !cause.is::<Self>() && !cause.is::<Rejected>()
        };
        if error.downcast_ref::<Problem>().is_some_and(unusable) || !error.chain().all(asked) {
            return error;
        }
        let reason = format!("{error:#}");
        match error.downcast::<Problem>() {
            Ok(Problem { code, next, .. }) => Self { reason, code, next }.into(),
            Err(_) => Self::because(reason),
        }
    }
}

impl std::fmt::Display for No {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.reason)
    }
}

impl std::error::Error for No {}

#[cfg(test)]
mod tests {
    use anyhow::{Context, anyhow};

    use super::*;

    #[test]
    fn a_missing_file_is_no_answer() {
        assert!(No::from_check(anyhow!("missing or different base.sierra.json")).is::<No>());
        let gone = Err::<(), _>(std::io::Error::from(std::io::ErrorKind::NotFound));
        let gone = gone.context("cannot run hc-check (set HC_CHECK)").expect_err("gone");
        assert!(!No::from_check(gone).is::<No>());
        let wrong = Problem::new(Code::Usage, "unknown rule o3", "correct the names");
        assert!(!No::from_check(wrong.into()).is::<No>());
        let version = Problem::new(Code::WrongVersion, "it is scarb 2.18.0", "install the other");
        assert!(!No::from_check(version.into()).is::<No>());
        let unsupported = Problem::new(Code::Unsupported, "no rule for this syntax", "none");
        assert!(!No::from_check(unsupported.into()).is::<No>());
    }

    #[test]
    fn a_reason_keeps_its_context_once() {
        let inner = No::because("no supported rewrite").context("optimizing a.json");
        assert_eq!(
            format!("{:#}", No::from_check(inner)),
            "optimizing a.json: no supported rewrite"
        );
    }

    #[test]
    fn a_problem_keeps_its_code_and_its_next_step() {
        let problem = Problem::new(Code::OtherInput, "it was made with --no-gas", "add --no-gas");
        let no = No::from_check(anyhow::Error::new(problem).context("reading b"));
        let no = no.downcast_ref::<No>().expect("the answer no");
        assert_eq!((no.code, no.next.as_deref()), (Code::OtherInput, Some("add --no-gas")));
        assert_eq!(no.to_string(), "reading b: it was made with --no-gas");
    }
}
