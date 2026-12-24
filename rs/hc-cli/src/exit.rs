//! The exit codes of the commands for users. `docs/reference/conventions.md` explains them.
//!
//! The single steps, such as `hc compile`, keep the codes of their twin `hc-hs`: 0, 1 for every
//! error, and 3 for a program outside the supported subset.

/// The answer is no: not certified, above a limit, a shown difference, a failed check.
pub(crate) const FINDING: u8 = 1;
/// The command gave no answer. This is also the code for a wrong option.
pub(crate) const ERROR: u8 = 2;
/// Something was not measured, not decided or is not supported. This says neither yes nor no.
pub(crate) const UNKNOWN: u8 = 3;

/// The answer no of a command that has no report for it. It is not a fault of the command.
#[derive(Debug)]
pub(crate) struct No(String);

impl No {
    pub(crate) fn new(reason: impl Into<String>) -> anyhow::Error {
        anyhow::Error::new(Self(reason.into()))
    }

    /// Read an error of a check as the answer no, unless a file or a program could not be used.
    pub(crate) fn from_check(error: anyhow::Error) -> anyhow::Error {
        if error.chain().any(|cause| cause.is::<std::io::Error>() || cause.is::<Self>()) {
            return error;
        }
        Self::new(format!("{error:#}"))
    }
}

impl std::fmt::Display for No {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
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
    }

    #[test]
    fn a_reason_keeps_its_context_once() {
        let inner = No::new("no supported rewrite").context("optimizing a.json");
        assert_eq!(
            format!("{:#}", No::from_check(inner)),
            "optimizing a.json: no supported rewrite"
        );
    }
}
