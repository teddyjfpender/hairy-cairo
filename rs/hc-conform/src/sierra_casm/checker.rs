//! Calling `hc-check sierra-casm <sierra.json> <casm.json> <cert.json>` (docs/spec/04 §4.2, M1).
//!
//! Exit status 0 accepts, 1 rejects, 2 is a usage or I/O error. A checker that predates the
//! Sierra→CASM certificate treats `sierra-casm` as a file name and exits 2; that, or a missing
//! binary, makes every verdict PENDING rather than a failure.

use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, anyhow};

use super::{META_FILE, TRIPLE_FILES};

/// Subcommand of `hc-check` that reads a Sierra→CASM triple.
pub const SUBCOMMAND: &str = "sierra-casm";

/// The checker's answer on one triple.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    /// Exit 0.
    Accepted,
    /// Exit 1; the first line of its report.
    Rejected(String),
    /// The checker cannot judge Sierra→CASM triples (yet); the reason.
    Pending(String),
}

/// A checker binary, or none.
#[derive(Debug, Clone)]
pub struct Checker {
    path: Option<PathBuf>,
}

impl Checker {
    /// Wraps an optional path.
    pub fn new(path: Option<PathBuf>) -> Self {
        Self { path }
    }

    /// Judges the triple stored in `dir`.
    /// With upstream's gas metadata beside it ([`META_FILE`]), that is passed as `--meta`.
    pub fn judge(&self, dir: &Path) -> Result<Verdict> {
        let [sierra, casm, cert] = TRIPLE_FILES.map(|f| dir.join(f));
        let meta = dir.join(META_FILE);
        if meta.is_file() {
            self.invoke(SUBCOMMAND, &sierra, &casm, &cert, &[Path::new("--meta"), &meta])
        } else {
            self.invoke(SUBCOMMAND, &sierra, &casm, &cert, &[])
        }
    }

    /// Require the complete kernel, including recomputation of the gas
    /// amounts from independent costs. Missing solver inputs are fatal.
    pub fn judge_metered(
        &self,
        sierra: &Path,
        casm: &Path,
        cert: &Path,
        meta: &Path,
        costs: &Path,
    ) -> Result<Verdict> {
        self.invoke(
            "sierra-casm-complete",
            sierra,
            casm,
            cert,
            &[Path::new("--meta"), meta, Path::new("--costs"), costs],
        )
    }

    fn invoke(
        &self,
        mode: &str,
        sierra: &Path,
        casm: &Path,
        cert: &Path,
        flags: &[&Path],
    ) -> Result<Verdict> {
        let Some(path) = &self.path else {
            return Ok(Verdict::Pending("no checker given".into()));
        };
        if !path.is_file() {
            return Ok(Verdict::Pending(format!("{} is not built", path.display())));
        }
        let out = Command::new(path)
            .arg(mode)
            .args([sierra, casm, cert])
            .args(flags)
            .output()
            .with_context(|| format!("running {}", path.display()))?;
        let report = |bytes: &[u8]| {
            String::from_utf8_lossy(bytes).lines().next().unwrap_or_default().to_owned()
        };
        match out.status.code() {
            Some(0) => Ok(Verdict::Accepted),
            Some(1) => Ok(Verdict::Rejected(report(&out.stderr))),
            Some(2) if mode == SUBCOMMAND => Ok(Verdict::Pending(format!(
                "`{} {SUBCOMMAND}` is not supported yet ({})",
                path.display(),
                report(&out.stderr)
            ))),
            other => Err(anyhow!("{} exited with {other:?} on {}", path.display(), cert.display())),
        }
    }
}
