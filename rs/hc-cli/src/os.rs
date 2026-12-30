//! Run the OS evidence tools in a trusted source checkout selected by the caller.

use anyhow::{Context, Result, ensure};
use clap::{Args, ValueEnum};
use std::path::PathBuf;
use std::process::Command;

#[derive(Debug, Clone, Copy, ValueEnum)]
enum Action {
    /// Check program identity and metadata, with optional Core upgrade checks.
    Inspect,
    /// Execute the PIE and check dispatch, slots, count cells and pointer chains.
    Replay,
    /// Also check every step in Lean, recompute builtin records and check modular batches.
    Verify,
}

#[derive(Debug, Args)]
pub(crate) struct Options {
    #[arg(value_enum)]
    action: Action,
    /// Trusted Hairy Cairo source checkout whose audit tools will be executed.
    #[arg(long)]
    repo: PathBuf,
    /// Python interpreter in the pinned cairo-lang environment.
    #[arg(long, default_value = "python3")]
    python: PathBuf,
    /// One full OS Cairo PIE. Omit only to inspect the pinned snapshot.
    pie: Option<PathBuf>,
    /// Trusted os-replay VM binary, required for replay and verify.
    #[arg(long)]
    runner: Option<PathBuf>,
    /// Restrict evidence to the exact September archives instead of the December program.
    #[arg(long, conflicts_with = "require_pinned_program")]
    historical: bool,
    /// Require the December program hash (the default).
    #[arg(long)]
    require_pinned_program: bool,
    #[command(flatten)]
    checks: Checks,
    /// Archive endpoint to recheck the Core getters. Repeat for independent providers.
    #[arg(long)]
    eth: Vec<String>,
    /// Also compare finalized Core getters, requires --eth.
    #[arg(long)]
    finalized: bool,
    /// Mainnet RPC for both boundary roots and hashes.
    #[arg(long)]
    starknet: Option<String>,
    /// Create a new JSON evidence file. Existing files are never replaced.
    #[arg(long)]
    report: Option<PathBuf>,
}

#[derive(Debug, Args)]
struct Checks {
    /// Explicitly request all six pointer checks, always enabled for replay and verify.
    #[arg(long)]
    check_assumptions: bool,
    /// Check all transitions in Lean during replay. Always enabled for verify.
    #[arg(long)]
    lean: bool,
    /// Reject even a single absent output lane during verify.
    #[arg(long)]
    require_complete: bool,
}

pub(crate) fn run(o: &Options) -> Result<()> {
    let script = o
        .repo
        .join("tools/os_evidence.py")
        .canonicalize()
        .context("locating tools/os_evidence.py in --repo")?;
    let mut cmd = Command::new(&o.python);
    cmd.arg("-I").arg(script).arg(match o.action {
        Action::Inspect => "inspect",
        Action::Replay => "replay",
        Action::Verify => "verify",
    });
    for (flag, enabled) in [
        ("--historical", o.historical),
        ("--require-pinned-program", o.require_pinned_program),
        ("--check-assumptions", o.checks.check_assumptions),
        ("--lean", o.checks.lean),
        ("--require-complete", o.checks.require_complete),
        ("--finalized", o.finalized),
    ] {
        if enabled {
            cmd.arg(flag);
        }
    }
    if let Some(path) = &o.runner {
        cmd.arg("--runner").arg(path);
    }
    if let Some(path) = &o.report {
        cmd.arg("--report").arg(path);
    }
    if let Some(url) = &o.starknet {
        cmd.arg("--starknet").arg(url);
    }
    for url in &o.eth {
        cmd.arg("--eth").arg(url);
    }
    if let Some(path) = &o.pie {
        cmd.arg("--").arg(path);
    }
    let status = cmd.status().context("running OS evidence checks")?;
    ensure!(status.success(), "OS evidence checks failed ({status})");
    Ok(())
}
