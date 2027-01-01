//! Package the optional orchestration layer with the binary. No checkout or pip needed.
use crate::{gas::advise::explore, scratch::Scratch};
use anyhow::{Context, Result};
use std::{
    ffi::OsString,
    path::Path,
    process::{Command, ExitCode},
};

fn execute(args: &[OsString], json: bool, report: Option<&Path>) -> Result<ExitCode> {
    if let [command, root] = args
        && command == "catalog"
    {
        let payload = explore::catalog(Path::new(root))?.to_string();
        if let Some(path) = report {
            use std::io::Write;
            std::fs::File::create_new(path)?.write_all(payload.as_bytes())?;
        }
        println!("{payload}");
        return Ok(ExitCode::SUCCESS);
    }
    let scratch = Scratch::new(&std::env::temp_dir())?;
    for (name, body) in [
        ("foundry", include_str!("foundry.py")),
        ("resolution", include_str!("resolution.py")),
        ("proofs", include_str!("proofs.py")),
        ("reuse", include_str!("reuse.py")),
        ("driver", include_str!("driver.py")),
        ("discovery", include_str!("discovery.py")),
        ("measure", include_str!("measure.py")),
        ("semantics", include_str!("semantics.py")),
        ("search", include_str!("search.py")),
        ("history", include_str!("history.py")),
    ] {
        std::fs::write(scratch.path(&format!("{name}.py")), body)?;
    }
    let mut cmd = Command::new(crate::tool("HC_PYTHON", "python3"));
    if json {
        cmd.env("HC_CAMPAIGN_JSON", "1");
    }
    if let Some(path) = report {
        cmd.env("HC_CAMPAIGN_REPORT", path);
    }
    let status = cmd
        .arg("-I")
        .arg(scratch.path("driver.py"))
        .args(args)
        .env("HC", std::env::current_exe()?)
        .env("HC_ORACLE", crate::oracle())
        .env("O2_RUN", crate::tool("O2_RUN", "o2-run"))
        .status()
        .context("hc campaign requires Python 3.11 or newer")?;
    Ok(ExitCode::from(status.code().and_then(|n| u8::try_from(n).ok()).unwrap_or(2)))
}
pub(crate) fn run(args: &[OsString], json: bool, report: Option<&Path>) -> ExitCode {
    execute(args, json, report).unwrap_or_else(|e| {
        eprintln!("hc campaign: {e:#}");
        ExitCode::from(2)
    })
}
