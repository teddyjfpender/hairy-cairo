//! Differential testing: two implementations, byte-identical output.

use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, anyhow};

use crate::corpus::{SIERRA_TEXT, programs};

fn output(command: &[String], arg: &Path) -> Result<Vec<u8>> {
    let (program, args) = command.split_first().ok_or_else(|| anyhow!("empty command"))?;
    let out = Command::new(program)
        .args(args)
        .arg(arg)
        .output()
        .with_context(|| format!("running {program}"))?;
    if !out.status.success() {
        return Err(anyhow!(
            "{program} failed on {}: {}",
            arg.display(),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(out.stdout)
}

/// Runs both commands on every corpus Sierra text file. Returns the number of disagreements.
pub fn run(corpus: &Path, rust: &[String], haskell: &[String]) -> Result<usize> {
    let mut failures = 0;
    for dir in programs(corpus)? {
        let sierra = dir.join(SIERRA_TEXT);
        let (left, right) = (output(rust, &sierra)?, output(haskell, &sierra)?);
        if left == right {
            println!("agree {}", sierra.display());
        } else {
            eprintln!(
                "disagree {}:\n  rust:    {}  haskell: {}",
                sierra.display(),
                String::from_utf8_lossy(&left),
                String::from_utf8_lossy(&right)
            );
            failures += 1;
        }
    }
    Ok(failures)
}
