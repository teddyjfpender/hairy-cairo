//! Differential testing over the corpus: hairy-cairo's implementations against the oracle and
//! against each other (docs/spec/09 §9.2, D-ORACLE-CASM and D-HS-RS).
//!
//! The oracle side is the pinned corpus, which `hc-conform verify` ties to the oracle byte for byte
//! in the same `make conform`. Each stage calls a documented subcommand of `hc` (Rust) and `hc-hs`
//! (Haskell):
//!
//! | Stage | Command | Must equal |
//! |-------|---------|------------|
//! | `sierra-sections` | `<bin> sierra-sections <program.sierra>` | the other implementation |
//! | `sierra-text` | `<bin> sierra-text <program.sierra.json>` (stdout) | pinned `program.sierra` |
//! | `casm` | `<bin> compile <program.sierra.json> -o <out>` | pinned `program.casm.json` |
//! | `run` | follows `casm` | pinned `run.json` |
//!
//! An implementation without a stage's subcommand (it exits 2 printing its usage, or the binary is
//! missing) is PENDING for that stage: reported, not a failure. Any other disagreement or error is
//! a failure. CASM identical to the oracle's runs identically, so `run` passes exactly when `casm`
//! does; running CASM that differs from the oracle's is not implemented yet (TODO(M3), D-EXEC).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result};

use crate::corpus::{CASM_JSON, SIERRA_JSON, SIERRA_TEXT, programs};

/// One implementation under test.
#[derive(Debug, Clone)]
pub struct Implementation {
    /// `rust` or `haskell`.
    pub name: &'static str,
    /// Its command-line binary.
    pub binary: PathBuf,
}

/// What one command did.
enum Outcome {
    Output(Vec<u8>),
    Pending(String),
    Failed(String),
}

fn invoke(binary: &Path, subcommand: &str, args: &[&Path]) -> Result<Outcome> {
    let name = binary.file_name().and_then(|n| n.to_str()).unwrap_or("?").to_owned();
    if !binary.is_file() {
        return Ok(Outcome::Pending(format!("{name} is not built")));
    }
    let out = Command::new(binary)
        .arg(subcommand)
        .args(args)
        .output()
        .with_context(|| format!("running {}", binary.display()))?;
    let stderr = String::from_utf8_lossy(&out.stderr);
    Ok(match out.status.code() {
        Some(0) => Outcome::Output(out.stdout),
        Some(2) if stderr.contains("usage") || stderr.contains("Usage") => {
            Outcome::Pending(format!("{name} has no `{subcommand}`"))
        }
        code => Outcome::Failed(format!("exit {code:?}: {}", stderr.lines().next().unwrap_or(""))),
    })
}

#[derive(Default)]
struct Tally {
    pass: usize,
    fail: usize,
    pending: BTreeMap<String, usize>,
}

impl Tally {
    /// Records an outcome compared with `expected`; true if it passed.
    fn check(&mut self, stage: &str, program: &str, outcome: Outcome, expected: &[u8]) -> bool {
        match outcome {
            Outcome::Output(bytes) if bytes == expected => {
                self.pass += 1;
                return true;
            }
            Outcome::Output(_) => self.fail(stage, program, "differs"),
            Outcome::Failed(why) => self.fail(stage, program, &why),
            Outcome::Pending(why) => *self.pending.entry(why).or_default() += 1,
        }
        false
    }

    fn fail(&mut self, stage: &str, program: &str, why: &str) {
        eprintln!("FAIL {stage} {program}: {why}");
        self.fail += 1;
    }
}

/// Runs every stage for every implementation on every corpus program. Returns the failure count.
pub fn run(
    corpus: &Path,
    rust: &Implementation,
    haskell: &Implementation,
    scratch: &Path,
) -> Result<usize> {
    let dirs = programs(corpus)?;
    let mut tallies: BTreeMap<String, Tally> = BTreeMap::new();
    std::fs::create_dir_all(scratch)?;

    for dir in &dirs {
        let program = dir.file_name().and_then(|n| n.to_str()).unwrap_or("?").to_owned();
        let sierra_text = dir.join(SIERRA_TEXT);
        let sierra_json = dir.join(SIERRA_JSON);

        let tally = tallies.entry("sierra-sections (rust = haskell)".into()).or_default();
        match (
            invoke(&rust.binary, "sierra-sections", &[&sierra_text])?,
            invoke(&haskell.binary, "sierra-sections", &[&sierra_text])?,
        ) {
            (Outcome::Output(left), right) => {
                tally.check("sierra-sections", &program, right, &left);
            }
            (other, _) => {
                tally.check("sierra-sections", &program, other, &[]);
            }
        }

        let pinned_text = std::fs::read(&sierra_text)?;
        let pinned_casm = std::fs::read(dir.join(CASM_JSON))?;
        for implementation in [rust, haskell] {
            let name = implementation.name;
            let outcome = invoke(&implementation.binary, "sierra-text", &[&sierra_json])?;
            let stage = format!("sierra-text ({name} = oracle)");
            tallies.entry(stage.clone()).or_default().check(
                &stage,
                &program,
                outcome,
                &pinned_text,
            );

            let out = scratch.join(format!("{program}.{name}.casm.json"));
            let _ = std::fs::remove_file(&out);
            let outcome = match invoke(
                &implementation.binary,
                "compile",
                &[&sierra_json, Path::new("-o"), &out],
            )? {
                Outcome::Output(_) => Outcome::Output(std::fs::read(&out).unwrap_or_default()),
                other => other,
            };
            let pending = matches!(outcome, Outcome::Pending(_));
            let stage = format!("casm ({name} = oracle)");
            let identical = tallies.entry(stage.clone()).or_default().check(
                &stage,
                &program,
                outcome,
                &pinned_casm,
            );

            let run = tallies.entry(format!("run ({name} = oracle)")).or_default();
            if identical {
                run.pass += 1;
            } else if pending {
                *run.pending.entry("waits for the casm stage".into()).or_default() += 1;
            } else {
                run.fail("run", &program, "CASM differs from the oracle's; running it is TODO(M3)");
            }
        }
    }

    let mut failures = 0;
    println!("differential over {} programs:", dirs.len());
    for (stage, tally) in &tallies {
        let pending: usize = tally.pending.values().sum();
        println!(
            "  {stage:<34} pass {:>3}  fail {:>3}  pending {:>3}",
            tally.pass, tally.fail, pending
        );
        for (why, n) in &tally.pending {
            println!("    PENDING {n}: {why}");
        }
        failures += tally.fail;
    }
    Ok(failures)
}
