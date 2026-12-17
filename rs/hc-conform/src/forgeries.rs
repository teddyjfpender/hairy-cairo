//! Forgery rejection for the M0 precursor certificate (docs/spec/04 §4.7): the checker must
//! reject every forged `casm-encoding` envelope.
//!
//! Hand-written forgeries live in `conformance/forgeries/{encoding,envelope}/*.json`. Mutants are generated
//! here from genuine certificates; each mutation targets a forgery class the current checker is
//! meant to catch (see `conformance/forgeries/README.md`). Mutations that could produce another
//! *valid* certificate are deliberately not generated until the checker's claims cover them.

use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, anyhow};
use serde_json::Value;

/// Exit status of `hc-check` for a rejected certificate.
const REJECTED: i32 = 1;

fn check(checker: &Path, certificate: &Path) -> Result<i32> {
    let status = Command::new(checker)
        .arg(certificate)
        .output()
        .with_context(|| format!("running {}", checker.display()))?
        .status;
    status.code().ok_or_else(|| anyhow!("checker killed on {}", certificate.display()))
}

fn json_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    for entry in std::fs::read_dir(dir).with_context(|| format!("reading {}", dir.display()))? {
        let path = entry?.path();
        if path.is_dir() {
            json_files(&path, out)?;
        } else if path.extension().is_some_and(|e| e == "json") {
            out.push(path);
        }
    }
    Ok(())
}

/// One mutation: a name and a rewrite of the first instruction entry.
type Mutation = (&'static str, fn(&mut Value));

fn word_of(entry: &Value) -> u128 {
    entry["word"].as_str().and_then(|w| w.parse().ok()).unwrap_or(0)
}

const MUTATIONS: [Mutation; 5] = [
    ("two-op1-sources", |e| {
        let w = word_of(e) | (0b11 << (48 + 2));
        e["word"] = Value::String(w.to_string());
    }),
    ("res-on-jnz", |e| {
        let w = (word_of(e) & !(0b111 << (48 + 7))) | (1 << (48 + 9)) | (1 << (48 + 5));
        e["word"] = Value::String(w.to_string());
    }),
    ("size-lie", |e| {
        let size = e["size"].as_u64().unwrap_or(1);
        e["size"] = Value::from(3 - size);
    }),
    ("too-wide", |e| {
        let w = word_of(e) | (1 << 66);
        e["word"] = Value::String(w.to_string());
    }),
    ("not-a-number", |e| e["word"] = Value::String("0x10".into())),
];

/// Returns the number of forgeries the checker failed to reject.
pub fn run(
    forgeries: &[PathBuf],
    genuine: &[PathBuf],
    checker: &Path,
    scratch: &Path,
) -> Result<usize> {
    let mut failures = 0;
    let mut cases = Vec::new();
    for dir in forgeries {
        json_files(dir, &mut cases)?;
    }
    std::fs::create_dir_all(scratch)?;
    for certificate in genuine {
        if check(checker, certificate)? != 0 {
            eprintln!("genuine certificate rejected: {}", certificate.display());
            failures += 1;
            continue;
        }
        let original: Value = serde_json::from_str(&std::fs::read_to_string(certificate)?)?;
        let stem = certificate.file_stem().and_then(|s| s.to_str()).unwrap_or("cert");
        for (name, mutate) in MUTATIONS {
            let mut mutant = original.clone();
            if let Some(first) = mutant.pointer_mut("/body/instructions/0") {
                mutate(first);
            }
            let path = scratch.join(format!("{stem}.{name}.json"));
            std::fs::write(&path, serde_json::to_string(&mutant)?)?;
            cases.push(path);
        }
    }
    cases.sort();
    for case in &cases {
        let code = check(checker, case)?;
        if code != REJECTED {
            eprintln!("NOT REJECTED (exit {code}): {}", case.display());
            failures += 1;
        }
    }
    println!(
        "casm-encoding forgeries: {} forgeries, {} genuine, {failures} failure(s)",
        cases.len(),
        genuine.len()
    );
    Ok(failures)
}
