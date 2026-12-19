//! Differential testing over the corpus: hairy-cairo's implementations against the oracle and
//! against each other, and their certificates through the checker (docs/spec/09 §9.2,
//! D-ORACLE-CASM and D-HS-RS).
//!
//! The oracle side is the pinned corpus, which `hc-conform verify` ties to the oracle byte for byte
//! in the same `make conform`. Each stage calls a documented subcommand of `hc` (Rust) and `hc-hs`
//! (Haskell):
//!
//! | Stage | Command | Must equal |
//! |-------|---------|------------|
//! | `sierra-sections` | `<bin> sierra-sections <program.sierra>` | the other implementation |
//! | `sierra-text` | `<bin> sierra-text <program.sierra.json>` (stdout) | pinned `program.sierra` |
//! | `casm` | `<bin> compile <program.sierra.json> -o <out> --cert-v1 <cert> --claims registry --target-cairo VERSION` | pinned `program.casm.json`, every field but `producer` |
//! | Sierra text input | compile-sierra <program.sierra> with certificate | same CASM and certificate as JSON input |
//! | `certificate` | the `<cert>` that `compile` wrote | the oracle's v1 certificate, byte for byte |
//! | `checked` | `hc-check sierra-casm-complete <pinned sierra> <out> <cert> --meta <oracle> --costs <oracle>` | exit 0 |
//! | `run` | follows `casm` | pinned `run.json` |
//! | `casm (rust = haskell)` | the two `compile` outputs | each other (D-HS-RS), every field but `producer` |
//! | `certificate (rust = haskell)` | the two `<cert>`s | each other, byte for byte |
//!
//! The pairwise stages also require both implementations to agree on accepting or declining a
//! program (08 §8.2 item 4): one compiling what the other declines is a failure.
//!
//! An implementation without a stage's subcommand (it exits 2 printing its usage, or the binary is
//! missing) is PENDING for that stage. One that declines a program because it lies outside the
//! subset it implements (exit 3) is UNSUPPORTED for it. Both are reported, never failures; any
//! other disagreement or error is a failure. CASM identical to the oracle's runs identically, so
//! `run` passes exactly when `casm` does; running CASM that differs from the oracle's is not
//! implemented yet (TODO(M3), D-EXEC).
//!
//! **Coverage floor.** Pending and unsupported are not failures, so on their own nothing stops an
//! implementation from regressing to declining everything (review2 finding 6). With `--expect`
//! (`conformance/expected-support.json`: per implementation, the programs it must compile), a
//! listed program that fails the Sierra text checks or does not pass `casm`, `certificate` and `checked` is a failure. A program
//! that passes and is not listed is reported (`NEW`) so the list can be raised; it never fails.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result};
use hc_oracle::{certificate, sierra};
use serde_json::Value;

use crate::corpus::{CASM_JSON, SIERRA_JSON, SIERRA_TEXT, programs};
use crate::sierra_casm::checker::{Checker, Verdict};

/// Exit status with which an implementation declines a program outside its subset.
const EXIT_UNSUPPORTED: i32 = 3;

/// One implementation under test.
#[derive(Debug, Clone)]
pub struct Implementation {
    /// `rust` or `haskell`.
    pub name: &'static str,
    /// Its command-line binary.
    pub binary: PathBuf,
}

/// What one command did.
#[derive(Debug, Clone)]
enum Outcome {
    Output(Vec<u8>),
    Pending(String),
    Unsupported(String),
    Failed(String),
}

impl Outcome {
    /// The same outcome with the output replaced, for stages that follow a successful compile.
    fn then(&self, output: impl FnOnce() -> Result<Self>) -> Result<Self> {
        match self {
            Self::Output(_) => output(),
            other => Ok(other.clone()),
        }
    }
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
    let first_line = stderr.lines().next().unwrap_or("").to_owned();
    Ok(match out.status.code() {
        Some(0) => Outcome::Output(out.stdout),
        Some(2) if stderr.contains("usage") || stderr.contains("Usage") => {
            Outcome::Pending(format!("{name} has no `{subcommand}`"))
        }
        Some(EXIT_UNSUPPORTED) => Outcome::Unsupported(first_line),
        code => Outcome::Failed(format!("exit {code:?}: {first_line}")),
    })
}

/// A CASM artifact with its `producer` removed: the field that names who wrote it is the one
/// field allowed to differ.
fn without_producer(bytes: &[u8]) -> Option<Value> {
    let mut value: Value = serde_json::from_slice(bytes).ok()?;
    value.as_object_mut()?.remove("producer");
    Some(value)
}

#[derive(Default)]
struct Tally {
    pass: usize,
    fail: usize,
    pending: BTreeMap<String, usize>,
    /// Declined programs, by reason (without the declaration's debug name).
    unsupported: BTreeMap<String, usize>,
}

impl Tally {
    /// Records an outcome judged by `same`; true if it passed.
    fn judge(
        &mut self,
        stage: &str,
        program: &str,
        outcome: Outcome,
        same: impl FnOnce(&[u8]) -> bool,
    ) -> bool {
        match outcome {
            Outcome::Output(bytes) if same(&bytes) => {
                self.pass += 1;
                return true;
            }
            Outcome::Output(_) => self.fail(stage, program, "differs"),
            Outcome::Failed(why) => self.fail(stage, program, &why),
            Outcome::Pending(why) => *self.pending.entry(why).or_default() += 1,
            Outcome::Unsupported(why) => {
                let reason = why.split(" (first declared").next().unwrap_or(&why).to_owned();
                *self.unsupported.entry(reason).or_default() += 1;
            }
        }
        false
    }

    /// Records a byte comparison with `expected`.
    fn check(&mut self, stage: &str, program: &str, outcome: Outcome, expected: &[u8]) -> bool {
        self.judge(stage, program, outcome, |bytes| bytes == expected)
    }

    fn fail(&mut self, stage: &str, program: &str, why: &str) {
        eprintln!("FAIL {stage} {program}: {why}");
        self.fail += 1;
    }
}

/// Derive the reference claims and solver inputs once per program. Gas
/// metadata and costs must come from the linked, versioned oracle, never
/// from either producer under test.
fn reference(sierra: &Path, meta: &Path, costs: &Path) -> Result<Vec<u8>> {
    let text = std::fs::read_to_string(sierra)?;
    let program = sierra::from_json_str(&text)?;
    let cert = certificate::v1::sierra_casm_with(&program, certificate::v1::Claims::Registry)?;
    let amounts = certificate::gas_meta(&program, text.as_bytes())?;
    let prices = hc_oracle::gas_costs::gas_costs(&program, text.as_bytes())?;
    std::fs::write(meta, hc_core::to_canonical(&amounts)? + "\n")?;
    std::fs::write(costs, hc_core::to_canonical(&prices)? + "\n")?;
    Ok((hc_core::to_canonical(&cert)? + "\n").into_bytes())
}

/// The coverage floor: per implementation name, the programs it must compile (`--expect`).
pub type Expected = BTreeMap<String, BTreeSet<String>>;

/// Reads `conformance/expected-support.json`: `{"<implementation>": ["<program>", ...], ...}`.
pub fn read_expected(path: &Path) -> Result<Expected> {
    let text =
        std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    let value: Value = serde_json::from_str(&text)?;
    let object = value.as_object().context("expected-support: not a JSON object")?;
    let mut expected = Expected::new();
    for (name, programs) in object {
        if name.starts_with('_') {
            continue;
        }
        let list = programs.as_array().with_context(|| format!("expected-support: {name}"))?;
        let set = list
            .iter()
            .map(|p| p.as_str().map(str::to_owned).context("expected-support: program name"))
            .collect::<Result<BTreeSet<_>>>()?;
        expected.insert(name.clone(), set);
    }
    Ok(expected)
}

/// Fails every program of the floor an implementation no longer compiles; reports new ones.
fn floor(expected: &Expected, supported: &BTreeMap<&'static str, BTreeSet<String>>) -> usize {
    let mut failures = 0;
    for (name, want) in expected {
        let empty = BTreeSet::new();
        let got = supported.get(name.as_str()).unwrap_or(&empty);
        for program in want.difference(got) {
            eprintln!(
                "FAIL coverage ({name}) {program}: listed in the expected-support floor, but no \
                 longer round-trips Sierra or compiles both inputs with an equal, accepted certificate"
            );
            failures += 1;
        }
        let new: Vec<_> = got.difference(want).collect();
        println!(
            "  coverage floor ({name}): {} / {} listed programs pass, {} not listed{}",
            want.intersection(got).count(),
            want.len(),
            new.len(),
            if new.is_empty() {
                String::new()
            } else {
                format!(" (NEW, raise the floor: {new:?})")
            }
        );
    }
    failures
}

/// Use the exact same producer options regardless of input encoding.
fn compile_registry(
    binary: &Path,
    mode: &str,
    source: &Path,
    out: &Path,
    cert: &Path,
) -> Result<Outcome> {
    invoke(
        binary,
        mode,
        &[
            source,
            Path::new("-o"),
            out,
            Path::new("--cert-v1"),
            cert,
            Path::new("--claims"),
            Path::new("registry"),
            Path::new("--target-cairo"),
            Path::new(hc_oracle::UPSTREAM_VERSION),
        ],
    )
}

fn compare_text_input(
    tallies: &mut BTreeMap<String, Tally>,
    implementation: &Implementation,
    scratch: &Path,
    program: &str,
    sierra_text: &Path,
    (compiled, out, cert): (&Outcome, &Path, &Path),
) -> Result<bool> {
    let name = implementation.name;
    // A text parse must reproduce every instruction, hint and claim. Comparing
    // the artifacts to the JSON route also catches nondeterminism in the writer.
    let text_out = scratch.join(format!("{program}.{name}.text.casm.json"));
    let text_cert = scratch.join(format!("{program}.{name}.text.cert.json"));
    for stale in [&text_out, &text_cert] {
        let _ = std::fs::remove_file(stale);
    }
    let text_compile = compile_registry(
        &implementation.binary,
        "compile-sierra",
        sierra_text,
        &text_out,
        &text_cert,
    )?;
    let stage = format!("compile-sierra ({name} text = JSON)");
    let compared = text_compile.then(|| {
        if !matches!(compiled, Outcome::Output(_))
            || std::fs::read(&text_out)? != std::fs::read(out)?
        {
            return Ok(Outcome::Failed("CASM differs".into()));
        }
        if std::fs::read(&text_cert)? != std::fs::read(cert)? {
            return Ok(Outcome::Failed("certificate differs".into()));
        }
        Ok(Outcome::Output(Vec::new()))
    })?;
    Ok(tallies.entry(stage.clone()).or_default().check(&stage, program, compared, &[]))
}

fn compare_sections(
    tallies: &mut BTreeMap<String, Tally>,
    implementations: &[Implementation],
    program: &str,
    sierra_text: &Path,
) -> Result<()> {
    if let [first, second] = implementations {
        let stage = format!("sierra-sections ({} = {})", first.name, second.name);
        let tally = tallies.entry(stage.clone()).or_default();
        match invoke(&first.binary, "sierra-sections", &[sierra_text])? {
            Outcome::Output(left) => {
                let right = invoke(&second.binary, "sierra-sections", &[sierra_text])?;
                tally.check(&stage, program, right, &left);
            }
            other => {
                tally.check(&stage, program, other, &[]);
            }
        }
    }

    Ok(())
}

/// Runs every stage for every implementation on every corpus program. Returns the failure count.
pub fn run(
    corpus: &Path,
    implementations: &[Implementation],
    checker: &Checker,
    scratch: &Path,
    expected: Option<&Expected>,
) -> Result<usize> {
    let dirs = programs(corpus)?;
    let mut tallies: BTreeMap<String, Tally> = BTreeMap::new();
    let mut supported: BTreeMap<&'static str, BTreeSet<String>> = BTreeMap::new();
    std::fs::create_dir_all(scratch)?;

    for dir in &dirs {
        let program = dir.file_name().and_then(|n| n.to_str()).unwrap_or("?").to_owned();
        let sierra_text = dir.join(SIERRA_TEXT);
        let sierra_json = dir.join(SIERRA_JSON);

        compare_sections(&mut tallies, implementations, &program, &sierra_text)?;
        let mut compiled_by: Vec<(&'static str, Outcome, PathBuf, PathBuf)> = Vec::new();
        let pinned_text = std::fs::read(&sierra_text)?;
        let pinned_casm = without_producer(&std::fs::read(dir.join(CASM_JSON))?)
            .with_context(|| format!("{program}: pinned CASM is not a JSON object"))?;
        let meta = scratch.join(format!("{program}.meta.json"));
        let costs = scratch.join(format!("{program}.costs.json"));
        let expected_cert = reference(&sierra_json, &meta, &costs)
            .with_context(|| format!("{program}: producing reference claims and gas inputs"))?;
        for implementation in implementations {
            let name = implementation.name;
            let stage = format!("sierra-text ({name} = oracle)");
            let outcome = invoke(&implementation.binary, "sierra-text", &[&sierra_json])?;
            let printed = tallies.entry(stage.clone()).or_default().check(
                &stage,
                &program,
                outcome,
                &pinned_text,
            );

            let out = scratch.join(format!("{program}.{name}.casm.json"));
            let cert = scratch.join(format!("{program}.{name}.cert.json"));
            for stale in [&out, &cert] {
                let _ = std::fs::remove_file(stale);
            }
            let compiled =
                compile_registry(&implementation.binary, "compile", &sierra_json, &out, &cert)?;

            let stage = format!("casm ({name} = oracle)");
            let casm = compiled.then(|| Ok(Outcome::Output(std::fs::read(&out)?)))?;
            let identical =
                tallies.entry(stage.clone()).or_default().judge(&stage, &program, casm, |bytes| {
                    without_producer(bytes).as_ref() == Some(&pinned_casm)
                });

            let run = tallies.entry(format!("run ({name} = oracle)")).or_default();
            match &compiled {
                _ if identical => run.pass += 1,
                Outcome::Pending(_) => {
                    *run.pending.entry("waits for the casm stage".into()).or_default() += 1;
                }
                Outcome::Unsupported(why) => {
                    run.judge("run", &program, Outcome::Unsupported(why.clone()), |_| false);
                }
                _ => run.fail(
                    "run",
                    &program,
                    "CASM differs from the oracle's; running it is TODO(M3)",
                ),
            }

            let stage = format!("certificate ({name} = oracle)");
            let written = compiled.then(|| Ok(Outcome::Output(std::fs::read(&cert)?)))?;
            let cert_equal = tallies.entry(stage.clone()).or_default().check(
                &stage,
                &program,
                written,
                &expected_cert,
            );

            let stage = format!("checked ({name}, hc-check sierra-casm-complete)");
            let verdict = compiled.then(|| {
                Ok(match checker.judge_metered(&sierra_json, &out, &cert, &meta, &costs)? {
                    Verdict::Accepted => Outcome::Output(Vec::new()),
                    Verdict::Rejected(why) => Outcome::Failed(format!("rejected: {why}")),
                    Verdict::Pending(why) => Outcome::Pending(why),
                })
            })?;
            let accepted =
                tallies.entry(stage.clone()).or_default().check(&stage, &program, verdict, &[]);
            let parsed = compare_text_input(
                &mut tallies,
                implementation,
                scratch,
                &program,
                &sierra_text,
                (&compiled, &out, &cert),
            )?;
            if printed && parsed && identical && cert_equal && accepted {
                supported.entry(name).or_default().insert(program.clone());
            }
            compiled_by.push((name, compiled, out, cert));
        }
        if let [first, second] = compiled_by.as_slice() {
            pairwise(&mut tallies, &program, first, second)?;
        }
    }

    println!("differential over {} programs:", dirs.len());
    let failures = report(&tallies);
    Ok(failures + expected.map_or(0, |e| floor(e, &supported)))
}

/// D-HS-RS: the two implementations' CASM and certificates against each other, and their
/// agreement on which programs lie inside the subset.
fn pairwise(
    tallies: &mut BTreeMap<String, Tally>,
    program: &str,
    first: &(&'static str, Outcome, PathBuf, PathBuf),
    second: &(&'static str, Outcome, PathBuf, PathBuf),
) -> Result<()> {
    let (a, b) = (first.0, second.0);
    let casm_stage = format!("casm ({a} = {b})");
    let cert_stage = format!("certificate ({a} = {b})");
    match (&first.1, &second.1) {
        (Outcome::Output(_), Outcome::Output(_)) => {
            let left = without_producer(&std::fs::read(&first.2)?);
            let right = std::fs::read(&second.2)?;
            tallies.entry(casm_stage.clone()).or_default().judge(
                &casm_stage,
                program,
                Outcome::Output(right),
                |bytes| left.is_some() && without_producer(bytes) == left,
            );
            let left = std::fs::read(&first.3)?;
            let right = std::fs::read(&second.3)?;
            tallies.entry(cert_stage.clone()).or_default().check(
                &cert_stage,
                program,
                Outcome::Output(right),
                &left,
            );
        }
        // The first implementation (Rust, the port) declines what the second (Haskell, the
        // reference) compiles: the port lags the reference. Pending, not a pass and not a
        // failure; the per-implementation stages against the oracle already count it as
        // unsupported. The reverse (the port compiles what the reference declines) stays a
        // failure: the port must not widen the subset on its own.
        (Outcome::Unsupported(why), Outcome::Output(_)) => {
            for stage in [&casm_stage, &cert_stage] {
                *tallies
                    .entry(stage.clone())
                    .or_default()
                    .pending
                    .entry(format!("{a} lags {b}: {why}"))
                    .or_default() += 1;
            }
        }
        (Outcome::Output(_), Outcome::Unsupported(_)) => {
            for stage in [&casm_stage, &cert_stage] {
                tallies.entry(stage.clone()).or_default().fail(
                    stage,
                    program,
                    "the first implementation compiles what the second (reference) declines",
                );
            }
        }
        (Outcome::Unsupported(why), _) | (_, Outcome::Unsupported(why)) => {
            for stage in [&casm_stage, &cert_stage] {
                tallies.entry(stage.clone()).or_default().judge(
                    stage,
                    program,
                    Outcome::Unsupported(why.clone()),
                    |_| false,
                );
            }
        }
        (Outcome::Pending(why), _) | (_, Outcome::Pending(why)) => {
            for stage in [&casm_stage, &cert_stage] {
                *tallies
                    .entry(stage.clone())
                    .or_default()
                    .pending
                    .entry(why.clone())
                    .or_default() += 1;
            }
        }
        _ => {
            for stage in [&casm_stage, &cert_stage] {
                *tallies
                    .entry(stage.clone())
                    .or_default()
                    .pending
                    .entry("an implementation failed (reported above)".into())
                    .or_default() += 1;
            }
        }
    }
    Ok(())
}

/// Prints every stage's tally; returns the failure count.
fn report(tallies: &BTreeMap<String, Tally>) -> usize {
    let mut failures = 0;
    for (stage, tally) in tallies {
        let pending: usize = tally.pending.values().sum();
        let unsupported: usize = tally.unsupported.values().sum();
        println!(
            "  {stage:<40} pass {:>3}  fail {:>3}  unsupported {:>3}  pending {:>3}",
            tally.pass, tally.fail, unsupported, pending
        );
        for (why, n) in &tally.pending {
            println!("    PENDING {n}: {why}");
        }
        if stage.starts_with("casm") {
            for (why, n) in &tally.unsupported {
                println!("    UNSUPPORTED {n}: {why}");
            }
        }
        failures += tally.fail;
    }
    failures
}

#[cfg(test)]
mod tests {
    use super::without_producer;

    #[test]
    fn only_the_producer_may_differ() {
        let a = br#"{"producer":"a","bytecode":["1"]}"#;
        let b = br#"{"bytecode":["1"],"producer":"b"}"#;
        let c = br#"{"bytecode":["2"],"producer":"a"}"#;
        assert_eq!(without_producer(a), without_producer(b));
        assert_ne!(without_producer(a), without_producer(c));
        assert_eq!(without_producer(b"[]"), None);
    }
}
