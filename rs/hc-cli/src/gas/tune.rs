//! Workload-guided Sierra search. Rebuild every candidate from the original,
//! then compare the exact verified class with the same Foundry baseline.
use anyhow::{Context, Result, ensure};
use hc_core::sha256_hex;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use super::project::{Filter, Key, Project};
use super::{Verdict, prices::Prices, replaced};
use crate::{class, exit, oracle, problem, process};

#[derive(Debug, clap::Args)]
pub(crate) struct Options {
    /// Original Starknet Sierra class.
    original: PathBuf,
    /// Trusted Foundry package. Run its tests and save traces.
    package: PathBuf,
    /// Optimize this Contract.function. All measured calls must avoid regressions.
    #[arg(long, value_name = "NAME")]
    entry: String,
    /// New directory outside the package for bundles, classes and selection.json.
    #[arg(short, long, value_name = "DIR")]
    out: PathBuf,
    /// Ordered trial groups. Use commas to try rules together. Repeat for more trials.
    #[arg(long, value_name = "RULES")]
    trial: Vec<String>,
    /// Minimum mean gas saving against the original.
    #[arg(long = "min-mean-saving", value_name = "GAS", default_value_t = 1)]
    min_saving: u64,
    /// Reject candidates above this many Sierra program felts.
    #[arg(long, value_name = "COUNT")]
    max_felts: Option<usize>,
    /// Require exactly this many calls to the target.
    #[arg(long, value_name = "COUNT")]
    calls: Option<u64>,
    /// Only tests whose name contains this text. With `--run`, Foundry runs no others.
    #[arg(long, value_name = "TEXT")]
    test: Option<String>,
    /// Print the full report as JSON.
    #[arg(long)]
    json: bool,
    /// Also write the JSON report to a file.
    #[arg(long, value_name = "FILE")]
    report: Option<PathBuf>,
}

type Costs = BTreeMap<Key, u64>;

fn costs(project: &Project, prices: &Prices) -> Result<Costs> {
    let calls = project.calls(prices)?;
    ensure!(
        project.fuzzed.is_empty() && project.verdict(&calls) == Verdict::Complete,
        "need complete deterministic traces and passing tests"
    );
    let mut out = Costs::new();
    for call in calls {
        ensure!(call.failed == Some(false), "a traced call failed in {}", call.key.test);
        ensure!(out.insert(call.key, u64::try_from(call.total)?).is_none(), "duplicate call");
    }
    Ok(out)
}

#[derive(PartialOrd, Ord, PartialEq, Eq, Copy, Clone, Debug)]
struct Score {
    total: u64,
    worst: u64,
    felts: usize,
}

fn score(costs: &Costs, entry: &str, felts: usize) -> Result<(Score, u64)> {
    let mut score = Score { total: 0, worst: 0, felts };
    let mut count = 0;
    for (key, &gas) in costs {
        if key.entry() == entry {
            count += 1;
            score.total = score.total.checked_add(gas).context("gas total overflow")?;
            score.worst = score.worst.max(gas);
        }
    }
    ensure!(count > 0, "no calls to {entry}");
    Ok((score, count))
}

fn compare(old: &Costs, new: &Costs) -> Result<(bool, Vec<Value>)> {
    ensure!(old.keys().eq(new.keys()), "test, entry point or call count changed");
    let mut regression = false;
    let mut pairs = Vec::new();
    for (key, &before) in old {
        let after = new[key];
        regression |= after > before;
        pairs.push(json!({"test":key.test,"entry":key.entry(),"number":key.number,"old":before,"new":after}));
    }
    Ok((regression, pairs))
}

fn length(doc: &Value) -> Result<usize> {
    Ok(doc["sierra_program"].as_array().context("missing Sierra program")?.len())
}

fn check_source(project: &Project, contract: &str, original: &Value) -> Result<()> {
    let mut matched = false;
    for (name, path) in project.used() {
        if name == contract {
            let (_, built) = class::load(path)?;
            for field in ["sierra_program", "contract_class_version", "entry_points_by_type", "abi"]
            {
                ensure!(
                    built[field] == original[field],
                    "Foundry baseline differs from original at {field}"
                );
            }
            matched = true;
        }
    }
    ensure!(matched, "no traced class for {contract}");
    Ok(())
}

pub(super) fn build(
    original: &Path,
    folder: &Path,
    rules: Option<&str>,
    entries: usize,
) -> Result<(PathBuf, String, usize)> {
    fs::create_dir(folder)?;
    let bundle = folder.join("bundle");
    let file = folder.join("candidate.contract_class.json");
    let hc = std::env::current_exe()?;
    let mut flags = vec!["--contract"];
    if let Some(rules) = rules {
        flags.extend(["--rules", rules]);
    }
    process::tool(
        Command::new(&hc).arg("optimize").arg(original).args(&flags).arg("-o").arg(&bundle),
        "hc optimize",
    )?;
    process::tool(
        Command::new(oracle())
            .arg("class-repack")
            .arg(original)
            .arg(bundle.join("program.sierra.json"))
            .args(["--pass-gas", "--compute", "-o"])
            .arg(&file),
        "class-repack",
    )?;
    let receipt = folder.join("verify.json");
    process::tool(
        Command::new(hc)
            .arg("verify")
            .arg(&bundle)
            .arg("--against")
            .arg(original)
            .args(&flags)
            .arg("--class")
            .arg(&file)
            .arg("--report")
            .arg(&receipt),
        "hc verify",
    )?;
    let verified: Value = serde_json::from_slice(&fs::read(receipt)?)?;
    let (bytes, doc) = class::load(&file)?;
    let digest = sha256_hex(&bytes);
    ensure!(
        entries > 0
            && verified["never_dearer"]["entries"] == json!((0..entries).collect::<Vec<_>>())
            && verified["not_compared"].is_null()
            && verified["class"]["file_sha256"] == digest,
        "missing entry point comparison or class digest mismatch"
    );
    Ok((file, digest, length(&doc)?))
}

fn search(o: &Options) -> Result<Value> {
    let (contract, func) = o.entry.split_once('.').context("expected Contract.function")?;
    ensure!(
        [func, contract]
            .iter()
            .all(|name| !name.is_empty()
                && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')),
        "expected Contract.function"
    );
    let original = o.original.canonicalize()?;
    let (bytes, doc) = class::load(&original)?;
    let entries = class::points(&doc)?.len();
    let package = o.package.canonicalize()?;
    let parent = o
        .out
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
        .canonicalize()?;
    ensure!(!parent.starts_with(&package), "choose an output directory outside the package");
    fs::create_dir(&o.out)?;
    let out = o.out.canonicalize()?;
    let filter = Filter {
        run: true,
        test: o.test.clone(),
        replaced: vec![contract.to_owned()],
        ..Filter::default()
    };
    let baseline = Project::read(&package, &filter)?;
    check_source(&baseline, contract, &doc)?;
    let prices = baseline.prices.first().context("no gas price table")?;
    let old = costs(&baseline, prices)?;
    let (initial, count) = score(&old, &o.entry, length(&doc)?)?;
    if let Some(expected) = o.calls {
        ensure!(count == expected, "expected {expected} calls to {}, found {count}", o.entry);
    }
    let mut best = initial;
    let mut selected = original.clone();
    let mut hash = sha256_hex(&bytes);
    let mut kept = Vec::<String>::new();
    let mut history = Vec::new();
    let defaults = ["share".to_owned(), "joins".to_owned(), "inline".to_owned()];
    let trials = if o.trial.is_empty() { &defaults[..] } else { &o.trial };
    for (index, group) in trials.iter().enumerate() {
        let mut rules = kept.clone();
        rules.extend(group.split(',').map(str::to_owned));
        ensure!(
            rules.iter().collect::<BTreeSet<_>>().len() == rules.len(),
            "duplicate rule in trial"
        );
        let folder = out.join(index.to_string());
        let (file, digest, felts) = build(&original, &folder, Some(&rules.join(",")), entries)?;
        ensure!(fs::read(&original)? == bytes, "original changed during search");
        if o.max_felts.is_some_and(|max| felts > max) {
            history
                .push(json!({"rules":rules,"felts":felts,"reason":"size limit","accepted":false}));
            continue;
        }
        let replacement = replaced::Class { contract: contract.to_owned(), file: file.clone() };
        let run = replaced::Run::new(&baseline, &filter, &[replacement])?;
        ensure!(
            run.project.tests == baseline.tests
                && run.project.profiles() == baseline.profiles()
                && run.project.prices.iter().any(|p| p.starknet == prices.starknet),
            "test count, profile or pricing changed"
        );
        ensure!(sha256_hex(&fs::read(&file)?) == digest, "candidate changed");
        let new = costs(&run.project, prices)?;
        let (regressed, pairs) = compare(&old, &new)?;
        let (next, _) = score(&new, &o.entry, felts)?;
        let accepted =
            !regressed && next < best && (initial.total - next.total) / count >= o.min_saving;
        history.push(json!({
            "rules": rules, "accepted": accepted, "regression": regressed,
            "calls": pairs, "felts": felts, "sha256": digest,
            "total": next.total, "worst": next.worst
        }));
        if accepted {
            kept = rules;
            best = next;
            selected = file;
            hash = digest;
        }
    }
    ensure!(
        fs::read(&original)? == bytes && sha256_hex(&fs::read(&selected)?) == hash,
        "input or selection changed"
    );
    let result = json!({
        "format": "hc-tune/v1", "basis": "measured", "exit_code": 0, "entry": o.entry, "count": count,
        "original_sha256": sha256_hex(&bytes), "original_total": initial.total,
        "original_worst": initial.worst, "original_felts": initial.felts,
        "starknet": prices.starknet, "profiles": baseline.profiles(),
        "min_saving": o.min_saving, "max_felts": o.max_felts,
        "trials": history, "selected_rules": kept, "selected": selected,
        "selected_sha256": hash, "total": best.total, "worst": best.worst, "felts": best.felts
    });
    fs::write(out.join("selection.json"), serde_json::to_vec_pretty(&result)?)?;
    Ok(result)
}

pub(crate) fn run(options: &Options) -> ExitCode {
    let sink = crate::report::Sink {
        command: "tune",
        json: options.json,
        report: options.report.as_ref(),
        markdown: None,
        inputs: vec![&options.original, &options.package],
    };
    sink.run(|| search(options).map(|r| (r, 0)), |report| format!(
        "hc tune: {} calls to {}, measured total {} -> {} gas, worst {} -> {} gas\nselected {}\n",
        report["count"], options.entry, report["original_total"], report["total"],
        report["original_worst"], report["worst"], report["selected"]
    ), |_| String::new()).unwrap_or_else(|e| problem::print("tune", options.json, exit::ERROR, &e))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn calls(values: &[u64]) -> Costs {
        values
            .iter()
            .enumerate()
            .map(|(i, &gas)| {
                (
                    Key {
                        test: "suite".into(),
                        contract: "C".into(),
                        function: "f".into(),
                        number: i + 1,
                    },
                    gas,
                )
            })
            .collect()
    }

    #[test]
    fn reject_missing_or_regressed_calls_even_if_total_improves() {
        let old = calls(&[100, 20]);
        assert!(compare(&old, &calls(&[90])).is_err());
        assert!(compare(&old, &calls(&[50, 21])).unwrap().0);
        assert!(!compare(&old, &calls(&[50, 20])).unwrap().0);
    }

    #[test]
    fn score_only_the_named_entry() {
        let mut data = calls(&[90, 20]);
        data.insert(
            Key { test: "suite".into(), contract: "C".into(), function: "g".into(), number: 1 },
            500,
        );
        assert_eq!(
            score(&data, "C.f", 42).unwrap(),
            (Score { total: 110, worst: 90, felts: 42 }, 2)
        );
        assert!(score(&data, "C.missing", 42).is_err());
        assert!(score(&calls(&[u64::MAX, 1]), "C.f", 42).is_err());
    }
}
