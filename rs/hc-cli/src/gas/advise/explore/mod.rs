//! Empirical source optimization for trusted Scarb packages. Unlike `hc tune`,
//! matching a collection of executions does not establish a refinement theorem.
mod plan;
mod replay;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::ExitCode;

use anyhow::{Context, Result, ensure};
use hc_core::sha256_hex;
use serde_json::{Value, json};

use super::measure;
use crate::{exit, problem, scratch::Scratch};
use plan::Plan;
use replay::{Artifact, Call, Scenario};

#[derive(Debug, clap::Args)]
pub(crate) struct Options {
    /// Trusted standalone Scarb package with src/ and a release Starknet target.
    package: PathBuf,
    /// File stem under target/release (without `.contract_class.json`).
    #[arg(long = "class-name", value_name = "NAME")]
    class: String,
    /// Stateful o2-run calls in JSON. Each file starts from fresh state.
    #[arg(long, required = true, value_name = "FILE")]
    scenario: Vec<PathBuf>,
    /// Run these independent scenarios only on the final selection and original.
    #[arg(long, value_name = "FILE")]
    check: Vec<PathBuf>,
    /// Restrict edits to one or more package-relative Cairo paths, for example src/math.cairo.
    #[arg(long, value_name = "PATH")]
    source: Vec<PathBuf>,
    /// Only rank calls of these entry points. Every call must still pass.
    #[arg(long, value_name = "NAME")]
    entry: Vec<String>,
    /// New directory outside the package for the patch, Sierra class, and evidence.
    #[arg(short, long, value_name = "DIR")]
    out: PathBuf,
    /// Use function costs from an hc gas report to prioritize candidates.
    #[arg(long = "gas-report", value_name = "FILE")]
    profile: Option<PathBuf>,
    /// Replay a previous selection.json first. Use --trials 1 to stop there.
    #[arg(long = "recipe", value_name = "FILE")]
    seed: Option<PathBuf>,
    /// Measure each single omission from the recipe, then try removing the redundant edits together.
    #[arg(long, requires = "seed", conflicts_with = "profile")]
    ablate: bool,
    /// Maximum number of candidate builds.
    #[arg(long, default_value_t = 24, value_name = "COUNT")]
    trials: usize,
    /// Keep this many distinct parents after each round.
    #[arg(long, default_value_t = 2, value_name = "COUNT")]
    beam: usize,
    /// Limit the size of the stock compiler output. No bytecode edits are made.
    #[arg(long, default_value_t = 81920, value_name = "COUNT")]
    max_words: u64,
    /// Optional Sierra class file budget, in bytes.
    #[arg(long, value_name = "COUNT")]
    max_bytes: Option<usize>,
    /// After source search, try a verified Sierra pass ("all" or comma-separated rules).
    #[arg(long, value_name = "RULES")]
    finish_sierra: Option<String>,
    /// Also write the JSON report to a file.
    #[arg(long, value_name = "FILE")]
    report: Option<PathBuf>,
    /// Print the full report as JSON.
    #[arg(long)]
    json: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Score {
    total: u64,
    worst: u64,
    words: u64,
    felts: u64,
}

#[derive(Clone)]
struct Trial {
    edits: Vec<usize>,
    score: Score,
    class: Vec<u8>,
    calls: Vec<Call>,
}

fn compare(original: &[Call], candidate: &[Call], entries: &[String]) -> Result<(u64, u64)> {
    ensure!(!candidate.is_empty() && original.len() == candidate.len(), "call count changed");
    let mut total = 0u64;
    let mut worst = 0u64;
    let mut seen = BTreeSet::new();
    for (i, (old, new)) in original.iter().zip(candidate).enumerate() {
        ensure!(
            old.name == new.name && old.hash == new.hash,
            "call {i} {} changed results or effects",
            old.name
        );
        ensure!(
            new.gas <= old.gas,
            "call {i} {} regressed from {} to {}",
            old.name,
            old.gas,
            new.gas
        );
        if entries.is_empty() || entries.contains(&old.name) {
            seen.insert(&old.name);
            total = total.checked_add(new.gas).context("gas overflow")?;
            worst = worst.max(new.gas);
        }
    }
    ensure!(entries.iter().all(|e| seen.contains(e)), "a requested entry did not run");
    Ok((total, worst))
}

fn accept(o: &Options, base: &Artifact, art: Artifact, edits: Vec<usize>) -> Result<Trial> {
    ensure!(art.interface == base.interface, "ABI or entry selectors changed");
    ensure!(art.words <= o.max_words, "{} stock words exceed the limit", art.words);
    ensure!(
        o.max_bytes.is_none_or(|n| art.bytes.len() <= n),
        "{} bytes exceed the limit",
        art.bytes.len()
    );
    let (total, worst) = compare(&base.calls, &art.calls, &o.entry)?;
    Ok(Trial {
        edits,
        score: Score { total, worst, words: art.words, felts: art.felts },
        class: art.bytes,
        calls: art.calls,
    })
}

fn rows(base: &[Call], candidate: &[Call]) -> Value {
    Value::Array(
        base.iter()
            .zip(candidate)
            .map(|(a, b)| {
                json!({
                    "entry":a.name,"old":a.gas,"new":b.gas,"result_and_effects_sha256":a.hash
                })
            })
            .collect(),
    )
}

/// Keep target-only ranking separate from workload-wide reporting. This
/// includes setup calls and expected panics, even when an entry filter is set.
fn totals(calls: &Value) -> Result<Value> {
    #[derive(Default)]
    struct Counts {
        old: u64,
        new: u64,
        calls: usize,
        cheaper: usize,
    }
    impl Counts {
        fn add(&mut self, old: u64, new: u64) -> Result<()> {
            self.old = self.old.checked_add(old).context("baseline gas overflow")?;
            self.new = self.new.checked_add(new).context("candidate gas overflow")?;
            self.calls += 1;
            self.cheaper += usize::from(new < old);
            Ok(())
        }
        fn report(&self) -> Value {
            json!({"old":self.old,"new":self.new,"calls":self.calls,"cheaper":self.cheaper})
        }
    }
    let mut all = Counts::default();
    let mut by_entry = BTreeMap::<&str, Counts>::new();
    for call in calls.as_array().context("missing calls")? {
        let name = call["entry"].as_str().context("missing entry")?;
        let old = call["old"].as_u64().context("missing original gas")?;
        let new = call["new"].as_u64().context("missing selected gas")?;
        all.add(old, new)?;
        by_entry.entry(name).or_default().add(old, new)?;
    }
    let entries =
        by_entry.into_iter().map(|(entry, c)| (entry, c.report())).collect::<BTreeMap<_, _>>();
    Ok(json!({"all":all.report(),"entries":entries}))
}

fn describe(files: &[Scenario]) -> Value {
    Value::Array(files.iter().map(|s|json!({"path":s.name,"sha256":s.hash,"calls":s.input["calls"].as_array().map(Vec::len)})).collect())
}

fn record(trial: &Trial) -> Value {
    let score = trial.score;
    json!({"changes":trial.edits,"total":score.total,"worst":score.worst,"stock_words":score.words,
        "sierra_felts":score.felts,"bytes":trial.class.len(),"sha256":sha256_hex(&trial.class)})
}

enum Mutation {
    Replay(Vec<usize>),
    Add(usize),
    Omit(usize),
    Prune(BTreeSet<usize>),
}

fn schedule(order: Vec<usize>, seed: Option<Vec<usize>>, ablate: bool) -> Vec<Mutation> {
    let mut queue = vec![];
    if let Some(ids) = seed {
        queue.push(Mutation::Replay(ids.clone()));
        if ablate {
            queue.extend(ids.into_iter().map(Mutation::Omit));
            return queue;
        }
    }
    queue.extend(order.into_iter().map(Mutation::Add));
    queue
}

impl Plan {
    fn mutate(&self, parent: &[usize], op: &Mutation) -> Option<(Vec<usize>, &'static str)> {
        match op {
            Mutation::Replay(ids) => Some((ids.clone(), "recipe")),
            Mutation::Omit(id) => {
                Some((parent.iter().copied().filter(|old| old != id).collect(), "omit"))
            }
            Mutation::Prune(ids) => {
                Some((parent.iter().copied().filter(|i| !ids.contains(i)).collect(), "prune"))
            }
            Mutation::Add(id) => {
                if parent.contains(id) {
                    return None;
                }
                let mut ids: Vec<_> =
                    parent.iter().copied().filter(|&old| !self.conflicts(*id, old)).collect();
                ids.push(*id);
                Some((ids, self.changes[*id].rule))
            }
        }
    }
}

fn search(
    o: &Options,
    plan: &Plan,
    package: &std::path::Path,
    scenarios: &[Scenario],
    base: &Artifact,
    queue: (Vec<usize>, Option<Vec<usize>>),
) -> Result<(Trial, usize, usize)> {
    let (order, seed) = queue;
    let initial = baseline(o, base)?;
    let total = initial.score.total;
    let mut beam = vec![initial];
    let mut attempted = BTreeSet::new();
    let mut replayed = None;
    let mut previous = BTreeSet::new();
    let mut log = fs::File::create(o.out.join("trials.jsonl"))?;
    let mut count = 0;
    let mut passed = 0;
    if !o.json {
        eprintln!(
            "{} candidates, baseline {total} gas on {} calls",
            plan.changes.len(),
            base.calls.len()
        );
    }
    let mut queue = schedule(order, seed, o.ablate).into_iter();
    let mut removable = BTreeSet::new();
    // Savings can interact. Only a fresh build can justify dropping several edits.
    while let Some(choice) = queue
        .next()
        .or_else(|| (removable.len() > 1).then(|| Mutation::Prune(std::mem::take(&mut removable))))
    {
        // Omissions use the fixed seed, even after an earlier omission wins.
        let mut accepted = Vec::new();
        let parents = if matches!(choice, Mutation::Omit(_) | Mutation::Prune(_)) {
            std::slice::from_ref(replayed.as_ref().context("cannot ablate a rejected recipe")?)
        } else {
            beam.as_slice()
        };
        for parent in parents {
            if count >= o.trials {
                break;
            }
            let Some((ids, rule)) = plan.mutate(&parent.edits, &choice) else {
                continue;
            };
            let mut key = ids.clone();
            key.sort_unstable();
            if !attempted.insert(key) {
                continue;
            }
            let (patch, updates) = plan.render(&ids)?;
            plan.apply(package, &updates, &mut previous)?;
            count += 1;
            let mut row = json!({"trial":count,"operation":rule,"parent":parent.edits,"changes":ids,"patch_sha256":sha256_hex(patch.as_bytes())});
            let trial =
                Artifact::build(package, &o.class, scenarios).and_then(|a| accept(o, base, a, ids));
            match trial {
                Err(e) => row["rejected"] = json!(format!("{e:#}")),
                Ok(t) => {
                    if let Mutation::Omit(id) = choice
                        && t.score <= parent.score
                    {
                        removable.insert(id);
                    }
                    passed += 1;
                    row["measured"] = record(&t);
                    if !o.json
                        && t.score < beam[0].score
                        && accepted.iter().all(|other: &Trial| t.score < other.score)
                    {
                        eprintln!(
                            "trial {count} {} -> {} gas ({} words)",
                            rule, t.score.total, t.score.words
                        );
                    }
                    accepted.push(t);
                }
            }
            writeln!(log, "{row}")?;
        }
        if o.ablate && matches!(choice, Mutation::Replay(_)) {
            replayed = accepted.first().cloned();
        }
        beam.extend(accepted);
        beam.sort_by_key(|t| (t.score, t.edits.len()));
        let mut unique = BTreeSet::new();
        beam.retain(|t| unique.insert(t.score));
        beam.truncate(o.beam);
        if count >= o.trials {
            break;
        }
    }
    Ok((beam.remove(0), count, passed))
}

fn baseline(o: &Options, base: &Artifact) -> Result<Trial> {
    let (total, worst) = compare(&base.calls, &base.calls, &o.entry)?;
    Ok(Trial {
        edits: vec![],
        score: Score { total, worst, words: base.words, felts: base.felts },
        class: base.bytes.clone(),
        calls: base.calls.clone(),
    })
}

/// Only this optional step has a Sierra verification receipt. Its input is
/// the class rebuilt from the source patch, never the original package.
fn finish(
    o: &Options,
    base: &Artifact,
    scenarios: &[Scenario],
    winner: &mut Trial,
) -> Result<Value> {
    let Some(rules) = &o.finish_sierra else {
        return Ok(Value::Null);
    };
    ensure!(!rules.trim().is_empty(), "provide Sierra rules or all");
    let source = o.out.join("source.contract_class.json");
    fs::write(&source, &winner.class)?;
    let entries = crate::class::points(&serde_json::from_slice(&winner.class)?)?.len();
    let (file, digest, _) = crate::gas::tune::build(
        &source,
        &o.out.join("sierra"),
        (rules != "all").then_some(rules),
        entries,
    )?;
    let bytes = fs::read(file)?;
    ensure!(
        fs::read(&source)? == winner.class && sha256_hex(&bytes) == digest,
        "class changed during verification"
    );
    let mut result =
        json!({"rules":rules,"source":record(winner),"verified_sha256":digest,"accepted":false});
    let art = Artifact::measure(&bytes, scenarios)?;
    match accept(o, base, art, winner.edits.clone()).and_then(|trial| {
        compare(&winner.calls, &trial.calls, &o.entry)?;
        ensure!(trial.score.total < winner.score.total, "no additional gas saved");
        Ok(trial)
    }) {
        Ok(trial) => {
            result["accepted"] = json!(true);
            *winner = trial;
        }
        Err(e) => result["rejected"] = json!(format!("{e:#}")),
    }
    Ok(result)
}

fn validate(checks: &[Scenario], original: &Trial, winner: &mut Trial) -> Result<(Value, Value)> {
    if checks.is_empty() {
        return Ok((json!([]), Value::Null));
    }
    let reference = Artifact::measure(&original.class, checks).context("baseline check failed")?;
    let mut withheld = Value::Null;
    if winner.class != original.class {
        let candidate =
            Artifact::measure(&winner.class, checks).context("candidate check failed")?;
        match compare(&reference.calls, &candidate.calls, &[]) {
            Ok(_) => return Ok((rows(&reference.calls, &candidate.calls), Value::Null)),
            Err(e) => {
                withheld = json!({"candidate":record(winner),"reason":format!("{e:#}")});
                winner.clone_from(original);
            }
        }
    }
    Ok((rows(&reference.calls, &reference.calls), withheld))
}

fn explore(o: &Options) -> Result<Value> {
    ensure!(o.trials > 0 && (1..=16).contains(&o.beam), "use at least one trial and beam 1..16");
    ensure!(
        !o.class.is_empty()
            && o.class.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-')),
        "invalid class stem"
    );
    let root = o.package.canonicalize()?;
    ensure!(root.join("Scarb.toml").is_file(), "no Scarb.toml");
    let paths = |v: &[PathBuf]| v.iter().map(|p| Scenario::read(p)).collect::<Result<Vec<_>>>();
    let scenarios = paths(&o.scenario)?;
    let checks = paths(&o.check)?;
    ensure!(
        !checks.iter().any(|c| scenarios.iter().any(|s| s.input == c.input)),
        "a check scenario is already used for selection"
    );
    let parent = o
        .out
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| std::path::Path::new("."))
        .canonicalize()?;
    ensure!(!parent.starts_with(&root), "output directory must be outside the package");
    let scratch = Scratch::new(&std::env::temp_dir())?;
    let package = scratch.path("package");
    measure::copy(&root, &package)?;
    let plan = Plan::read(&package, &o.source)?;
    let profile = o.profile.as_ref().map(fs::read).transpose()?;
    let report = profile.as_deref().map(serde_json::from_slice).transpose()?;
    let order = plan.order(report.as_ref())?;
    let seed = o
        .seed
        .as_ref()
        .map(|path| -> Result<Vec<usize>> {
            let doc = crate::unique_json::parse(&fs::read(path)?)?;
            ensure!(doc["class"] == o.class, "seed is for a different class");
            plan.seed(&doc)
        })
        .transpose()?;
    fs::create_dir(&o.out).context("expected a new output directory")?;
    let write =
        |name: &str, value: &Value| fs::write(o.out.join(name), serde_json::to_vec_pretty(value)?);
    write("plan.json", &plan.catalog())?;
    write("order.json", &if o.ablate { json!(seed) } else { json!(order) })?;
    let base = Artifact::build(&package, &o.class, &scenarios).context("baseline failed")?;
    let original = baseline(o, &base)?;
    let total = original.score.total;
    let (mut winner, count, passed) = search(o, &plan, &package, &scenarios, &base, (order, seed))?;
    if winner.score.total >= total {
        winner.clone_from(&original);
    }
    let sierra = finish(o, &base, &scenarios, &mut winner)?;
    let (check_calls, withheld) = validate(&checks, &original, &mut winner)?;
    ensure!(
        winner.score.words <= o.max_words && o.max_bytes.is_none_or(|n| winner.class.len() <= n),
        "no qualifying class fits the budget"
    );
    let (patch, _) = plan.render(&winner.edits)?;
    fs::write(o.out.join("selected.patch"), patch.as_bytes())?;
    let class = o.out.join("selected.contract_class.json");
    fs::write(&class, &winner.class)?;
    let training = rows(&base.calls, &winner.calls);
    let summary = json!({
        "format":"hc-explore/v1",
        "exit_code":0,
        "evidence":"Source changes are empirical. Optional Sierra verification starts at the rebuilt source class.",
        "class":o.class,
        "selected_class_hash":crate::identity::hash(&class,&winner.class)?,
        "entries":o.entry,
        "ablate":o.ablate,
        "beam":o.beam,
        "max_words":o.max_words,
        "max_bytes":o.max_bytes,
        "trials":count,
        "passed":passed,
        "original":record(&original),
        "sierra":sierra,
        "selected":record(&winner),
        "withheld":withheld,
        "profile_sha256":profile.as_deref().map(sha256_hex),
        "recipe":plan.recipe(&winner.edits),
        "patch_sha256":sha256_hex(patch.as_bytes()),
        "scenarios":describe(&scenarios),
        "checks":describe(&checks),
        "training_totals":totals(&training)?,
        "check_totals":totals(&check_calls)?,
        "calls":training,
        "check_calls":check_calls
    });
    write("selection.json", &summary)?;
    Ok(summary)
}

pub(crate) fn catalog(root: &std::path::Path) -> Result<Value> {
    let plan = Plan::read(root, &[])?;
    Ok(plan.campaign())
}

pub(crate) fn run(o: &Options) -> ExitCode {
    let sink = crate::report::Sink {
        command: "explore",
        json: o.json,
        report: o.report.as_ref(),
        markdown: None,
        inputs: std::iter::once(&o.package)
            .chain(&o.scenario)
            .chain(&o.check)
            .chain(&o.profile)
            .chain(&o.seed)
            .map(PathBuf::as_path)
            .collect(),
    };
    sink.run(|| explore(o).map(|r| (r, 0)), |v| display(v, &o.out), |_| String::new())
        .unwrap_or_else(|e| problem::print("explore", o.json, exit::ERROR, &e))
}

fn display(v: &Value, dir: &std::path::Path) -> String {
    use std::fmt::Write as _;
    let mut text = format!(
        "hc explore: {} of {} trials passed. Ranked gas {} -> {}.\n",
        v["passed"], v["trials"], v["original"]["total"], v["selected"]["total"]
    );
    let held = &v["check_totals"]["all"];
    if held["calls"].as_u64().unwrap_or_default() > 0 {
        let _ = writeln!(
            text,
            "Validation gas {} -> {}. {} of {} calls cheaper.",
            held["old"], held["new"], held["cheaper"], held["calls"]
        );
    }
    if let Some(reason) = v["withheld"]["reason"].as_str() {
        let _ = writeln!(text, "Held back after validation: {reason}");
    } else if v["sierra"]["accepted"] == true {
        text.push_str("Sierra verification starts at the rebuilt source class.\n");
    } else if let Some(reason) = v["sierra"]["rejected"].as_str() {
        let _ = writeln!(text, "Skipped Sierra result: {reason}");
    }
    let _ = writeln!(
        text,
        "Source changes were measured on supplied calls only. Review {} before use.",
        dir.join("selection.json").display()
    );
    text
}

#[cfg(test)]
mod tests {
    use super::*;
    fn calls() -> Vec<Call> {
        vec![
            Call { name: "a".into(), gas: 9, hash: "a".into() },
            Call { name: "b".into(), gas: 6, hash: "b".into() },
        ]
    }
    #[test]
    fn a_faster_target_cannot_hide_a_regression() {
        let old = calls();
        let mut new = calls();
        new[0].gas = 1;
        let target = vec!["a".to_owned()];
        assert_eq!(compare(&old, &new, &target).unwrap(), (1, 1));
        new[1].gas += 1;
        assert!(compare(&old, &new, &target).is_err());
        new[1].gas -= 1;
        new[1].hash.clear();
        assert!(compare(&old, &new, &target).is_err());
        assert!(compare(&old, &new[..1], &target).is_err());
        assert!(compare(&old, &old, &["missing".into()]).is_err());
    }

    #[test]
    fn omit_each_edit_exactly_once_from_the_replayed_set() {
        let queue = schedule(vec![7, 0, 3, 2], Some(vec![2, 3]), true);
        assert!(matches!(&queue[..], [Mutation::Replay(_), Mutation::Omit(2), Mutation::Omit(3)]));
        let full = schedule(vec![7, 0], Some(vec![2, 3]), false);
        assert!(matches!(&full[..], [Mutation::Replay(_), Mutation::Add(7), Mutation::Add(0)]));
    }

    #[test]
    fn aggregate_entries_separately_from_ranking() {
        let mut candidate = calls();
        candidate[0].gas = 5;
        let report = totals(&rows(&calls(), &candidate)).unwrap();
        assert_eq!(report["all"], json!({"calls":2,"cheaper":1,"old":15,"new":11}));
        assert_eq!(report["entries"]["a"]["new"], 5);
        assert_eq!(report["entries"]["b"]["cheaper"], 0);
        assert_eq!(totals(&json!([])).unwrap()["all"]["calls"], 0);
    }
}
