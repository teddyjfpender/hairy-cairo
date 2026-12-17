//! Forgery recipes: generating them (`hc-conform forge`) and replaying and judging them
//! (`hc-conform forgeries --recipes`).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, anyhow, ensure};
use serde::{Deserialize, Serialize};

use super::checker::{Checker, Verdict};
use super::edits::{self, Edit};
use super::exec::{Execution, Runs};
use super::operators::{Base, OPERATORS};
use super::{Digests, Triple, view};
use crate::corpus;

/// Format tag of a recipe file.
pub const FORMAT: &str = "hc-forgery/sierra-casm/v1";

/// One forgery, as committed under `conformance/forgeries/sierra-casm/`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Recipe {
    /// [`FORMAT`].
    pub format: String,
    /// Forgery class (docs/spec/09 §9.3).
    pub class: String,
    /// Obligation whose check must reject it (docs/spec/04 §4.3).
    pub reject: String,
    /// Operator that produced it.
    pub operator: String,
    /// Corpus case it is derived from.
    pub case: String,
    /// Whether the genuine certificate claims the edited site. A claimed forgery must be
    /// rejected; an unclaimed one (inside a statement a partial certificate leaves uncertified)
    /// is outside the certificate's assertion and is reported, not required.
    pub claimed: bool,
    /// What it changes, in words.
    pub description: String,
    /// The edits, replayed in order on the genuine triple.
    pub edits: Vec<Edit>,
    /// Digests of the genuine triple the edits apply to.
    pub base_sha256: Digests,
    /// Digests of the forged triple.
    pub forged_sha256: Digests,
    /// D-EXEC: what running the forged CASM did, against the genuine run (`exec.rs`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub execution: Option<Execution>,
}

/// Lower-case directory name of a class (`F-HINT` → `f-hint`).
fn class_dir(class: &str) -> String {
    class.to_ascii_lowercase()
}

fn case_name(dir: &Path) -> Result<String> {
    dir.file_name()
        .and_then(|n| n.to_str())
        .map(str::to_owned)
        .ok_or_else(|| anyhow!("bad case directory {}", dir.display()))
}

/// Picks `k` of `n` candidates, spread evenly and deterministically.
fn spread(n: usize, k: usize) -> Vec<usize> {
    let k = k.min(n);
    (0..k).map(|i| (2 * i + 1) * n / (2 * k)).collect()
}

/// Writes recipes for every corpus case and operator (`per_operator` sites each), replacing
/// whatever recipes `out` held. Returns the number written.
pub fn forge(corpus_dir: &Path, out: &Path, per_operator: usize) -> Result<usize> {
    if out.exists() {
        for path in recipe_files(out)? {
            std::fs::remove_file(&path)?;
        }
    }
    let cases = corpus::programs(corpus_dir)?;
    let mut written = 0;
    let mut runs = Runs::default();
    for (i, dir) in cases.iter().enumerate() {
        let case = case_name(dir)?;
        let neighbour = case_name(&cases[(i + 1) % cases.len()])?;
        let triple = Triple::genuine(dir)?;
        let facts = Triple::facts(dir)?;
        let base_sha256 = triple.digests()?;
        let placed = view::decode(&triple.casm)?;
        let statements = view::statements(&facts, &triple.cert)?;
        let base = Base {
            case: &case,
            triple: &triple,
            facts: &facts,
            placed: &placed,
            statements: &statements,
            neighbour: &neighbour,
        };
        let mut count = 0;
        for operator in OPERATORS {
            // Sites the certificate claims first: those are the forgeries it must reject.
            let all = (operator.candidates)(&base);
            let (claimed, unclaimed): (Vec<_>, Vec<_>) =
                all.into_iter().partition(|c| base.claims(c));
            let candidates = if claimed.is_empty() { unclaimed } else { claimed };
            for (k, pick) in spread(candidates.len(), per_operator).into_iter().enumerate() {
                let candidate = &candidates[pick];
                let mut forged = triple.clone();
                edits::apply(&mut forged, &candidate.edits, corpus_dir)?;
                let forged_sha256 = forged.digests()?;
                ensure!(forged_sha256 != base_sha256, "{case}: {} changed nothing", operator.name);
                let execution = runs.confirm(&case, &triple, &forged)?;
                let recipe = Recipe {
                    format: FORMAT.into(),
                    class: operator.class.into(),
                    reject: operator.reject.into(),
                    operator: operator.name.into(),
                    case: case.clone(),
                    claimed: base.claims(candidate),
                    description: candidate.description.clone(),
                    edits: candidate.edits.clone(),
                    base_sha256: base_sha256.clone(),
                    forged_sha256,
                    execution: Some(execution),
                };
                let suffix = if per_operator > 1 { format!(".{k}") } else { String::new() };
                let path = out
                    .join(class_dir(operator.class))
                    .join(format!("{case}.{}{suffix}.json", operator.name));
                std::fs::create_dir_all(path.parent().unwrap_or(out))?;
                std::fs::write(&path, serde_json::to_string_pretty(&recipe)? + "\n")?;
                count += 1;
            }
        }
        println!("forged {case}: {count} recipe(s)");
        written += count;
    }
    println!("{written} recipe(s) in {}", out.display());
    Ok(written)
}

/// Every `*.json` file under `dir`, sorted.
pub fn recipe_files(dir: &Path) -> Result<Vec<PathBuf>> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for entry in std::fs::read_dir(&d).with_context(|| format!("reading {}", d.display()))? {
            let path = entry?.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|e| e == "json") {
                out.push(path);
            }
        }
    }
    out.sort();
    Ok(out)
}

/// Verdicts of one forgery class.
#[derive(Debug, Default, Clone, Copy)]
pub struct ClassTally {
    /// Claimed forgeries rejected.
    pub rejected: usize,
    /// Claimed forgeries accepted: soundness failures.
    pub accepted: usize,
    /// Unclaimed forgeries rejected anyway.
    pub unclaimed_rejected: usize,
    /// Unclaimed forgeries accepted (outside a partial certificate's assertion).
    pub unclaimed_accepted: usize,
}

/// Totals of a recipe run.
#[derive(Debug, Default)]
pub struct Outcome {
    /// Problems: stale recipes, rejected genuine triples, accepted claimed forgeries, checker
    /// errors.
    pub failures: usize,
    /// Verdicts by class.
    pub by_class: BTreeMap<String, ClassTally>,
    /// Forgeries not judged because the checker cannot read Sierra→CASM triples.
    pub pending: usize,
    /// D-EXEC: (class, claimed, checker verdict accepted?, execution) → count.
    pub by_execution: BTreeMap<(String, bool, bool, Execution), usize>,
}

/// Whether the recipe records `execution` (D-EXEC); reports a stale record.
fn recorded(path: &Path, recipe: &Recipe, execution: &Execution) -> bool {
    let same = recipe.execution.as_ref() == Some(execution);
    if !same {
        eprintln!(
            "STALE {}: execution is {execution:?}, recorded {:?} (run `make forge` and review)",
            path.display(),
            recipe.execution
        );
    }
    same
}

/// Replays every recipe in `dir`, requires the recorded digests, writes each forged triple to
/// `scratch/<class>/<name>/` and asks the checker. Genuine triples of the cases used are written
/// to `scratch/genuine/<case>/` and must be accepted.
pub fn run(corpus_dir: &Path, dir: &Path, checker: &Checker, scratch: &Path) -> Result<Outcome> {
    let mut outcome = Outcome::default();
    let mut recipes = Vec::new();
    for path in recipe_files(dir)? {
        let text = std::fs::read_to_string(&path)?;
        let recipe: Recipe =
            serde_json::from_str(&text).with_context(|| format!("parsing {}", path.display()))?;
        ensure!(recipe.format == FORMAT, "{}: unknown format {}", path.display(), recipe.format);
        recipes.push((path, recipe));
    }

    let mut genuine: BTreeMap<String, Triple> = BTreeMap::new();
    let mut runs = Runs::default();
    let mut pending_reason: Option<String> = None;
    let mut genuine_accepted = 0;
    for case in
        recipes.iter().map(|(_, r)| r.case.clone()).collect::<std::collections::BTreeSet<_>>()
    {
        let triple = Triple::genuine(&corpus_dir.join(&case))?;
        let at = scratch.join("genuine").join(&case);
        triple.write(&at)?;
        match checker.judge(&at)? {
            Verdict::Accepted => genuine_accepted += 1,
            Verdict::Rejected(why) => {
                eprintln!("GENUINE REJECTED {case}: {why}");
                outcome.failures += 1;
            }
            Verdict::Pending(why) => pending_reason = Some(why),
        }
        genuine.insert(case, triple);
    }

    for (path, recipe) in &recipes {
        let name = path.file_stem().and_then(|s| s.to_str()).unwrap_or("forgery");
        let base = genuine.get(&recipe.case).ok_or_else(|| anyhow!("no case {}", recipe.case))?;
        if base.digests()? != recipe.base_sha256 {
            eprintln!(
                "STALE {}: the genuine triple changed (run `make forge` and review)",
                path.display()
            );
            outcome.failures += 1;
            continue;
        }
        let mut forged = base.clone();
        edits::apply(&mut forged, &recipe.edits, corpus_dir)
            .with_context(|| format!("replaying {}", path.display()))?;
        if forged.digests()? != recipe.forged_sha256 {
            eprintln!("STALE {}: replay does not reproduce the recorded forgery", path.display());
            outcome.failures += 1;
            continue;
        }
        let execution = runs.confirm(&recipe.case, base, &forged)?;
        outcome.failures += usize::from(!recorded(path, recipe, &execution));
        let at = scratch.join(class_dir(&recipe.class)).join(name);
        forged.write(&at)?;
        if pending_reason.is_some() {
            outcome.pending += 1;
            continue;
        }
        let tally = outcome.by_class.entry(recipe.class.clone()).or_default();
        let verdict = checker.judge(&at)?;
        *outcome
            .by_execution
            .entry((
                recipe.class.clone(),
                recipe.claimed,
                matches!(verdict, Verdict::Accepted),
                execution,
            ))
            .or_default() += 1;
        match (verdict, recipe.claimed) {
            (Verdict::Rejected(_), true) => tally.rejected += 1,
            (Verdict::Rejected(_), false) => tally.unclaimed_rejected += 1,
            (Verdict::Accepted, true) => {
                tally.accepted += 1;
                eprintln!(
                    "ACCEPTED FORGERY ({}, expected {}): {}",
                    recipe.class,
                    recipe.reject,
                    path.display()
                );
                outcome.failures += 1;
            }
            (Verdict::Accepted, false) => tally.unclaimed_accepted += 1,
            (Verdict::Pending(why), _) => {
                eprintln!("CHECKER ERROR on {}: {why}", path.display());
                outcome.failures += 1;
            }
        }
    }

    println!("sierra-casm forgeries: {} replayed over {} case(s)", recipes.len(), genuine.len());
    if let Some(why) = pending_reason {
        println!("sierra-casm forgeries: PENDING {} (checker not judged: {why})", outcome.pending);
        return Ok(outcome);
    }
    print_table(&outcome.by_class);
    print_execution(&outcome.by_execution);
    println!(
        "sierra-casm forgeries: {genuine_accepted} of {} genuine triple(s) accepted",
        genuine.len()
    );
    Ok(outcome)
}

/// Prints the verdicts by class and in total.
fn print_table(by_class: &BTreeMap<String, ClassTally>) {
    println!(
        "  {:<11} {:>8} {:>8} {:>18} {:>18}",
        "class", "rejected", "ACCEPTED", "unclaimed rejected", "unclaimed accepted"
    );
    let mut total = ClassTally::default();
    for (class, t) in by_class {
        println!(
            "  {class:<11} {:>8} {:>8} {:>18} {:>18}",
            t.rejected, t.accepted, t.unclaimed_rejected, t.unclaimed_accepted
        );
        total.rejected += t.rejected;
        total.accepted += t.accepted;
        total.unclaimed_rejected += t.unclaimed_rejected;
        total.unclaimed_accepted += t.unclaimed_accepted;
    }
    println!(
        "  {:<11} {:>8} {:>8} {:>18} {:>18}",
        "total", total.rejected, total.accepted, total.unclaimed_rejected, total.unclaimed_accepted
    );
}

/// Prints the D-EXEC table: per class, how many forgeries change behaviour when run, split by
/// claimed or not and by the checker's verdict.
fn print_execution(by: &BTreeMap<(String, bool, bool, Execution), usize>) {
    println!("sierra-casm forgeries by execution (D-EXEC, upstream VM, corpus input):");
    println!(
        "  {:<11} {:<9} {:<9} {:<8} {:<17} {:>5}",
        "class", "claimed", "checker", "verdict", "how", "count"
    );
    let mut totals: BTreeMap<(bool, bool, String), usize> = BTreeMap::new();
    for ((class, claimed, accepted, e), n) in by {
        println!(
            "  {class:<11} {:<9} {:<9} {:<8} {:<17} {n:>5}",
            if *claimed { "claimed" } else { "unclaimed" },
            if *accepted { "ACCEPTED" } else { "rejected" },
            e.verdict,
            e.how
        );
        *totals.entry((*claimed, *accepted, e.verdict.clone())).or_default() += n;
    }
    for ((claimed, accepted, verdict), n) in totals {
        println!(
            "  total       {:<9} {:<9} {verdict:<8} {:<17} {n:>5}",
            if claimed { "claimed" } else { "unclaimed" },
            if accepted { "ACCEPTED" } else { "rejected" },
            ""
        );
    }
}

#[cfg(test)]
mod tests {
    use super::spread;

    #[test]
    fn spread_is_even_and_bounded() {
        assert_eq!(spread(0, 1), Vec::<usize>::new());
        assert_eq!(spread(10, 1), vec![5]);
        assert_eq!(spread(10, 2), vec![2, 7]);
        assert_eq!(spread(3, 5), vec![0, 1, 2]);
    }
}
