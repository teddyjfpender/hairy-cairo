//! The proof and the search for all entry points of two classes.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::ErrorKind;
use std::path::PathBuf;
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use anyhow::{Context, Result, anyhow, bail};
use serde_json::{Value, json};

use super::claim::{SAME, Scope};
use super::class::{Class, Key};
use super::conditions;
use super::words::Words;
use super::{Options, settled};
use crate::{diff, names, process, report::Basis, scratch::Scratch, tool};

/// What the checker prints and what the search writes.
const PROOF: &str = "hc-check/same/v1";
const SEARCH: &str = "hc-meta/class-differ/v1";
/// Time to read the classes, on top of the limit for each entry point.
const START: u64 = 60;

/// An entry point of both classes, with its positions in them.
#[derive(Clone, Debug)]
struct Pair {
    key: Key,
    old: usize,
    new: usize,
}

/// Run `work` on batches, several at a time. It can put smaller batches back.
fn share<T: Send>(
    jobs: usize,
    batches: Vec<Vec<T>>,
    work: impl Fn(Vec<T>) -> Result<Vec<Vec<T>>> + Sync,
) -> Result<()> {
    let queue = Mutex::new((VecDeque::from(batches), 0usize));
    let failure = Mutex::new(None);
    let take = || -> Option<Option<Vec<T>>> {
        let mut queue = queue.lock().ok()?;
        match queue.0.pop_front() {
            Some(batch) => {
                queue.1 += 1;
                Some(Some(batch))
            }
            // Another worker may still put a batch back.
            None if queue.1 > 0 => Some(None),
            None => None,
        }
    };
    std::thread::scope(|scope| {
        for _ in 0..jobs {
            scope.spawn(|| {
                while let Some(batch) = take() {
                    let Some(batch) = batch else {
                        std::thread::sleep(Duration::from_millis(20));
                        continue;
                    };
                    let result = work(batch);
                    let Ok(mut queue) = queue.lock() else { return };
                    queue.1 -= 1;
                    match result {
                        Ok(more) => queue.0.extend(more),
                        Err(error) => {
                            queue.0.clear();
                            if let Ok(mut failure) = failure.lock() {
                                failure.get_or_insert(error);
                            }
                        }
                    }
                }
            });
        }
    });
    match failure.into_inner() {
        Ok(None) => Ok(()),
        Ok(Some(error)) => Err(error),
        Err(_) => Err(anyhow!("a worker stopped")),
    }
}

/// Equal parts of a list, one for each job.
fn parts<T: Clone>(list: &[T], jobs: usize) -> Vec<Vec<T>> {
    list.chunks(list.len().div_ceil(jobs).max(1)).map(<[T]>::to_vec).collect()
}

/// What the checker said about some pairs: an answer for each in their order, or why it gave none.
type Proofs = std::result::Result<Vec<Value>, String>;

/// Ask the checker about these pairs.
fn prove(old: &Class, new: &Class, pairs: &[Pair], scope: Scope, seconds: u64) -> Result<Proofs> {
    let mut command = Command::new(tool("HC_CHECK", "hc-check"));
    command.arg("sierra-same").arg(&old.sierra).arg(&new.sierra);
    command.args(pairs.iter().map(|pair| format!("{}:{}", pair.old, pair.new)));
    command.args(scope.arguments());
    let limit = START + seconds * u64::try_from(pairs.len())?;
    let run = match process::bounded(&mut command, Duration::from_secs(limit)) {
        Ok(run) => run,
        Err(error) if error.kind() == ErrorKind::TimedOut => {
            return Ok(Err(format!("the checker did not answer in time (--timeout {seconds})")));
        }
        Err(error) => return Err(error).context("cannot run hc-check (set HC_CHECK)"),
    };
    if !matches!(run.status.code(), Some(0 | 2)) {
        // A crash in one entry point must not hide the others.
        if run.status.code().is_none() {
            return Ok(Err(format!("the checker crashed ({})", run.status)));
        }
        bail!("hc-check: {}", String::from_utf8_lossy(&run.stderr).trim());
    }
    let mut answer: Value =
        serde_json::from_slice(&run.stdout).context("reading the answer of hc-check")?;
    if answer["format"] != PROOF {
        bail!("hc-check wrote {} and not {PROOF}. Build both programs together", answer["format"]);
    }
    let rows = match answer["functions"].take() {
        Value::Array(rows) if rows.len() == pairs.len() => rows,
        _ => bail!("hc-check left out some functions"),
    };
    for (row, pair) in rows.iter().zip(pairs) {
        if row["old"] != json!(pair.old) || row["new"] != json!(pair.new) {
            bail!("hc-check answered for other functions");
        }
    }
    Ok(Ok(rows))
}

fn undecided(old: &Class, new: &Class, row: &Value) -> Value {
    let obstacle = &row["obstacle"];
    let number = |value: &Value| value.as_u64().and_then(|n| usize::try_from(n).ok());
    let at = |class: &Class, side: &str| {
        let path = obstacle[format!("{side}_path")].as_array().into_iter().flatten();
        let mut path: Vec<usize> = path.filter_map(number).collect();
        // Without a path the statement alone has to do.
        let last = number(&obstacle[format!("{side}_statement")])?;
        if path.first() != Some(&last) {
            path = vec![last];
        }
        class.place(&path)
    };
    let operand = |side: &str| obstacle.get(format!("{side}_operand")).cloned().unwrap_or_default();
    json!({
        "result": "not decided", "basis": null,
        "obstacle": { "reason": obstacle["reason"], "old": at(old, "old"), "new": at(new, "new"),
            "operands": { "old": operand("old"), "new": operand("new") } },
    })
}

/// Look for inputs on which the classes differ. No answer means that the time was over.
fn search(
    old: &Class,
    new: &Class,
    batch: &[(Pair, String)],
    output: &PathBuf,
    options: &Options,
) -> Result<Option<Vec<Value>>> {
    let mut command = Command::new(crate::oracle());
    command.arg("class-differ").arg(&old.path).arg(&new.path).arg("-o").arg(output);
    command.args(["--inputs", &options.inputs.to_string()]);
    command.args(["--seconds", &options.timeout.to_string(), "--seed", &options.seed.to_string()]);
    command.args(batch.iter().flat_map(|(_, target)| ["--entry", target]));
    command.args(options.ignore_panic_data.then_some("--ignore-panic-data"));
    // One input can take long, so the limit leaves room.
    let limit = START + 2 * options.timeout * u64::try_from(batch.len())?;
    let run = match process::bounded(&mut command, Duration::from_secs(limit)) {
        Ok(run) => run,
        Err(error) if error.kind() == ErrorKind::TimedOut => return Ok(None),
        Err(error) => return Err(error).context("cannot run hc-oracle (set HC_ORACLE)"),
    };
    if !run.status.success() {
        bail!("hc-oracle class-differ: {}", String::from_utf8_lossy(&run.stderr).trim());
    }
    let mut answer: Value = serde_json::from_slice(&std::fs::read(output)?)
        .context("reading the answer of hc-oracle")?;
    if answer["format"] != SEARCH {
        bail!(
            "hc-oracle wrote {} and not {SEARCH}. Build both programs together",
            answer["format"]
        );
    }
    let facts =
        json!({ "runner": answer["runner"], "chosen": answer["chosen"], "fixed": answer["fixed"] });
    let Value::Array(mut rows) = answer["entry_points"].take() else {
        bail!("hc-oracle wrote no entry points");
    };
    if rows.len() != batch.len() {
        bail!("hc-oracle left out some entry points");
    }
    for row in &mut rows {
        row["facts"] = facts.clone();
    }
    Ok(Some(rows))
}

type Answers = BTreeMap<Key, Value>;

fn lost<T>(_: T) -> anyhow::Error {
    anyhow!("a worker stopped")
}

/// The answers of the checker for these pairs.
fn proofs(
    old: &Class,
    new: &Class,
    pairs: &[Pair],
    scope: Scope,
    options: &Options,
) -> Result<Answers> {
    let answers = Mutex::new(Answers::new());
    share(options.jobs(), parts(pairs, options.jobs()), |batch| {
        let found = prove(old, new, &batch, scope, options.timeout)?;
        if found.is_err() && batch.len() > 1 {
            return Ok(parts(&batch, 2));
        }
        let mut answers = answers.lock().map_err(lost)?;
        let rows = match found {
            Ok(rows) => rows,
            Err(reason) => {
                for pair in batch {
                    let obstacle = json!({ "reason": reason, "old": null, "new": null });
                    let row =
                        json!({ "result": "not decided", "basis": null, "obstacle": obstacle });
                    answers.insert(pair.key, row);
                }
                return Ok(vec![]);
            }
        };
        for (pair, row) in batch.into_iter().zip(rows) {
            let proved = row["result"] == scope.word() && row["evidence"] == "proved";
            let row = if proved {
                json!({ "result": scope.word(), "basis": Basis::Proved.word() })
            } else {
                undecided(old, new, &row)
            };
            answers.insert(pair.key, row);
        }
        Ok(vec![])
    })?;
    answers.into_inner().map_err(lost)
}

/// Look for a difference where there is no proof, and add what the runs showed to the answers.
fn differences(
    old: &Class,
    new: &Class,
    pairs: &[Pair],
    scratch: &Scratch,
    options: &Options,
    answers: &mut Answers,
) -> Result<()> {
    let mut open = Vec::new();
    for pair in pairs {
        let Some(row) = answers.get(&pair.key).filter(|row| !settled(row)) else {
            continue;
        };
        let Key { kind, selector } = &pair.key;
        let at = |side: &str| row["obstacle"][side]["statement"].as_u64();
        let target = match (at("old"), at("new")) {
            (Some(old), Some(new)) => format!("{kind}:{selector}:{old}:{new}"),
            _ => format!("{kind}:{selector}"),
        };
        open.push((pair.clone(), target));
    }
    let found = Mutex::new(Vec::new());
    let count = AtomicUsize::new(0);
    share(options.jobs(), parts(&open, options.jobs()), |batch| {
        let file = format!("search-{}.json", count.fetch_add(1, Ordering::Relaxed));
        match search(old, new, &batch, &scratch.path(&file), options)? {
            Some(rows) => {
                let rows = batch.into_iter().map(|(pair, _)| pair.key).zip(rows);
                found.lock().map_err(lost)?.extend(rows);
                Ok(vec![])
            }
            None if batch.len() > 1 => Ok(parts(&batch, 2)),
            None => Ok(vec![]),
        }
    })?;
    let found = found.into_inner().map_err(lost)?;
    let words = if found.iter().any(|(_, row)| !row["difference"].is_null()) {
        Words::of([old, new])
    } else {
        Words::default()
    };
    for (key, mut row) in found {
        let Some(answer) = answers.get_mut(&key) else { continue };
        let difference = row["difference"].take();
        answer["search"] = json!({
            "basis": Basis::Measured.word(), "runner": row["facts"]["runner"], "seed": options.seed,
            "inputs": row["inputs"], "agreed": row["agreed"], "returned": row["returned"],
            "other_panic_data": row["other_panic_data"], "made": row["made"], "signatures": row["signatures"],
            "panics": row["panics"], "unknown": row["unknown"], "reached": row["reached"],
            "statements": { "old": coverage(old, new, &row["statements"]["old"]),
                "new": coverage(new, old, &row["statements"]["new"]) },
            "chosen": row["facts"]["chosen"], "fixed": row["facts"]["fixed"],
            "ended_by": row["ended_by"],
        });
        if !difference.is_null() {
            answer["result"] = json!("different");
            answer["basis"] = json!(Basis::Measured.word());
            answer["difference"] = difference;
            answer["difference"]["names"] = words.names(&answer["difference"]);
        }
    }
    Ok(())
}

/// Learn whether a weaker proof exists that the user did not ask for. The answer stays as it is, and the next
/// step names the option only if it helps.
fn offer(
    old: &Class,
    new: &Class,
    pairs: &[Pair],
    options: &Options,
    answers: &mut Answers,
) -> Result<()> {
    let mut wanted: BTreeMap<&str, (Scope, Vec<Pair>)> = BTreeMap::new();
    for pair in pairs {
        let Some(row) = answers.get(&pair.key).filter(|row| row["result"] == "not decided") else {
            continue;
        };
        let reason = row["obstacle"]["reason"].as_str().unwrap_or_default();
        if let Some((option, scope)) = Scope::weaker(options, reason) {
            wanted.entry(option).or_insert((scope, vec![])).1.push(pair.clone());
        }
    }
    for (option, (scope, pairs)) in wanted {
        for (key, row) in proofs(old, new, &pairs, scope, options)? {
            if let Some(answer) = answers.get_mut(&key) {
                answer["weaker"] = json!({ "option": option, "result": row["result"] });
            }
        }
    }
    Ok(())
}

/// Add to each open answer what changed in the code. The proof stops at the first place where it cannot show
/// that the values are equal, and this can be far behind the edit, in code that nobody changed.
fn changes(old: &Class, new: &Class, answers: &mut Answers) -> Result<()> {
    let found = diff::Changes::read(&old.path, &new.path)?;
    for (Key { kind, selector }, row) in answers {
        if row["result"] != "not decided" {
            continue;
        }
        if let Some(code) = found.of(kind, selector) {
            row["code"] = code.clone();
        }
        let at = row["obstacle"]["new"]["statement"].as_u64();
        let at = at.and_then(|at| usize::try_from(at).ok());
        row["obstacle"]["code_changed"] =
            json!(at.and_then(|at| found.touches(kind, selector, at)));
    }
    Ok(())
}

/// External entry points that the user did not ask for. No answer says anything about them.
pub(super) fn left_out(old: &Class, new: &Class, options: &Options) -> usize {
    let keys: BTreeSet<&Key> = old.entries.keys().chain(new.entries.keys()).collect();
    keys.into_iter().filter(|key| key.kind == "external" && !wanted(key, options)).count()
}

/// The rows of the report for two classes, in the order of kind and name.
pub(super) fn entry_points(
    old: &Class,
    new: &Class,
    scratch: &Scratch,
    options: &Options,
) -> Result<Vec<Value>> {
    let mut keys: Vec<Key> = old.entries.keys().chain(new.entries.keys()).cloned().collect();
    keys.retain(|key| wanted(key, options));
    keys.sort_by_key(|key| (key.kind, name(new, old, key), key.selector.clone()));
    keys.dedup();
    let pair = |key: &Key| {
        let (old, new) = (*old.entries.get(key)?, *new.entries.get(key)?);
        Some(Pair { key: key.clone(), old, new })
    };
    let mut answers = Answers::new();
    let mut pairs: Vec<Pair> = keys.iter().filter_map(pair).collect();
    // One program behaves like itself. There is nothing to prove, and nothing to search.
    if std::fs::read(&old.sierra)? == std::fs::read(&new.sierra)? {
        let (one, other): (Vec<Pair>, Vec<Pair>) =
            pairs.into_iter().partition(|pair| pair.old == pair.new);
        pairs = other;
        let same = json!({ "result": SAME, "basis": Basis::Compared.word() });
        answers.extend(one.into_iter().map(|pair| (pair.key, same.clone())));
    }
    for scope in Scope::wanted(options).filter(|_| !pairs.is_empty()) {
        let open = |pair: &&Pair| answers.get(&pair.key).is_none_or(|row| !settled(row));
        let open: Vec<Pair> = pairs.iter().filter(open).cloned().collect();
        // With a weaker proof, `obstacle` is what stopped the stronger one. Without a proof it is what
        // stopped the weakest one, because the user knows about the rest.
        for (key, row) in proofs(old, new, &open, scope, options)? {
            let Some(answer) = answers.get_mut(&key) else {
                answers.insert(key, row);
                continue;
            };
            if settled(&row) {
                answer["result"] = row["result"].clone();
                answer["basis"] = row["basis"].clone();
            } else {
                *answer = row;
            }
        }
    }
    if !options.no_search {
        differences(old, new, &pairs, scratch, options, &mut answers)?;
    }
    offer(old, new, &pairs, options, &mut answers)?;
    if answers.values().any(|row| row["result"] == "not decided") {
        changes(old, new, &mut answers)?;
    }
    let row = |key: &Key| {
        let mut row = answers
            .remove(key)
            .unwrap_or_else(|| lonely(if old.entries.contains_key(key) { "old" } else { "new" }));
        label(&mut row, new, old, key);
        row
    };
    Ok(keys.iter().map(row).collect())
}

/// The rows of a class that only one version has.
pub(super) fn alone(class: &Class, side: &str, options: &Options) -> Vec<Value> {
    let mut keys: Vec<&Key> = class.entries.keys().filter(|key| wanted(key, options)).collect();
    keys.sort_by_key(|key| (key.kind, name(class, class, key)));
    let row = |key: &&Key| {
        let mut row = lonely(side);
        label(&mut row, class, class, key);
        row
    };
    keys.iter().map(row).collect()
}

/// How much of an entry point the inputs ran, the lines of the source that none of them ran, and
/// the lines with a branch that none of them took.
fn coverage(class: &Class, other: &Class, statements: &Value) -> Value {
    let list = |name: &str| -> Vec<usize> {
        let rows = statements[name].as_array().into_iter().flatten();
        rows.filter_map(|n| usize::try_from(n.as_u64()?).ok()).collect()
    };
    let (ran, missed) = (list("ran"), list("missed"));
    let lines =
        |some: &[usize], without: &[usize]| class.has_places.then(|| class.lines(some, without));
    json!({ "ran": ran.len(), "all": ran.len() + missed.len(), "lines_not_run": lines(&missed, &ran),
        "lines_one_way": lines(&list("open"), &[]),
        "conditions_one_way": conditions::one_way(class, other, &list("open")) })
}

fn lonely(side: &str) -> Value {
    json!({ "result": "no counterpart", "basis": Basis::Compared.word(), "only_in": side })
}

/// Whether the user asked for this entry point, by its name or its selector.
fn wanted(key: &Key, options: &Options) -> bool {
    let fits = |want: &String| {
        names::fits(want, &key.selector)
            || (want.starts_with("0x") && names::normal(want) == key.selector)
    };
    options.entry.is_empty() || options.entry.iter().any(fits)
}

/// The name that has this selector, or the selector.
fn name(new: &Class, old: &Class, key: &Key) -> String {
    new.name(key).or_else(|| old.name(key)).unwrap_or_else(|| key.selector.clone())
}

fn label(row: &mut Value, new: &Class, old: &Class, key: &Key) {
    row["kind"] = json!(key.kind);
    row["selector"] = json!(key.selector);
    row["name"] = json!(name(new, old, key));
    let other = old.identity["file_sha256"] != new.identity["file_sha256"];
    row["low_gas"] = json!(other && settled(row) && (new.is_lenient(key) || old.is_lenient(key)));
    row["calls_out"] = json!(new.calls_out(key) || old.calls_out(key));
    let only = match (old.delegates(key), new.delegates(key)) {
        (Some(false), Some(true)) => Some("new"),
        (Some(true), Some(false)) => Some("old"),
        _ => None,
    };
    row["library_call"] = only.map_or(Value::Null, |side| json!({ "only_in": side }));
    // Somebody who reads the class file sees this name.
    row["false_name"] = json!(new.false_name(key).or_else(|| old.false_name(key)));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn batches_come_back_in_smaller_parts() -> Result<()> {
        let done = Mutex::new(vec![]);
        let list: Vec<u32> = (0..23).collect();
        share(3, parts(&list, 3), |batch| {
            // The batch with the number 7 fails until 7 is alone.
            if batch.contains(&7) && batch.len() > 1 {
                return Ok(parts(&batch, 2));
            }
            done.lock().expect("no panic").extend(batch);
            Ok(vec![])
        })?;
        let mut done = done.into_inner()?.clone();
        done.sort_unstable();
        assert_eq!(done, list);
        assert!(share(2, vec![vec![1], vec![2]], |_| bail!("no")).is_err());
        Ok(())
    }
}
