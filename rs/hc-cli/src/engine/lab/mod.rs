//! `hc rule`: the optimization lab (docs/optimization-lab.md).
//!
//! It takes a rewrite that a text describes and says where it applies, what each kind of use saves
//! on every path, whether the proved checker accepts it, the smallest input on which it is wrong
//! or dearer, what a proof still needs, and how it combines with the other rules. `--mine` looks
//! for new candidates.
//!
//! Nothing here extends what the checker trusts. Each line of the report starts with its basis:
//! `proved` is a verdict of `hc-check` for all inputs, `measured` comes from runs of the pinned
//! compiler's code, `estimated` from solved prices, and `reported` from the text of the programs.

mod fragment;
mod mine;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};

use super::certificate;
use super::contract;
use super::front::Origin;
use super::inline::Costs;
use super::keep::Keep;
use super::pattern::{self, Rule, Types, Use};
use super::price;
use super::rules::Contract;
use super::store::{Store, encode};
use crate::exit::{ERROR, FINDING};
use crate::problem;
use crate::report::{self, Basis, Sink, say};
use crate::scratch::Scratch;
use crate::tool;
use fragment::{Fragment, Sample};

#[derive(Debug, clap::Args)]
pub(crate) struct Options {
    /// A file with rules, or the name of a rule that ships with the compiler.
    #[arg(required_unless_present = "mine", conflicts_with = "mine")]
    rule: Option<String>,
    /// Programs: Sierra JSON files, or directories with `input.sierra.json` or
    /// `program.sierra.json` below them. `input.entries.json` next to one gives the prices of its
    /// entry points, and `visits.json` how often recorded calls run each statement.
    #[arg(long = "on", value_name = "PATH", required = true, num_args = 1..)]
    programs: Vec<PathBuf>,
    /// Look for operations that a rule could save, instead of trying one.
    #[arg(long)]
    mine: bool,
    /// Show at most this many candidates or kinds of use.
    #[arg(long, value_name = "COUNT", default_value_t = 10)]
    limit: usize,
    /// Try all uses together on this many programs, those with the most recorded runs first.
    #[arg(long, value_name = "COUNT", default_value_t = 3)]
    judge: usize,
    /// Print the full report as JSON.
    #[arg(long)]
    json: bool,
    /// Also write the JSON report to a file.
    #[arg(long, value_name = "FILE")]
    report: Option<PathBuf>,
}

/// What the theorem behind `hc-check sierra-improves` says (docs/spec/25-improvement.md).
const IMPROVES: &str = "equal results and never more gas, for all inputs, until the old code runs \
                        out of gas. This is about Sierra and not about CASM";

/// The rules of these files, for `hc optimize --pattern`.
pub(super) fn written(files: &[PathBuf]) -> Result<Vec<Contract>> {
    let mut out: Vec<Contract> = Vec::new();
    for file in files {
        for rule in load(file)? {
            let rule = Contract::written(rule)?;
            ensure!(out.iter().all(|r| r.name != rule.name), "two rules are named {}", rule.name);
            out.push(rule);
        }
    }
    Ok(out)
}

fn load(file: &Path) -> Result<Vec<Rule>> {
    let text = fs::read_to_string(file).with_context(|| format!("reading {}", file.display()))?;
    pattern::read(&text).with_context(|| file.display().to_string())
}

/// Where a program is, and a short name for it.
struct Source {
    name: String,
    path: PathBuf,
}

struct Program {
    bytes: Vec<u8>,
    doc: Value,
    types: Types,
    entries: Costs,
    /// Recorded runs of each statement.
    visits: BTreeMap<usize, u64>,
    calls: u64,
}

const FILES: [&str; 2] = ["input.sierra.json", "program.sierra.json"];

fn find(root: &Path, dir: &Path, out: &mut Vec<Source>) -> Result<()> {
    let mut rows = dir.read_dir()?.map(|e| Ok(e?.path())).collect::<Result<Vec<_>>>()?;
    rows.sort();
    for path in rows {
        if path.is_dir() {
            find(root, &path, out)?;
        } else if path.file_name().is_some_and(|n| FILES.iter().any(|f| n == *f)) {
            let parts = dir.strip_prefix(root).unwrap_or(dir).iter();
            let parts: Vec<_> =
                parts.filter(|p| *p != "decoded").map(|p| p.to_string_lossy()).collect();
            let name = if parts.is_empty() { root.display().to_string() } else { parts.join("/") };
            out.push(Source { name, path });
        }
    }
    Ok(())
}

fn sources(paths: &[PathBuf]) -> Result<Vec<Source>> {
    let mut out = Vec::new();
    for path in paths {
        if path.is_dir() {
            find(path, path, &mut out)?;
        } else {
            let name = path.file_name().context("not a file")?.to_string_lossy();
            out.push(Source { name: name.into_owned(), path: path.clone() });
        }
    }
    ensure!(!out.is_empty(), "no Sierra programs there");
    // The same program can be in several places. The first one counts.
    let mut seen = BTreeSet::new();
    let mut once = Vec::new();
    for source in out {
        let bytes =
            fs::read(&source.path).with_context(|| format!("reading {}", source.path.display()))?;
        if seen.insert(hc_core::sha256_hex(&bytes)) {
            once.push(source);
        }
    }
    Ok(once)
}

/// A generous price for each function that no other one calls, for a program without prices.
fn guessed(p: &hc_sierra::SierraProgram) -> Costs {
    let called: BTreeSet<_> = p
        .libfuncs
        .iter()
        .flat_map(|d| &d.long.args)
        .filter_map(|a| match a {
            hc_sierra::GenericArg::UserFunc(f) => Some(*f),
            _ => None,
        })
        .collect();
    let open = p.functions.iter().filter(|f| !called.contains(&f.id));
    open.map(|f| (f.entry, 10_000_000)).collect()
}

impl Source {
    fn read(&self) -> Result<Program> {
        let bytes =
            fs::read(&self.path).with_context(|| format!("reading {}", self.path.display()))?;
        let mut doc: Value = serde_json::from_slice(&bytes)?;
        let p = hc_sierra::parse_json(&bytes)?;
        let beside = |name: &str| self.path.with_file_name(name);
        let entries = beside("input.entries.json");
        let entries = if entries.is_file() {
            hc_core::entry::parse(&fs::read_to_string(entries)?).map_err(anyhow::Error::msg)?
        } else {
            guessed(&p)
        };
        let (mut visits, mut calls) = (BTreeMap::new(), 0);
        if let Ok(text) = fs::read(beside("visits.json")) {
            let record: Value = serde_json::from_slice(&text)?;
            calls = record["calls"].as_u64().context("visits.json: no calls")?;
            visits = serde_json::from_value(record["visits"].clone()).context("visits.json")?;
        }
        // The engine moves statements, so notes about their places have to go.
        let noted = doc.as_object_mut().is_some_and(|o| o.remove("debug_info").is_some());
        let bytes = if noted { encode(&doc)? } else { bytes };
        Ok(Program { bytes, doc, types: Types::new(&p), entries, visits, calls })
    }
}

/// Lines for a reader, and the same facts as JSON.
#[derive(Default)]
struct Notes(Vec<(&'static str, String)>);

impl Notes {
    fn add(&mut self, basis: Basis, text: impl Into<String>) {
        self.0.push((basis.word(), text.into()));
    }

    fn say(&mut self, word: &'static str, text: impl Into<String>) {
        self.0.push((word, text.into()));
    }

    fn print(&self, indent: &str) {
        for (word, text) in &self.0 {
            say(format!("{indent}{word:<9} {text}"));
        }
    }

    fn json(&self) -> Value {
        let basis = |word: &str| {
            use Basis::{Compared, Estimated, Measured, Proved, Reported};
            let all = [Proved, Measured, Compared, Estimated, Reported];
            all.iter().any(|basis| basis.word() == word).then(|| word.to_owned())
        };
        let row = |(word, text): &(&'static str, String)| json!({"word": word, "basis": basis(word), "text": text});
        self.0.iter().map(row).collect()
    }
}

fn count(n: usize, what: &str) -> String {
    format!("{n} {what}{}", if n == 1 { "" } else { "s" })
}

/// Uses that differ only in their place.
struct Shape {
    lines: Vec<String>,
    uses: usize,
    programs: BTreeSet<usize>,
    /// Recorded runs.
    runs: u64,
    /// The first one, with its program.
    first: (usize, Use),
}

/// What a kind of use does by itself.
struct Verdict {
    notes: Notes,
    /// The least and the most gas that a run saves.
    saves: Option<(i64, i64)>,
    wrong: bool,
    dearer: bool,
    proved: bool,
}

/// The files of a use by itself.
struct Files<'a>(&'a Scratch);

impl Files<'_> {
    fn write(&self, which: &str, doc: &Value, entries: &Costs) -> Result<[PathBuf; 2]> {
        let [sierra, prices, charges] =
            ["sierra", "entries", "charges"].map(|end| self.0.path(&format!("{which}.{end}.json")));
        // Every contract gets this layout in the end, so a jump should not count here.
        let (doc, entries, _) = contract::jumps(&encode(doc)?, entries)?;
        fs::write(&sierra, encode(&doc)?)?;
        fs::write(&prices, encode(&json!(entries))?)?;
        price::oracle("gas-costs", &sierra, &prices, &charges)?;
        Ok([sierra, charges])
    }
}

/// The gas of the runs on each branch, for a reader.
fn paths(samples: &[Sample]) -> Vec<String> {
    let mut by: BTreeMap<(&str, i64, i64), usize> = BTreeMap::new();
    for s in samples {
        let way = s.old.values.first().map_or("", String::as_str);
        *by.entry((way, s.old.gas, s.new.gas)).or_default() += 1;
    }
    let mut ways: Vec<&str> = by.keys().map(|k| k.0).collect();
    ways.dedup();
    by.iter()
        .map(|((way, old, new), n)| {
            let place = ways.iter().position(|w| w == way).unwrap_or(0) + 1;
            let runs = count(*n, "input");
            format!("path {place}: {old} -> {new} gas with the code around it, {runs}")
        })
        .collect()
}

/// How the checker reads the operations of a program, by name.
fn meanings(sierra: &Path) -> Result<BTreeMap<String, String>> {
    let done = Command::new(tool("HC_CHECK", "hc-check"))
        .arg("sierra-meanings")
        .arg(sierra)
        .output()
        .context("cannot run hc-check (set HC_CHECK)")?;
    ensure!(
        done.status.success(),
        "hc-check sierra-meanings: {}",
        String::from_utf8_lossy(&done.stderr).trim()
    );
    let p = hc_sierra::parse_json(&fs::read(sierra)?)?;
    let text = String::from_utf8(done.stdout)?;
    let mut out = BTreeMap::new();
    for line in text.lines() {
        let (id, kind) = line.split_once(' ').context("unexpected answer from hc-check")?;
        let id: u64 = id.parse()?;
        let d = p.libfuncs.iter().find(|d| d.id.0 == id).context("unknown operation")?;
        out.insert(d.long.generic.clone(), kind.to_owned());
    }
    Ok(out)
}

/// What is missing before the checker can accept a use that it refused.
fn needs(of: &Use, files: [&Path; 2], notes: &mut Notes) -> Result<()> {
    let names: BTreeSet<_> = of.steps.iter().map(|s| s.info.name.clone()).collect();
    let mut kinds = meanings(files[0])?;
    let old: BTreeSet<_> = kinds.keys().cloned().collect();
    kinds.extend(meanings(files[1])?.into_iter().filter(|(name, _)| !old.contains(name)));
    let mut known = true;
    for (name, kind) in kinds.iter().filter(|(n, _)| names.contains(*n) || !old.contains(*n)) {
        match kind.split(' ').next().unwrap_or_default() {
            "unknown" => {
                known = false;
                notes.say("needs", format!(
                    "a meaning for {name} in spec/HairyCairoSpec/Improve/Operations.lean, with its proof"
                ));
            }
            "function" => {
                known = false;
                notes.say("needs", format!(
                    "a definition of {name}: the checker only knows that equal operands give equal results"
                ));
            }
            "request" => {
                known = false;
                notes.say("needs", format!(
                    "another claim: {name} is a request to the system, and the theorem keeps all requests"
                ));
            }
            _ => {}
        }
    }
    if known {
        notes.say("needs", "a law for this equation in spec/HairyCairoSpec/Improve/Names.lean: every operation has a meaning");
    }
    Ok(())
}

/// Look at one kind of use by itself.
fn judge(rule: &Rule, program: &Program, of: &Use) -> Result<Verdict> {
    let mut v = Verdict {
        notes: Notes::default(),
        saves: None,
        wrong: false,
        dearer: false,
        proved: false,
    };
    let alone = match fragment::build(&program.doc, &program.types, of) {
        Ok(alone) => alone,
        Err(why) => {
            v.notes.say("not run", format!("{why:#}. The verdicts on whole programs still count"));
            return Ok(v);
        }
    };
    let entries = Costs::from([(0, 1_000_000)]);
    let (new, moved, cert) = match pattern::apply(rule, &alone.doc, &entries, &Keep::default()) {
        Ok(product) => product,
        Err(why) => {
            v.notes
                .say("not run", format!("the rewritten use does not compile by itself: {why:#}"));
            return Ok(v);
        }
    };
    if cert["sites"].as_array().is_none_or(Vec::is_empty) {
        v.notes.say("not run", "the rule does not rewrite this use by itself");
        return Ok(v);
    }
    let scratch = Scratch::new(&std::env::temp_dir().canonicalize()?)?;
    let files = Files(&scratch);
    let [old, before] = files.write("old", &alone.doc, &entries)?;
    let [new, after] = files.write("new", &new, &moved)?;
    let programs = [old.as_path(), new.as_path()];
    let samples = alone.compare(&program.types, programs)?;
    report(&mut v, &alone, &program.types, programs, samples)?;
    match certificate::improves(programs, [&before, &after])? {
        None => {
            ensure!(
                !v.wrong && !v.dearer,
                "hc-check accepts a use that runs refute. Please report this as a soundness bug"
            );
            v.proved = true;
            v.notes.add(Basis::Proved, IMPROVES);
        }
        Some(why) => {
            v.notes.say("refused", format!("by the checker: {why}"));
            if !v.wrong && !v.dearer {
                needs(of, programs, &mut v.notes)?;
            }
        }
    }
    Ok(v)
}

/// What the runs show, with the smallest input that speaks against the rule.
fn report(
    v: &mut Verdict,
    alone: &Fragment,
    types: &Types,
    files: [&Path; 2],
    samples: Vec<Sample>,
) -> Result<()> {
    let total = count(samples.len(), "input");
    let saved = |s: &Sample| s.old.gas - s.new.gas;
    let all = samples.iter().map(saved);
    v.saves = all.clone().min().zip(all.max());
    let ways = paths(&samples);
    let wrong = |s: &Sample| s.old.values != s.new.values;
    let dearer = |s: &Sample| s.new.gas > s.old.gas;
    let bad = samples.iter().filter(|s| wrong(s)).count();
    v.wrong = bad > 0;
    v.dearer = !v.wrong && samples.iter().any(dearer);
    if !v.wrong {
        v.notes.add(Basis::Measured, format!("equal results on {total}"));
        for way in ways {
            v.notes.add(Basis::Measured, way);
        }
    }
    let mut samples = samples;
    if v.wrong {
        let at = samples.iter().position(wrong).context("no counterexample")?;
        let s = alone.shrink(types, files, samples.swap_remove(at), wrong)?;
        v.notes.add(
            Basis::Measured,
            format!("wrong on {bad} of {total}. The smallest found: {}", alone.show(&s.input)),
        );
        v.notes.add(
            Basis::Measured,
            format!("  before {}, after {}", fragment::outcome(&s.old), fragment::outcome(&s.new)),
        );
    } else if v.dearer {
        let at = samples.iter().position(dearer).context("no counterexample")?;
        let s = alone.shrink(types, files, samples.swap_remove(at), dearer)?;
        v.notes.add(
            Basis::Measured,
            format!("dearer with {}: {} -> {} gas", alone.show(&s.input), s.old.gas, s.new.gas),
        );
    }
    Ok(())
}

/// All uses of a rule in some programs.
struct Found {
    shapes: Vec<Shape>,
    /// Uses, functions, recorded runs and recorded calls of each program with a use.
    programs: BTreeMap<usize, (usize, BTreeSet<usize>, u64)>,
    calls: u64,
    unread: Vec<(usize, String)>,
}

fn survey(rule: &Rule, all: &[Source]) -> Found {
    let mut shapes: BTreeMap<Vec<String>, Shape> = BTreeMap::new();
    let mut found = Found { shapes: vec![], programs: BTreeMap::new(), calls: 0, unread: vec![] };
    for (i, source) in all.iter().enumerate() {
        let read = source.read().and_then(|p| Ok((pattern::uses(rule, &p.doc)?, p)));
        let (uses, program) = match read {
            Ok(read) => read,
            Err(why) => {
                found.unread.push((i, format!("{why:#}")));
                continue;
            }
        };
        found.calls += program.calls;
        for of in uses {
            let runs = program.visits.get(&of.call).copied().unwrap_or(0);
            let row = found.programs.entry(i).or_default();
            row.0 += 1;
            row.1.insert(of.function);
            row.2 += runs;
            let lines = fragment::text(&program.types, &of);
            let shape = shapes.entry(lines.clone()).or_insert_with(|| Shape {
                lines,
                uses: 0,
                programs: BTreeSet::new(),
                runs: 0,
                first: (i, of),
            });
            shape.uses += 1;
            shape.programs.insert(i);
            shape.runs += runs;
        }
    }
    found.shapes = shapes.into_values().collect();
    found.shapes.sort_by_key(|s| std::cmp::Reverse((s.runs, s.uses)));
    found
}

/// One run of the whole optimizer, or the reason why it failed.
fn optimized(program: &Program, rules: Option<&[String]>, extra: &[Contract]) -> Result<Value> {
    let dir = std::env::temp_dir().join(format!("hc-rule-{}", std::process::id()));
    let mut store = Store::open(&dir, false)?;
    let entries = store.path("given.entries.json");
    fs::write(&entries, encode(&json!(program.entries))?)?;
    let options = contract::Options {
        entry_costs: Some(&entries),
        source: None,
        rules,
        written: extra,
        allow_dearer: false,
        refund_yield: 100,
        require_rewrite: false,
        quiet: true,
    };
    let origin = Origin { path: &dir, sierra: program.bytes.clone(), facts: vec![] };
    contract::run(&mut store, &origin, &options)
}

fn gas(report: &Value) -> Result<[i64; 2]> {
    let of = |i: usize| report["estimated_gas"][i].as_i64().context("no estimate");
    Ok([of(0)?, of(1)?])
}

/// Try all uses in one program together, alone and with the other rules.
fn whole(rule: &Contract, program: &Program) -> Result<Notes> {
    let mut notes = Notes::default();
    let dir = std::env::temp_dir().join(format!("hc-rule-{}", std::process::id()));
    let mut store = Store::open(&dir, false)?;
    let trial = contract::trial(&mut store, rule, &program.bytes, &program.entries)?;
    drop(store);
    let offered = trial.kept.len() + trial.refused.len();
    if trial.kept.is_empty() {
        notes.say("refused", format!("no use of {offered}"));
    } else {
        notes.add(
            Basis::Proved,
            format!(
                "{} of {} accepted together: {IMPROVES}",
                trial.kept.len(),
                count(offered, "use")
            ),
        );
    }
    for (row, why) in trial.refused.iter().take(3) {
        notes.say("refused", format!("the use at statement {row}: {why}"));
    }
    if trial.refused.len() > 3 {
        notes.say("refused", format!("{} more", trial.refused.len() - 3));
    }
    if trial.kept.is_empty() {
        return Ok(notes);
    }
    let [old, new] = trial.prices;
    notes.add(
        Basis::Estimated,
        format!(
            "solved price {} -> {} gas, {} -> {} words",
            old.cost, new.cost, old.words, new.words
        ),
    );
    // The other rules without this one, and with it.
    let shipped = super::rules::CONTRACT.iter().any(|r| r.name == rule.name);
    let others: Vec<String> = super::rules::CONTRACT
        .iter()
        .filter(|r| r.stock && r.name != rule.name)
        .map(|r| r.name.to_owned())
        .collect();
    let mut all = others.clone();
    let extra = if shipped {
        all.push(rule.name.to_owned());
        vec![]
    } else {
        vec![*rule]
    };
    let without = optimized(program, Some(&others), &[])?;
    let with = optimized(program, Some(&all), &extra)?;
    let ([start, b], [_, c]) = (gas(&without)?, gas(&with)?);
    notes.add(
        Basis::Estimated,
        format!(
            "saved by the solved price: this rule {}, the other rules {}, all together {}",
            old.cost - new.cost,
            start - b,
            start - c
        ),
    );
    let used = with["rewrites"][rule.name].as_u64().unwrap_or(0);
    let used = usize::try_from(used)?;
    notes.add(
        Basis::Estimated,
        format!(
            "the best program that was found with all rules has {} of this one",
            count(used, "use")
        ),
    );
    Ok(notes)
}

fn chosen(options: &Options) -> Result<Vec<Rule>> {
    let name = options.rule.as_deref().context("no rule")?;
    if let Some(rule) = pattern::library()?.into_iter().find(|r| r.name == name) {
        return Ok(vec![rule]);
    }
    load(Path::new(name))
}

/// Try one rule. Whether no run speaks against it.
fn attempt(rule: &Rule, all: &[Source], options: &Options) -> Result<(bool, Value)> {
    say(format!("rule {}", rule.name));
    for line in rule.says.lines() {
        say(format!("  {line}"));
    }
    let found = survey(rule, all);
    let uses: usize = found.programs.values().map(|p| p.0).sum();
    let functions: usize = found.programs.values().map(|p| p.1.len()).sum();
    let runs: u64 = found.programs.values().map(|p| p.2).sum();
    let mut places = Notes::default();
    places.add(
        Basis::Reported,
        format!(
            "{} in {}, in {} of {}",
            count(uses, "use"),
            count(functions, "function"),
            found.programs.len(),
            count(all.len(), "program")
        ),
    );
    if found.calls > 0 {
        places.add(
            Basis::Measured,
            format!("they run {runs} times in {} recorded calls", found.calls),
        );
    }
    for (i, why) in found.unread.iter().take(3) {
        places.say("not read", format!("{}: {why}", all[*i].name));
    }
    if found.unread.len() > 3 {
        places.say("not read", format!("{} more", found.unread.len() - 3));
    }
    say("\nplaces");
    places.print("  ");
    let mut fine = true;
    let (mut kinds, mut estimate) = (Vec::new(), (0i128, 0i128));
    let shown = found.shapes.len().min(options.limit);
    if shown > 0 {
        say(format!(
            "\nkinds of use ({shown} of {}, by recorded runs, then by uses)",
            found.shapes.len()
        ));
    }
    for shape in found.shapes.iter().take(options.limit) {
        say(format!("\n  {}", shape.lines.join("\n  ")));
        let program = all[shape.first.0].read()?;
        let mut v = judge(rule, &program, &shape.first.1)?;
        fine &= !v.wrong && !v.dearer;
        let where_ =
            format!("{} in {}", count(shape.uses, "use"), count(shape.programs.len(), "program"));
        v.notes.0.insert(0, (Basis::Reported.word(), where_));
        if let Some((lo, hi)) = v.saves {
            estimate.0 += i128::from(lo) * i128::from(shape.runs);
            estimate.1 += i128::from(hi) * i128::from(shape.runs);
        }
        v.notes.print("    ");
        kinds.push(json!({
            "lines": shape.lines, "uses": shape.uses, "programs": shape.programs.len(),
            "runs": shape.runs, "saves": v.saves, "proved": v.proved, "wrong": v.wrong,
            "dearer": v.dearer, "notes": v.notes.json(),
        }));
    }
    if runs > 0 {
        say("\nrecorded calls");
        let mut notes = Notes::default();
        notes.add(
            Basis::Estimated,
            format!(
                "the kinds above save {} to {} gas: runs of each use times what it saves by itself",
                estimate.0, estimate.1
            ),
        );
        notes.print("  ");
    }
    let row = Contract::library(rule).map_or_else(|| Contract::written(rule.clone()), Ok)?;
    let mut order: Vec<_> = found.programs.iter().collect();
    order.sort_by_key(|(_, p)| std::cmp::Reverse((p.2, p.0)));
    let mut wholes = Vec::new();
    for (&i, _) in order.into_iter().take(options.judge) {
        say(format!("\nprogram {}", all[i].name));
        let notes = all[i].read().and_then(|p| whole(&row, &p)).unwrap_or_else(|why| {
            let mut notes = Notes::default();
            notes.say("not run", format!("{why:#}"));
            notes
        });
        notes.print("  ");
        wholes.push(json!({"program": all[i].name, "notes": notes.json()}));
    }
    let report = json!({
        "rule": rule.name, "text": rule.text, "programs": all.len(), "uses": uses,
        "programs_with_uses": found.programs.len(), "functions": functions, "runs": runs,
        "recorded_calls": found.calls, "places": places.json(), "kinds": kinds,
        "whole_programs": wholes,
    });
    Ok((fine, report))
}

pub(crate) fn run(options: &Options) -> ExitCode {
    report::live(!options.json);
    let mut inputs: Vec<&Path> = options.programs.iter().map(PathBuf::as_path).collect();
    inputs.extend(options.rule.as_deref().map(Path::new));
    let sink = Sink {
        command: "rule",
        json: options.json,
        report: options.report.as_ref(),
        markdown: None,
        inputs,
    };
    // The text was printed on the way.
    sink.run(|| test(options), |_| String::new(), |_| String::new())
        .unwrap_or_else(|error| problem::print("rule", options.json, ERROR, &error))
}

/// Try the rules. The answer is no if a run speaks against one.
fn test(options: &Options) -> Result<(Value, u8)> {
    let all = sources(&options.programs)?;
    let (mut fine, mut reports) = (true, Vec::new());
    if options.mine {
        reports.push(mine::run(&all, options.limit)?);
    } else {
        let rules = chosen(options)?;
        if rules.is_empty() {
            bail!("the file has no rule");
        }
        for (i, rule) in rules.iter().enumerate() {
            if i > 0 {
                say("");
            }
            let (ok, report) = attempt(rule, &all, options)?;
            fine &= ok;
            reports.push(report);
        }
    }
    let (result, code) = if fine { ("complete", 0) } else { ("finding", FINDING) };
    let next = (!fine).then_some(
        "correct the rule with the smallest input that is wrong or dearer, or exclude it with `when`",
    );
    let doc = json!({"format": "hc-rule/v1", "result": result, "next": next, "reports": reports});
    Ok((doc, code))
}
