//! `hc rule`: the optimization lab (docs/optimization-lab.md).
//!
//! It takes a rewrite that a text describes and says where it applies, what each kind of use saves
//! on every path, whether the proved checker accepts it, the smallest input on which it is wrong
//! or dearer, what a proof still needs, and how it combines with the other rules. `--mine` looks
//! for new candidates.
//!
//! Nothing here extends what the checker trusts. Each line of the report starts with its basis:
//! `proved` is a verdict of `hc-check` or of Lean for all inputs, `measured` comes from runs of the
//! pinned compiler's code, `estimated` from solved prices, and `reported` from the text of the programs.

mod aim;
mod fragment;
mod mine;
mod proof;
pub(crate) mod worth;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use anyhow::{Context, Result, bail, ensure};
use num_bigint::BigInt;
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
use crate::exit::{ERROR, FINDING, UNKNOWN};
use crate::problem;
use crate::report::{self, Basis, Sink, say};
use crate::scratch::Scratch;
use crate::smt::{Answer, Solver};
use crate::tool;
use aim::Aim;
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
    /// Try all uses together on this many programs, those with the most recorded runs first. This
    /// runs the whole optimizer several times for each. 0 leaves it out.
    #[arg(long, value_name = "COUNT", default_value_t = 3)]
    judge: usize,
    /// The built `spec` directory of this repository, with which Lean checks proofs.
    ///
    /// The rule becomes an equation, and Lean tries to prove it.
    #[arg(long, value_name = "SPEC", conflicts_with = "mine")]
    lean: Option<PathBuf>,
    /// A Lean file with a proof of the equation by hand, as `theorem proof`. If it does not exist,
    /// it gets the start of one.
    #[arg(long, value_name = "FILE", requires = "lean")]
    proof: Option<PathBuf>,
    /// An SMT solver, such as z3. It looks for an input on which the rule is wrong.
    ///
    /// The command writes the question for each kind of use, and the VM runs what the solver finds. That
    /// there is no such input is the word of the solver, and no proof.
    #[arg(long, value_name = "NAME", conflicts_with = "mine")]
    solver: Option<PathBuf>,
    /// Exit with 0 and not with 3 if something is unknown. The report still names it.
    ///
    /// A rule is unknown if no run tested it, or if no run took one of the branches of `find` and nothing
    /// says that none can.
    #[arg(long)]
    allow_unknown: bool,
    /// Print the full report as JSON.
    #[arg(long)]
    json: bool,
    /// Also write the JSON report to a file.
    ///
    /// It has the finished parts while the command runs.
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
    let rules = pattern::read(&text).with_context(|| file.display().to_string())?;
    pattern::check(&rules).with_context(|| file.display().to_string())?;
    Ok(rules)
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
    /// Nothing gives the prices of the entry points.
    open: bool,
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

/// Generous prices for the functions that no other one calls, for a program without prices.
///
/// A function without branches has exactly one price, and a cheaper version has another one. The
/// checker compares programs at equal prices, so the functions that it calls take its place. The
/// solver then finds its price. No function gets a price if another one with a price can call it.
fn guessed(p: &hc_sierra::SierraProgram) -> Costs {
    let by_id = |f| p.functions.iter().position(|g| g.id == f);
    let callee: BTreeMap<_, _> = p
        .libfuncs
        .iter()
        .filter_map(|d| {
            let user = d.long.args.iter().find_map(|a| match a {
                hc_sierra::GenericArg::UserFunc(f) => Some(*f),
                _ => None,
            });
            Some((d.id, by_id(user?)?))
        })
        .collect();
    let calls_of = |f: &hc_sierra::Function| {
        let next = p.functions.iter().map(|g| g.entry).filter(|e| *e > f.entry).min();
        let body = &p.statements[f.entry..next.unwrap_or(p.statements.len())];
        let calls = body.iter().filter_map(|s| match s {
            hc_sierra::Statement::Invoke(call) => Some(call),
            hc_sierra::Statement::Return(_) => None,
        });
        let forks = calls.clone().any(|call| call.branches.len() > 1);
        (forks, calls.filter_map(|call| callee.get(&call.libfunc).copied()).collect())
    };
    let bodies: Vec<(bool, BTreeSet<usize>)> = p.functions.iter().map(calls_of).collect();
    let open: Vec<_> = price::uncalled(p).into_iter().filter_map(|f| by_id(f.id)).collect();
    priced(&bodies, open).into_iter().map(|f| (p.functions[f].entry, 10_000_000)).collect()
}

/// Which functions get a price: from `open`, down through functions without a branch. Each function
/// has whether it has one, and what it calls.
fn priced(bodies: &[(bool, BTreeSet<usize>)], open: Vec<usize>) -> BTreeSet<usize> {
    let reach = |from: Vec<usize>, through: &dyn Fn(usize) -> bool| {
        let (mut seen, mut next) = (BTreeSet::new(), from);
        while let Some(f) = next.pop() {
            if seen.insert(f) && through(f) {
                next.extend(&bodies[f].1);
            }
        }
        seen
    };
    let mut found = reach(open, &|f| !bodies[f].0);
    found.retain(|f| bodies[*f].0);
    for f in found.clone() {
        // Of functions that call each other, the first one stays.
        if found.contains(&f) {
            let below = reach(bodies[f].1.iter().copied().collect(), &|_| true);
            found.retain(|g| *g == f || !below.contains(g));
        }
    }
    found
}

impl Source {
    fn read(&self) -> Result<Program> {
        let bytes =
            fs::read(&self.path).with_context(|| format!("reading {}", self.path.display()))?;
        let mut doc: Value = serde_json::from_slice(&bytes)?;
        let p = hc_sierra::parse_json(&bytes)?;
        let beside = |name: &str| self.path.with_file_name(name);
        let entries = beside("input.entries.json");
        let open = !entries.is_file();
        let entries = if open {
            guessed(&p)
        } else {
            hc_core::entry::parse(&fs::read_to_string(entries)?).map_err(anyhow::Error::msg)?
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
        Ok(Program { bytes, doc, types: Types::new(&p), entries, open, visits, calls })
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
    /// The least and the most gas that a run saves which gets to the lines of `find`.
    saves: Option<(i64, i64)>,
    /// All inputs, and those that get there.
    inputs: [usize; 2],
    wrong: bool,
    dearer: bool,
    proved: bool,
    /// Branches of the last line that no run took.
    unseen: Vec<usize>,
    /// What an SMT solver said.
    solver: Asked,
}

impl Verdict {
    /// No run took one of the branches, and neither the checker nor a solver says anything about it.
    fn untested(&self) -> bool {
        let covered = self.proved || matches!(self.solver, Asked::Right);
        !self.unseen.is_empty() && !covered && !self.wrong && !self.dearer
    }
}

/// The answer of an SMT solver about one kind of use.
enum Asked {
    /// The user named none.
    Nobody,
    /// It says that the rule is right.
    Right,
    /// It found this input.
    Wrong(Vec<BigInt>),
    /// It has no answer, or the rule has no form as a question.
    Open(String),
}

impl Asked {
    fn json(&self) -> Value {
        match self {
            Self::Nobody => Value::Null,
            Self::Right => json!({"answer": "no input makes the rule wrong"}),
            Self::Wrong(input) => {
                let input: Vec<_> = input.iter().map(ToString::to_string).collect();
                json!({"answer": "an input makes the rule wrong", "input": input})
            }
            Self::Open(why) => json!({"answer": null, "why": why}),
        }
    }
}

/// Ask the solver for an input on which the rule is wrong.
fn asked(
    rule: &Rule,
    (of, types): (&Use, &Types),
    alone: &Fragment,
    solver: Option<&Path>,
    scratch: &Scratch,
) -> Result<Asked> {
    let Some(program) = solver else { return Ok(Asked::Nobody) };
    let question = match pattern::question(rule, of, types, &alone.arguments) {
        Ok(question) => question,
        Err(why) => return Ok(Asked::Open(format!("{why:#}"))),
    };
    let names: Vec<_> = (0..alone.arguments.len()).map(|i| format!("x{i}")).collect();
    let solver = Solver { program, dir: scratch.path("") };
    Ok(match solver.ask(&question, &names)? {
        Answer::Nothing => Asked::Right,
        Answer::Open(why) => Asked::Open(why),
        Answer::Found(all) => {
            let value = |name| all.get(name).cloned().context("the solver left out a number");
            Asked::Wrong(names.iter().map(value).collect::<Result<_>>()?)
        }
    })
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
fn paths(samples: &[&Sample]) -> Vec<String> {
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
fn needs(rule: &Rule, of: &Use, files: [&Path; 2], notes: &mut Notes) -> Result<()> {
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
        notes.say(
            "needs",
            match pattern::Equation::of(rule) {
                Ok(_) => "a proved equation in spec/HairyCairoSpec/Improve/Rules.lean: every \
                          operation has a meaning. --lean SPEC writes it and tries to prove it"
                    .to_owned(),
                Err(why) => format!(
                    "a new kind of step in spec/HairyCairoSpec/Improve/Graph.lean, with its proof. \
                     An equation is not enough: {why:#}"
                ),
            },
        );
    }
    Ok(())
}

/// Look at one kind of use by itself.
fn judge(
    rule: &Rule,
    (doc, types): (&Value, &Types),
    of: &Use,
    solver: Option<&Path>,
) -> Result<Verdict> {
    let mut v = Verdict {
        notes: Notes::default(),
        saves: None,
        inputs: [0, 0],
        wrong: false,
        dearer: false,
        proved: false,
        unseen: vec![],
        solver: Asked::Nobody,
    };
    let alone = match fragment::build(doc, types, of) {
        Ok(alone) => alone,
        Err(why) => {
            v.notes.say("not run", format!("{why:#}"));
            return Ok(v);
        }
    };
    let entries = Costs::from([(0, 1_000_000)]);
    let done = pattern::explained(rule, &alone.doc, &entries, &Keep::default());
    let ((new, moved, cert), declined) = match done {
        Ok(done) => done,
        Err(why) => {
            v.notes
                .say("not run", format!("the rewritten use does not compile by itself: {why:#}"));
            return Ok(v);
        }
    };
    if cert["sites"].as_array().is_none_or(Vec::is_empty) {
        let why = declined.first().map_or_else(
            || "the pattern does not match these lines by themselves".to_owned(),
            |(_, why)| format!("the rule does not rewrite this use: {why}"),
        );
        v.notes.say("not run", why);
        return Ok(v);
    }
    let scratch = Scratch::new(&std::env::temp_dir().canonicalize()?)?;
    let files = Files(&scratch);
    v.solver = asked(rule, (of, types), &alone, solver, &scratch)?;
    let aim = Aim { of, types, arguments: &alone.arguments };
    let found = match &v.solver {
        Asked::Wrong(input) => Some(input.clone()),
        _ => None,
    };
    let ran = || -> Result<_> {
        let [old, before] = files.write("old", &alone.doc, &entries)?;
        let [new, after] = files.write("new", &new, &moved)?;
        let samples = alone.compare(&aim, [&old, &new], found)?;
        Ok(([old, new], [before, after], samples))
    };
    let (programs, [before, after], samples) = match ran() {
        Ok(ran) => ran,
        Err(why) => {
            v.notes.say("not run", format!("{why:#}"));
            return Ok(v);
        }
    };
    let programs = [programs[0].as_path(), programs[1].as_path()];
    let name = &of.steps.last().context("an empty use")?.info.name;
    let same = samples.iter().all(|s| match (aim.walk(&s.input), alone.end(&s.old)) {
        (Some(walk), end) => walk.end == end,
        (None, _) => true,
    });
    report(&mut v, &alone, types, programs, samples)?;
    let judged = certificate::improves(programs, [&before, &after])?;
    if v.saves.is_none() && judged.is_some() {
        return Ok(v);
    }
    word(&mut v, solver, same);
    match judged {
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
            if !v.wrong {
                unseen(&mut v, rule, name);
            }
            if !v.wrong && !v.dearer {
                needs(rule, of, programs, &mut v.notes)?;
            }
        }
    }
    Ok(v)
}

/// What the solver says about the rule, next to the runs. `same` says that the runs took the branches of
/// the table from which the question is.
fn word(v: &mut Verdict, solver: Option<&Path>, same: bool) {
    let Some(program) = solver else { return };
    let name = Solver { program, dir: PathBuf::new() }.name();
    if !same {
        v.solver = Asked::Open("its question does not describe the operations as they run".into());
    }
    match &v.solver {
        Asked::Nobody => {}
        Asked::Right => v.notes.add(
            Basis::Reported,
            format!(
                "{name} says that no numbers of these types make the rule wrong. Nothing here checks \
                 that answer, and it says nothing about gas"
            ),
        ),
        Asked::Wrong(_) if v.wrong => {
            v.notes.add(Basis::Measured, format!("{name} found an input too, and it is among these runs"));
        }
        Asked::Wrong(_) => {
            let why = "its input does not show a mistake on the VM, so the question is not right";
            v.notes.say("open", format!("no answer from {name}: {why}"));
            v.solver = Asked::Open(why.into());
        }
        Asked::Open(why) => v.notes.say("open", format!("no answer from {name}: {why}")),
    }
}

/// Say which branches of the replaced operation no run took, so that nothing tested the rule there.
fn unseen(v: &mut Verdict, rule: &Rule, name: &str) {
    if v.unseen.is_empty() {
        return;
    }
    let all: Vec<_> = v.unseen.iter().map(ToString::to_string).collect();
    let all = format!("branch {}", all.join(" or "));
    let excluded = rule.takes().is_some_and(|b| !v.unseen.contains(&b));
    let why = if matches!(v.solver, Asked::Right) {
        "The word of the solver covers it"
    } else if excluded {
        "The rule says that none can, and these runs do not show that. One that does would be a \
         counterexample"
    } else {
        "These runs say nothing about the rule there"
    };
    v.notes.say("open", format!("no run took {all} of {name}. {why}"));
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
    let reached: Vec<&Sample> = samples.iter().filter(|s| alone.end(&s.old).is_some()).collect();
    v.inputs = [samples.len(), reached.len()];
    if reached.is_empty() {
        let why = "after the lines before it, so nothing tested the rule. The conditions can be rare, or \
                   impossible together";
        v.notes.say("not run", format!("none of {total} gets to the line of `find` {why}"));
        return Ok(());
    }
    let ends: BTreeSet<_> = reached.iter().filter_map(|s| alone.end(&s.old)).collect();
    v.unseen = (0..alone.branches).filter(|b| !ends.contains(b)).collect();
    // The other runs end before, so they do not speak for the rule.
    let saved = |s: &&Sample| s.old.gas - s.new.gas;
    let all = reached.iter().map(saved);
    v.saves = all.clone().min().zip(all.max());
    let wrong = |s: &Sample| s.old.values != s.new.values;
    let dearer = |s: &Sample| s.new.gas > s.old.gas;
    let bad = samples.iter().filter(|s| wrong(s)).count();
    v.wrong = bad > 0;
    v.dearer = !v.wrong && samples.iter().any(dearer);
    if reached.len() < samples.len() {
        let text = format!("{} of {total} get to the line of `find`", reached.len());
        v.notes.add(Basis::Measured, text);
    }
    if !v.wrong {
        v.notes.add(Basis::Measured, format!("equal results on {}", count(reached.len(), "input")));
        for way in paths(&reached) {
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
        payer: if program.open { contract::Payer::Caller } else { contract::Payer::Host },
    };
    let origin = Origin { path: &dir, sierra: program.bytes.clone(), facts: vec![] };
    contract::run(&mut store, &origin, &options)
}

fn gas(report: &Value) -> Result<[i64; 2]> {
    let of = |i: usize| report["estimated_gas"][i].as_i64().context("no estimate");
    Ok([of(0)?, of(1)?])
}

/// Try all uses in one program together, alone and with the other rules. `told` gets the progress, since each
/// of the three steps can take minutes.
fn whole(text: &Rule, rule: &Contract, program: &Program, told: &dyn Fn(String)) -> Result<Notes> {
    let mut notes = Notes::default();
    if program.entries.is_empty() {
        notes.say(
            "not run",
            "no function of this program has a branch. Then each has one price, a cheaper version has \
             another one, and the checker compares programs at equal prices",
        );
        return Ok(notes);
    }
    let dir = std::env::temp_dir().join(format!("hc-rule-{}", std::process::id()));
    let mut store = Store::open(&dir, false)?;
    told("step 1 of 3, the checker on all uses of this rule alone".into());
    let trial = contract::trial(&mut store, rule, &program.bytes, &program.entries, program.open)?;
    drop(store);
    let offered = trial.kept.len() + trial.refused.len();
    if offered == 0 {
        let keep = Keep::default();
        let (_, declined) = pattern::explained(text, &program.doc, &program.entries, &keep)?;
        for (row, why) in declined.iter().take(3) {
            notes.say("not run", format!("the use at statement {row} is not rewritten: {why}"));
        }
        if declined.len() > 3 {
            notes.say("not run", format!("{} more", declined.len() - 3));
        }
    } else if trial.kept.is_empty() {
        notes.say("refused", format!("all {} that the rule rewrites", count(offered, "use")));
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
        let why = if why.contains("cannot enforce cost at statement") {
            "an entry point has no branch after this, so it has one price and not the given one. A caller \
             with a branch would do"
        } else {
            why
        };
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
    told(format!(
        "{} of {} accepted. Step 2 of 3, the optimizer with the other rules",
        trial.kept.len(),
        count(offered, "use")
    ));
    let without = optimized(program, Some(&others), &[])?;
    told("step 3 of 3, the optimizer with all rules".into());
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

/// What to do after a run that speaks against a rule.
const BAD: &str =
    "correct the rule with the smallest input that is wrong or dearer, or exclude it with `when`";
const REFUSED: &str = "finish the proof. `lake env lean` with the file of --proof, in the directory of --lean, shows what is left";
const UNTESTED: &str = "read after `not run` and `open` what no run tested. A program with a use of the rule (--on), a \
                        proof (--lean) or an SMT solver (--solver) can decide it";

/// Kinds of use with their verdicts.
#[derive(Default)]
struct Kinds {
    rows: Vec<Value>,
    /// How many ran, before and after the rewrite.
    ran: usize,
    /// How many the checker accepts. A proof needs no run.
    proved: usize,
    bad: bool,
    /// No run took one of the branches, and neither the checker nor a solver excludes it.
    unseen: bool,
    /// The least and the most that the recorded calls save, and the runs that have no answer.
    saves: (i128, i128),
    open: u64,
}

impl Kinds {
    /// A run came to the lines of `find`, or the checker accepts a use.
    fn tested(&self) -> bool {
        self.ran + self.proved > 0
    }

    /// The answer about a rule. Lean `refused` a proof by hand, or `proved` the equation.
    fn trial(&self, refused: bool, proved: bool) -> Trial {
        match self.tested() {
            _ if self.bad => Trial::Bad,
            _ if refused => Trial::Refused,
            false => Trial::Untested,
            // An equation covers all inputs.
            true if self.unseen && !proved => Trial::Untested,
            true => Trial::Fine,
        }
    }

    /// The checker accepts each kind that ran.
    fn accepted(&self) -> bool {
        let ran = |r: &&Value| !r["saves"].is_null();
        self.ran > 0 && self.rows.iter().filter(ran).all(|r| r["proved"] == true)
    }

    /// Judge one kind and print what came of it.
    fn add(
        &mut self,
        rule: &Rule,
        program: (&Value, &Types),
        (shape, made): (&Shape, bool),
        solver: Option<&Path>,
    ) -> Result<()> {
        say(format!("\n  {}", shape.lines.join("\n  ")));
        let mut v = judge(rule, program, &shape.first.1, solver)?;
        self.bad |= v.wrong || v.dearer;
        self.unseen |= v.untested();
        self.ran += usize::from(v.saves.is_some());
        self.proved += usize::from(v.proved);
        let places = if made {
            "no program has it. It is made from the text of the rule".to_owned()
        } else {
            format!("{} in {}", count(shape.uses, "use"), count(shape.programs.len(), "program"))
        };
        v.notes.0.insert(0, (Basis::Reported.word(), places));
        if let Some((lo, hi)) = v.saves {
            self.saves.0 += i128::from(lo) * i128::from(shape.runs);
            self.saves.1 += i128::from(hi) * i128::from(shape.runs);
        } else {
            self.open += shape.runs;
        }
        v.notes.print("    ");
        self.rows.push(json!({
            "lines": shape.lines, "uses": shape.uses, "programs": shape.programs.len(),
            "runs": shape.runs, "inputs": v.inputs[0], "reached": v.inputs[1], "saves": v.saves,
            "proved": v.proved, "wrong": v.wrong, "dearer": v.dearer, "branches_not_run": v.unseen,
            "solver": v.solver.json(), "made_from_text": made, "notes": v.notes.json(),
        }));
        Ok(())
    }

    /// Make uses for a rule that no program has a use of.
    fn sketch(&mut self, rule: &Rule, top: usize, solver: Option<&Path>) -> Result<()> {
        say("\nkinds of use, made from the text of the rule");
        let matches = |s: &pattern::Sketch| {
            let alone = fragment::build(&s.doc, &s.types, &s.of)?;
            ensure!(!pattern::uses(rule, &alone.doc)?.is_empty(), "the pattern does not match");
            // The pinned compiler may refuse some choices of types.
            let scratch = Scratch::new(&std::env::temp_dir().canonicalize()?)?;
            Files(&scratch).write("made", &alone.doc, &Costs::from([(0, 1_000_000)]))?;
            Ok(())
        };
        match pattern::sketches(rule, top, matches) {
            Ok(all) => {
                for pattern::Sketch { doc, types, of } in all {
                    let lines = fragment::text(&types, &of);
                    let programs = BTreeSet::new();
                    let shape = Shape { lines, uses: 0, programs, runs: 0, first: (0, of) };
                    self.add(rule, (&doc, &types), (&shape, true), solver)?;
                }
            }
            Err(why) => {
                let mut notes = Notes::default();
                notes.say("not run", format!("no use can be made: {why:#}"));
                notes.print("  ");
            }
        }
        Ok(())
    }

    /// What the kinds of use that ran save on the recorded calls.
    fn recorded(&self, runs: u64) -> Notes {
        let mut notes = Notes::default();
        if runs > 0 && self.ran > 0 {
            let (lo, hi) = self.saves;
            let text = format!(
                "the kinds above save {lo} to {hi} gas: runs of each use times what it saves by itself"
            );
            notes.add(Basis::Estimated, text);
        }
        if self.open > 0 {
            notes.say("not run", format!("{} runs are of kinds that did not run here", self.open));
        }
        notes
    }
}

/// Where the uses of a rule are.
fn places(found: &Found, all: &[Source], uses: usize, runs: u64) -> Notes {
    let functions: usize = found.programs.values().map(|p| p.1.len()).sum();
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
    places
}

/// What the runs of a rule say. The last one is the worst.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Trial {
    Fine,
    Untested,
    /// Lean refuses the proof by hand.
    Refused,
    Bad,
}

/// Try one rule. `save` gets the report after the
/// kinds of use and after each whole program.
fn attempt(
    rule: &Rule,
    all: &[Source],
    options: &Options,
    mut save: impl FnMut(&Value) -> Result<()>,
) -> Result<Trial> {
    let start = Instant::now();
    let told =
        |what: String| eprintln!("[{:>4} s] {}: {what}", start.elapsed().as_secs(), rule.name);
    say(format!("rule {}", rule.name));
    for line in rule.says.lines() {
        say(format!("  {line}"));
    }
    told(format!("looking for uses in {}", count(all.len(), "program")));
    let found = survey(rule, all);
    let uses: usize = found.programs.values().map(|p| p.0).sum();
    let runs: u64 = found.programs.values().map(|p| p.2).sum();
    let places = places(&found, all, uses, runs);
    say("\nplaces");
    places.print("  ");
    let mut kinds = Kinds::default();
    let shown = found.shapes.len().min(options.limit);
    if shown > 0 {
        say(format!(
            "\nkinds of use ({shown} of {}, by recorded runs, then by uses)",
            found.shapes.len()
        ));
    } else {
        told("making uses from the text".into());
        kinds.sketch(rule, options.limit, options.solver.as_deref())?;
    }
    for (i, shape) in found.shapes.iter().take(options.limit).enumerate() {
        told(format!("kind of use {} of {shown}", i + 1));
        let program = all[shape.first.0].read()?;
        let program = (&program.doc, &program.types);
        kinds.add(rule, program, (shape, false), options.solver.as_deref())?;
    }
    let recorded = kinds.recorded(runs);
    if !recorded.0.is_empty() {
        say("\nrecorded calls");
        recorded.print("  ");
    }
    if !kinds.tested() {
        say("\nNothing was tested, so nothing speaks for this rule or against it.");
    }
    let (mut refused, mut proved) = (false, false);
    let proof = match &options.lean {
        Some(spec) => {
            told("asking Lean".into());
            let proof = proof::prove(rule, spec, options.proof.as_deref(), kinds.ran > 0)?;
            refused = proof.refused;
            proved = proof.entry.is_some();
            say("\nproof");
            proof.notes.print("  ");
            // The checker has the equation if it accepts every kind that ran.
            if let Some(entry) = proof.entry.as_ref().filter(|_| !kinds.accepted()) {
                proof::next(entry);
            }
            proof.json
        }
        None => Value::Null,
    };
    let row = Contract::library(rule).map_or_else(|| Contract::written(rule.clone()), Ok)?;
    let mut order: Vec<_> = found.programs.iter().collect();
    order.sort_by_key(|(_, p)| std::cmp::Reverse((p.2, p.0)));
    order.truncate(options.judge);
    let mut report = json!({
        "rule": rule.name, "text": rule.text, "programs": all.len(), "uses": uses,
        "programs_with_uses": found.programs.len(),
        "functions": found.programs.values().map(|p| p.1.len()).sum::<usize>(), "runs": runs,
        "recorded_calls": found.calls, "places": places.json(), "kinds": kinds.rows,
        "tested": kinds.tested(),
        "every_branch_known": kinds.tested() && !kinds.unseen, "proof": proof,
        "recorded": recorded.json(),
        "whole_programs": [], "complete": order.is_empty(),
    });
    save(&report)?;
    if !order.is_empty() {
        say(format!(
            "\nThe answers above are complete. What follows tries {}, with several runs of the \
             optimizer for each. --judge 0 leaves it out.",
            count(order.len(), "whole program")
        ));
    }
    let last = order.len();
    for (n, (&i, _)) in order.into_iter().enumerate() {
        told(format!("whole program {} of {last}, {}", n + 1, all[i].name));
        say(format!("\nprogram {}", all[i].name));
        let notes =
            all[i].read().and_then(|p| whole(rule, &row, &p, &told)).unwrap_or_else(|why| {
                let mut notes = Notes::default();
                notes.say("not run", format!("{why:#}"));
                notes
            });
        notes.print("  ");
        if let Some(wholes) = report["whole_programs"].as_array_mut() {
            wholes.push(json!({"program": all[i].name, "notes": notes.json()}));
        }
        report["complete"] = json!(n + 1 == last);
        save(&report)?;
    }
    told("done".into());
    Ok(kinds.trial(refused, proved))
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
    sink.run(|| test(options, |report| sink.partial(report)), |_| String::new(), |_| String::new())
        .unwrap_or_else(|error| problem::print("rule", options.json, ERROR, &error))
}

/// The format of the report.
const FORMAT: &str = "hc-rule/v1";

/// Try the rules. The answer is no if a run speaks against one, or if Lean refuses a proof. It is
/// unknown if no run tested one. `save` gets the finished parts.
fn test(options: &Options, save: impl Fn(&Value) -> Result<()>) -> Result<(Value, u8)> {
    let doc = |result, next: Option<&str>, reports: &[Value]| json!({"format": FORMAT, "result": result, "next": next, "reports": reports});
    let all = sources(&options.programs)?;
    if options.mine {
        return Ok((doc(Some("complete"), None, &[mine::run(&all, options.limit)?]), 0));
    }
    let rules = chosen(options)?;
    if rules.is_empty() {
        bail!("the file has no rule");
    }
    ensure!(options.proof.is_none() || rules.len() == 1, "--proof takes a file with one rule");
    let (mut worst, mut reports) = (Trial::Fine, Vec::new());
    for (i, rule) in rules.iter().enumerate() {
        if i > 0 {
            say("");
        }
        reports.push(Value::Null);
        let trial = attempt(rule, &all, options, |report| {
            reports[i] = report.clone();
            save(&doc(None, None, &reports))
        })?;
        worst = worst.max(trial);
    }
    let (result, code, next) = match worst {
        Trial::Fine => ("complete", 0, None),
        Trial::Untested if options.allow_unknown => ("unknown", 0, Some(UNTESTED)),
        Trial::Untested => ("unknown", UNKNOWN, Some(UNTESTED)),
        Trial::Refused => ("finding", FINDING, Some(REFUSED)),
        Trial::Bad => ("finding", FINDING, Some(BAD)),
    };
    Ok((doc(Some(result), next, &reports), code))
}

#[cfg(test)]
mod tests {
    use super::priced;

    /// The functions with a price. Each row has whether it has a branch, and what it calls.
    fn of(rows: &[(bool, &[usize])], open: &[usize]) -> Vec<usize> {
        let bodies: Vec<_> =
            rows.iter().map(|(forks, calls)| (*forks, calls.iter().copied().collect())).collect();
        priced(&bodies, open.to_vec()).into_iter().collect()
    }

    #[test]
    fn a_function_without_a_branch_hands_its_price_down() {
        assert_eq!(of(&[(true, &[]), (true, &[0])], &[1]), [1]);
        assert_eq!(of(&[(true, &[]), (false, &[0]), (false, &[1])], &[2]), [0]);
        assert_eq!(of(&[(false, &[])], &[0]), [0_usize; 0]);
    }

    #[test]
    fn no_price_is_inside_another_one() {
        // 0 is called by 1, which has a price, and by 2, which cannot have one.
        assert_eq!(of(&[(true, &[]), (true, &[0]), (false, &[0])], &[1, 2]), [1]);
        // 0 and 1 call each other.
        assert_eq!(of(&[(true, &[1]), (true, &[0]), (false, &[0, 1])], &[2]), [0]);
        assert_eq!(of(&[(true, &[0])], &[0]), [0]);
    }
}
