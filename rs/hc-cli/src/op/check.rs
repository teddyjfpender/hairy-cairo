//! The checks of one specialisation.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command as Process;

use anyhow::{Context, Result, anyhow, bail, ensure};
use hc_compile::compiler::StatementInfo;
use hc_compile::describe::meaning::{self, Expected, Instance, Meaning, Names};
use hc_compile::describe::{Code as Body, Input as Mode, ParameterName};
use hc_compile::expression::{ApChange, CellExpr};
use hc_compile::gas::{ConstCost, Token, fixed_prices};
use hc_compile::libfuncs::trace;
use hc_compile::registry::{DeferredKind, RefInfo, SierraApChange};
use hc_sierra::GenericArg;
use num_bigint::BigInt;
use num_traits::One;
use serde_json::{Value as Json, json};

use super::document::stem;
use super::forge::{Search, Truth, search};
use super::goal::{Attempt, Goal, Supplied, goal};
use super::harness::{Harness, build, is_builtin};
use super::inputs::{Argument, Input, Inputs, Outputs, Random};
use super::path::{Code, Path as Route, Segment, Value, reduce};
use super::{Bench, Located, Options};
use crate::engine::lab::worth::{Replaced, Worth, worth};
use crate::report::Basis;

/// What one branch costs.
#[derive(Debug, Clone)]
pub(super) struct Branch {
    pub(super) label: &'static str,
    pub(super) line: usize,
    pub(super) price: Option<(ConstCost, BTreeMap<Token, i64>)>,
    pub(super) ap: Option<usize>,
    /// The least and the most steps of a path.
    pub(super) steps: [usize; 2],
    /// Range checks of the dearest path.
    pub(super) checks: usize,
    pub(super) holes: usize,
    /// Inputs that ended here.
    pub(super) hits: usize,
}

pub(super) struct Report {
    pub(super) operation: String,
    pub(super) name: String,
    pub(super) line: usize,
    /// The word for how it is known, the check and its result.
    pub(super) checks: Vec<(&'static str, &'static str, String)>,
    pub(super) failures: Vec<Located>,
    /// Advice that fails no check.
    pub(super) notes: Vec<Located>,
    pub(super) branches: Vec<Branch>,
    pub(super) harness: Option<Harness>,
    pub(super) goal: Option<Goal>,
    /// What the meaning assumes about the inputs.
    pub(super) given: Option<String>,
    /// The proof of the goal that Lean accepts.
    pub(super) proof: Option<String>,
    /// What Lean says about the automatic proof if it does not get through, and the file in which
    /// a proof by hand was looked for.
    pub(super) left: Option<(String, Option<PathBuf>)>,
    /// The dishonest run that was found, for the page.
    pub(super) forgery: Option<String>,
    /// What it would save on recorded calls.
    pub(super) worth: Option<Worth>,
    /// Output cells that the meaning leaves open, in words.
    pub(super) loose: Vec<String>,
    /// Types of outputs whose values nothing here knows.
    pub(super) untyped: BTreeSet<String>,
    /// A run has a result that is not the right one.
    pub(super) refuted: bool,
}

impl Report {
    fn new(id: &str, line: usize) -> Self {
        Self {
            operation: id.to_owned(),
            name: id.to_owned(),
            line,
            checks: vec![],
            failures: vec![],
            notes: vec![],
            branches: vec![],
            harness: None,
            goal: None,
            given: None,
            proof: None,
            left: None,
            forgery: None,
            worth: None,
            loose: vec![],
            untyped: BTreeSet::new(),
            refuted: false,
        }
    }

    fn good(&mut self, basis: Basis, what: &'static str, text: impl Into<String>) {
        self.checks.push((basis.word(), what, text.into()));
    }

    /// A check that did not run says nothing about the operation.
    fn open(&mut self, what: &'static str, text: impl Into<String>) {
        self.checks.push(("unknown", what, text.into()));
    }

    fn bad(&mut self, line: impl Into<Option<usize>>, why: impl Into<String>) {
        let line = line.into().or(Some(self.line));
        self.failures.push(Located::new(line, why));
    }

    pub(super) fn text(&self, bench: &Bench) -> String {
        let origin = bench.origin(&self.operation).word();
        let place = bench.place(&self.operation);
        let mut out = format!("{} ({place}:{}, {origin})\n", self.name, self.line);
        let at = |f: &Located| {
            let file = if f.meaning { &bench.file } else { place };
            format!("{file}:{}", f.line.unwrap_or(self.line))
        };
        for (basis, what, text) in &self.checks {
            let _ = writeln!(out, "  {basis:<9} {what:<10} {text}");
        }
        for b in &self.branches {
            let _ = writeln!(out, "  estimated {:<10} {}", b.name(), b.cost());
            let ended = count(b.hits, "input");
            let _ = writeln!(out, "  measured  {:<10} {ended} ended here", b.name());
        }
        let _ = writeln!(out, "  proved    {}", self.proved());
        for f in &self.notes {
            let _ = writeln!(out, "note {}: {}", at(f), f.why);
        }
        for f in &self.failures {
            let _ = writeln!(out, "FAIL {}: {}", at(f), f.why);
        }
        out
    }

    /// What is proved, in words. The theorem is about runs that leave the code. It does not say
    /// that there is one.
    pub(super) fn proved(&self) -> String {
        if self.proof.is_none() {
            return match &self.left {
                Some((_, Some(path))) => format!(
                    "nothing: the automatic proof does not get through, and there is no proof by \
                     hand at {}",
                    path.display()
                ),
                Some((_, None)) => {
                    "nothing: the automatic proof does not get through. -o DIR writes what is left, \
                     and --proofs DIR takes a proof by hand"
                        .into()
                }
                None if self.goal.is_some() && self.failures.is_empty() => {
                    "nothing. --lean SPEC tries it".into()
                }
                None => "nothing".into(),
            };
        }
        let inputs = match &self.given {
            Some(condition) => format!("inputs of its types with {condition}"),
            None => "all inputs of its types".to_owned(),
        };
        let mut left = String::new();
        if !self.loose.is_empty() {
            let _ = write!(
                left,
                ". It says nothing about the value of {}",
                self.loose.join(", or of ")
            );
        }
        if !self.untyped.is_empty() {
            let types: Vec<_> = self.untyped.iter().collect();
            let _ = write!(left, ". It does not say that outputs are valid as {}", list(&types));
        }
        format!(
            "no wrong result, by Lean: for {inputs}, every run that leaves the code gives what the \
             meaning says, whatever the prover writes{left}. Not proved: that each input has such a run. \
             It is about arguments in a function's parameter cells, and no certificate uses it"
        )
    }

    /// A proof and a run that refutes it cannot both be right. Then neither counts.
    fn settle(&mut self) {
        if self.refuted && self.proof.take().is_some() {
            self.bad(
                None,
                "Lean accepts a proof that there is no wrong result, and a run has one. So hc op has a \
                 fault: the goal and the run do not mean the same. Do not trust either, and report it",
            );
        }
    }

    /// Adds what the operation would save in place of the code that `replaces` names.
    pub(super) fn estimate(&mut self, bench: &Bench, programs: &[PathBuf]) -> Result<()> {
        let Some(block) = bench.extra.replaced.get(&self.operation) else { return Ok(()) };
        let prices: Option<Vec<_>> = self.branches.iter().map(|b| b.price.clone()).collect();
        let (Some(prices), Some(h), true) = (prices, &self.harness, self.failures.is_empty())
        else {
            let why = "no estimate for recorded calls: a check failed, or the price is not fixed";
            self.notes.push(Located::meaning(block.line, why));
            return Ok(());
        };
        let gives = bench.ds.results(&self.operation).into_iter().map(str::to_owned).collect();
        let takes = bench.ds.parameters(&self.operation).unwrap_or_default();
        let takes = takes.into_iter().zip(&h.libfunc.sig.params);
        let takes = takes.filter(|(_, t)| !is_builtin(&h.program, **t));
        let takes = takes.flat_map(|((_, name), _)| match name {
            ParameterName::Cells(names) => names,
            ParameterName::Whole(_) | ParameterName::Buffer(_) => vec![],
        });
        let of = Replaced {
            operation: &self.operation,
            line: block.line,
            lines: &block.lines,
            takes: takes.map(str::to_owned).collect(),
            gives,
        };
        let worth = worth(programs, &of, &prices)?;
        let (found, ran, estimate) = worth.text();
        self.good(Basis::Compared, "places", found);
        self.good(Basis::Measured, "recorded", ran);
        if let Some(text) = estimate {
            self.good(Basis::Estimated, "worth", text);
        }
        self.worth = Some(worth);
        Ok(())
    }

    pub(super) fn json(&self) -> Json {
        let branch = |b: &Branch| {
            let price = b.price.as_ref().map(|(p, tokens)| {
                let tokens: BTreeMap<_, _> =
                    tokens.iter().map(|(t, n)| (format!("{t:?}"), *n)).collect();
                json!({"steps": p.steps, "range_checks": p.range_checks,
                       "range_checks96": p.range_checks96, "holes": p.holes, "gas": p.value(),
                       "builtins": tokens})
            });
            json!({"label": b.label, "line": b.line, "declared": price, "ap": b.ap,
                   "steps": b.steps, "range_checks": b.checks, "holes": b.holes, "runs": b.hits})
        };
        let row = |f: &Located| json!({"line": f.line, "why": f.why});
        json!({
            "operation": self.name,
            "line": self.line,
            "checks": self.checks.iter().map(|(basis, what, text)| json!({
                "basis": basis,
                "check": what, "result": text})).collect::<Vec<_>>(),
            "branches": self.branches.iter().map(branch).collect::<Vec<_>>(),
            "failures": self.failures.iter().map(row).collect::<Vec<_>>(),
            "notes": self.notes.iter().map(row).collect::<Vec<_>>(),
            "given": self.given,
            "recorded_calls": self.worth.as_ref().map(Worth::json),
            "proved": self.proof.is_some(),
            "left_open": self.loose,
            "unknown_types": self.untyped,
            "proof_says": self.proof.as_ref().map(|_| self.proved()),
            "left_to_prove": self.left.as_ref().map(|(left, _)| left),
        })
    }
}

impl Branch {
    pub(super) fn name(&self) -> String {
        if self.label.is_empty() { "main".into() } else { format!("@{}", self.label) }
    }

    pub(super) fn cost(&self) -> String {
        let [low, high] = self.steps;
        let steps = if low == high { high.to_string() } else { format!("{low} to {high}") };
        let price = self
            .price
            .as_ref()
            .map_or_else(String::new, |(p, _)| format!(", price {} gas", p.value()));
        format!(
            "{steps} steps, {}, {}{price}",
            count(self.checks, "range check"),
            count(self.holes, "memory hole")
        )
    }
}

/// The output cells that the meaning leaves open, as words for a report.
fn loose(meaning: &Meaning) -> Vec<String> {
    let cells = meaning.open().into_iter().map(|(label, i, owed)| {
        let branch = if label.is_empty() { "main".to_owned() } else { format!("@{label}") };
        let why = if owed { "owed(..): a later operation has to check it" } else { "`_`" };
        format!("output cell {i} of {branch} ({why})")
    });
    cells.collect()
}

fn numbers(cells: &[String]) -> Vec<BigInt> {
    cells.iter().filter_map(|cell| cell.parse().ok()).collect()
}

/// `1 step`, `2 steps`.
pub(super) fn count(n: usize, what: &str) -> String {
    format!("{n} {what}{}", if n == 1 { "" } else { "s" })
}

/// A list with `, ` between the items.
pub(super) fn list<T: ToString>(items: &[T]) -> String {
    items.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ")
}

/// One specialisation to check.
pub(super) struct Job<'a> {
    pub(super) bench: &'a Bench,
    pub(super) instance: &'a Instance,
    pub(super) options: &'a Options,
    pub(super) dir: &'a Path,
}

impl Job<'_> {
    /// Runs every check. Later checks are left out when one that they need fails.
    pub(super) fn run(&self) -> Result<Report> {
        let (ds, id) = (&self.bench.ds, self.instance.operation);
        let (line, _) = ds.lines(id).ok_or_else(|| anyhow!("no operation {id}"))?;
        let mut report = Report::new(id, line);
        report.given = self.bench.given(id).map(|(_, condition)| condition);
        match build(ds, id, &self.instance.arguments) {
            Ok(harness) => {
                report.name = harness.program.libfunc_name(hc_sierra::LibfuncId(0));
                self.description(&harness, &mut report)?;
                report.harness = Some(harness);
            }
            Err(problems) => problems.into_iter().for_each(|p| report.bad(p.line, p.why)),
        }
        report.settle();
        Ok(report)
    }

    /// What needs no run: both backends, the signature and the price. Then the rest.
    fn description(&self, harness: &Harness, report: &mut Report) -> Result<()> {
        let (ds, id, line) = (&self.bench.ds, self.instance.operation, report.line);
        let declared = ds.lines(id).map(|(_, branches)| branches).unwrap_or_default();
        // The labels and lines of `branch each ..` do not map to branches one by one.
        if declared.len() != harness.libfunc.sig.branches.len() {
            report.bad(line, "the workbench needs a fixed number of branches");
            return Ok(());
        }
        let words = harness.compiled.statements[0].end;
        let hints: usize = harness.code().iter().map(|(_, i)| i.hints.len()).sum();
        match harness.compare(&self.bench.text, self.dir, &crate::tool("HC_HS", "hc-hs")) {
            Ok(()) => report.good(
                Basis::Compared,
                "backends",
                format!(
                    "the Rust and Haskell backends emit the same {} and {}",
                    count(words, "word"),
                    count(hints, "hint")
                ),
            ),
            Err(e) => report.bad(line, e.to_string()),
        }
        let branch = |((line, label), price): (&(usize, &'static str), _)| Branch {
            label,
            line: *line,
            price,
            ap: None,
            steps: [0, 0],
            checks: 0,
            holes: 0,
            hits: 0,
        };
        report.branches = declared.iter().zip(fixed_prices(&harness.libfunc)).map(branch).collect();
        let Some(names) = ds.parameters(id) else {
            report.bad(line, "the workbench needs a fixed number of parameters");
            return Ok(());
        };
        let names: Vec<ParameterName> = names.into_iter().map(|(_, n)| n).collect();
        let inputs = match Inputs::new(harness, names, &ds.generics(id).unwrap_or_default()) {
            Ok(inputs) => inputs,
            Err(e) => {
                report.bad(line, e.to_string());
                return Ok(());
            }
        };
        if let Some(name) = inputs.ambiguous() {
            let why = format!("rename a parameter: {name} is also the name of another cell");
            report.bad(line, why);
            return Ok(());
        }
        let statement = &harness.compiled.statements[0];
        references(harness, statement, report);
        match code(harness, &inputs, statement).paths(&arguments(&inputs, None)) {
            Ok(paths) => costs(harness, &inputs, &paths, report),
            Err(e) => report.bad(line, format!("cost not checked: {e}")),
        }
        self.behaviour(harness, &inputs, report)
    }

    /// Compares the code with the meaning, and with the official operation if there is one.
    fn behaviour(&self, harness: &Harness, inputs: &Inputs, report: &mut Report) -> Result<()> {
        let id = self.instance.operation;
        let Some(meaning) = self.bench.extra.meanings.get(id) else {
            let own = Some(report.line).filter(|_| self.bench.own.contains(id));
            let why = format!("nothing says what it computes: add `meaning {id}`");
            report.failures.push(Located::meaning(own.or(Some(self.instance.line)), why));
            return Ok(());
        };
        let mut known = true;
        for (at, label) in meaning.labels() {
            if !report.branches.iter().any(|b| b.label == label) {
                let why = format!("the operation has no branch @{label}");
                report.failures.push(Located::meaning(at, why));
                known = false;
            }
        }
        if !known {
            return Ok(());
        }
        let lines = match &harness.libfunc.code {
            Body::Template(t) => trace(t).map_err(|(_, e)| anyhow!(e))?.lines,
            _ => vec![],
        };
        let ranges = ranges(self.bench, id, harness);
        let types = (0..report.branches.len()).map(|b| Outputs::new(harness, b));
        let types = types.collect::<Result<Vec<_>>>()?;
        report.untyped = types.iter().flat_map(|t| t.unknown.iter().cloned()).collect();
        report.loose = loose(meaning);
        if !report.untyped.is_empty() {
            let unknown: Vec<_> = report.untyped.iter().collect();
            let text = format!("not checked that outputs are valid as {}", list(&unknown));
            report.open("types", text);
        }
        let runs = Runs {
            types: &types,
            bench: self.bench,
            meaning,
            ranges: &ranges,
            harness,
            inputs,
            lines: &lines,
            dir: self.dir,
        };
        self.lean(&runs, report)?;
        let Some((cases, undefined)) = self.cases(&runs, report) else { return Ok(()) };
        if cases.is_empty() {
            let line = report.given.as_ref().and(self.bench.given(id)).map(|(line, _)| line);
            let why = format!(
                "none of {undefined} inputs has {}. So no run tests the operation, and a proof could be \
                 about no input at all",
                report.given.as_deref().unwrap_or("`given`")
            );
            report.failures.push(Located::meaning(line.or(Some(meaning.line)), why));
            report.proof = None;
            return Ok(());
        }
        let outcomes = runs.honest(&cases)?;
        if runs.compare(&cases, &outcomes, report) {
            let mut text =
                format!("{} on cairo-vm agree with the meaning", count(cases.len(), "run"));
            if report.untyped.is_empty() {
                text += " and the types of the outputs";
            }
            if undefined > 0 {
                let given = report.given.as_deref().unwrap_or("`given`");
                let _ = write!(text, " ({undefined} other inputs do not have {given})");
            }
            runs.ways(&outcomes, &mut text, report);
            report.good(Basis::Measured, "runs", text);
            let code = code(harness, inputs, &harness.compiled.statements[0]);
            runs.dishonest(&code, &cases, &outcomes, self.options.search, report)?;
        }
        if let Some(official) = meaning.like {
            runs.like(&self.instance.arguments, official, &cases, &outcomes, report)?;
        }
        Ok(())
    }

    /// Inputs with what the meaning says for them, and how many inputs do not meet `given`.
    /// `None` if the meaning has no answer for one, which is a failure.
    fn cases(&self, runs: &Runs<'_>, report: &mut Report) -> Option<(Cases, usize)> {
        let (inputs, limit) = (runs.inputs, self.options.inputs);
        let random = &mut Random(self.options.seed);
        let mut expect = |input: Input, cases: &mut Cases| {
            let names = inputs.names(&input);
            match runs.meaning.evaluate(&self.bench.ds, &names, runs.ranges) {
                Ok(expected) => {
                    let defined = expected.map(|e| cases.push((input, e))).is_some();
                    Some(usize::from(!defined))
                }
                Err((at, why)) => {
                    let why = format!("{why}, for {}", inputs.show(&input));
                    report.failures.push(Located::meaning(at, why));
                    None
                }
            }
        };
        let (mut cases, mut undefined) = (Vec::new(), 0);
        for input in inputs.generate(4 * limit, random) {
            undefined += expect(input, &mut cases)?;
        }
        // Few inputs meet a narrow `given`. Others are next to these.
        for _ in 0..8 * limit {
            if cases.is_empty() || cases.len() >= limit {
                break;
            }
            let start = &cases[random.below(cases.len())].0;
            if let Some(input) = inputs.near(start, random)
                && cases.iter().all(|(old, _)| *old != input)
            {
                undefined += expect(input, &mut cases)?;
            }
        }
        let code = code(runs.harness, inputs, &runs.harness.compiled.statements[0]);
        for input in inputs.aimed(&code, limit / 4, random) {
            if cases.iter().all(|(old, _)| *old != input) {
                undefined += expect(input, &mut cases)?;
            }
        }
        Some((balanced(cases, limit), undefined))
    }

    /// States the Lean goal, and lets Lean check it and its proof.
    fn lean(&self, runs: &Runs<'_>, report: &mut Report) -> Result<()> {
        if runs.lines.is_empty() {
            return Ok(());
        }
        let stated = goal(
            runs.harness,
            runs.inputs,
            &report.branches,
            runs.meaning,
            &self.bench.ds,
            runs.ranges,
        );
        let goal = match stated {
            Ok(goal) => goal,
            Err((line, why)) => {
                let line = line.or(Some(runs.meaning.line));
                report.notes.push(Located::meaning(line, format!("no Lean goal: {why}")));
                return Ok(());
            }
        };
        if let (Some(spec), true) = (&self.options.lean, report.failures.is_empty()) {
            let path = |dir: &PathBuf| dir.join(format!("{}.lean", stem(&report.name)));
            let path = self.options.proofs.as_ref().map(path);
            let supplied = match path.clone().filter(|p| p.exists()) {
                Some(path) => Some(Supplied { text: std::fs::read_to_string(&path)?, path }),
                None => None,
            };
            match goal.prove(&report.name, supplied.as_ref(), spec, self.dir) {
                Ok(Attempt::Holds(proof)) => report.proof = Some(proof),
                Ok(Attempt::Open(left)) => report.left = Some((left, path)),
                Err(e) => report.bad(None, e.to_string()),
            }
        }
        report.goal = Some(goal);
        Ok(())
    }
}

/// Inputs with what the meaning says for them.
type Cases = Vec<(Input, Expected)>;

/// Up to `n` cases, with the same share for every branch as far as there are enough.
fn balanced(cases: Cases, n: usize) -> Cases {
    let mut sides: BTreeMap<&str, Cases> = BTreeMap::new();
    for case in cases {
        sides.entry(case.1.label).or_default().push(case);
    }
    let mut sides: Vec<_> = sides.into_values().collect();
    sides.sort_by_key(Vec::len);
    let mut out = Vec::new();
    let mut left = sides.len();
    for side in sides {
        let share = (n - out.len()) / left;
        left -= 1;
        // The edges come first and aimed inputs last, so both ends of the list count.
        let skip = side.len().saturating_sub(share);
        let half = share / 2;
        out.extend(
            side.into_iter()
                .enumerate()
                .filter(|(i, _)| *i < half || *i >= half + skip)
                .map(|c| c.1),
        );
    }
    out
}

fn ranges(bench: &Bench, id: &str, h: &Harness) -> BTreeMap<String, (BigInt, BigInt)> {
    let names = bench.ds.generics(id).unwrap_or_default();
    let ranges = names.iter().zip(&h.libfunc.args).filter_map(|(name, arg)| {
        let GenericArg::Type(t) = arg else { return None };
        let range = h.registry.type_range(*t)?;
        Some(((*name).to_owned(), (range.lower, range.upper)))
    });
    ranges.collect()
}

/// The operation's code with the exits of the harness.
fn code<'a>(h: &'a Harness, inputs: &Inputs, statement: &'a StatementInfo) -> Code<'a> {
    let builtins = inputs.arguments.iter().filter_map(|a| match a {
        Argument::Builtin(name) => Some(name.clone()),
        Argument::Cells { .. } => None,
    });
    Code {
        instructions: h.code().into_iter().collect(),
        exits: statement.branches.iter().map(|b| h.compiled.statements[b.target].start).collect(),
        outputs: statement.branches.iter().map(|b| b.refs.as_slice()).collect(),
        builtins: builtins.collect(),
    }
}

/// The cells of the arguments for an input, or without values.
fn arguments(inputs: &Inputs, input: Option<&Input>) -> Vec<Option<Value>> {
    let known = |i: usize| input.map(|v| v[i].clone());
    inputs.places(&(0..inputs.width()).map(known).collect::<Vec<_>>())
}

/// Compares what the signature says about each output's place with the emitted references.
fn references(h: &Harness, statement: &StatementInfo, report: &mut Report) {
    let mut wrong = Vec::new();
    // Outputs and `ap` changes with a promise that this function can check, and all others.
    let (mut outputs, mut moves) = ([0, 0], [0, 0]);
    for ((branch, sig), row) in
        statement.branches.iter().zip(&h.libfunc.sig.branches).zip(&mut report.branches)
    {
        let ApChange::Known(ap) = branch.ap_change else {
            outputs[1] += branch.refs.len();
            moves[1] += 1;
            continue;
        };
        row.ap = Some(ap);
        moves[usize::from(sig.ap_change != SierraApChange::Known(true))] += 1;
        let mut fresh: Vec<(usize, &[CellExpr])> = Vec::new();
        for (i, (cells, var)) in branch.refs.iter().zip(&sig.vars).enumerate() {
            let mut checked = true;
            let all = |f: fn(&CellExpr) -> bool| cells.iter().all(f);
            let holds = match &var.reference {
                RefInfo::NewTempVar(n) => {
                    fresh.push((*n, cells));
                    true
                }
                RefInfo::SimpleDerefs | RefInfo::NewLocalVar => {
                    all(|c| matches!(c, CellExpr::Deref(_)))
                }
                RefInfo::ZeroSized => cells.is_empty(),
                RefInfo::Deferred(DeferredKind::Const) => all(|c| matches!(c, CellExpr::Imm(_))),
                RefInfo::Deferred(DeferredKind::AddConst) => all(|c| {
                    matches!(
                        c,
                        CellExpr::Deref(_)
                            | CellExpr::BinOp(
                                hc_compile::expression::CellOperator::Add,
                                _,
                                hc_casm::DerefOrImm::Imm(_)
                            )
                    )
                }),
                RefInfo::SameAsParam(_) | RefInfo::PartialParam(_) | RefInfo::Deferred(_) => {
                    checked = false;
                    true
                }
            };
            outputs[usize::from(!checked)] += 1;
            if !holds {
                let shown = list(cells);
                wrong.push((row.line, format!("output {i} is {shown}, not {:?}", var.reference)));
            }
        }
        fresh.sort_by_key(|(n, _)| *n);
        let cells: Vec<_> = fresh.iter().flat_map(|(_, cells)| cells.iter()).collect();
        let total = i16::try_from(cells.len()).unwrap_or(i16::MAX);
        let on_top = cells
            .iter()
            .zip(-total..)
            .all(|(c, offset)| **c == CellExpr::Deref(hc_casm::CellRef::ap(offset)));
        if !on_top {
            wrong.push((
                row.line,
                format!("its tmp outputs are at {}, not at the top of the stack", list(&cells)),
            ));
        }
        if sig.ap_change == (SierraApChange::Known(true)) && ap != cells.len() {
            wrong.push((
                row.line,
                format!("`newvars` promises that ap moves by its {total} tmp cells, not by {ap}"),
            ));
        }
    }
    if wrong.is_empty() {
        // The parts that there are, such as `2 outputs and 1 ap change`.
        let parts = |i: usize| {
            let all = [(outputs[i], "output"), (moves[i], "ap change")];
            let some = all.into_iter().filter(|(n, _)| *n > 0).map(|(n, what)| count(n, what));
            some.collect::<Vec<_>>().join(" and ")
        };
        let (closed, open) = (parts(0), parts(1));
        let mut text = if closed.is_empty() {
            "nothing that the workbench can compare".to_owned()
        } else {
            format!("the places of {closed} match the code")
        };
        if !open.is_empty() {
            let _ = write!(text, ". Not compared: {open}");
        }
        report.good(Basis::Compared, "signature", text);
    }
    for (line, why) in wrong {
        report.bad(line, why);
    }
}

/// The memory holes of a path that the price does not pay for.
fn unpaid(row: &Branch, price: &ConstCost) -> Option<Located> {
    let left = i64::try_from(row.holes).unwrap_or(i64::MAX);
    let why = format!(
        "a path leaves {}, and the price pays for {}. Each costs the prover {} gas. `hole {left}` in the \
         cost lets the caller pay",
        count(row.holes, "memory hole"),
        price.holes,
        ConstCost { holes: 1, ..ConstCost::default() }.value(),
    );
    (left > price.holes).then(|| Located::new(row.line, why))
}

/// The declared slack of the builtin pointers.
fn slack(h: &Harness, kinds: &[&str], paths: &[Route], report: &mut Report) {
    // The slack of a buffer is one less than the most cells written.
    let modes = match &h.libfunc.code {
        Body::Template(t) => t.inputs.iter().flatten().copied().collect::<Vec<_>>(),
        _ => vec![],
    };
    let slacks = modes.iter().filter_map(|m| if let Mode::Buffer(n) = m { Some(*n) } else { None });
    for (i, slack) in slacks.enumerate().take(kinds.len()) {
        let most = paths.iter().map(|p| p.written(i)).max().unwrap_or(0);
        let needed = i64::try_from(most).unwrap_or(i64::MAX) - 1;
        if slack < needed {
            let name = kinds[i];
            let why = format!(
                "the parameter {name}+{slack} should be +{needed} for {most} cells. As it is, a \
                 pointer with an offset near 2^15 fails inside the compiler"
            );
            report.notes.push(Located::new(report.line, why));
        }
    }
}

fn costs(h: &Harness, inputs: &Inputs, paths: &[Route], report: &mut Report) {
    let kinds: Vec<_> = inputs
        .arguments
        .iter()
        .filter_map(|a| if let Argument::Builtin(name) = a { Some(name.as_str()) } else { None })
        .collect();
    let mut wrong = Vec::new();
    let mut open = BTreeSet::new();
    let mut cheap = Vec::new();
    for (b, row) in report.branches.iter_mut().enumerate() {
        let mine: Vec<_> = paths.iter().filter(|p| p.branch == b).collect();
        let Some(low) = mine.iter().map(|p| p.steps).min() else {
            wrong.push((row.line, "no path of the code reaches this branch".to_owned()));
            continue;
        };
        let high = mine.iter().map(|p| p.steps).max().unwrap_or(low);
        row.steps = [low, high];
        row.holes = mine.iter().map(|p| p.holes()).max().unwrap_or(0);
        let used = |p: &Route, kind: &str| {
            (0..kinds.len()).filter(|i| kinds[*i] == kind).map(|i| p.written(i)).sum::<usize>()
        };
        let most = |kind: &str| mine.iter().map(|p| used(p, kind)).max().unwrap_or(0);
        row.checks = most("RangeCheck");
        let Some((price, tokens)) = &row.price else {
            open.insert(format!("the price of {}, which only a program fixes", row.name()));
            continue;
        };
        let others = tokens.iter().filter(|(token, n)| **token != Token::Const && **n != 0);
        open.extend(others.map(|(token, _)| format!("uses of {token:?}")));
        cheap.extend(unpaid(row, price));
        if usize::try_from(price.holes).is_ok_and(|n| n > row.holes) {
            open.insert("memory holes".to_owned());
        }
        let measured = [
            ("steps", price.steps, high),
            ("range checks", price.range_checks, row.checks),
            ("96-bit range checks", price.range_checks96, most("RangeCheck96")),
        ];
        for (what, says, has) in measured {
            let has = i64::try_from(has).unwrap_or(i64::MAX);
            if says < has {
                wrong.push((row.line, format!("the price is {says} {what}, a path uses {has}")));
            } else if says > has {
                wrong.push((
                    row.line,
                    format!("the price is {says} {what}, the dearest path uses {has}"),
                ));
            }
        }
        // The pointer that comes back must point behind the last checked cell.
        for p in &mine {
            for v in p.outputs.iter().flatten() {
                if let Value::Pointer(i, to) = v
                    && usize::try_from(*to).ok() != Some(p.written(*i))
                {
                    let n = p.written(*i);
                    let kind = kinds[*i];
                    wrong.push((
                        row.line,
                        format!("it returns {kind} moved by {to} after {n} cells were written"),
                    ));
                }
            }
        }
    }
    report.notes.extend(cheap);
    slack(h, &kinds, paths, report);
    if wrong.is_empty() {
        let mut text = format!(
            "each price has the steps and range checks of the dearest path, of {}",
            count(paths.len(), "path")
        );
        if !open.is_empty() {
            let open: Vec<_> = open.into_iter().collect();
            let _ = write!(text, ". Not compared: {}", list(&open));
        }
        report.good(Basis::Compared, "price", text);
    }
    wrong.dedup();
    for (line, why) in wrong {
        report.bad(line, why);
    }
}

/// What the VM says about one run.
#[derive(Debug, Clone)]
struct Outcome {
    error: Option<String>,
    pc: usize,
    outputs: Vec<String>,
    stack: Vec<Option<String>>,
    /// Which word ran after which.
    ways: Vec<(usize, usize)>,
}

impl Outcome {
    fn read(row: &Json) -> Option<Self> {
        let text = |v: &Json| v.as_str().map(ToOwned::to_owned);
        Some(Self {
            error: row.get("error").and_then(text),
            pc: usize::try_from(row["pc"].as_u64()?).ok()?,
            outputs: row["outputs"].as_array()?.iter().map(text).collect::<Option<_>>()?,
            stack: row["stack"].as_array()?.iter().map(text).collect(),
            ways: serde_json::from_value(row["ways"].clone()).ok()?,
        })
    }
}

struct Runs<'a> {
    /// The values that the outputs of each branch can have.
    types: &'a [Outputs],
    bench: &'a Bench,
    meaning: &'a Meaning,
    ranges: &'a BTreeMap<String, (BigInt, BigInt)>,
    harness: &'a Harness,
    inputs: &'a Inputs,
    /// The line of each instruction.
    lines: &'a [usize],
    dir: &'a Path,
}

impl Runs<'_> {
    fn call(&self, h: &Harness, calls: &[Json]) -> Result<Vec<Outcome>> {
        let mut pc = 0;
        let mut hints = Vec::new();
        for i in &h.compiled.instructions {
            if !i.hints.is_empty() {
                hints.push(json!([
                    pc,
                    i.hints.iter().map(hc_casm::Hint::debug).collect::<Vec<_>>()
                ]));
            }
            pc += i.size();
        }
        let words: Vec<_> = h.compiled.bytecode.iter().map(ToString::to_string).collect();
        let input =
            json!({"bytecode": words, "hints": hints, "outputs": h.returned(), "runs": calls});
        let path = self.dir.join("runs.json");
        std::fs::write(&path, input.to_string())?;
        let tool = crate::oracle();
        let done = Process::new(&tool)
            .arg("code-run")
            .arg(&path)
            .output()
            .with_context(|| format!("running {}", tool.display()))?;
        if !done.status.success() {
            bail!("hc-oracle code-run: {}", String::from_utf8_lossy(&done.stderr).trim());
        }
        let rows: Vec<Json> = serde_json::from_slice(&done.stdout)?;
        let out = rows.iter().map(Outcome::read).collect::<Option<Vec<_>>>();
        let out = out.context("hc and hc-oracle do not understand each other. Build both from one revision, or set HC_ORACLE")?;
        ensure!(out.len() == calls.len(), "missing runs");
        Ok(out)
    }

    fn owe(&self, names: &Names, line: usize, cells: &[Option<BigInt>]) -> Vec<(usize, BigInt)> {
        self.meaning.owed(&self.bench.ds, names, self.ranges, line, cells).unwrap_or_default()
    }

    fn arguments(&self, input: &Input) -> Vec<String> {
        let mut out = Vec::new();
        for a in &self.inputs.arguments {
            match a {
                Argument::Builtin(name) => out.push(format!("@{name}")),
                Argument::Cells { first, count } => {
                    out.extend(input[*first..first + count].iter().map(ToString::to_string));
                }
            }
        }
        out
    }

    fn honest(&self, cases: &[(Input, Expected)]) -> Result<Vec<Outcome>> {
        self.honest_on(self.harness, cases)
    }

    fn honest_on(&self, h: &Harness, cases: &[(Input, Expected)]) -> Result<Vec<Outcome>> {
        let call =
            |(input, _): &(Input, Expected)| json!({"args": self.arguments(input), "honest": true});
        self.call(h, &cases.iter().map(call).collect::<Vec<_>>())
    }

    /// The line of the instruction at a word.
    fn line_at(&self, pc: usize) -> Option<usize> {
        let code = self.harness.code();
        let index = code.iter().position(|(at, i)| (*at..at + i.size()).contains(&pc))?;
        self.lines.get(index).copied()
    }

    /// Checks every run against the meaning. True if all agree and all branches ran.
    fn compare(
        &self,
        cases: &[(Input, Expected)],
        outcomes: &[Outcome],
        report: &mut Report,
    ) -> bool {
        let mut problems: Vec<(Option<usize>, &'static str, String, usize)> = Vec::new();
        let mut add = |line: Option<usize>, kind: &'static str, why: String| match problems
            .iter_mut()
            .find(|p| p.0 == line && p.1 == kind)
        {
            Some(p) => p.3 += 1,
            None => problems.push((line, kind, why, 1)),
        };
        for ((input, expected), outcome) in cases.iter().zip(outcomes) {
            let shown = self.inputs.show(input);
            if let Some(e) = &outcome.error {
                let e = e.lines().last().unwrap_or(e);
                let why = format!("no honest run for {shown}: {e}");
                add(self.line_at(outcome.pc), "refused", why);
                continue;
            }
            let Some((branch, cells)) = self.harness.split(&outcome.outputs) else {
                add(None, "shape", format!("a malformed result for {shown}"));
                continue;
            };
            let row = &mut report.branches[branch];
            row.hits += 1;
            let (name, at) = (row.name(), row.line);
            let says = if expected.label.is_empty() {
                "main".to_owned()
            } else {
                format!("@{}", expected.label)
            };
            if row.label != expected.label {
                let why = format!(
                    "for {shown} the code ends in {name}, the meaning (line {}) says {says}",
                    expected.line
                );
                add(Some(at), "branch", why);
            } else if expected.cells.len() != cells.len() {
                let why = format!(
                    "{name} has {} output cells, the meaning gives {}",
                    cells.len(),
                    expected.cells.len()
                );
                add(Some(expected.line), "count", why);
            } else if let Some(i) = (0..cells.len()).find(|i| {
                expected.cells[*i].as_ref().is_some_and(|v| reduce(v).to_string() != cells[*i])
            }) {
                let value = expected.cells[i].clone().unwrap_or_default();
                let why = format!(
                    "for {shown} output cell {i} is {}, the meaning (line {}) says {value}",
                    cells[i], expected.line
                );
                // Nothing in the operation fixes an owed cell, so a proof does not speak about it.
                let kind = if expected.owed.contains(&i) { "owed" } else { "value" };
                add(Some(at), kind, why);
            } else if let Some((i, ty)) = self.types[branch].wrong(&numbers(cells), &expected.owed)
            {
                let why =
                    format!("for {shown} output cell {i} is {}, which is no valid {ty}", cells[i]);
                add(Some(at), "type", why);
            }
        }
        report.refuted |= problems.iter().any(|p| ["branch", "value", "type"].contains(&p.1));
        for (line, kind, why, n) in &problems {
            let more = if *n > 1 { format!(" ({} more inputs)", n - 1) } else { String::new() };
            let place = if *kind == "count" { Located::meaning } else { Located::new };
            report.failures.push(place(line.or(Some(report.line)), format!("{why}{more}")));
        }
        let missing: Vec<_> = report
            .branches
            .iter()
            .filter(|b| b.hits == 0 && problems.is_empty())
            .map(|b| (b.line, format!("no input ends in {}", b.name())))
            .collect();
        let complete = missing.is_empty();
        for (line, why) in missing {
            report.bad(line, why);
        }
        problems.is_empty() && complete
    }

    /// Says which sides of the jumps ran. A side that did not run may be a dead end.
    fn ways(&self, outcomes: &[Outcome], text: &mut String, report: &mut Report) {
        let ran: BTreeSet<_> = outcomes.iter().flat_map(|o| &o.ways).copied().collect();
        let mut jumps = 0;
        let mut open = BTreeSet::new();
        for (pc, i) in self.harness.code() {
            let hc_casm::Body::Jnz { target: hc_casm::DerefOrImm::Imm(n), .. } = &i.body else {
                continue;
            };
            jumps += 1;
            let to = isize::try_from(n).ok().and_then(|n| pc.checked_add_signed(n));
            for (next, taken) in [(Some(pc + i.size()), false), (to, true)] {
                if next.is_none_or(|next| !ran.contains(&(pc, next))) {
                    open.insert((self.line_at(pc), taken));
                }
            }
        }
        if jumps > 0 && open.is_empty() {
            let _ = write!(text, ". Both sides of {} ran", count(jumps, "jump"));
        }
        for (line, taken) in open {
            let side = if taken { "a value that is not zero" } else { "zero" };
            let why = format!(
                "no run had {side} at this jump, so the code behind it was not tested. If an input \
                 can get there, look whether it has a run"
            );
            report.notes.push(Located::new(line, why));
        }
    }

    /// Looks for wrong results that the code accepts, and confirms each on the VM.
    fn dishonest(
        &self,
        code: &Code<'_>,
        cases: &[(Input, Expected)],
        outcomes: &[Outcome],
        limit: usize,
        report: &mut Report,
    ) -> Result<()> {
        if let Some(name) = code.builtins.iter().find(|b| !b.starts_with("RangeCheck")) {
            report.open("dishonest", format!("not searched for dishonest runs: it uses {name}"));
            return Ok(());
        }
        // Inputs from the whole list, and every branch of the honest result.
        let stride = cases.len().div_ceil(limit.max(1)).max(1);
        let mut picked: Vec<usize> = (0..cases.len()).step_by(stride).collect();
        for b in &report.branches {
            picked.extend((0..cases.len()).filter(|i| cases[*i].1.label == b.label).take(3));
        }
        picked.sort_unstable();
        picked.dedup();
        let (mut tried, mut exhausted) = (0, 0);
        for i in picked.iter().copied() {
            let (input, _) = &cases[i];
            let paths = match code.paths(&arguments(self.inputs, Some(input))) {
                Ok(paths) => paths,
                Err(e) => {
                    report.open("dishonest", format!("not searched for dishonest runs: {e}"));
                    return Ok(());
                }
            };
            let Search { found, exhausted: all } =
                self.search(&paths, &cases[i], &outcomes[i], report, None);
            tried += 1;
            exhausted += usize::from(all);
            let Some(forgery) = found else { continue };
            let names: Vec<_> = code.builtins.iter().map(String::as_str).collect();
            let preset: Vec<_> = forgery
                .cells
                .iter()
                .map(|((segment, at), v)| {
                    let place = match segment {
                        Segment::Frame => "stack",
                        Segment::Builtin(b) => names[*b],
                    };
                    json!([place, at, v.to_string()])
                })
                .collect();
            let call = json!({"args": self.arguments(input), "honest": false, "preset": preset});
            let outcome = self.call(self.harness, &[call])?.remove(0);
            ensure!(
                outcome.error.is_none(),
                "the VM refuses a dishonest run that the search found: {:?}",
                outcome.error
            );
            let (branch, got) = self.harness.split(&outcome.outputs).context("no result")?;
            ensure!(branch == forgery.branch, "the VM ends in another branch than the search");
            let row = &report.branches[branch];
            // The first cell that differs from the honest run points at the open choice.
            let honest = &outcomes[i].stack;
            let odd = forgery.cells.iter().find_map(|((segment, at), v)| {
                let at = usize::try_from(*at).ok().filter(|_| *segment == Segment::Frame)?;
                let old = honest.get(at)?.as_ref()?;
                (*old != v.to_string()).then_some((at, v, old))
            });
            let route = paths.iter().find(|p| p.branch == branch);
            let used = odd
                .and_then(|(at, ..)| self.line_at(*route?.touched.get(&i64::try_from(at).ok()?)?));
            let mut why = format!(
                "a dishonest prover can end in {} with [{}] for {}, and cairo-vm accepts it",
                row.name(),
                list(got),
                self.inputs.show(input),
            );
            if let Some((at, v, old)) = odd {
                let _ = write!(why, ". It sets cell {at} to {v} instead of {old}");
            }
            let line = used.or(Some(row.line));
            report.forgery = Some(why.clone());
            report.refuted = true;
            report.bad(line, why);
            return Ok(());
        }
        let text = format!(
            "none found on {tried} inputs. Every choice was tried on {exhausted} of them. This is \
             a search, not a proof"
        );
        report.good(Basis::Measured, "dishonest", text);
        self.needed(code, cases, outcomes, &picked, report);
        Ok(())
    }

    fn search(
        &self,
        paths: &[Route],
        (input, expected): &(Input, Expected),
        outcome: &Outcome,
        report: &Report,
        without: Option<usize>,
    ) -> Search {
        let branch = report.branches.iter().position(|b| b.label == expected.label);
        let cells: Vec<_> = expected.cells.iter().map(|c| c.as_ref().map(reduce)).collect();
        let truth = Truth {
            // The honest run ended in this branch, so there is one.
            branch: branch.unwrap_or(usize::MAX),
            cells: &cells,
            owed: &expected.owed,
            owe: &|cells| self.owe(&self.inputs.names(input), expected.line, cells),
            fits: &|branch, cells| {
                let owed: &[usize] = if report.branches[branch].label == expected.label {
                    &expected.owed
                } else {
                    &[]
                };
                self.types[branch].wrong(cells, owed).is_none()
            },
        };
        search(paths, &truth, &self.pool(input, outcome), 4000, without)
    }

    /// Leaves out one range check at a time. The search should then find a wrong result. This
    /// tests the search, and shows checks that the operation may not need.
    fn needed(
        &self,
        code: &Code<'_>,
        cases: &[(Input, Expected)],
        outcomes: &[Outcome],
        picked: &[usize],
        report: &mut Report,
    ) {
        let mut open: BTreeMap<usize, bool> = BTreeMap::new();
        for i in picked {
            let Ok(paths) = code.paths(&arguments(self.inputs, Some(&cases[*i].0))) else { return };
            for at in paths.iter().flat_map(|p| &p.checked) {
                open.entry(*at).or_insert(false);
            }
            for (at, needed) in open.iter_mut().filter(|(_, needed)| !**needed) {
                *needed = self
                    .search(&paths, &cases[*i], &outcomes[*i], report, Some(*at))
                    .found
                    .is_some();
            }
        }
        // Code that a definition repeats has the same line.
        let mut lines: BTreeMap<Option<usize>, bool> = BTreeMap::new();
        for (at, needed) in open {
            *lines.entry(self.line_at(at)).or_default() |= needed;
        }
        let all = lines.len();
        let needed = lines.values().filter(|n| **n).count();
        if all > 0 {
            let text = format!(
                "{needed} of {all} lines with range checks are needed: without one, the search finds \
                 a wrong result"
            );
            report.good(Basis::Measured, "checks", text);
        }
        for (line, _) in lines.into_iter().filter(|(_, needed)| !needed) {
            let why = "without the range check here, the search still finds no wrong result. The check \
                       may be redundant, or the search too weak";
            report.notes.push(Located::new(line, why));
        }
    }

    /// Values that are worth trying for a cell that the prover chooses.
    fn pool(&self, input: &Input, honest: &Outcome) -> Vec<BigInt> {
        let mut out: Vec<BigInt> = [0, 1, 2].map(BigInt::from).to_vec();
        let near = |v: &BigInt| [v.clone(), v + 1i32, v - 1i32];
        for cell in honest.stack.iter().flatten() {
            if let Ok(v) = cell.parse::<BigInt>() {
                out.extend(near(&v));
            }
        }
        out.extend(input.iter().flat_map(near));
        for bits in [64u32, 128] {
            out.extend(near(&(BigInt::one() << bits)));
        }
        out.extend(self.inputs.constants().iter().cloned());
        let mut seen = BTreeSet::new();
        out.iter().map(reduce).filter(|v| seen.insert(v.clone())).take(96).collect()
    }

    /// Compares with an operation of the shipped descriptions, which `make check-descriptions`
    /// compares with upstream.
    fn like(
        &self,
        arguments: &[meaning::Argument],
        (line, official): (usize, &str),
        cases: &[(Input, Expected)],
        outcomes: &[Outcome],
        report: &mut Report,
    ) -> Result<()> {
        let h = self.harness;
        let other = match build(&self.bench.shipped, official, arguments) {
            Ok(other) => other,
            Err(p) => {
                let why = p.first().map_or("", |p| p.why.as_str());
                let why = format!("no shipped operation {official} with these arguments: {why}");
                report.failures.push(Located::meaning(line, why));
                return Ok(());
            }
        };
        let types = |h: &Harness, ts: &[hc_sierra::TypeId]| {
            ts.iter().map(|t| h.type_name(*t)).collect::<Vec<_>>()
        };
        let same = types(h, &h.libfunc.sig.params) == types(&other, &other.libfunc.sig.params)
            && h.payloads == other.payloads;
        if !same {
            let why = format!("{official} has other parameters or outputs");
            report.failures.push(Located::meaning(line, why));
            return Ok(());
        }
        let theirs = self.honest_on(&other, cases)?;
        let differ = outcomes.iter().zip(&theirs).position(|(a, b)| {
            a.error.is_some() != b.error.is_some() || h.split(&a.outputs) != other.split(&b.outputs)
        });
        match differ {
            None => report.good(
                Basis::Compared,
                "official",
                format!("{} runs give the same results as {official}", cases.len()),
            ),
            Some(i) => {
                let shown = self.inputs.show(&cases[i].0);
                let why = format!("{official} gives another result for {shown}");
                report.failures.push(Located::meaning(line, why));
            }
        }
        let words = |h: &Harness| h.compiled.bytecode[..h.compiled.statements[0].end].to_vec();
        let same = if words(h) == words(&other) { "the same" } else { "other" };
        let prices = fixed_prices(&other.libfunc);
        for (row, theirs) in report.branches.clone().iter().zip(prices) {
            if let (Some((ours, _)), Some((theirs, _))) = (&row.price, theirs) {
                let text = format!(
                    "{} costs {} gas, {official} {} ({same} code)",
                    row.name(),
                    ours.value(),
                    theirs.value()
                );
                report.good(Basis::Compared, "official", text);
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::Report;

    #[test]
    fn a_proof_does_not_count_against_a_run() {
        let mut report = Report::new("op", 3);
        report.proof = Some("theorem proof".into());
        report.settle();
        assert!(report.proof.is_some() && report.failures.is_empty());
        report.refuted = true;
        report.settle();
        assert!(report.proof.is_none());
        assert_eq!(report.failures.len(), 1);
        // Without a proof there is nothing to settle.
        report.settle();
        assert_eq!(report.failures.len(), 1);
    }
}
