//! `hc advise`: changes to the source that make the saved test calls cheaper.
//!
//! The gas comes from the same traces as in `hc gas`. The places come from rules on the source
//! text, which are not proved. A rule that is in doubt gives no edit, and the report says why.
//! No file of the project is ever changed. `--patches` writes patch files, and `--measure` tries
//! each patch on a copy.

mod across;
mod cost;
mod effects;
pub(crate) mod explore;
mod flow;
mod hashes;
mod kernels;
mod lanes;
pub(super) mod measure;
mod members;
mod patch;
mod report;
mod rules;
mod suggest;
mod together;
pub(super) mod tree;
mod types;
mod what_if;
mod wide;

use std::path::{Component, Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context, Result};
use serde_json::Value;

use self::cost::{Costs, PerCall};
use self::effects::Library;
use self::measure::Tried;
use self::suggest::{Here, Skipped, Suggestion};
use self::together::Together;
use self::tree::Tree;
use self::types::Types;
use super::project::{Filter, Project};
use crate::exit::ERROR;
use crate::problem;
use crate::report::Sink;

/// A new variable cannot have one of these names.
const KEYWORDS: [&str; 12] =
    ["as", "const", "else", "enum", "extern", "fn", "if", "impl", "match", "mod", "type", "use"];

#[derive(Debug, clap::Args)]
pub(crate) struct Options {
    /// Package directory with the saved traces in `snfoundry_trace`.
    #[arg(default_value = ".")]
    path: PathBuf,
    #[command(flatten)]
    filter: Filter,
    /// Leave out suggestions that save less gas than this in one call.
    #[arg(long, value_name = "GAS", default_value_t = 1000)]
    min_saving: i64,
    /// Show at most this many suggestions.
    #[arg(long, value_name = "COUNT", default_value_t = 20)]
    limit: usize,
    /// Try each shown patch, and the one for all together, on a copy of the project: build it, run
    /// all tests, compare the gas.
    #[arg(long)]
    measure: bool,
    /// Write a patch file for each shown suggestion into this new directory, and one for those that go
    /// together.
    #[arg(long, value_name = "DIR")]
    patches: Option<PathBuf>,
    /// Print the full report as JSON.
    #[arg(long)]
    json: bool,
    /// Also write the JSON report to a file.
    #[arg(long, value_name = "FILE")]
    report: Option<PathBuf>,
    /// Exit with 0 and not with 3 if something is unknown. The report still names it.
    #[arg(long)]
    allow_unknown: bool,
}

/// A suggestion with what it saves.
#[derive(Debug)]
struct Advice {
    suggestion: Suggestion,
    saving: PerCall,
    measured: Option<measure::Outcome>,
    /// Numbers of the other suggestions that change the same text.
    overlaps: Vec<usize>,
}

/// All that the report needs.
struct Advised<'a> {
    project: &'a Project,
    trees: &'a [Tree],
    names: Vec<Option<PathBuf>>,
    /// Where the patch files go.
    patches: Option<PathBuf>,
    costs: Costs<'a>,
    /// Price of a storage slot that was empty before the transaction.
    new_slot: i64,
    good: Vec<Advice>,
    together: Option<Together>,
    skipped: Vec<(Skipped, i64)>,
    /// Places that the rules found and that no measured call runs.
    unused: usize,
    hidden: usize,
    broken: Vec<String>,
}

pub(crate) fn run(options: &Options) -> ExitCode {
    let traces = crate::report::files(&options.path.join(super::foundry::TRACES));
    let sink = Sink {
        command: "advise",
        json: options.json,
        report: options.report.as_ref(),
        markdown: None,
        inputs: std::iter::once(&options.path).chain(&traces).map(PathBuf::as_path).collect(),
    };
    sink.run(|| advise(options).map_err(super::known), report::text, |_| String::new())
        .unwrap_or_else(|error| problem::print("advise", options.json, ERROR, &error))
}

/// Code for tests is not worth a change.
fn is_test(name: &str) -> bool {
    Path::new(name).components().any(|part| {
        let Component::Normal(part) = part else { return false };
        let part = part.to_string_lossy().to_lowercase();
        let stem = part.strip_suffix(".cairo").unwrap_or(&part);
        ["test", "tests", "testing", "mocks"].contains(&stem)
            || ["mock", "test_"].iter().any(|start| stem.starts_with(start))
            || ["_mock", "_mocks", "_test", "_tests"].iter().any(|end| stem.ends_with(end))
    })
}

/// The directory that holds all files that can be edited, and the names of the files in it.
pub(super) fn base(project: &Project) -> (PathBuf, Vec<Option<PathBuf>>) {
    let mut base = project.root.clone();
    let real = |path: &Path| path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    let paths: Vec<Option<PathBuf>> = project
        .sources
        .files
        .iter()
        .map(|file| (!file.dependency).then(|| real(&file.path)))
        .collect();
    for path in paths.iter().flatten() {
        while !path.starts_with(&base) && base.pop() {}
    }
    let names = paths
        .into_iter()
        .map(|path| path.and_then(|path| path.strip_prefix(&base).ok().map(Path::to_path_buf)))
        .collect();
    (base, names)
}

/// Functions with a test attribute, or in a module that only tests use.
fn in_tests(tree: &Tree, node: tree::Node) -> bool {
    std::iter::once(node).chain(tree.around(node)).any(|node| {
        let attributes = tree.child(node, "AttributeList").map(|list| tree.tokens(list));
        attributes.is_some_and(|text| text.contains("#[test]") || text.contains("#[cfg(test)]"))
    })
}

fn find(
    library: &Library,
    types: &Types,
    trees: &[Tree],
    editable: &[bool],
    names: &[&str],
) -> (Vec<Suggestion>, Vec<Skipped>) {
    let kernels = kernels::Kernels::read(trees, library);
    let (mut good, mut skipped) = rules::structs(library, types, trees, names);
    for function in &library.functions {
        let tree = &trees[function.file];
        if !editable[function.file] || in_tests(tree, function.node) {
            continue;
        }
        let here = Here { library, types, tree, function };
        let found = flow::walk(library, types, tree, function);
        for (more, refused) in [here.all(&found), rules::clones(&here)] {
            good.extend(more);
            skipped.extend(refused);
        }
        good.extend(rules::branches(&here));
        good.extend(rules::divisions(&here));
        good.extend(rules::products(&here));
        good.extend(hashes::find(&here));
        good.extend(lanes::find(&here));
        good.extend(kernels.find(&here));
        for mut edit in kernels.fixed_point(&here, false).into_iter().chain(kernels.unroll(&here)) {
            edit.safety = suggest::Safety::Review;
            good.push(edit);
        }
        for width in [8, 16, 32, 64, 128] {
            good.extend(rules::felt_sum(&here, width));
        }
        let (more, refused) = members::unused(&here, &found.rewrites);
        // The new code for the members has the address only once.
        good.retain(|one| {
            one.file != function.file || !more.iter().any(|new| one.rule.covered(&new.rule))
        });
        good.extend(more);
        skipped.extend(refused);
        skipped.extend(rules::neighbours(&here));
    }
    good.retain(|one| editable[one.file]);
    skipped.retain(|one| editable[one.file]);
    (good, skipped)
}

/// Take the best suggestion first. Its gas does not count again for a later one.
fn choose(
    costs: &mut Costs,
    project: &Project,
    trees: &[Tree],
    found: Vec<Suggestion>,
    least: i64,
) -> Vec<Advice> {
    let mut open: Vec<(i64, PerCall, Suggestion)> = found
        .into_iter()
        .map(|one| {
            let saving = costs.saving(project, one.file, trees, &one.rule);
            (costs.best(&saving), saving, one)
        })
        .filter(|&(gas, ..)| gas >= least.max(1))
        .collect();
    let mut good: Vec<Advice> = Vec::new();
    loop {
        // The last of equal ones is the first in the source.
        open.sort_by(|a, b| (a.0, b.2.file, b.2.line).cmp(&(b.0, a.2.file, a.2.line)));
        let Some((gas, _, one)) = open.pop() else { break };
        let saving = costs.saving(project, one.file, trees, &one.rule);
        let now = costs.best(&saving);
        if now < least.max(1) {
            continue;
        }
        if now < gas {
            open.push((now, saving, one));
            continue;
        }
        costs.take(project, trees, one.file, &one.rule);
        good.push(Advice { suggestion: one, saving, measured: None, overlaps: Vec::new() });
    }
    good
}

/// Tell each suggestion which others change the same text.
fn compare(good: &mut [Advice]) {
    for at in 0..good.len() {
        let clash = |other: &usize| {
            let edits = |at: usize| good[at].suggestion.edits.as_slice();
            *other != at && patch::overlap(edits(*other), edits(at))
        };
        good[at].overlaps = (0..good.len()).filter(clash).map(|other| other + 1).collect();
    }
}

fn advise(options: &Options) -> Result<(Value, u8)> {
    let filter = Filter { exact: true, ..options.filter.clone() };
    let project = Project::read(&options.path, &filter)?;
    filter.require_used(&project)?;
    let table = project.prices.first().context("no price table")?;
    let calls = project.calls(table)?;
    let paths: Vec<PathBuf> = project.sources.files.iter().map(|file| file.path.clone()).collect();
    let trees = tree::parse(&paths)?;
    let (library, types) = (Library::read(&trees), Types::read(&trees));
    let files = &project.sources.files;
    let editable: Vec<bool> = files
        .iter()
        .zip(&trees)
        .map(|(file, tree)| !file.dependency && !tree.broken && !is_test(&file.name))
        .collect();
    let broken = files.iter().zip(&trees).filter(|(file, tree)| !file.dependency && tree.broken);
    let broken = broken.map(|(file, _)| file.name.clone()).collect();
    let shown: Vec<&str> = files.iter().map(|file| file.name.as_str()).collect();
    let (found, skipped) = find(&library, &types, &trees, &editable, &shown);
    let mut costs = Costs::new(&project, &calls, &trees, options.min_saving);
    let unused = found.iter().filter(|one| !costs.reaches(one.file, &one.rule)).count();
    let mut skipped: Vec<(Skipped, i64)> = skipped
        .into_iter()
        .filter_map(|one| {
            let rule = cost::Rule::All(one.ranges.clone());
            let gas = costs.best(&costs.saving(&project, one.file, &trees, &rule));
            (gas >= options.min_saving.max(1)).then_some((one, gas))
        })
        .collect();
    let mut notes = across::repeated(&costs, &project, &library, &trees, &editable);
    let wanted = |file: usize, node| editable[file] && !in_tests(&trees[file], node);
    notes.extend(wide::values(&costs, &project, &library, &types, &trees, wanted));
    skipped.extend(notes.into_iter().filter(|(_, gas)| *gas >= options.min_saving.max(1)));
    let mut good = choose(&mut costs, &project, &trees, found, options.min_saving);
    let hidden = good.len().saturating_sub(options.limit);
    good.truncate(options.limit);
    compare(&mut good);
    let has = |file: usize, name: &str| trees[file].identifiers(0).any(|other| other == name);
    let text = |file: usize, (from, to): cost::Range| &trees[file].text[from..to];
    let source = together::Source { used: &has, text: &text };
    skipped.sort_by_key(|&(_, gas)| std::cmp::Reverse(gas));
    let (base, names) = base(&project);
    let mut bench = None;
    if options.measure && !good.is_empty() {
        // The patches must be measured on the code that the traces are about.
        let profile = project.profiles().into_iter().next();
        let only = options.filter.test.as_deref();
        let bench = bench.insert(measure::Bench::new(&base, &project.root, only, profile)?);
        for one in &mut good {
            one.measured = Some(bench.run(&one.suggestion.edits, &names, &trees)?);
        }
    }
    let together = if let Some(bench) = &bench {
        let attempt = |edits: &[suggest::Edit]| {
            let outcome = bench.run(edits, &names, &trees)?;
            Ok(outcome.fault().map_or_else(|| Tried::Good(Some(outcome)), Tried::Bad))
        };
        Together::new(&good, &source, Some(attempt))?
    } else {
        // Someone who lets this command run the tests also lets it start the compiler.
        let checker = if options.filter.run && good.len() > 1 {
            measure::Checker::new(&base, &project.root)?
        } else {
            None
        };
        let attempt = checker
            .as_ref()
            .map(|checker| |edits: &[suggest::Edit]| checker.run(edits, &names, &trees));
        Together::new(&good, &source, attempt)?
    };
    let advised = Advised {
        project: &project,
        trees: &trees,
        names,
        patches: options.patches.clone(),
        costs,
        new_slot: table.new_slot,
        good,
        together,
        skipped,
        unused,
        hidden,
        broken,
    };
    if let Some(directory) = &options.patches {
        advised.write(directory)?;
    }
    let verdict = project.verdict(&calls);
    let report = advised.report(verdict, &base, table);
    Ok((report, verdict.code(options.allow_unknown)))
}
