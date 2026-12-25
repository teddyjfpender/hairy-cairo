//! `hc facts` and `hc panics`: what can an entry point do, and how can it fail?
//!
//! They read the Sierra of a class. The lists have everything that some path through the program does, also
//! on paths that no input takes. So an effect that is not in a list does not happen in the code of the class.

mod flow;
mod place;
mod proof;
mod report;
mod rows;
mod step;
mod value;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context, Result, bail};
use serde_json::{Value, json};

use self::flow::Flow;
use self::place::Speech;
use self::proof::Proofs;
use self::rows::Entry;
use crate::diff::class::{Class, Key};
use crate::exit::{ERROR, UNKNOWN};
use crate::problem::{self, Code, Problem};
use crate::report::{Basis, Sink};
use crate::words::{self, Words};
use crate::{fresh, names, same};

const FACTS: &str = "hc-facts/v1";
const PANICS: &str = "hc-panics/v1";
/// The analysis follows calls with calls of its own.
const STACK: usize = 1 << 30;

/// The longest claim that the report makes, and what it rests on.
const CLAIM: &str = "The lists have everything that the code of this class can do on any path, and more: a row \
    does not say that an input leads there. That an effect is not listed rests on one rule: only an operation that \
    takes the system pointer can make a system call, and the report has each such operation on every path.";

#[derive(Debug, clap::Args)]
pub(crate) struct Options {
    /// A Sierra class (`*.contract_class.json`), or a directory with such files.
    class: PathBuf,
    /// Only this entry point, by name or selector. Can be given more than once.
    #[arg(long, value_name = "NAME")]
    entry: Vec<String>,
    /// Print the full report as JSON.
    #[arg(long)]
    json: bool,
    /// Also write the JSON report to a file.
    #[arg(long, value_name = "FILE")]
    report: Option<PathBuf>,
    /// Also write a short summary in Markdown to a file, for a pull request.
    #[arg(long, value_name = "FILE")]
    markdown: Option<PathBuf>,
    /// Exit with 0 and not with 3 if something is unknown. The report still names it.
    #[arg(long)]
    allow_unknown: bool,
    #[command(flatten)]
    fresh: fresh::Stale,
}

/// Which of the two commands it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum View {
    Facts,
    Panics,
}

impl View {
    const fn command(self) -> &'static str {
        match self {
            Self::Facts => "facts",
            Self::Panics => "panics",
        }
    }
}

pub(crate) fn run(options: &Options, view: View) -> ExitCode {
    let mut inputs = vec![options.class.as_path()];
    let files = same::classes(&options.class).unwrap_or_default();
    inputs.extend(files.values().map(PathBuf::as_path));
    let command = view.command();
    let sink = Sink {
        command,
        json: options.json,
        report: options.report.as_ref(),
        markdown: options.markdown.as_ref(),
        inputs,
    };
    let make = || {
        let value = classes(options, view)?;
        let unknown = value["result"] == "unknown" && !options.allow_unknown;
        Ok((value, if unknown { UNKNOWN } else { 0 }))
    };
    let done = match view {
        View::Facts => sink.run(make, report::facts, report::facts_markdown),
        View::Panics => sink.run(make, report::panics, report::panics_markdown),
    };
    done.unwrap_or_else(|error| problem::print(command, options.json, ERROR, &error))
}

fn classes(options: &Options, view: View) -> Result<Value> {
    let path = &options.class;
    if !path.exists() {
        bail!("{} does not exist", path.display());
    }
    let files: BTreeMap<String, PathBuf> = if path.is_dir() {
        same::classes(path)?
    } else {
        let name = path.file_name().map_or_else(String::new, |n| n.to_string_lossy().into_owned());
        let name = name.strip_suffix(same::SUFFIX).unwrap_or(&name).to_owned();
        BTreeMap::from([(name, path.clone())])
    };
    let mut check = fresh::Check::new(&options.fresh);
    let mut rows = vec![];
    for (name, file) in &files {
        let source = check.file(file)?;
        let mut row = apart(file, || class(name, file, &options.entry, view, true))?;
        row["source_check"] = source;
        rows.push(row);
    }
    if !options.entry.is_empty() {
        rows.retain(|row| row["entry_points"].as_array().is_some_and(|list| !list.is_empty()));
        if rows.is_empty() {
            return Err(Problem::new(
                Code::UnknownEntryPoint,
                format!("no class has an entry point {}", options.entry.join(", ")),
                "leave out --entry to see all entry points",
            )
            .into());
        }
    }
    let result = summary(&rows);
    let unknown = result == "unknown";
    Ok(match view {
        View::Facts => json!({
            "format": FACTS, "result": result, "claim": CLAIM, "classes": rows,
            "next": unknown.then_some("read the source at each line with 'computed address' or 'unknown'"),
        }),
        View::Panics => json!({
            "format": PANICS, "result": result, "classes": rows,
            "next": unknown.then_some("read the source of the entry points that have 'unknown'"),
        }),
    })
}

/// The values of the analysis share memory, so they stay on one thread, with a stack of their own.
fn apart(file: &Path, work: impl FnOnce() -> Result<Value> + Send) -> Result<Value> {
    std::thread::scope(|scope| {
        let thread = std::thread::Builder::new().stack_size(STACK).spawn_scoped(scope, work);
        let thread = thread.context("starting a thread")?;
        thread.join().unwrap_or_else(|_| bail!("the analysis of {} stopped", file.display()))
    })
}

/// The effects of all entry points of a class for another command, which does not say `proved`.
pub(crate) fn effects(file: &Path) -> Result<Value> {
    apart(file, || class("", file, &[], View::Facts, false))
}

/// `unknown` if a part is.
fn summary(rows: &[Value]) -> &'static str {
    if rows.iter().any(|row| row["result"] == "unknown") { "unknown" } else { "complete" }
}

/// The report on one class.
fn class(name: &str, file: &Path, only: &[String], view: View, prove: bool) -> Result<Value> {
    let class = Class::read(file)?;
    let abi = &class.seen["abi"];
    let labels = class.program.type_names().chain(words::common());
    let words = Words::of([abi], labels, &fresh::sources(file).into_iter().collect());
    let known = names::interface(abi);
    let titled = |(key, function): (&Key, &usize)| {
        let title = known.get(&key.selector).cloned();
        let label = class.program.full_name(*function);
        title.or_else(|| names::from_debug(label?, &key.selector))
    };
    let wanted = |entry: &(&Key, &usize)| {
        let title = titled(*entry);
        let this =
            |want: &String| title.as_ref() == Some(want) || names::normal(want) == entry.0.selector;
        only.is_empty() || only.iter().any(this)
    };
    let entries: Vec<(&Key, &usize)> = class.entries.iter().filter(wanted).collect();
    let functions: Vec<usize> = entries.iter().map(|(_, function)| **function).collect();
    let proofs = (view == View::Facts && prove).then(|| Proofs::ask(&class, &functions));
    let checker = proofs.as_ref().and_then(|p| p.as_ref().err()).map(|error| format!("{error:#}"));
    let proofs = proofs.and_then(Result::ok);
    let mut flow = Flow::new(&class.program);
    let mut rows = vec![];
    for (at, (key, function)) in entries.into_iter().enumerate() {
        let title = titled((key, function));
        let label = class.program.full_name(*function);
        let entry = flow.entry(*function)?;
        let reach = flow.reach(entry);
        let arguments =
            title.as_ref().map(|name| place::arguments(abi, key.kind, name)).unwrap_or_default();
        let speech = Speech { words: &words, arguments };
        let handler = key.kind == "l1_handler";
        let entry = Entry { class: &class, flow: &flow, reach: &reach, speech: &speech, handler };
        let mut row = entry.report();
        let returns = class.program.function(*function)?.ret_types.last();
        let panics = returns.is_some_and(|id| step::is_panic_result(&class.program, *id));
        row["panics_known"] = json!(panics);
        if view == View::Facts {
            complete(&mut row, proofs.as_ref(), at).with_context(|| {
                format!("entry point {}", title.as_ref().unwrap_or(&key.selector))
            })?;
        } else {
            row = json!({
                "panics": row["panics"], "panics_known": panics,
                "result": if panics { "complete" } else { "unknown" },
            });
        }
        row["kind"] = json!(key.kind);
        row["name"] = json!(title.as_ref().unwrap_or(&key.selector));
        row["selector"] = json!(key.selector);
        row["false_name"] = json!(
            label.filter(|_| title.is_none()).and_then(|l| names::false_name(l, &key.selector))
        );
        row["view"] = json!(title.as_ref().and_then(|name| called_view(abi, key, name)));
        rows.push(row);
    }
    rows.sort_by_key(|row| {
        let text = |key: &str| row[key].as_str().unwrap_or_default().to_owned();
        (text("kind"), text("name"))
    });
    Ok(json!({
        "name": name, "file": file, "identity": class.identity, "result": summary(&rows),
        "basis": Basis::Estimated.word(),
        "versions": { "sierra": class.versions[0], "cairo": class.versions[1] },
        "source_places": !class.places.is_empty(), "checker_problem": checker,
        "entry_points": rows,
    }))
}

/// Whether the ABI calls an entry point a view.
fn called_view(abi: &Value, key: &Key, name: &str) -> Option<bool> {
    let items = abi.as_array()?.iter();
    let nested = items.clone().flat_map(|item| item["items"].as_array().into_iter().flatten());
    let mut items = items.chain(nested);
    let item = items.find(|item| item["type"] == "function" && item["name"] == name)?;
    (key.kind == "external").then(|| item["state_mutability"] == "view")
}

/// Add what the report does not know, and what the entry point never does.
fn complete(row: &mut Value, proofs: Option<&Proofs>, at: usize) -> Result<()> {
    let list = |key: &str| row[key].as_array().map_or(&[][..], Vec::as_slice);
    let mut unknown = vec![];
    let mut add = |text: String, places: &Value, computed: bool| {
        unknown.push(json!({ "text": text, "places": places, "computed_address": computed }));
    };
    for (key, what) in [("writes", "writes an address"), ("reads", "reads an address")] {
        for place in list(key).iter().filter(|place| place["address"].is_null()) {
            let text = place["place"].as_str().unwrap_or_default();
            add(format!("{what} that it computes: {text}"), &place["places"], true);
        }
    }
    for call in list("calls").iter().filter(|call| call["kind"] == "library call") {
        let class = call["target"].as_str().unwrap_or_default();
        let text =
            format!("runs the code of class {class}, which can do everything to this contract");
        add(text, &call["places"], false);
    }
    for name in list("unknown") {
        let name = (name["operation"].as_str().unwrap_or_default(), &name["places"]);
        add(format!("runs {}, which this command does not know", name.0), name.1, false);
    }
    let kind = |kind: &str| list("calls").iter().any(|call| call["kind"] == kind);
    let has = |key: &str| !list(key).is_empty();
    let foreign = kind("library call") || has("unknown");
    let never = proof::absent(proofs, at, |effect| match effect {
        "calls" => kind("call") || kind("meta transaction"),
        "library calls" => kind("library call"),
        "deploys" => kind("deployment"),
        "replaces the class" => has("replaces_class"),
        "emits" => has("events"),
        "messages to L1" => has("messages"),
        effect => has(effect),
    })?;
    row["never"] = json!(never);
    row["own_code_only"] = json!(foreign);
    row["result"] = json!(if unknown.is_empty() { "complete" } else { "unknown" });
    row["unknown"] = json!(unknown);
    Ok(())
}
