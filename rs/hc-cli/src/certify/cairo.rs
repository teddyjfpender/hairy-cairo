//! The option `--source`: compare the entry points of a contract class with the Cairo source of the contract.
//!
//! `hc-check contract-source` does the work, on the same Sierra, CASM, certificate, costs and table of entry
//! points as the other checks. It reads the source with a reader of our own. That this reader understands Cairo as
//! the official compiler does is tested and not proved, so the result is no claim: the check offers none, and
//! nothing in this module can add one. The report has it in fields of its own.

use std::collections::BTreeSet;
use std::fmt::Write;
use std::fs;
use std::path::PathBuf;

use anyhow::{Context, Result, ensure};
use clap::builder::NonEmptyStringValueParser;
use hc_core::sha256_hex;
use num_bigint::BigUint;
use serde_json::{Map, Value, json};

use super::checks::{Answer, Check, Checker, Status, read};
use super::claims;
use super::unit::{
    CASM, CERT, COSTS, ENTRIES, Entry, ORIGINAL, ORIGINAL_COSTS, ORIGINAL_SIERRA, SIERRA,
    SIGNATURES, TARGET, Unit,
};
use crate::problem::{Code, Problem};
use crate::process;

pub(super) const ID: &str = "contract-source";

/// The name of the theorem about an accepted entry point.
const THEOREM: &str = "HairyCairoChecker.V1.Contract.follows";
/// The module of the first file, if the user names none. The checker has the same default.
const HOME: &str = "crate";
const EVERY: &str = "every-entry-point";

/// What an accepted entry point says, and what it does not say.
const MEANING: &str = "Experimental, and no claim of this report. Take an accepted entry point and any call of it \
    that ends and meets the premises in its row. The CASM then does what our reader of Cairo understood from the \
    source. That step is proved in Lean. That the reader understands Cairo as the official compiler does is NOT \
    proved: the reader is trusted, and tests compare it with that compiler on examples. This is no defence against \
    somebody who writes a source to deceive you.";

/// The part of `not_covered` for a report with this comparison.
pub(super) const GAP: &str = "That the Cairo source means what our reader understood. The comparison with --source \
    rests on it, and it is tested and not proved.";

/// What to do about a refusal.
const ADVICE: &str = "look at the reason of each entry point. The source and the class can differ there. The reader \
    also refuses parts of Cairo that it does not know, and that is not a fault in your contract. If the file has \
    several contracts, name one with --source-contract. Give the files of components with --source-module";

#[derive(Debug, Default, clap::Args)]
#[group(id = "contract_source_options")]
pub(super) struct Options {
    /// Experimental: also compare the entry points of a contract class with this Cairo file, which has the
    /// contract. Requires all class and source entry points and no unread components unless --source-entry
    /// names a subset. Our reader of Cairo is trusted and not proved, so this gives no claim.
    #[arg(long, value_name = "FILE")]
    pub(super) source: Option<PathBuf>,
    /// Limit the requirement of --source to these names. Each must be accepted. Repeat the option or
    /// separate names by commas.
    #[arg(long, value_name = "NAME", value_delimiter = ',', requires = "source",
        value_parser = NonEmptyStringValueParser::new())]
    source_entry: Vec<String>,
    /// The name of the contract, if the file of --source has several.
    #[arg(long, value_name = "NAME", requires = "source", value_parser = NonEmptyStringValueParser::new())]
    source_contract: Option<String>,
    /// The module of the file of --source, such as `my_package::token`. [default: crate]
    #[arg(long, value_name = "NAME", requires = "source", value_parser = NonEmptyStringValueParser::new())]
    source_at: Option<String>,
    /// Another Cairo file that the contract uses: its module, `=` and the file, such as
    /// `my_package::gate=src/gate.cairo`. Repeat it for each file.
    #[arg(long, value_name = "NAME=VALUE", value_parser = module, requires = "source")]
    source_module: Vec<(String, PathBuf)>,
}

fn module(text: &str) -> Result<(String, PathBuf), String> {
    match text.split_once('=') {
        Some((name, file)) if !name.is_empty() && !file.is_empty() => {
            Ok((name.to_owned(), file.into()))
        }
        _ => {
            Err("expected the module and its file, such as my_package::gate=src/gate.cairo".into())
        }
    }
}

impl Options {
    /// Every file that this comparison reads.
    pub(super) fn paths(&self) -> impl Iterator<Item = &PathBuf> {
        self.source.iter().chain(self.source_module.iter().map(|(_, path)| path))
    }

    /// Read the files. The checker gets these bytes, whatever happens to the files later.
    pub(super) fn read(&self) -> Result<Option<Asked>> {
        let Some(path) = &self.source else { return Ok(None) };
        let home = self.source_at.clone().unwrap_or_else(|| HOME.to_owned());
        let named = std::iter::once((home, path))
            .chain(self.source_module.iter().map(|(m, p)| (m.clone(), p)));
        let mut files: Vec<File> = Vec::new();
        for (module, path) in named {
            if files.iter().any(|file| file.module == module) {
                let reason = format!("two files are given for the module {module}");
                let next = "give each file its own module with --source-at and --source-module";
                return Err(Problem::new(Code::Usage, reason, next).into());
            }
            let bytes = fs::read(path).map_err(|e| {
                let reason = format!("reading the source {}: {e}", path.display());
                Problem::new(Code::Other, reason, "check the path of --source or --source-module")
            })?;
            files.push(File { module, path: path.clone(), bytes });
        }
        let (contract, entries) = (self.source_contract.clone(), self.source_entry.clone());
        Ok(Some(Asked { files, contract, entries }))
    }
}

#[derive(Debug, Clone)]
struct File {
    module: String,
    path: PathBuf,
    bytes: Vec<u8>,
}

/// What the user asked about, with the text of the source.
#[derive(Debug, Clone)]
pub(super) struct Asked {
    /// The file with the contract comes first.
    files: Vec<File>,
    contract: Option<String>,
    /// The entry points that have to be accepted.
    entries: Vec<String>,
}

impl Asked {
    /// The user can change a file during the run. Then the report would name a text that is gone.
    pub(super) fn unchanged(&self) -> Result<()> {
        for file in &self.files {
            let now = fs::read(&file.path).context("reading the source again")?;
            ensure!(now == file.bytes, "{} changed during the run", file.path.display());
        }
        Ok(())
    }
}

/// Runs after the other checks of a class, if the user gives a source.
pub(super) fn check(unit: &Unit, checker: &Checker, rows: &[Check]) -> Option<Check> {
    unit.asked.as_ref().map(|asked| compare(unit, checker, asked, rows))
}

fn compare(unit: &Unit, checker: &Checker, asked: &Asked, rows: &[Check]) -> Check {
    let check = Check::new(ID, &[]);
    if !rows.iter().any(|row| row.id == "sierra-casm-complete" && row.status == Status::Accepted) {
        return check.says(Status::NotRun, "the step from Sierra to CASM is not accepted");
    }
    if let Some((status, why)) = checker.missing(ID) {
        return check.says(status, why);
    }
    let original = unit.bytes(ORIGINAL).is_some();
    if original && unit.bytes(SIGNATURES).is_none() {
        return check.says(Status::NotRun, "the comparison with --original did not run");
    }
    let mut command = checker.run(ID);
    let mut staged = Vec::new();
    for (n, file) in asked.files.iter().enumerate() {
        let path = unit.path(&format!("source.{n}.cairo"));
        if let Err(e) = fs::write(&path, &file.bytes) {
            return check.says(Status::Failed, format!("staging the source: {e}"));
        }
        staged.push(path);
    }
    command.arg(&staged[0]);
    for name in [SIERRA, CASM, CERT, COSTS, ENTRIES] {
        command.arg(unit.path(name));
    }
    command.arg("--at").arg(&asked.files[0].module);
    for (file, path) in asked.files.iter().zip(&staged).skip(1) {
        command.arg("--module").arg(&file.module).arg(path);
    }
    if let Some(name) = &asked.contract {
        command.arg("--contract").arg(name);
    }
    if original {
        command.arg("--original");
        for name in [ORIGINAL_SIERRA, ORIGINAL_COSTS, SIGNATURES] {
            command.arg(unit.path(name));
        }
    }
    for name in &asked.entries {
        command.arg("--require").arg(name);
    }
    let output = match process::output(command.arg("--json")) {
        Ok(output) => output,
        Err(e) => return check.says(Status::Failed, e.to_string()),
    };
    let same = staged.iter().zip(&asked.files);
    if !same.into_iter().all(|(path, file)| fs::read(path).is_ok_and(|now| now == file.bytes)) {
        return check.says(Status::Failed, "the staged source changed during the check");
    }
    // A refusal has the same form, because it gives a reason for each entry point.
    if output.status.code() == Some(1) && !output.stdout.is_empty() && output.stderr.is_empty() {
        return match verified(unit, asked, &output.stdout, false) {
            Ok(receipt) => decide(asked, receipt),
            Err(e) => check.says(Status::Failed, format!("{e:#}")),
        };
    }
    match read(output) {
        Answer::Accepted(bytes) => match verified(unit, asked, &bytes, true) {
            Ok(receipt) => decide(asked, receipt),
            Err(e) => check.says(Status::Untrusted, format!("{e:#}")),
        },
        Answer::Untrusted(why) => check.says(Status::Untrusted, why),
        Answer::Refused(why) | Answer::Failed(why) => check.says(Status::Failed, why),
    }
}

/// The checker can accept some entries and leave others unread. Retain its exact receipt, but require
/// the whole comparison by default. A named request is already checked against every named row in `expected`.
fn decide(asked: &Asked, receipt: Value) -> Check {
    let check = Check::new(ID, &[]);
    if receipt["result"] == "accepted" && (!asked.entries.is_empty() || receipt["scope"] == EVERY) {
        let reason = partial(&receipt);
        return Check { reason, ..check.accepts(None, receipt) };
    }
    let why = gaps(asked, &receipt).join(". ");
    Check { receipt: Some(receipt), ..check.says(Status::Refused, why) }
}

/// The answer, if it is one that these files and these options can have.
fn verified(unit: &Unit, asked: &Asked, stdout: &[u8], accepted: bool) -> Result<Value> {
    // This refuses a second value for a key and any text behind the answer.
    let verdict = crate::unique_json::parse(stdout).context("the answer is not JSON")?;
    let expected = expected(unit, asked, &verdict)?;
    ensure!(verdict == expected, "the answer does not fit the files that were checked");
    ensure!(
        (expected["result"] == "accepted") == accepted,
        "the exit code does not fit the answer"
    );
    Ok(expected)
}

fn text(value: &Value) -> Option<&str> {
    value.as_str().filter(|text| !text.is_empty())
}

fn rows(value: &Value) -> &[Value] {
    value.as_array().map(Vec::as_slice).unwrap_or_default()
}

/// The kinds of `Entry` with their names in the answer, in its order.
const KINDS: [(&str, &str); 3] =
    [("external", "external"), ("constructor", "constructor"), HANDLER];
const HANDLER: (&str, &str) = ("l1-handler", "l1_handler");

/// Reconstruct coverage from the class itself. A name, a count or a selector without its dispatch kind
/// cannot identify an entry. The checker currently emits only external and constructor source rows.
fn dispatch(class: &[Entry], answers: &[Value]) -> Result<(Vec<Value>, Vec<Value>)> {
    let known: Vec<(&str, String)> = KINDS
        .iter()
        .flat_map(|(kind, name)| {
            let entries = class.iter().filter(move |entry| entry.kind == *kind);
            entries.map(move |entry| (*name, entry.number.to_string()))
        })
        .collect();
    let mut left: BTreeSet<_> =
        known.iter().map(|(kind, selector)| (*kind, selector.as_str())).collect();
    ensure!(left.len() == class.len(), "an unknown kind or a repeated selector in the class");
    let mut seen = BTreeSet::new();
    let mut entries = Vec::new();
    for answer in answers {
        let (kind, selector) = (text(&answer["kind"]), text(&answer["selector"]));
        let (kind, selector) = kind.zip(selector).context("an entry point without a selector")?;
        ensure!(matches!(kind, "external" | "constructor"), "unknown source entry kind {kind}");
        ensure!(seen.insert((kind, selector)), "the answer has an entry point twice");
        let name = text(&answer["name"]).context("an entry point without a name")?;
        let number = selector.parse::<BigUint>().context("invalid source selector")?;
        ensure!(
            number.to_string() == selector && crate::names::fits(name, &format!("0x{number:x}")),
            "the selector does not match the name {name}"
        );
        let entry = row(answer, left.remove(&(kind, selector)))?;
        ensure!(
            kind != "constructor" || name == "constructor" || entry["result"] != "accepted",
            "an accepted constructor with the wrong name"
        );
        entries.push(entry);
    }
    let missing = known
        .iter()
        .filter(|(kind, selector)| left.contains(&(*kind, selector.as_str())))
        .map(|(kind, selector)| json!({"kind": kind, "selector": selector}))
        .collect();
    Ok((entries, missing))
}

/// The only answer that fits this class and these verdicts. The verdict, the premises and the reason of an entry
/// point come from the checker, and everything that follows from the files is made here.
fn expected(unit: &Unit, asked: &Asked, verdict: &Value) -> Result<Value> {
    let answers = verdict["entries"].as_array().context("the answer has no entry points")?;
    let (entries, mut missing) = dispatch(&unit.entries, answers)?;
    let accepted = entries.iter().filter(|row| row["result"] == "accepted").count();
    let refused = |name: &&String| {
        let mut own = entries.iter().filter(|row| row["name"] == name.as_str()).peekable();
        own.peek().is_none() || own.any(|row| row["result"] != "accepted")
    };
    let lacking: Vec<&str> = asked.entries.iter().filter(refused).map(String::as_str).collect();
    // Without an entry point, the reason can be about the source or the class as a whole.
    let whole = entries.is_empty() && verdict["reason"] != "no entry point is accepted";
    let reason = if whole {
        Some(text(&verdict["reason"]).context("a refusal without a reason")?.to_owned())
    } else if accepted == 0 {
        Some("no entry point is accepted".to_owned())
    } else if lacking.is_empty() {
        None
    } else {
        Some(format!("required and not accepted: {}", lacking.join(", ")))
    };
    if whole {
        missing.clear();
    }
    let unread =
        verdict["unread"].as_object().context("the answer does not say what it left out")?;
    ensure!(unread.values().all(|why| text(why).is_some()), "a part is left out without a reason");
    let every = !whole && accepted == entries.len() && missing.is_empty() && unread.is_empty();
    ensure!(
        verdict["limits"]["status"] == "experimental"
            && text(&verdict["limits"]["reader"]).is_some(),
        "the answer does not name its limits"
    );
    let meaning =
        text(&verdict["cross_check"]["meaning"]).context("no word about a cross-check")?;
    ensure!(
        verdict["theorem"] == THEOREM,
        "the answer names a theorem that this version of hc does not know"
    );
    let sources: Map<String, Value> =
        asked.files.iter().map(|f| (f.module.clone(), json!(sha256_hex(&f.bytes)))).collect();
    let mut receipt = json!({
        "format": "hc-check/contract-source/v1", "upstream": TARGET.upstream(), "production": false,
        "result": if reason.is_none() { "accepted" } else { "refused" },
        "scope": if every { EVERY } else { "accepted-entry-points" },
        "entries": entries, "not_in_source": missing, "unread": unread, "limits": verdict["limits"],
        "cross_check": {"ran": false, "meaning": meaning}, "theorem": THEOREM, "source_sha256": sources,
        "sierra_sha256": unit.digest(SIERRA), "casm_sha256": unit.digest(CASM),
        "certificate_sha256": unit.digest(CERT), "costs_sha256": unit.digest(COSTS),
        "entries_sha256": unit.digest(ENTRIES),
    });
    if let Some(reason) = &reason {
        receipt["reason"] = json!(reason);
    } else {
        ensure!(text(&verdict["properties"]["meaning"]).is_some(), "no word about properties");
        receipt["properties"] = verdict["properties"].clone();
    }
    if !asked.entries.is_empty() {
        receipt["required"] = json!(asked.entries);
    }
    if unit.bytes(ORIGINAL).is_some() {
        receipt["original"] = original(unit, &verdict["original"], accepted > 0)?;
    }
    Ok(receipt)
}

/// One entry point. It is accepted only if the class has it and the checker names the premises.
fn row(answer: &Value, known: bool) -> Result<Value> {
    let name = text(&answer["name"]).context("an entry point without a name")?;
    let mut row = json!({"name": name, "kind": answer["kind"], "selector": answer["selector"]});
    let shown = answer["price"].is_u64() && answer["steps"].is_u64();
    let result = if let Some(reason) = text(&answer["reason"]) {
        row["reason"] = json!(reason);
        if shown { "sierra-only" } else { "refused" }
    } else {
        ensure!(known && shown, "{name} is accepted, and the class does not have it");
        let premises: Vec<&str> =
            rows(&answer["premises"]).iter().filter_map(Value::as_str).collect();
        let known = |name: &&str| claims::PREMISES.iter().any(|(known, _)| known == name);
        ensure!(
            premises.starts_with(&claims::ALWAYS) && premises.iter().all(known),
            "{name} is accepted without the premises of every call"
        );
        row["premises"] = json!(premises);
        if let Some(summary) = text(&answer["summary"]) {
            row["summary"] = json!(summary);
        }
        "accepted"
    };
    if shown {
        row["price"] = answer["price"].clone();
        row["steps"] = answer["steps"].clone();
    }
    row["result"] = json!(result);
    Ok(row)
}

/// What the answer says about the class of `--original`. The digests are those of our files.
fn original(unit: &Unit, answer: &Value, some: bool) -> Result<Value> {
    let mut answer = answer.clone();
    let fields = answer.as_object_mut().context("no word about the original")?;
    ensure!(
        !some || fields["result"] == "accepted",
        "accepted without the comparison with the original"
    );
    for (key, name) in [
        ("original_sierra_sha256", ORIGINAL_SIERRA),
        ("original_costs_sha256", ORIGINAL_COSTS),
        ("signatures_sha256", SIGNATURES),
    ] {
        fields.insert(key.to_owned(), unit.digest(name));
    }
    Ok(answer)
}

fn accepted(receipt: &Value) -> usize {
    rows(&receipt["entries"]).iter().filter(|row| row["result"] == "accepted").count()
}

/// An entry point of the source by its kind and name. The reader knows no L1 handlers and calls each function
/// external that is no constructor. So the kind is left out if the class has an L1 handler with this selector.
fn title(row: &Value, not_in_source: &Value) -> String {
    let name = row["name"].as_str().unwrap_or_default();
    let mut handlers = rows(not_in_source).iter().filter(|other| {
        other["kind"].as_str().is_some_and(|kind| kind == HANDLER.0 || kind == HANDLER.1)
    });
    if handlers.any(|other| other["selector"] == row["selector"]) {
        return name.to_owned();
    }
    format!("{} {name}", row["kind"].as_str().unwrap_or_default())
}

/// How much of the source an accepted answer covers, if it is not all.
fn partial(receipt: &Value) -> Option<String> {
    (receipt["scope"] != EVERY).then(|| {
        let (some, all) = (accepted(receipt), rows(&receipt["entries"]).len());
        format!(
            "{some} of {all} entry points of the source are accepted. The report has the reason of each \
             other one, and what the class has beside them"
        )
    })
}

/// Why the comparison does not give what the user asked for, with the entry points by name.
fn gaps(asked: &Asked, receipt: &Value) -> Vec<String> {
    let entries = rows(&receipt["entries"]);
    if entries.is_empty() {
        return vec![receipt["reason"].as_str().unwrap_or_default().to_owned()];
    }
    let refused = |row: &&Value| row["result"] != "accepted";
    let line = |row: &Value| {
        let why = row["reason"].as_str().unwrap_or_default();
        format!("{}: {why}", title(row, &receipt["not_in_source"]))
    };
    let mut lines = Vec::new();
    if asked.entries.is_empty() {
        lines.extend(entries.iter().filter(refused).map(line));
        for entry in rows(&receipt["not_in_source"]) {
            let kind = entry["kind"].as_str().unwrap_or_default();
            let selector = entry["selector"].as_str().unwrap_or_default();
            lines.push(format!("{kind} selector {selector} is missing from the source comparison"));
        }
        for (part, why) in receipt["unread"].as_object().into_iter().flatten() {
            lines.push(format!("{part} was not read: {}", why.as_str().unwrap_or_default()));
        }
        return lines;
    }
    for name in &asked.entries {
        let own: Vec<_> = entries.iter().filter(|row| row["name"] == name.as_str()).collect();
        if own.is_empty() {
            lines.push(format!("{name}: the source has no entry point with this name"));
        }
        lines.extend(own.into_iter().filter(refused).map(line));
    }
    lines
}

/// The reasons for exit code 1, one for each entry point.
pub(super) fn reasons(unit: &Unit, checks: &[Check]) -> Vec<String> {
    let (Some(asked), Some(check)) = (&unit.asked, checks.iter().find(|c| c.id == ID)) else {
        return Vec::new();
    };
    match (check.status, &check.receipt) {
        (Status::Accepted | Status::Failed | Status::Untrusted, _) => Vec::new(),
        (_, Some(receipt)) => {
            let mut missing = gaps(asked, receipt);
            if missing.is_empty() {
                missing.push("the comparison did not cover the requested entry points".to_owned());
            }
            missing.iter().map(|why| format!("not accepted from the source: {why}")).collect()
        }
        (_, None) => {
            let why = check.reason.as_deref().unwrap_or("no reason given");
            vec![format!("the comparison with the source did not run: {why}")]
        }
    }
}

/// The advice for a refusal.
pub(super) fn advice(units: &[Value]) -> Value {
    let help = units.iter().map(|unit| &unit["contract_source"]["help"]);
    help.into_iter().find(|help| !help.is_null()).cloned().unwrap_or(Value::Null)
}

/// The part of the report about the source, if the user asked for it. `trusted` is false if no answer of this run
/// counts.
pub(super) fn section(unit: &Unit, checks: &[Check], trusted: bool) -> Option<Value> {
    let asked = unit.asked.as_ref()?;
    let check = checks.iter().find(|c| c.id == ID);
    let receipt = check.and_then(|c| c.receipt.as_ref()).filter(|_| trusted);
    let none = Value::Null;
    let receipt = receipt.unwrap_or(&none);
    let files: Vec<Value> = asked
        .files
        .iter()
        .map(|file| {
            json!({"module": file.module, "path": file.path.display().to_string(),
                   "sha256": sha256_hex(&file.bytes)})
        })
        .collect();
    let kind = |row: &Value| {
        let name = row["kind"].as_str().unwrap_or_default();
        KINDS.iter().find(|(_, known)| *known == name).map(|(kind, _)| *kind)
    };
    let class = |row: &Value| {
        let number = row["selector"].as_str().and_then(|n| n.parse::<BigUint>().ok());
        let own = unit
            .entries
            .iter()
            .find(|entry| Some(entry.kind) == kind(row) && Some(&entry.number) == number.as_ref());
        let selector = own.map(|entry| entry.selector.clone());
        let selector = selector.or_else(|| number.map(|n| format!("0x{n:x}")));
        (selector, own.and_then(|entry| entry.name.clone()))
    };
    let entries: Vec<Value> = rows(&receipt["entries"])
        .iter()
        .map(|row| {
            json!({"kind": kind(row), "selector": class(row).0, "name": row["name"],
                   "accepted": row["result"] == "accepted", "reason": row["reason"],
                   "premises": row["premises"], "summary": row["summary"]})
        })
        .collect();
    let missing: Vec<Value> = rows(&receipt["not_in_source"])
        .iter()
        .map(|row| {
            let (selector, name) = class(row);
            json!({"kind": kind(row), "selector": selector, "name": name})
        })
        .collect();
    let required: Vec<Value> = asked
        .entries
        .iter()
        .map(|name| {
            let mut own = entries.iter().filter(|row| row["name"] == name.as_str()).peekable();
            let reached = own.peek().is_some() && own.all(|row| row["accepted"] == true);
            json!({"name": name, "accepted": reached})
        })
        .collect();
    let status = check.map_or(Status::NotRun, |c| c.status);
    let help = (trusted && status == Status::Refused).then_some(ADVICE);
    Some(json!({
        "status": status.name(), "experimental": true, "proved": false,
        "requested_scope": if asked.entries.is_empty() { EVERY } else { "named-entry-points" },
        "complete": receipt["result"] == "accepted" && receipt["scope"] == EVERY,
        "meaning": MEANING, "help": help, "files": files, "contract": asked.contract, "entries": entries,
        "required": required, "not_in_source": missing, "unread": receipt["unread"],
    }))
}

/// Whether some entry point is accepted from the source in this report.
pub(super) fn used(units: &[Value]) -> bool {
    units.iter().any(|unit| counts(unit).0 > 0)
}

fn counts(unit: &Value) -> (usize, usize) {
    let entries = rows(&unit["contract_source"]["entries"]);
    (entries.iter().filter(|row| row["accepted"] == true).count(), entries.len())
}

/// The line under a certified result.
pub(super) fn headline(units: &[Value]) -> Option<String> {
    let (some, all) = counts(units.first()?);
    (some > 0).then(|| {
        format!(
            "An experimental comparison with the source accepts {some} of {all} entry points. It is \
             not a claim, because our reader of Cairo is tested and not proved."
        )
    })
}

/// The part of the text about the source.
pub(super) fn print(
    out: &mut String,
    unit: &Value,
    paragraph: impl Fn(&mut String, &str, usize, &str),
) {
    let found = &unit["contract_source"];
    if !found.is_object() {
        return;
    }
    out.push_str("\n  Compared with the Cairo source (experimental)\n");
    if found["requested_scope"] == EVERY {
        out.push_str("  Required: every class and source entry point, with no unread component.\n");
    } else {
        let names: Vec<_> =
            rows(&found["required"]).iter().filter_map(|row| text(&row["name"])).collect();
        paragraph(out, "  Required only: ", 6, &names.join(", "));
    }
    paragraph(out, "  ", 2, found["meaning"].as_str().unwrap_or_default());
    for file in rows(&found["files"]) {
        let [module, path] = ["module", "path"].map(|key| file[key].as_str().unwrap_or_default());
        paragraph(out, "  Source: ", 4, &format!("{path} (module {module})"));
    }
    let (yes, no): (Vec<_>, Vec<_>) =
        rows(&found["entries"]).iter().partition(|row| row["accepted"] == true);
    if !yes.is_empty() {
        let names: Vec<String> =
            yes.iter().map(|row| title(row, &found["not_in_source"])).collect();
        paragraph(out, "  accepted: ", 6, &names.join(", "));
    }
    let premises: BTreeSet<&str> =
        yes.iter().flat_map(|row| rows(&row["premises"])).filter_map(Value::as_str).collect();
    if !premises.is_empty() {
        let names: Vec<&str> = premises.into_iter().collect();
        paragraph(out, "      Premises: ", 6, &names.join(", "));
    }
    for row in no {
        let why = row["reason"].as_str().unwrap_or_default();
        paragraph(
            out,
            "  not accepted: ",
            6,
            &format!("{}: {why}", title(row, &found["not_in_source"])),
        );
    }
    for row in rows(&found["not_in_source"]) {
        // The class can lack the name of an entry point.
        let name = row["name"].as_str().or(row["selector"].as_str()).unwrap_or_default();
        let kind = row["kind"].as_str().unwrap_or_default();
        let why = if kind == HANDLER.0 { ". The reader knows no L1 handlers" } else { "" };
        let line = format!("{kind} {name}{why}");
        paragraph(out, "  in the class, and not compared with the source: ", 6, &line);
    }
    for (part, why) in found["unread"].as_object().into_iter().flatten() {
        let mut line = part.clone();
        let _ = write!(line, ": {}", why.as_str().unwrap_or_default());
        paragraph(out, "  not read: ", 6, &line);
    }
    if let Some(help) = found["help"].as_str() {
        paragraph(out, "  What to do: ", 4, &format!("{help}."));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn asked(names: &[&str]) -> Asked {
        let entries = names.iter().map(|name| (*name).to_owned()).collect();
        Asked { files: Vec::new(), contract: None, entries }
    }

    #[test]
    fn a_file_needs_a_module() {
        assert_eq!(module("a::b=c=d.cairo"), Ok(("a::b".to_owned(), "c=d.cairo".into())));
        for text in ["", "a", "=b", "a="] {
            assert!(module(text).is_err(), "{text}");
        }
    }

    fn entry(kind: &'static str, name: &str) -> Entry {
        let selector = crate::names::selector(name);
        let number = BigUint::parse_bytes(&selector.as_bytes()[2..], 16).unwrap();
        Entry { kind, selector, number, name: None, false_name: None, function: 0, offset: 0 }
    }

    fn accepted_row(kind: &'static str, name: &str) -> Value {
        json!({"kind":kind, "name":name, "selector":entry(kind, name).number.to_string(),
            "result":"accepted", "price":1, "steps":2, "premises":claims::ALWAYS})
    }

    #[test]
    fn coverage_matches_distinct_dispatch_keys_and_names() {
        let class = [entry("external", "get"), entry("constructor", "constructor")];
        let get = accepted_row("external", "get");
        let init = accepted_row("constructor", "constructor");
        let all = [init.clone(), get.clone()];
        assert_eq!(dispatch(&class, &all).unwrap(), (all.to_vec(), vec![]));
        let (_, missing) = dispatch(&class, std::slice::from_ref(&get)).unwrap();
        assert_eq!(missing, [json!({"kind":"constructor", "selector":init["selector"]})]);
        assert!(dispatch(&class, &[get.clone(), get.clone()]).is_err());
        assert!(dispatch(&[entry("external", "get"), entry("external", "get")], &all).is_err());
        assert!(dispatch(&class, &[accepted_row("external", "other")]).is_err());
        for (field, value) in [
            ("name", json!("renamed")),
            ("kind", json!("constructor")),
            ("kind", json!("l1_handler")),
            ("selector", json!("01")),
        ] {
            let mut changed = get.clone();
            changed[field] = value;
            assert!(dispatch(&class, &[changed]).is_err());
        }
        // Equal numeric selectors in two dispatch tables are still two distinct obligations.
        let mixed = [entry("external", "get"), entry("l1-handler", "get")];
        let (_, missing) = dispatch(&mixed, &[get]).unwrap();
        assert_eq!(missing, [json!({"kind":"l1_handler", "selector":mixed[1].number.to_string()})]);
        assert!(dispatch(&mixed, &[accepted_row("l1_handler", "get")]).is_err());
    }

    #[test]
    fn a_partial_receipt_can_only_satisfy_an_explicit_request() {
        let all = asked(&[]);
        let some = asked(&["get"]);
        let get = accepted_row("external", "get");
        let mut receipt = json!({"result":"accepted", "scope":EVERY, "entries":[get],
                                 "not_in_source":[], "unread":{}});
        assert_eq!(decide(&all, receipt.clone()).status, Status::Accepted);
        receipt["scope"] = json!("accepted-entry-points");
        for (field, value, reason) in [
            (
                "not_in_source",
                json!([{"kind":"l1_handler","selector":"5"}]),
                "l1_handler selector 5",
            ),
            ("unread", json!({"token":"unsupported"}), "token was not read"),
            (
                "entries",
                json!([get, {"name":"set","kind":"external","result":"refused",
                "reason":"changed"}]),
                "external set: changed",
            ),
        ] {
            let mut part = receipt.clone();
            part[field] = value;
            let refused = decide(&all, part.clone());
            assert_eq!(refused.status, Status::Refused);
            assert!(refused.reason.unwrap().contains(reason));
            assert_eq!(refused.receipt.as_ref(), Some(&part));
            part["required"] = json!(["get"]);
            assert_eq!(decide(&some, part).status, Status::Accepted);
        }
        receipt["result"] = json!("refused");
        receipt["reason"] = json!("required and not accepted: missing");
        assert_eq!(decide(&asked(&["missing"]), receipt).status, Status::Refused);
    }

    #[test]
    fn a_refusal_names_the_entry_point_and_the_reason() {
        let row = |name: &str, result: &str| json!({"kind": "external", "name": name, "result": result, "reason": "why"});
        let receipt = json!({"entries": [row("a", "accepted"), row("b", "refused"), row("c", "sierra-only")]});
        assert_eq!(gaps(&asked(&[]), &receipt), ["external b: why", "external c: why"]);
        assert_eq!(gaps(&asked(&["a", "c"]), &receipt), ["external c: why"]);
        assert_eq!(
            gaps(&asked(&["x"]), &receipt),
            ["x: the source has no entry point with this name"]
        );
        // The class has b as an L1 handler, and c only as another external entry point.
        let mut handler = receipt;
        for (row, selector) in
            handler["entries"].as_array_mut().unwrap().iter_mut().zip(["1", "2", "3"])
        {
            row["selector"] = json!(selector);
        }
        handler["not_in_source"] =
            json!([{"kind": "l1_handler", "selector": "2"}, {"kind": "external", "selector": "3"}]);
        assert_eq!(
            gaps(&asked(&[]), &handler),
            [
                "b: why",
                "external c: why",
                "l1_handler selector 2 is missing from the source comparison",
                "external selector 3 is missing from the source comparison"
            ]
        );
        let whole = json!({"entries": [], "reason": "source: no"});
        assert_eq!(gaps(&asked(&["a"]), &whole), ["source: no"]);
    }

    #[test]
    fn an_accepted_entry_point_is_in_the_class_and_has_premises() {
        let good = json!({"name": "f", "kind": "external", "selector": "5", "result": "accepted", "price": 1,
                          "steps": 2, "premises": claims::ALWAYS});
        assert_eq!(row(&good, true).unwrap(), good);
        assert!(row(&good, false).is_err());
        for (key, value) in
            [("premises", json!([])), ("premises", json!(["other"])), ("price", Value::Null)]
        {
            let mut bad = good.clone();
            bad[key] = value;
            assert!(row(&bad, true).is_err(), "{bad}");
        }
        let mut refused = good;
        refused["reason"] = json!("no");
        assert_eq!(row(&refused, true).unwrap()["result"], "sierra-only");
    }
}
