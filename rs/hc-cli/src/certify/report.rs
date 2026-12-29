//! The report as JSON, and the text for people. The text is made only from the JSON, so it cannot
//! say more. `docs/certify.md` describes the fields.

use std::collections::BTreeMap;
use std::fmt::Write;

use serde_json::{Value, json};

use super::adapters;
use super::cairo;
use super::calls;
use super::checks::{Check, Status};
use super::claims::{self, Claim};
use super::names;
use super::original;
use super::place::Place;
use super::unit::{CLASS, Refusal, TARGET, Unit};
use crate::fresh;
use crate::identity;

/// Changes when a field is removed or gets another meaning. New fields can appear without that.
pub(crate) const FORMAT: &str = "hc-certify/v1";

/// Operations in the text for one assumption. The JSON has them all.
const OPERATIONS: usize = 6;
/// The text has the functions and lines of an assumption with at most so many places.
const PLACES: usize = 3;

fn place(place: Option<&Place>) -> Value {
    place.map_or(Value::Null, Place::json)
}

/// A refusal without its advice, for a command without a report.
pub(super) fn refusal_line(why: &Refusal) -> String {
    let at = why.place.as_ref().and_then(|place| location(&place.json()));
    let at = at.map_or(String::new(), |at| format!(" ({at})"));
    clean(&format!("{}{at}", why.reason))
}

fn refusal(refusal: &Refusal) -> Value {
    json!({"stage": refusal.stage, "reason": refusal.reason, "help": refusal.help,
           "place": place(refusal.place.as_ref())})
}

/// `clean` is false if the official compiler refuses the program. Then nobody can say that a refusal here is
/// no fault of the program.
fn check(check: &Check, trusted: bool, clean: bool) -> Value {
    let grant = check.grant.filter(|_| trusted);
    // An accepted check can refuse a part, such as some entry points of a contract.
    let help = matches!(check.status, Status::Refused | Status::Accepted)
        .then(|| check.reason.as_deref().and_then(claims::explain))
        .flatten();
    let help = help.map(|text| if clean { text } else { claims::without_excuse(text) });
    json!({
        "id": check.id, "status": check.status.name(), "reason": check.reason, "help": help,
        "place": place(check.place.as_ref()), "receipt": check.receipt.as_ref().filter(|_| trusted),
        "claims": grant.iter().flat_map(|g| g.claims).map(|c| c.name()).collect::<Vec<_>>(),
        "offers": check.offers.iter().map(|c| c.name()).collect::<Vec<_>>(),
    })
}

/// One accepted check can give a claim and its weaker forms. Show the strongest one in words. Only the claim
/// about honest placements has a row of its own too, because it has a premise of its own.
/// A claim about the source names its functions, and with gas the counter that each one needs.
fn proved(unit: &Unit, checks: &[Check]) -> Vec<Value> {
    let listed = names::listed(unit, checks);
    checks
        .iter()
        .filter_map(|check| check.grant.map(|grant| (check, grant)))
        .flat_map(|(check, grant)| {
            let weaker = claims::honest(&grant).map(|weaker| (check, weaker));
            [Some((check, grant)), weaker].into_iter().flatten()
        })
        .map(|(check, grant)| {
            let receipt = check.receipt.as_ref().unwrap_or(&Value::Null);
            let source = listed.as_ref().filter(|_| grant.claims[0].covers_source());
            let premises = match check.receipt.as_ref().filter(|_| matches!(check.id, adapters::CLASS_ID | "contract-entry")) {
                Some(receipt) => json!(adapters::premise_names(receipt)),
                None if grant.claims[0] == Claim::SourceToCasmHonest => json!([claims::PLACEMENT]),
                None => json!(special(check).into_iter().map(|a| a.name).collect::<Vec<_>>()),
            };
            let entries = if check.id == "contract-entry" {
                receipt["entry"].as_str().map(|name| vec![name.to_owned()])
            } else {
                calls::covered(unit, check)
            };
            json!({
                "premises": premises, "entry_points": entries, "functions": source.map(|(functions, _)| functions),
                "parts": source.map(|(_, parts)| parts),
                "headroom": receipt["headroom"], "gas_per_site": receipt["gas_per_site"],
                "runs": receipt["runs"],
                "theorem": receipt.get("theorem").or_else(|| receipt.get("claim")),
                "claim": grant.claims[0].name(), "strength": grant.strength,
                "checked_by": check.id, "proved": grant.proved, "limits": grant.limits,
            })
        })
        .collect()
}

/// The premises that belong to the claim of this check and not to the others.
fn special(check: &Check) -> Vec<claims::Assumption> {
    if check.id == original::ID {
        return check.receipt.as_ref().map(original::premises).unwrap_or_default();
    }
    let room = check.receipt.as_ref().is_some_and(|r| r["headroom"].is_object());
    let storage = check.grant.is_some_and(|g| g.claims.contains(&Claim::StorageSafe));
    [(room, claims::HEADROOM), (storage, claims::STORAGE_GAS)]
        .into_iter()
        .filter_map(|(needed, name)| needed.then_some(name))
        .chain(calls::premises(check))
        .map(|name| claims::special(name, ""))
        .collect()
}

/// The assumptions with their places. An entry point gets those that it can reach.
fn assumed(unit: &Unit, checks: &[Check], entries: &mut [Value]) -> Vec<Value> {
    let receipt = |id: &str| {
        let row = checks.iter().find(|c| c.id == id && c.status == Status::Accepted);
        row.and_then(|c| c.receipt.as_ref())
    };
    let Some(base) = receipt("sierra-casm-complete") else { return Vec::new() };
    let mut rows =
        claims::assumptions(&base["proof_scopes"], unit.metered, unit.bytes(CLASS).is_some());
    // Two checks can share a premise.
    let accepted = || checks.iter().filter(|c| c.status == Status::Accepted);
    let mut own: Vec<_> = accepted().flat_map(special).collect();
    if accepted().any(|c| c.grant.is_some_and(|grant| claims::honest(&grant).is_some())) {
        own.push(claims::special(claims::PLACEMENT, ""));
    }
    let mut seen = std::collections::BTreeSet::new();
    rows.extend(own.into_iter().filter(|a| seen.insert(a.name.clone())));
    let mut rows: Vec<Value> = rows.iter().map(claims::Assumption::json).collect();
    if let Some(premises) = &unit.premises {
        let more = receipt(original::ID).map(|r| original::places(unit, r)).unwrap_or_default();
        premises.add(unit, &more, &mut rows, entries);
    }
    // These names belong to another program, so no place of ours is about them.
    let named = receipt(adapters::CLASS_ID)
        .or_else(|| receipt("contract-entry"))
        .map(adapters::premises)
        .into_iter()
        .flatten();
    rows.extend(named.map(|row| row.json()));
    rows
}

/// `trusted` is false when one answer cannot be trusted or a needed one is absent. Then no answer
/// of this run counts.
pub(super) fn unit(unit: &Unit, checks: &[Check], trusted: bool) -> Value {
    let digests: serde_json::Map<String, Value> =
        unit.files().keys().map(|name| ((*name).to_owned(), unit.digest(name))).collect();
    let mut entries = calls::entries(unit, if trusted { checks } else { &[] });
    let warnings: Vec<Value> = unit
        .warnings
        .iter()
        .map(|w| json!({"text": w.text, "place": place(w.place.as_ref())}))
        .collect();
    let (proved, assumed) = if trusted {
        (proved(unit, checks), assumed(unit, checks, &mut entries))
    } else {
        (Vec::new(), Vec::new())
    };
    let mut row = json!({
        "name": unit.name, "metered": unit.metered, "edition": unit.edition,
        "warnings": warnings, "refusal": null,
        "functions": unit.program.functions.len(), "statements": unit.program.statements.len(),
        "entry_points": entries, "sources": unit.sources, "sha256": digests,
        // The hash of the certified code. If no answer counts, no code is certified.
        "official_refusal": unit.official_refusal,
        "compiled_class_hash": if proved.is_empty() { &Value::Null } else { &unit.compiled },
        "proved": proved, "assumptions": assumed,
        "checks": checks
            .iter()
            .map(|c| check(c, trusted, unit.official_refusal.is_none()))
            .collect::<Vec<_>>(),
    });
    // Only a report that was asked about the source has this field.
    if let Some(found) = cairo::section(unit, checks, trusted) {
        row["contract_source"] = found;
    }
    row
}

/// A unit that the compiler refused has the same fields, and they are empty.
pub(super) fn refused(name: &str, why: &Refusal) -> Value {
    json!({
        "name": name, "metered": null, "edition": why.edition, "warnings": [],
        "refusal": refusal(why), "functions": null,
        "statements": null, "entry_points": [], "sources": {}, "sha256": {},
        "official_refusal": null, "compiled_class_hash": null, "proved": [],
        "assumptions": [], "checks": [],
    })
}

/// Where the Sierra comes from.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Source {
    Class,
    /// Our own front end.
    Own,
    /// The official front end.
    Official,
}

/// What nobody should read into the report. `known` says that the report has the compiled class hash.
pub(super) fn gaps(
    reached: &[Claim],
    source: Source,
    compared: bool,
    known: bool,
    notes: &[&'static str],
) -> Vec<&'static str> {
    let class = source == Source::Class;
    let mut rows = Vec::new();
    if !reached.iter().any(|claim| claim.covers_source()) {
        rows.push(match source {
            Source::Class => "The Cairo source. A contract class does not contain it.",
            Source::Own => "The step from the Cairo source to Sierra. The report starts at Sierra.",
            Source::Official => {
                "The step from the Cairo source to Sierra. The official Cairo 2.22.0 front end in \
                 hc-oracle made the Sierra, and nothing here compares it with the source."
            }
        });
    } else if !reached.iter().any(|claim| claim.reaches_casm()) {
        rows.push(
            "One proof from the Cairo source to CASM. There are two proofs that meet at Sierra, and \
             no theorem joins them.",
        );
    }
    rows.extend(notes);
    if class {
        rows.push(
            "Whether the deployed Starknet OS and bootloader meet the conditions for shared \
             builtin memory. Deriving the rules for each call assumes O1 (endpoints), O2 (stack \
             slots), O3 (advance checks), O4 (pointer handoff), O5 (checks in the OS prefix) \
             and O6 (range check split), plus valid whole segments and at most 2^64 calls. \
             No deployment was checked by this command. AddMod and MulMod are excluded from this coverage. \
             See docs/assumptions.md#builtins-across-calls.",
        );
    }
    if class && reached.contains(&Claim::ContractEntry) && !reached.contains(&Claim::ContractClass)
    {
        rows.push("Other entries, calls outside the selected domain, and whole-class histories.");
    }
    if class && !reached.contains(&Claim::FinishedCallsListed) {
        if !reached.contains(&Claim::ContractClass) && !reached.contains(&Claim::ContractEntry) {
            rows.push(
                "The rules of a Starknet call. The claims are about functions, not about calls.",
            );
        }
    } else if class {
        if !reached.contains(&Claim::FinishedCalls) {
            rows.push(
                "Calls of the entry points that the claim finished-calls-listed does not list. For them \
                 only the claims about functions hold.",
            );
        }
        rows.push(
            "Whether a call ends or succeeds, and what the network does with it: other contracts, \
             messages from L1, limits, validation and the Starknet operating system.",
        );
    }
    if class
        && (reached.contains(&Claim::ContractClass) || reached.contains(&Claim::ContractEntry))
        && !reached.contains(&Claim::Typed)
        && !reached.contains(&Claim::TypedFamily)
    {
        rows.push("The call theorem does not establish typed Sierra outcomes. Lowering alone allows an ill-typed Sierra operation.");
    }
    rows.push("Whether the program does what you want. This is not an audit.");
    if !class {
        rows.push(
            "Generic functions that nothing in the program calls with concrete types. The compiler \
             leaves them out without a message.",
        );
    }
    rows.push(if compared {
        "The runtime behavior of the hints of the compiled class. The compiled-class receipt lists \
         the fields compared. Matching structured hints alone cannot prove execution succeeds."
    } else if class && known {
        "The network. If it has the compiled class hash above for this class hash, it has the code \
         that was checked here. This command does not ask it."
    } else if class {
        "The compiled class of Scarb or the network. To compare it with the code that was checked \
         here, give it with --casm."
    } else {
        "The official compiler. Its output for the same source can differ from the CASM that was \
         checked here."
    });
    rows.push("Anything outside the program, such as the network, fees and other contracts.");
    rows
}

fn string<'a>(value: &'a Value, key: &str) -> &'a str {
    value[key].as_str().unwrap_or_default()
}

fn list<'a>(value: &'a Value, key: &str) -> &'a [Value] {
    value[key].as_array().map(Vec::as_slice).unwrap_or_default()
}

/// Checker output and paths are data, so control characters are not printed.
fn clean(text: &str) -> String {
    text.replace(char::is_control, " ")
}

/// Add a paragraph.
pub(super) fn paragraph(out: &mut String, first: &str, indent: usize, text: &str) {
    const WIDTH: usize = 92;
    let clean = clean(text);
    let mut line = first.to_owned();
    let mut empty = true;
    for word in clean.split_whitespace() {
        if !empty && line.chars().count() + word.chars().count() + 1 > WIDTH {
            out.push_str(line.trim_end());
            out.push('\n');
            line = " ".repeat(indent);
            empty = true;
        }
        if !empty {
            line.push(' ');
        }
        line.push_str(word);
        empty = false;
    }
    out.push_str(line.trim_end());
    out.push('\n');
}

pub(super) fn location(place: &Value) -> Option<String> {
    let mut text = String::new();
    if let Some(file) = place["file"].as_str() {
        let _ = write!(text, "at {file}:{}:{}", place["line"], place["column"]);
    }
    if let Some(function) = place["function"].as_str() {
        let _ = write!(text, " in {function}");
    }
    if let Some(inside) = place["inside"].as_str() {
        let _ = write!(text, " (inside the library function {inside})");
    }
    (!text.is_empty()).then(|| text.trim_start().to_owned())
}

fn explained(out: &mut String, value: &Value) {
    if let Some(at) = location(&value["place"]) {
        paragraph(out, "      ", 6, &at);
    }
    if let Some(help) = value["help"].as_str() {
        paragraph(out, "      ", 6, help);
    }
}

/// More warnings than these are only counted. The JSON report has all of them.
const WARNINGS: usize = 10;

fn warnings(out: &mut String, rows: &[Value]) {
    if !rows.is_empty() {
        out.push_str("\n  Warnings of the front end\n");
    }
    for row in rows.iter().take(WARNINGS) {
        let at = location(&row["place"]).map_or(String::new(), |at| format!(", {at}"));
        paragraph(out, "  * ", 4, &format!("{}{at}", string(row, "text")));
    }
    if rows.len() > WARNINGS {
        let _ = writeln!(out, "  and {} more, in the JSON report", rows.len() - WARNINGS);
    }
}

/// `certified` is the result for the whole input. Then a refusal cost only a claim that nobody asked
/// for, and the text says so once and not at each check.
fn checks(out: &mut String, rows: &[Value], certified: bool) {
    // An accepted check with a reason has a limit that the reader has to see.
    let accepted = |row: &&Value| string(row, "status") == "accepted" && row["reason"].is_null();
    let names: Vec<&str> = rows.iter().filter(accepted).map(|row| string(row, "id")).collect();
    out.push_str("\n  Checks\n");
    if !names.is_empty() {
        paragraph(out, "  accepted: ", 6, &names.join(", "));
    }
    let mut told = false;
    for row in rows.iter().filter(|row| !accepted(row)) {
        if certified && !told && string(row, "status") == "refused" {
            let text = "A refusal below is not a fault in your program. It means that the report has \
                        one claim less.";
            paragraph(out, "  ", 2, text);
            told = true;
        }
        let head = format!("  {}: ", string(row, "status"));
        paragraph(out, &head, 6, string(row, "id"));
        if let Some(reason) = row["reason"].as_str() {
            paragraph(out, "      ", 6, reason);
        }
        explained(out, row);
    }
}

fn entry_points(out: &mut String, points: &[Value]) {
    if !points.is_empty() {
        let _ = writeln!(out, "\n  Entry points of the class ({})", points.len());
    }
    for row in points {
        let selector = clean(string(row, "selector"));
        let kind = string(row, "kind");
        // Without a name that fits the selector, the selector is all that is known.
        let name = row["name"].as_str().map_or_else(|| "(no name)".to_owned(), clean);
        let _ = writeln!(out, "  {kind:<11} {name}\n    selector {selector}");
        if let Some(open) = row["open_assumptions"].as_object() {
            let rows = open.iter().map(|(name, count)| format!("{} {count}x", clean(name)));
            let rows: Vec<String> = rows.collect();
            let text =
                if rows.is_empty() { "none of the counted ones".into() } else { rows.join(", ") };
            paragraph(out, "    can reach the assumptions ", 6, &text);
        }
        if let Some(name) = row["false_name"].as_str() {
            let text = format!("the class calls it {name}, but that name has another selector.");
            paragraph(out, "    WARNING: ", 4, &text);
        }
    }
}

fn unit_text(out: &mut String, unit: &Value, certified: bool) {
    let gas = match unit["metered"].as_bool() {
        Some(true) => ", with gas",
        Some(false) => ", without gas",
        None => "",
    };
    let edition =
        unit["edition"].as_str().map_or(String::new(), |name| format!(", edition {}", clean(name)));
    let _ = writeln!(out, "\nProgram: {}{gas}{edition}", clean(string(unit, "name")));
    warnings(out, list(unit, "warnings"));
    if !unit["refusal"].is_null() {
        let why = &unit["refusal"];
        paragraph(
            out,
            "  Refused at ",
            6,
            &format!("{}: {}", string(why, "stage"), string(why, "reason")),
        );
        explained(out, why);
        return;
    }
    if !list(unit, "proved").is_empty() {
        out.push_str("\n  What is proved\n");
    }
    for row in list(unit, "proved") {
        let (claim, strength) = (string(row, "claim"), string(row, "strength"));
        paragraph(
            out,
            "  * ",
            4,
            &format!("{claim} ({strength}), by {}", string(row, "checked_by")),
        );
        paragraph(out, "      ", 6, string(row, "proved"));
        let functions: Vec<&str> =
            list(row, "functions").iter().filter_map(Value::as_str).collect();
        if !functions.is_empty() {
            paragraph(out, "      Functions: ", 6, &functions.join(", "));
        }
        let entries: Vec<&str> =
            list(row, "entry_points").iter().filter_map(Value::as_str).collect();
        if !entries.is_empty() {
            paragraph(out, "      Entry points: ", 6, &entries.join(", "));
        }
        // Such a name can have a comma of its own.
        let parts: Vec<&str> = list(row, "parts").iter().filter_map(Value::as_str).collect();
        if !parts.is_empty() {
            let text = format!("{}. The claim gives no result for them alone.", parts.join("; "));
            paragraph(out, "      Other functions: ", 6, &text);
        }
        if let Some(rooms) = row["headroom"].as_object() {
            let rooms: Vec<String> = rooms.iter().map(|(f, n)| format!("{f} {n}")).collect();
            paragraph(out, "      Gas headroom: ", 6, &rooms.join(", "));
        }
        if let Some(gas) = row["gas_per_site"].as_u64() {
            paragraph(out, "      Gas for one gas site: ", 6, &format!("at most {gas}"));
        }
        match row["runs"].as_str() {
            Some("only runs that end") => paragraph(
                out,
                "      Runs: ",
                6,
                "only runs that end. Sierra that never returns would also satisfy the claim.",
            ),
            Some(runs) => paragraph(out, "      Runs: ", 6, &format!("{runs}.")),
            None => {}
        }
        let premises: Vec<&str> = list(row, "premises").iter().filter_map(Value::as_str).collect();
        if !premises.is_empty() {
            paragraph(out, "      Also assumes: ", 6, &premises.join(", "));
        }
        paragraph(out, "      Limits: ", 6, string(row, "limits"));
    }
    assumptions(out, unit);
    checks(out, list(unit, "checks"), certified && unit["official_refusal"].is_null());
    entry_points(out, list(unit, "entry_points"));
    cairo::print(out, unit, paragraph);
}

fn assumptions(out: &mut String, unit: &Value) {
    if !list(unit, "assumptions").is_empty() {
        out.push_str("\n  What the proofs assume\n");
    }
    let mut short = false;
    for row in list(unit, "assumptions") {
        let count = row["count"].as_u64().map_or(String::new(), |n| format!(" ({n}x)"));
        let external = if row["external"] == true { ", external" } else { "" };
        let name = string(row, "name");
        paragraph(out, "  * ", 4, &format!("{name}{count}{external}: {}", string(row, "text")));
        short |= located(out, row);
    }
    if short {
        let text = "The JSON report has the function of every place, and its lines if the program \
                    has them.";
        paragraph(out, "  ", 2, text);
    }
}

/// Which operations have an assumption, and whether somebody still has to see to it. True if the text
/// leaves out functions and lines.
fn located(out: &mut String, row: &Value) -> bool {
    let number = |value: &Value, key: &str| value[key].as_u64().unwrap_or(0);
    let (closed, open) = (number(row, "closed"), number(row, "count") - number(row, "closed"));
    if closed > 0 {
        let text = if open == 0 {
            "the checker proves it for all of these places, so nobody has to check it.".to_owned()
        } else {
            format!("the checker proves it for {closed} of these places. {open} stay open.")
        };
        paragraph(out, "    Closed: ", 6, &text);
    }
    let left = |place: &Value| number(place, "count") - number(place, "closed");
    let places: Vec<_> = list(row, "places").iter().filter(|place| left(place) > 0).collect();
    if places.len() <= PLACES {
        for place in places {
            let (operation, count) = (clean(string(place, "operation")), left(place));
            let function = place["function"].as_str().map_or(String::new(), |f| format!(", {f}"));
            let lines = numbers(place["lines"].as_array().into_iter().flatten());
            let line = place["file"].as_str().map_or(String::new(), |f| format!(", {f}:{lines}"));
            paragraph(out, "    In: ", 6, &format!("{operation} {count}x{function}{line}"));
        }
        return false;
    }
    let mut operations: BTreeMap<&str, u64> = BTreeMap::new();
    for place in places {
        *operations.entry(string(place, "operation")).or_default() += left(place);
    }
    let mut rows: Vec<_> = operations.into_iter().collect();
    rows.sort_by_key(|(_, count)| std::cmp::Reverse(*count));
    let shown = rows.iter().take(OPERATIONS).map(|(name, n)| format!("{} {n}x", clean(name)));
    let mut text = shown.collect::<Vec<_>>().join(", ");
    if let more @ 1.. = rows.len().saturating_sub(OPERATIONS) {
        let _ = write!(text, " and {more} other operation{}", if more == 1 { "" } else { "s" });
    }
    paragraph(out, "    In: ", 6, &text);
    true
}

/// Numbers in a list.
fn numbers<'a>(rows: impl Iterator<Item = &'a Value>) -> String {
    rows.map(Value::to_string).collect::<Vec<_>>().join(", ")
}

/// The hash that the network has for the code. A reader compares it there.
fn compiled(out: &mut String, hash: &Value) {
    if let Some(reason) = hash["reason"].as_str() {
        paragraph(out, "  Compiled class hash: ", 4, &format!("not known. {reason}"));
    } else if hash.is_object() {
        out.push_str("  Compiled class hash of the certified code\n");
        for (kind, since) in [("blake2s", "since Starknet 0.14.1"), ("poseidon", "before that")] {
            let _ = writeln!(out, "    {} ({since})", clean(string(hash, kind)));
        }
    }
}

/// Whether every program has one proof from its Cairo source to CASM.
fn to_casm(report: &Value) -> bool {
    let claims = list(report, "claims").iter().filter_map(Value::as_str);
    claims.into_iter().any(|name| name.starts_with("source-to-casm"))
}

/// The range of a certified report. A proof from the source is shown with every strength that
/// occurs, because the programs of a project can differ.
fn range(report: &Value) -> String {
    if !to_casm(report) {
        return "Sierra to CASM".to_owned();
    }
    let rows = list(report, "units").iter().flat_map(|unit| list(unit, "proved"));
    let mut strengths: Vec<&str> = rows
        // The claim about honest placements always comes with a stronger one.
        .filter(|row| {
            let claim = string(row, "claim");
            claim.starts_with("source-to-casm") && claim != Claim::SourceToCasmHonest.name()
        })
        .map(|row| string(row, "strength"))
        .collect();
    strengths.sort_unstable();
    strengths.dedup();
    format!("Cairo source to CASM ({})", strengths.join("; "))
}

/// What was checked: the files, the versions that they name and their hashes.
fn identified(out: &mut String, report: &Value) {
    let input = &report["input"];
    let _ = write!(out, "  Input: {} ({})", clean(string(input, "path")), string(input, "kind"));
    if let Some(original) = input["original"].as_str() {
        let _ = write!(out, "\n  Original: {}", clean(original));
        let versions = &input["original_versions"];
        if versions.is_object() {
            let [sierra, compiler] = ["sierra", "compiler"].map(|key| clean(string(versions, key)));
            let _ = write!(out, " (it names Sierra {sierra} and compiler {compiler})");
        }
    }
    let cairo = TARGET.version();
    if let Some(versions) = input["versions"].as_object() {
        let [sierra, compiler] =
            ["sierra", "compiler"].map(|key| versions[key].as_str().unwrap_or_default());
        let text = format!(
            "the class names Sierra {sierra} and compiler {compiler}. The checks use the rules of \
             Cairo {cairo}."
        );
        out.push('\n');
        paragraph(out, "  Versions: ", 4, &text);
    } else {
        let _ = writeln!(out, ", Cairo {cairo}");
    }
    let identity = &input["identity"];
    if identity.is_object() {
        let hash = identity["class_hash"].as_str().unwrap_or("not known without an ABI");
        let _ = writeln!(out, "  Class hash: {}", clean(hash));
        let _ = writeln!(out, "  File sha256: {}", clean(string(identity, "file_sha256")));
        for unit in list(report, "units") {
            compiled(out, &unit["compiled_class_hash"]);
        }
    }
}

pub(super) fn text(report: &Value) -> String {
    let mut out = String::new();
    let names = |key: &str| {
        list(report, key).iter().filter_map(Value::as_str).collect::<Vec<_>>().join(", ")
    };
    match string(report, "result") {
        "certified" => {
            let _ = writeln!(out, "CERTIFIED: {}", range(report));
        }
        "not-certified" => out.push_str("NOT CERTIFIED\n"),
        _ => out.push_str("ERROR: this run proves nothing\n"),
    }
    for reason in list(report, "reasons") {
        paragraph(&mut out, "  ", 2, reason.as_str().unwrap_or_default());
    }
    // A refusal has its advice next to it.
    if let Some(next) = report["next"].as_str().filter(|_| report["result"] == "error") {
        paragraph(&mut out, "  Next: ", 4, next);
    }
    let input = &report["input"];
    if let Some(warning) = fresh::unproved(string(input, "path"), &input["source_check"]) {
        paragraph(&mut out, "  Warning: ", 4, &warning);
    }
    for unit in list(report, "units") {
        if let Some(why) = unit["official_refusal"].as_str() {
            let text = format!(
                "the official compiler {} REFUSES this class: {}. So it makes no compiled class, and nobody \
                 can declare the class if the network compiles it in the same way. The claims are about \
                 its functions only.",
                TARGET.version(),
                why.trim_end_matches('.')
            );
            paragraph(&mut out, "  Warning: ", 4, &text);
        }
    }
    if report["result"] == "certified" {
        paragraph(&mut out, "  Claims: ", 4, &names("claims"));
        if !report["source_covered"].as_bool().unwrap_or(false) {
            paragraph(&mut out, "  ", 2, "The Cairo source is NOT covered.");
        } else if !to_casm(report) {
            let text = "The Cairo source is covered only up to Sierra, by a proof of its own.";
            paragraph(&mut out, "  ", 2, text);
        }
        if let Some(text) = cairo::headline(list(report, "units")) {
            paragraph(&mut out, "  ", 2, &text);
        }
    }
    if let Some(command) = report["suggestion"]["command"].as_str() {
        paragraph(&mut out, "  ", 2, string(&report["suggestion"], "text"));
        // The user copies this line, so it is not wrapped.
        let _ = writeln!(out, "    {}", clean(command));
    }
    for note in list(report, "notes") {
        paragraph(&mut out, "  Note: ", 4, note.as_str().unwrap_or_default());
    }
    identified(&mut out, report);
    if report["frontend"] == "upstream" {
        let text = "official Cairo 2.22.0, in hc-oracle. It is not checked.";
        paragraph(&mut out, "  Front end: ", 4, text);
    }
    for row in list(report, "overrides") {
        let text = format!("{}={}", string(row, "name"), string(row, "value"));
        paragraph(&mut out, "  Set in the environment: ", 4, &text);
    }
    if report["result"] != "error" {
        let text = "docs/guide/read-a-report.md explains every part and every word.";
        paragraph(&mut out, "  Help: ", 4, text);
    }
    for unit in list(report, "units") {
        unit_text(&mut out, unit, report["result"] == "certified");
    }
    if !list(report, "not_covered").is_empty() {
        out.push_str("\nWhat this report does not cover\n");
    }
    for row in list(report, "not_covered") {
        paragraph(&mut out, "  * ", 4, row.as_str().unwrap_or_default());
    }
    if !list(report, "programs").is_empty() {
        out.push('\n');
        out.push_str(&identity::text(&report["programs"]));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_builtin_conditions_belong_to_class_reports_only() {
        for claims in [
            &[Claim::SierraToCasm][..],
            claims::FINISHED.claims,
            claims::LISTED.claims,
            claims::OPTIMIZED.claims,
        ] {
            let gaps = gaps(claims, Source::Class, false, true, &[]);
            let shared = gaps.iter().find(|gap| gap.contains("O1")).expect("OS conditions");
            for detail in [
                "O2",
                "O3",
                "O4",
                "O5",
                "O6",
                "bootloader",
                "whole segments",
                "2^64",
                "No deployment was checked",
                "AddMod and MulMod are excluded",
            ] {
                assert!(shared.contains(detail), "{shared}");
            }
        }
        for source in [Source::Own, Source::Official] {
            let gaps = gaps(&[Claim::SierraToCasm], source, false, false, &[]);
            assert!(gaps.iter().all(|gap| !gap.contains("O1")));
        }
    }

    #[test]
    fn builtin_disclosures_keep_the_original_premise_names() {
        let scopes = json!({"range_check": 2, "external_air": 1, "external_rc96": 1});
        for class in [false, true] {
            let rows = claims::assumptions(&scopes, false, class);
            for name in ["range_check", "external_air", "external_rc96"] {
                let row = rows.iter().find(|a| a.name == name).expect("counted assumption").json();
                assert_eq!(row["count"], scopes[name]);
                assert_eq!(string(&row, "text").contains("O1 to O6"), class);
            }
        }
        for name in ["air.pedersen", "air.poseidon", "air.ec_op"] {
            let row = claims::special(name, "").json();
            assert!(string(&row, "text").contains("fixed function F."));
        }
        for name in ["air.add_mod", "air.mul_mod"] {
            let row = claims::special(name, "").json();
            assert!(string(&row, "text").contains("separate batch"));
            assert!(string(&row, "text").contains("refuse circuit evaluation"));
        }
    }

    #[test]
    fn an_assumption_says_what_is_closed_and_where_the_rest_is() {
        let place = |operation: &str, count: u64, closed: u64| {
            json!({"operation": operation, "function": "a::f", "file": "a.cairo", "lines": [3, 5],
                   "count": count, "closed": closed})
        };
        let text = |places: &[Value]| {
            let sum = |key: &str| places.iter().filter_map(|p| p[key].as_u64()).sum::<u64>();
            let mut out = String::new();
            let row = json!({"count": sum("count"), "closed": sum("closed"), "places": places});
            let short = located(&mut out, &row);
            (out, short)
        };
        let (out, short) = text(&[place("mul", 2, 2)]);
        assert!(out.contains("Closed: the checker proves it for all") && !short, "{out}");
        assert!(!out.contains("In: "), "{out}");
        let (out, short) = text(&[place("mul", 2, 2), place("split", 3, 1)]);
        assert!(out.contains("for 3 of these places. 2 stay open."), "{out}");
        assert!(out.contains("In: split 2x, a::f, a.cairo:3, 5\n") && !short, "{out}");
        let names = ["a", "b", "c", "d", "e", "f", "g"];
        let (out, short) = text(&names.map(|name| place(name, 1, 0)));
        assert!(
            out.contains("In: a 1x, b 1x, c 1x, d 1x, e 1x, f 1x and 1 other operation\n"),
            "{out}"
        );
        assert!(short);
        assert_eq!(text(&[]), (String::new(), false));
    }

    #[test]
    fn text_has_no_control_characters_from_a_tool() {
        let mut out = String::new();
        paragraph(&mut out, "  ", 2, "a\u{1b}[31mb\nCERTIFIED c");
        assert_eq!(out, "  a [31mb CERTIFIED c\n");
    }

    #[test]
    fn an_accepted_check_keeps_its_limit_in_the_text() {
        let rows = [
            json!({"id": "plain", "status": "accepted", "reason": null}),
            json!({"id": "limited", "status": "accepted", "reason": "Its hints were not compared."}),
        ];
        let mut out = String::new();
        checks(&mut out, &rows, true);
        assert_eq!(
            out,
            "\n  Checks\n  accepted: plain\n  accepted: limited\n      Its hints were not compared.\n"
        );
    }

    #[test]
    fn long_text_is_wrapped() {
        let mut out = String::new();
        paragraph(&mut out, "* ", 2, &"word ".repeat(40));
        assert!(out.lines().count() > 2 && out.lines().all(|l| l.chars().count() <= 92));
        assert!(out.lines().skip(1).all(|l| l.starts_with("  word")));
    }
}
