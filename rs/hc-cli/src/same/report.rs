//! The report for a reader. Everything comes from the JSON form.

use std::fmt::Write;
use std::path::Path;

use serde_json::Value;

use super::claim::{self, SAME};
use super::{callbacks, conditions, low_gas, moved, settled, shown, signatures};
use crate::places::setting;
use crate::{diff, fresh, identity};

pub(super) fn text_of(value: &Value) -> &str {
    value.as_str().unwrap_or_default()
}

/// Felts in one line. A short string is shown as text too.
pub(super) fn felts(value: &Value) -> String {
    let list: Vec<&str> = value.as_array().into_iter().flatten().map(text_of).collect();
    let shown = list.iter().take(24).map(|felt| match readable(felt) {
        Some(text) => format!("{felt} ('{text}')"),
        None => (*felt).to_owned(),
    });
    let mut line = shown.collect::<Vec<_>>().join(" ");
    if list.len() > 24 {
        let _ = write!(line, " and {} more", list.len() - 24);
    }
    if line.is_empty() { "nothing".into() } else { line }
}

/// The text of a felt that looks like a short string.
fn readable(felt: &str) -> Option<String> {
    let digits = felt.strip_prefix("0x")?;
    if digits.len() < 8 || digits.len() % 2 == 1 {
        return None;
    }
    let byte = |i| u8::from_str_radix(digits.get(i..i + 2)?, 16).ok();
    let bytes: Option<Vec<u8>> = (0..digits.len()).step_by(2).map(byte).collect();
    let text = String::from_utf8(bytes?).ok()?;
    text.chars().all(|c| c == ' ' || c.is_ascii_graphic()).then_some(text)
}

fn place(value: &Value) -> String {
    let statement = &value["statement"];
    let before = &value["line_statement"];
    match (value["file"].as_str(), value["function"].as_str()) {
        (Some(file), Some(function)) if before.is_u64() && before != statement => {
            format!("after {file}:{}, in {function} (statement {statement})", value["line"])
        }
        (Some(file), _) => format!("{file}:{} (statement {statement})", value["line"]),
        (None, Some(function)) => format!("{function} (statement {statement})"),
        (None, None) => format!("statement {statement}"),
    }
}

/// What a run showed.
fn ending(value: &Value) -> String {
    if value["ending"] == "panic" {
        return format!("panics with {}", felts(&value["data"]));
    }
    let count = |key: &str| value[key].as_array().map_or(0, Vec::len);
    let mut line = format!("returns {}", felts(&value["data"]));
    let (writes, effects) = (count("storage"), count("effects"));
    if writes > 0 {
        let _ = write!(line, ", changes {writes} storage value{}", plural(writes));
    }
    if effects > 0 {
        let _ = write!(line, ", {effects} event{} or call{}", plural(effects), plural(effects));
    }
    line
}

fn plural(n: usize) -> &'static str {
    if n == 1 { "" } else { "s" }
}

pub(super) fn list(value: &Value) -> impl Iterator<Item = &Value> {
    value.as_array().into_iter().flatten()
}

fn words(value: &Value) -> String {
    list(value).map(text_of).collect::<Vec<_>>().join(", ")
}

fn difference(out: &mut String, value: &Value) {
    let input = &value["input"];
    let _ = writeln!(out, "      What differs: {}. The input:", shown::what(value));
    if input["types"] == "no ABI" {
        let _ = writeln!(out, "        calldata = {}", felts(&input["calldata"]));
    } else {
        for argument in list(&input["arguments"]) {
            let name = argument["name"].as_str().unwrap_or("(more calldata)");
            let _ = writeln!(out, "        {name} = {}", felts(&argument["felts"]));
        }
    }
    let _ = writeln!(out, "        caller = {}", text_of(&input["caller"]));
    for name in list(&input["unusual"]).map(text_of).filter(|name| *name != "caller") {
        let field = &input[name];
        let shown = if field.is_array() { felts(field) } else { text_of(field).to_owned() };
        let _ = writeln!(out, "        {} = {shown}", name.replace('_', " "));
    }
    let made = matches!(text_of(&input["state"]), "made by calls" | "new contract");
    if !made {
        for pair in list(&input["storage"]) {
            let place = shown::storage(value, text_of(&pair[0]));
            let _ = writeln!(out, "        storage {place} = {}", text_of(&pair[1]));
        }
    }
    for answer in list(&input["answers"]) {
        let verb = if answer["fails"] == true { "fails with" } else { "returns" };
        let call = shown::effect(value, answer);
        let _ = writeln!(out, "        {call} {verb} {}", felts(&answer["data"]));
    }
    for side in ["old", "new"] {
        let _ = writeln!(out, "      {side}: {}", ending(&value[side]));
    }
    shown::details(out, value);
    signatures::difference(out, value);
    if let Some(kinds) = shown::kinds(value) {
        let _ = writeln!(out, "      {kinds}.");
    }
    if made {
        before(out, value);
    } else if list(&input["storage"]).next().is_some() {
        let _ = writeln!(
            out,
            "      The search chose the storage. Check that the contract can come into this state."
        );
    }
}

/// The calls that bring the contract into the state of an input.
fn before(out: &mut String, difference: &Value) {
    let calls = &difference["input"]["calls"];
    if list(calls).next().is_none() {
        let _ = writeln!(out, "      This is the first call of a new contract.");
        return;
    }
    let _ = writeln!(out, "      These calls of the old version make the state before it:");
    for (at, call) in list(calls).enumerate() {
        let arguments = list(&call["arguments"]).map(|argument| {
            format!("{} = {}", text_of(&argument["name"]), felts(&argument["felts"]))
        });
        let _ = writeln!(
            out,
            "        {}. {}({}), caller {}, block timestamp {}",
            at + 1,
            text_of(&call["name"]),
            arguments.collect::<Vec<_>>().join(", "),
            text_of(&call["caller"]),
            text_of(&call["block_timestamp"])
        );
        for answer in list(&call["answers"]) {
            let verb = if answer["fails"] == true { "fails with" } else { "returns" };
            let call = shown::effect(difference, answer);
            let _ = writeln!(out, "           {call} {verb} {}", felts(&answer["data"]));
        }
    }
}

/// Lines of the source in a short form, such as `a.cairo:3, 7-9, b.cairo:1`. The JSON has all of them.
pub(super) fn ranges(lines: &Value) -> String {
    const SHOWN: usize = 12;
    let mut parts: Vec<(&str, u64, u64)> = Vec::new();
    for row in list(lines) {
        let (file, line) = (text_of(&row["file"]), row["line"].as_u64().unwrap_or(0));
        match parts.last_mut() {
            Some((last, _, end)) if *last == file && *end + 1 == line => *end = line,
            _ => parts.push((file, line, line)),
        }
    }
    let mut out = String::new();
    let mut before = "";
    for (file, start, end) in parts.iter().take(SHOWN) {
        out.push_str(if out.is_empty() { "" } else { ", " });
        if *file != before {
            let _ = write!(out, "{file}:");
        }
        let _ = write!(out, "{start}");
        if end > start {
            let _ = write!(out, "-{end}");
        }
        before = file;
    }
    if parts.len() > SHOWN {
        let _ = write!(out, " and {} more places (see --json)", parts.len() - SHOWN);
    }
    out
}

/// What the runs without a difference are worth. A reader takes many equal runs for evidence, so the
/// report says how many of them came to the change.
fn search(out: &mut String, search: &Value) {
    let count = |value: &Value| value.as_u64().unwrap_or(0);
    let (agreed, inputs) = (count(&search["agreed"]), count(&search["inputs"]));
    let returned = count(&search["returned"]);
    let _ = writeln!(
        out,
        "      measured: no difference on {agreed} of {inputs} inputs (official runner). Both versions \
         returned\n        on {returned} and panicked on {}{}",
        agreed.saturating_sub(returned),
        if list(&search["panics"]).next().is_some() { ", most often with:" } else { "." }
    );
    for panic in list(&search["panics"]) {
        let _ = writeln!(out, "        {} times: {}", panic["times"], felts(&panic["data"]));
    }
    for (why, times) in search["unknown"].as_object().into_iter().flatten() {
        let _ = writeln!(out, "      {times} more do not count: {why}.");
    }
    if let Some(made) = search["made"].as_u64() {
        let _ = writeln!(
            out,
            "      {made} of these inputs began in a state that calls of the old version make."
        );
    }
    signatures::search(out, search);
    let _ = writeln!(
        out,
        "      This is not evidence of equal behaviour: many inputs can end before the new code."
    );
    if search["ended_by"] == "time" {
        let _ = writeln!(
            out,
            "      The time limit ended this search, so another run can try another number of \
             inputs\n      (--inputs, --timeout)."
        );
    }
    let ran = |side: &str| {
        let part = &search["statements"][side];
        format!("{} of {}", count(&part["ran"]), count(&part["all"]))
    };
    let _ = writeln!(
        out,
        "      They ran {} statements of the old version and {} of the new one.",
        ran("old"),
        ran("new")
    );
    for side in ["new", "old"] {
        conditions::text(out, side, search);
    }
    for side in ["old", "new"] {
        for (field, what) in [
            ("lines_not_run", "No input ran these lines"),
            (
                "lines_one_way",
                "No input took one of the branches, such as an overflow, at these lines",
            ),
        ] {
            let lines = &search["statements"][side][field];
            if list(lines).next().is_some() {
                let _ =
                    writeln!(out, "      {what} of the {side} version:\n        {}", ranges(lines));
            }
        }
    }
    // Null: there is no such place, or it has no machine code that a run could show.
    let reached = ["old", "new"].map(|side| search["reached"][side].as_u64());
    for (side, times) in ["old", "new"].into_iter().zip(reached) {
        if let Some(times) = times {
            let _ = writeln!(out, "      {times} came to the {side} place above.");
        }
    }
    if let Some(count) = search["other_panic_data"].as_u64().filter(|count| *count > 0) {
        let _ = writeln!(
            out,
            "      {count} of them panicked in both versions with other data, which --ignore-panic-data accepts."
        );
    }
    for warning in search_warnings(search) {
        let _ = writeln!(out, "      WARNING: {warning}.");
    }
}

/// What a search without a difference does not say.
fn search_warnings(search: &Value) -> Vec<String> {
    let mut out = signatures::warning(search).into_iter().collect::<Vec<_>>();
    out.extend(
        conditions::added(search)
            .take(3)
            .map(|row| format!("no input took one of the two ways at {}", conditions::place(row))),
    );
    if search["returned"].as_u64().unwrap_or(0) == 0 {
        out.push("no input returned, so this search says nothing about calls that succeed".into());
    }
    let reached = ["old", "new"].map(|side| search["reached"][side].as_u64());
    let place = match reached {
        [Some(0), Some(0) | None] | [None, Some(0)] => "the change",
        [Some(0), Some(_)] => "the old place",
        [Some(_), Some(0)] => "the new place",
        _ => return out,
    };
    out.push(format!("no input came to {place}, so this search says nothing about the code there"));
    out
}

/// What a reader of this row has to know before he uses it.
pub(super) fn entry_warnings(row: &Value) -> Vec<String> {
    let mut out = Vec::new();
    if let Some(name) = row["false_name"].as_str() {
        out.push(format!("the class file calls it {name}, but that name has another selector"));
    }
    if row["result"] == "not decided" && row["search"].is_object() {
        out.extend(search_warnings(&row["search"]));
    }
    out
}

fn entry(out: &mut String, row: &Value) {
    let basis = row["basis"].as_str().unwrap_or("-");
    let (result, kind) = (text_of(&row["result"]), text_of(&row["kind"]));
    let _ = writeln!(out, "  {result:<14} {basis:<9} {kind:<11} {}", text_of(&row["name"]));
    if !settled(row) && row["name"] != row["selector"] {
        let _ = writeln!(out, "      selector {}", text_of(&row["selector"]));
    }
    let warnings = entry_warnings(row);
    if row["false_name"].is_string()
        && let Some(warning) = warnings.first()
    {
        let _ = writeln!(out, "      WARNING: {warning}.");
    }
    if result == "no counterpart" {
        let _ = writeln!(out, "      only in the {} class", text_of(&row["only_in"]));
    }
    for change in list(&row["abi_changes"]) {
        let _ = writeln!(
            out,
            "      ABI: {} changed ({} for users of the old one)",
            text_of(&change["what"]),
            text_of(&change["effect"])
        );
    }
    if result == "different" {
        difference(out, &row["difference"]);
    }
    if let Some(note) = moved::note(row) {
        let _ = writeln!(out, "      {note}.");
    }
    if result == "not decided" {
        let obstacle = &row["obstacle"];
        let _ = writeln!(out, "      The proof stopped: {}", text_of(&obstacle["reason"]));
        for side in ["old", "new"] {
            if !obstacle[side].is_null() {
                let _ = writeln!(out, "      {side}: {}", place(&obstacle[side]));
            }
            if let Some(operand) = obstacle["operands"][side].as_str() {
                let _ = writeln!(out, "        operand {operand}");
            }
        }
        changed(out, row);
        if let Some(found) = row.get("search") {
            search(out, found);
        }
        if let (Some(option), true) = (row["weaker"]["option"].as_str(), settled(&row["weaker"])) {
            let result = text_of(&row["weaker"]["result"]);
            let _ =
                writeln!(out, "      A weaker proof exists: {option} gives the answer `{result}`.");
        }
    }
}

/// Changed places of one entry point that the text and the summary show.
const PLACES: usize = 5;

/// What `hc diff` finds in the code of an entry point without a proof, as sentences.
pub(super) fn code_changes(row: &Value) -> Vec<String> {
    let code = &row["code"];
    let mut out = match text_of(&code["result"]) {
        "equal" => {
            vec!["nothing: this entry point reaches the same Sierra, apart from numbers".into()]
        }
        "" => return Vec::new(),
        _ => diff::reasons(code),
    };
    if out.len() > PLACES {
        let more = out.len() - PLACES;
        out.truncate(PLACES);
        out.push(format!("{more} more places, see `code` in the JSON or hc diff"));
    }
    out
}

/// Whether the proof stopped in a function that nobody changed.
pub(super) fn stopped_later(row: &Value) -> bool {
    row["obstacle"]["code_changed"] == false && row["code"]["result"] == "changed"
}

/// The edit itself, because the proof often stops behind it.
fn changed(out: &mut String, row: &Value) {
    let changes = code_changes(row);
    if changes.is_empty() {
        return;
    }
    if stopped_later(row) {
        let _ = writeln!(
            out,
            "      The function at this place did not change. Read the changes below first."
        );
    }
    let _ = writeln!(out, "      What changed in the code (compared):");
    for change in changes {
        let _ = writeln!(out, "        {change}");
    }
}

/// Which files were compared, and what in them does not fit together.
fn class(out: &mut String, class: &Value) {
    let _ = writeln!(out, "{}", text_of(&class["name"]));
    for side in ["old", "new"] {
        let identity = &class["identity"][side];
        if identity.is_null() {
            continue;
        }
        let hash = identity["class_hash"].as_str().unwrap_or("not known without an ABI");
        let _ = writeln!(
            out,
            "  {side}: {}\n    class hash  {hash}\n    file sha256 {}",
            text_of(&class[side]),
            text_of(&identity["file_sha256"])
        );
    }
    for warning in class_warnings(class) {
        let _ = writeln!(out, "  WARNING: {warning}.");
    }
    if class["result"] == "no counterpart" {
        let _ = writeln!(
            out,
            "  no counterpart: only in the {} version. Nothing of this class was compared.",
            text_of(&class["only_in"])
        );
    }
    if super::is_empty(class) {
        out.push_str("  not decided: no version has an entry point, so nothing was compared.\n");
    }
    // A class without a counterpart has no comparison.
    if !matches!(text_of(&class["abi"]["result"]), "" | "equal") {
        diff::abi_text(out, &class["abi"], usize::MAX);
    }
}

/// What does not fit together in the files of two classes.
pub(crate) fn class_warnings(class: &Value) -> Vec<String> {
    // The old version is often a copy that was kept, so only the new one should be the source.
    let check = |side: &str| (text_of(&class[side]).to_owned(), &class["source_check"][side]);
    let ((old, old_check), (new, new_check)) = (check("old"), check("new"));
    let files = [fresh::warning(&old, old_check), fresh::unproved(&new, new_check)];
    let mut out: Vec<String> = files.into_iter().flatten().collect();
    for side in ["old", "new"] {
        let gaps = &class["abi_gaps"][side];
        let (absent, unlisted) = (words(&gaps["no_entry_point"]), words(&gaps["not_in_abi"]));
        if !absent.is_empty() {
            out.push(format!(
                "the ABI of the {side} class names {absent}, but no entry point has this name"
            ));
        }
        if !unlisted.is_empty() {
            out.push(format!("the ABI of the {side} class leaves out the entry point {unlisted}"));
        }
    }
    out.extend(low_gas::warning(class));
    out
}

/// What the searches could and could not find.
fn scope(out: &mut String, search: &Value) {
    let field = |value: &Value| words(value).replace('_', " ");
    let _ = writeln!(
        out,
        "The search chose: {}.\nIt kept fixed: {}.",
        field(&search["chosen"]),
        list(&search["fixed"]).map(text_of).collect::<Vec<_>>().join("; ")
    );
}

/// The entry points that are the same, and how the report knows it.
pub(super) fn same(report: &Value) -> String {
    let by = |key: &str| report["same_by"][key].as_u64().unwrap_or(0);
    let all = report["counts"]["same"].as_u64().unwrap_or(0);
    match (by("proved"), by("compared")) {
        (_, 0) => format!("{all} same (proved), "),
        (0, _) => format!("{all} same (one program, compared), "),
        (proved, compared) => {
            format!("{all} same ({proved} proved, {compared} of one program, compared), ")
        }
    }
}

/// The part of the counts about the weaker proofs, if there are any.
pub(super) fn apart(report: &Value) -> String {
    let weaker = claim::ALL.map(claim::Scope::word).into_iter().filter(|word| *word != SAME);
    let count = |word: &&str| report["counts"][*word].as_u64().filter(|count| *count > 0);
    weaker.filter_map(|word| Some(format!("{} {word} (proved), ", count(&word)?))).collect()
}

pub(super) fn text(report: &Value) -> String {
    let mut out = String::new();
    let count = |key: &str| report["counts"][key].as_u64().unwrap_or(0);
    let _ = writeln!(
        out,
        "{}{}{} different (measured), {} not decided, {} without a counterpart",
        same(report),
        apart(report),
        count("different"),
        count("not decided"),
        count("no counterpart")
    );
    out.push('\n');
    let mut without_places = None;
    let mut searched = None;
    for row in list(&report["classes"]) {
        class(&mut out, row);
        // The answers that need a reader come first, and not between those that need none.
        let mut points: Vec<&Value> = list(&row["entry_points"]).collect();
        points.sort_by_key(|point| settled(point));
        for entry_point in points {
            entry(&mut out, entry_point);
            if entry_point["result"] != "not decided" {
                continue;
            }
            let places = &row["source_places"];
            if places["old"] != Value::Bool(true) && places["new"] != Value::Bool(true) {
                without_places.get_or_insert_with(|| setting(Path::new(text_of(&row["new"]))));
            }
            if !entry_point["search"].is_null() {
                searched = Some(&entry_point["search"]);
            }
        }
        out += &callbacks::text(row);
        out.push('\n');
    }
    let lonely = report["class_counts"]["no counterpart"].as_u64().unwrap_or(0);
    if lonely > 0 {
        let rows = list(&report["classes"]).filter(|row| row["result"] == "no counterpart");
        let names: Vec<String> = rows
            .map(|row| format!("{} (only {})", text_of(&row["name"]), text_of(&row["only_in"])))
            .collect();
        let noun = if lonely == 1 { "class" } else { "classes" };
        let _ = writeln!(out, "{lonely} {noun} without a counterpart: {}", names.join(", "));
    }
    if count("not decided") > 0 {
        let _ = writeln!(out, "Not decided says nothing about the behaviour.");
    }
    if let Some(search) = searched {
        scope(&mut out, search);
    }
    let _ = writeln!(out, "{}", text_of(&report["claim"]));
    for claim in ["claim_compared"].into_iter().chain(claim::MEANINGS) {
        if let Some(claim) = report[claim].as_str() {
            let _ = writeln!(out, "{claim}");
        }
    }
    out += &callbacks::elsewhere(report);
    let _ = writeln!(out, "{}", text_of(&report["gas"]));
    let proved = report["same_by"]["compared"] != report["counts"]["same"];
    if proved || claim::ALL.iter().any(|scope| scope.word() != SAME && count(scope.word()) > 0) {
        let _ = writeln!(out, "What a proof rests on besides Lean:");
        for item in list(&report["trusted"]) {
            let _ = writeln!(out, "  * {}", text_of(item));
        }
    }
    if let Some(setting) = without_places {
        let _ = writeln!(
            out,
            "To see source lines, add this to Scarb.toml and build again:\n{setting}"
        );
    }
    out + &identity::text(&report["programs"])
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    #[test]
    fn felts_that_are_text_are_readable() {
        assert_eq!(felts(&json!(["0x1", "0x656d707479"])), "0x1 0x656d707479 ('empty')");
        assert_eq!(felts(&json!([])), "nothing");
        assert_eq!(readable("0xca11"), None);
    }

    #[test]
    fn a_call_that_makes_the_state_names_what_it_asked() {
        let answer = json!({ "kind": "call", "target": "0x70", "selector": "0x5", "calldata": ["0x1"],
            "fails": false, "data": ["0x9"] });
        let call = json!({ "name": "deposit", "arguments": [], "caller": "0xca11",
            "block_timestamp": "0x0", "answers": [answer] });
        let mut out = String::new();
        before(&mut out, &json!({ "input": { "calls": [call] }, "names": { "0x5": "price" } }));
        assert!(out.contains("1. deposit(), caller 0xca11"), "{out}");
        assert!(out.ends_with("           call of price(0x1) at 0x70 returns 0x9\n"), "{out}");
    }

    #[test]
    fn an_undecided_row_never_says_changed() {
        let row = json!({ "result": "not decided", "basis": null, "kind": "external", "name": "f",
            "obstacle": { "reason": "other operands of storage_write_syscall",
                "old": { "statement": 4, "function": "a::f", "file": "src/lib.cairo", "line": 9 },
                "new": { "statement": 5, "function": "a::f", "file": null, "line": null } },
            "search": { "inputs": 10, "agreed": 9, "returned": 0, "reached": { "old": 3, "new": 0 },
                "panics": [{ "data": ["0x656d707479"], "times": 7 }], "unknown": { "out of gas": 1 },
                "statements": { "old": { "ran": 5, "all": 8 }, "new": { "ran": 6, "all": 9 } } } });
        let mut out = String::new();
        entry(&mut out, &row);
        assert!(out.contains("not decided    -         external    f\n"));
        assert!(out.contains("old: src/lib.cairo:9 (statement 4)"));
        assert!(out.contains("new: a::f (statement 5)"));
        assert!(out.contains("measured: no difference on 9 of 10 inputs"));
        assert!(
            out.contains("3 came to the old place above.\n      0 came to the new place above.")
        );
        assert!(out.contains("WARNING: no input came to the new place"));
        assert!(out.contains(
            "panicked on 9, most often with:\n        7 times: 0x656d707479 ('empty')\n"
        ));
        assert!(out.contains("1 more do not count: out of gas."));
        assert!(
            out.contains("WARNING: no input returned, so this search says nothing about calls")
        );
        // Without panics the sentence ends, and there is nothing to warn about.
        let mut out = String::new();
        search(
            &mut out,
            &json!({ "inputs": 4, "agreed": 4, "returned": 4, "reached": { "old": 1, "new": null },
                "panics": [], "unknown": {}, "statements": {} }),
        );
        assert!(out.contains("on 4 and panicked on 0.\n"));
        assert!(!out.contains("WARNING") && !out.contains("new place"));
        assert!(!out.contains("changed") && !out.contains("same"));
    }

    #[test]
    fn lines_are_joined_to_ranges() {
        let row = |file: &str, line: u64| json!({ "file": file, "line": line });
        let lines =
            json!([row("a.cairo", 3), row("a.cairo", 7), row("a.cairo", 8), row("b.cairo", 9)]);
        assert_eq!(ranges(&lines), "a.cairo:3, 7-8, b.cairo:9");
        let many: Vec<Value> = (0..20).map(|n| row("a.cairo", 2 * n)).collect();
        assert!(ranges(&json!(many)).ends_with(", 22 and 8 more places (see --json)"));
    }

    #[test]
    fn a_false_name_is_not_shown_as_a_name() {
        let row = json!({ "result": "no counterpart", "basis": "compared", "only_in": "new",
            "kind": "external", "name": "0x29", "selector": "0x29", "false_name": "get_version" });
        let mut out = String::new();
        entry(&mut out, &row);
        assert!(out.starts_with("  no counterpart compared  external    0x29\n"));
        assert!(
            out.contains("WARNING: the class file calls it get_version, but that name has another")
        );
    }

    #[test]
    fn a_lost_class_is_in_the_summary() {
        let report = json!({ "classes": [{ "name": "a_B", "result": "no counterpart", "only_in": "old",
            "entry_points": [] }], "counts": {}, "class_counts": { "no counterpart": 1 } });
        assert!(text(&report).contains("1 class without a counterpart: a_B (only old)"));
    }
}
