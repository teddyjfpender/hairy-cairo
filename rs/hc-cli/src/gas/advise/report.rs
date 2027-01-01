//! The report of `hc advise` as JSON, and the text for people, which is made only from the JSON.

use std::collections::BTreeMap;
use std::fmt::Write;
use std::path::Path;

use anyhow::{Context, Result};
use serde_json::{Value, json};

use super::cost::PerCall;
use super::measure::Outcome;
use super::suggest::{Edit, Safety, Suggestion};
use super::{Advice, Advised, patch};
use crate::gas::Verdict;
use crate::gas::prices::Prices;

/// Changes when a field is removed or gets another meaning. New fields can appear without that.
const FORMAT: &str = "hc-advise/v1";

fn safety(safety: Safety) -> &'static str {
    match safety {
        Safety::SameValue => "same-value",
        Safety::GasOnly => "gas-only",
        Safety::Review => "review-arithmetic",
        Safety::Layout => "breaks-stored-data",
    }
}

fn basis() -> Value {
    json!({
        "place": "estimated: rules on the source text found it. Nothing is proved",
        "saving": "estimated: from the measured gas of the lines that the edit removes",
        "assumes": "estimated: what a rule needs to be safe, and `safety` is the kind of the rule",
        "measured": "measured: the edit was built, and the project's tests ran on a copy",
        "new_slots_saving": "estimated: the measured saving that the lines do not explain, divided \
                             by the price of a slot. `saving` leaves out the gas of these slots",
        "new_slot": "estimated: the slots that the rule saves, times the price of the protocol for a slot \
                     that was empty",
        "builds": "compared: the compiler of `scarb` accepted a copy with the common patch",
        "total": crate::gas::report::TOTAL,
    })
}

/// L1 data gas for one new storage slot.
const SLOT_DATA: i64 = 32;

/// Foundry adds the price of new storage slots to the gas of a test, and no call has it. One slot
/// costs more than most errors of an estimate, so the rest gives their number. A slot also uses L1
/// data gas, so there cannot be more of them than `data` allows.
fn new_slots(rest: i64, price: i64, data: i64) -> i64 {
    if price == 0 {
        return 0;
    }
    let most = data / SLOT_DATA;
    (rest + price / 2).div_euclid(price).clamp(most.min(0), most.max(0))
}

fn numbers([saving, estimate, slots, data]: [i64; 4]) -> Value {
    json!({"saving": saving, "estimate": estimate, "new_slots_saving": slots,
           "l1_data_saving": data})
}

impl Advised<'_> {
    /// The mean over the calls of an entry point that get cheaper and do not fail.
    fn entries(&self, saving: &PerCall) -> Vec<Value> {
        let mut entries: BTreeMap<String, (i64, i64, i64)> = BTreeMap::new();
        let good = |&(at, &gas): &(&usize, &i64)| gas > 0 && !self.costs.failed.contains(at);
        for (&at, &gas) in saving.iter().filter(good) {
            let call = &self.costs.calls[at];
            let entry = entries.entry(call.key.entry()).or_default();
            *entry = (entry.0 + 1, entry.1 + gas, entry.2 + call.total);
        }
        let mut rows: Vec<_> = entries
            .into_iter()
            .map(|(name, (calls, gas, total))| (name, calls, gas / calls, total / calls))
            .collect();
        rows.sort_by_key(|&(_, _, gas, _)| std::cmp::Reverse(gas));
        rows.into_iter()
            .map(|(name, calls, gas, total)| {
                json!({"entry": name, "calls": calls, "saving": gas, "total": total})
            })
            .collect()
    }

    fn outcome(&self, saving: &PerCall, measured: Option<&Outcome>) -> Value {
        match measured {
            None => Value::Null,
            Some(Outcome::NoBuild(error)) => json!({"result": "does not build", "error": error}),
            Some(Outcome::TestsFail(tests)) => json!({"result": "tests fail", "tests": tests}),
            Some(Outcome::Measured(tests, without)) => {
                let mut expected: BTreeMap<&str, i64> = BTreeMap::new();
                for (&at, gas) in saving {
                    *expected.entry(&self.costs.calls[at].key.test).or_default() += gas;
                }
                // Tests without a trace have no estimate.
                let known = |test: &str| self.costs.calls.iter().any(|call| call.key.test == test);
                let (mut sums, mut rows) = ([0; 4], Vec::new());
                for (test, (old, new)) in tests.iter().filter(|(test, _)| known(test)) {
                    let expected = expected.get(test.as_str()).copied().unwrap_or(0);
                    let data = old.l1_data - new.l1_data;
                    let slots = new_slots(old.l2 - new.l2 - expected, self.new_slot, data);
                    let saving = old.l2 - new.l2 - slots * self.new_slot;
                    let row = [saving, expected, slots, data];
                    (0..4).for_each(|i| sums[i] += row[i]);
                    if row != [0; 4] {
                        let mut row = numbers(row);
                        row["test"] = json!(test);
                        rows.push(row);
                    }
                }
                let mut out = numbers(sums);
                out["result"] = json!("tests pass");
                out["l2_gas_saving"] = json!(sums[0] + sums[2] * self.new_slot);
                out["passed"] = json!(tests.len() + without);
                out["passed_without_gas"] = json!(without);
                out["tests"] = json!(rows);
                out
            }
        }
    }

    /// Where `--patches` wrote a file.
    fn file(&self, name: &str) -> Value {
        self.patches.as_ref().map_or(Value::Null, |directory| json!(directory.join(name)))
    }

    fn patch(&self, edits: &[Edit]) -> Result<String> {
        let mut out = String::new();
        for (file, edits) in patch::by_file(edits) {
            let name = self.names[file].as_ref().context("an edit is outside of the project")?;
            out += &patch::unified(&name.display().to_string(), &self.trees[file].text, &edits);
        }
        Ok(out)
    }

    /// What to do with the report, or nothing if it has no place to change.
    fn next(&self, verdict: Verdict) -> Option<String> {
        if verdict == Verdict::Finding {
            return Some(crate::gas::report::FAILED.into());
        }
        // A new build and test run replace the class and the traces, so without a copy nothing is left to compare.
        // The tests alone do not renew the class file.
        let keep = "keep a copy of the project";
        let apply = "run `scarb build` and the tests, compare the gas with `hc gas diff` and the behaviour of the class files \
                     with `hc same --ignore-reads`, and ask again";
        // A patch that was tried and failed is no step.
        let mut good = self.usable();
        if self.together.is_some() {
            let step = self.patches.as_ref().map_or_else(
                || format!("{keep}, write the patches with --patches DIR, apply DIR/{TOGETHER} with `git apply`, {apply}"),
                |directory| format!("{keep}, apply {} with `git apply`, {apply}", directory.join(TOGETHER).display()),
            );
            Some(step + &self.pack_first())
        } else if let Some((number, _)) = good.clone().find(|&(_, safety)| safety != Safety::Layout)
        {
            Some(format!(
                "{keep}, apply the `patch` of suggestion {number} with `git apply`, {apply}"
            ))
        } else if good.next().is_none() && !self.good.is_empty() {
            Some("apply none of the patches. Each one was tried, and `measured` says why it is not good".into())
        } else if !self.good.is_empty() {
            Some("use the patch only if no deployed contract has data in the old layout".into())
        } else if !self.skipped.is_empty() {
            Some(
                "read the places in `skipped`. They need your decision, and no patch is certain"
                    .into(),
            )
        } else if verdict == Verdict::Unknown {
            crate::gas::report::next(verdict, &[]).map(Into::into)
        } else {
            None
        }
    }

    /// Number and kind of each suggestion that was not tried or passed.
    fn usable(&self) -> impl Iterator<Item = (usize, Safety)> + Clone {
        let good = |one: &Advice| one.measured.as_ref().and_then(Outcome::fault).is_none();
        let all = self.good.iter().enumerate().filter(move |(_, one)| good(one));
        all.map(|(at, one)| (at + 1, one.suggestion.safety))
    }

    /// The common patch can read one member of a struct alone, and then no rule packs that struct any more.
    fn pack_first(&self) -> String {
        let layout = self.usable().filter(|&(_, safety)| safety == Safety::Layout);
        let numbers: Vec<usize> = layout.map(|(number, _)| number).collect();
        if numbers.is_empty() {
            return String::new();
        }
        format!(
            ". Only for a contract that is not deployed yet: decide about {} before that, because the common patch can \
             take this suggestion away",
            numbers_of(&json!(numbers))
        )
    }

    fn row(&self, number: usize, advice: &Advice) -> Value {
        let one = &advice.suggestion;
        let file = &self.project.sources.files[one.file];
        let text = self.trees[one.file].text.lines().nth(one.line - 1).unwrap_or_default().trim();
        let failing = |at: &usize| self.costs.failed.contains(at);
        let good = advice.saving.iter().filter(|(at, _)| !failing(at));
        let dearer: Vec<i64> = good.map(|(_, &gas)| -gas).filter(|&gas| gas > 0).collect();
        let count = i64::try_from(dearer.len()).unwrap_or(1).max(1);
        json!({
            "number": number, "kind": one.kind, "safety": safety(one.safety),
            "file": file.name, "line": one.line, "text": text, "function": one.function,
            "title": one.title, "reason": one.reason, "assumes": one.assumes,
            "saving": {
                "best_call": self.costs.best(&advice.saving),
                "all_calls": advice.saving.values().sum::<i64>(),
                "dearer_calls": dearer.len(),
                "dearer_by": dearer.iter().sum::<i64>() / count,
                "failing_calls": advice.saving.keys().filter(|at| failing(at)).count(),
                "new_slot": one.rule.slots() * self.new_slot,
                "entries": self.entries(&advice.saving),
            },
            "measured": self.outcome(&advice.saving, advice.measured.as_ref()),
            "overlaps": advice.overlaps,
            "patch": self.patch(&one.edits).unwrap_or_default(),
            "patch_file": self.file(&file_name(number, one)),
        })
    }

    /// The patch for all suggestions that go together, or null if there are not two of them.
    fn together(&self) -> Value {
        let Some(all) = &self.together else { return Value::Null };
        let left_out: Vec<Value> = all
            .left_out
            .iter()
            .map(|(number, why)| json!({"number": number, "reason": why}))
            .collect();
        json!({
            "numbers": all.numbers, "left_out": left_out,
            "saving": {
                "best_call": self.costs.best(&all.saving),
                "all_calls": all.saving.values().sum::<i64>(),
                "entries": self.entries(&all.saving),
            },
            "builds": all.builds.then_some(true),
            "measured": self.outcome(&all.saving, all.measured.as_ref()),
            "patch": self.patch(&all.edits).unwrap_or_default(),
            "patch_file": self.file(TOGETHER),
        })
    }

    pub(super) fn report(&self, verdict: Verdict, base: &Path, prices: &Prices) -> Value {
        let name = |file: usize| &self.project.sources.files[file].name;
        let skipped: Vec<Value> = self
            .skipped
            .iter()
            .map(|(one, gas)| {
                json!({"file": name(one.file), "line": one.line, "what": one.what,
                       "reason": one.reason, "gas": gas})
            })
            .collect();
        let unknown: BTreeMap<String, &String> = self
            .costs
            .calls
            .iter()
            .filter_map(|call| Some((call.key.entry(), call.gas.as_ref().err()?)))
            .collect();
        json!({
            "format": FORMAT, "result": verdict.name(), "basis": basis(),
            "tests": self.project.tests, "prices": crate::gas::report::prices(prices),
            "profiles": self.project.profiles(),
            "classes": crate::gas::report::classes(self.project, self.costs.calls),
            "patch_directory": base,
            "suggestions": self.good.iter().enumerate().map(|(i, one)| self.row(i + 1, one)).collect::<Vec<_>>(),
            "next": self.next(verdict), "together": self.together(),
            "not_shown": self.hidden, "not_run": self.unused, "skipped": skipped,
            "broken_files": self.broken, "unknown": unknown,
            "failed_tests": crate::gas::report::failed_tests(self.project),
            "untraced": crate::gas::report::untraced(self.project),
            "fuzz_tests": self.project.fuzzed, "warnings": self.project.warnings,
        })
    }

    /// A file for each suggestion and one for those that go together. An existing directory is refused, so
    /// nothing is overwritten. `git apply` and `patch` skip the lines before the patch.
    pub(super) fn write(&self, directory: &Path) -> Result<()> {
        std::fs::create_dir(directory)
            .with_context(|| format!("creating {}", directory.display()))?;
        let write = |name: String, head: String, edits: &[Edit]| {
            let path = directory.join(name);
            std::fs::write(&path, head + &self.patch(edits)?)
                .with_context(|| format!("writing {}", path.display()))
        };
        for (i, one) in self.good.iter().enumerate() {
            let one = &one.suggestion;
            let layout = one.safety == Safety::Layout;
            let name = &self.project.sources.files[one.file].name;
            let mut head = format!("# {}. {name}:{}  {}\n", i + 1, one.line, one.title);
            if layout {
                head +=
                    "# WARNING: a deployed contract cannot read its old data after this change\n";
            }
            let _ = writeln!(head, "# safe if: {}", one.assumes);
            write(file_name(i + 1, one), head, &one.edits)?;
        }
        if let Some(all) = &self.together {
            let head = format!(
                "# Suggestions {} in one patch. Do not apply their own files too\n",
                numbers_of(&json!(all.numbers))
            );
            write(TOGETHER.into(), head, &all.edits)?;
        }
        Ok(())
    }
}

/// The file with the patch for all suggestions that go together.
const TOGETHER: &str = "together.patch";

fn file_name(number: usize, one: &Suggestion) -> String {
    let end = if one.safety == Safety::Layout { "-BREAKS-STORED-DATA" } else { "" };
    format!("{number:02}-{}{end}.patch", one.kind)
}

/// A list of numbers as text.
fn numbers_of(value: &Value) -> String {
    list(value).iter().map(ToString::to_string).collect::<Vec<_>>().join(", ")
}

/// `1234567` as `1 234 567`.
fn gas(value: &Value) -> String {
    let number = value.as_i64().unwrap_or(0);
    let digits = number.unsigned_abs().to_string();
    let mut out = String::new();
    for (i, digit) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(' ');
        }
        out.push(digit);
    }
    if number < 0 { format!("-{out}") } else { out }
}

fn list(value: &Value) -> &[Value] {
    value.as_array().map_or(&[], Vec::as_slice)
}

fn word(value: &Value) -> &str {
    value.as_str().unwrap_or_default()
}

fn measured(out: &mut String, value: &Value) {
    match word(&value["result"]) {
        "" => {}
        "tests pass" => {
            let mut line = format!("   measured: {} gas less", gas(&value["l2_gas_saving"]));
            if value["l1_data_saving"] != json!(0) {
                let _ = write!(line, " and {} L1 data gas less", gas(&value["l1_data_saving"]));
            }
            let _ = write!(line, " in the tests. {} tests pass", value["passed"]);
            if value["passed_without_gas"] != json!(0) {
                let _ = write!(
                    line,
                    ", {} of them without gas to compare",
                    value["passed_without_gas"]
                );
            }
            let _ =
                write!(line, "\n   estimated: {} of it in their calls", gas(&value["estimate"]));
            if value["new_slots_saving"] != json!(0) {
                let _ = write!(line, ", and {} fewer new storage slots", value["new_slots_saving"]);
            }
            let _ = writeln!(out, "{line}");
        }
        "tests fail" => {
            let _ = writeln!(
                out,
                "   DO NOT USE: {} tests fail with this edit",
                list(&value["tests"]).len()
            );
        }
        _ => {
            let _ = writeln!(out, "   DO NOT USE: the edit does not build");
        }
    }
}

fn estimated(out: &mut String, saving: &Value) {
    for entry in list(&saving["entries"]).iter().take(3) {
        let _ = writeln!(
            out,
            "   estimated: {} of {} gas in a call of {}{}",
            gas(&entry["saving"]),
            gas(&entry["total"]),
            word(&entry["entry"]),
            match entry["calls"].as_i64() {
                Some(1) | None => String::new(),
                Some(calls) => format!(" (mean of the {calls} calls that get cheaper)"),
            }
        );
    }
}

fn together(out: &mut String, all: &Value) {
    let _ = writeln!(
        out,
        "\nTogether: {} in one patch ({})",
        numbers_of(&all["numbers"]),
        all["patch_file"].as_str().unwrap_or("--patches DIR writes it")
    );
    estimated(out, &all["saving"]);
    measured(out, &all["measured"]);
    if all["measured"].is_null() {
        out.push_str(if all["builds"] == json!(true) {
            "   compared: the compiler accepts a copy with this patch. No test ran with it\n"
        } else {
            "   not tried: nobody built this patch. --measure builds it and runs your tests\n"
        });
    }
    for one in list(&all["left_out"]) {
        let _ = writeln!(out, "   not in it: {} {}", one["number"], word(&one["reason"]));
    }
}

fn suggestion(out: &mut String, row: &Value) {
    let _ = writeln!(
        out,
        "\n{}. {}:{}  {}  [{}]",
        row["number"],
        word(&row["file"]),
        row["line"],
        word(&row["title"]),
        word(&row["kind"])
    );
    estimated(out, &row["saving"]);
    if row["saving"]["dearer_calls"] != json!(0) {
        let _ = writeln!(
            out,
            "   estimated: {} of the calls get dearer, by a mean of {} gas",
            row["saving"]["dearer_calls"],
            gas(&row["saving"]["dearer_by"])
        );
    }
    measured(out, &row["measured"]);
    if row["saving"]["new_slot"] != json!(0) {
        let _ = writeln!(
            out,
            "   estimated: also {} gas less in a transaction that stores a new value",
            gas(&row["saving"]["new_slot"])
        );
    }
    let _ = writeln!(out, "   why: {}", word(&row["reason"]));
    let _ = writeln!(out, "   safe if: {}", word(&row["assumes"]));
    if !list(&row["overlaps"]).is_empty() {
        let _ = writeln!(
            out,
            "   changes the same text as {}. Apply one, run the tests, and ask again",
            numbers_of(&row["overlaps"])
        );
    }
    if let Some(file) = row["patch_file"].as_str() {
        let _ = writeln!(out, "   patch: {file}");
        return;
    }
    for line in word(&row["patch"]).lines() {
        let _ = writeln!(out, "   | {line}");
    }
}

pub(super) fn text(report: &Value) -> String {
    let mut out = format!(
        "hc advise: {}, {} tests\n\
         estimated: rules on the source text found the places, and each saving comes from the\n\
         measured gas of the lines (prices of Starknet {}). Nothing is proved, and no file was changed\n",
        word(&report["result"]),
        report["tests"],
        word(&report["prices"]["starknet"])
    );
    crate::gas::report::failures(list(&report["failed_tests"]), &mut out);
    if list(&report["suggestions"]).is_empty() {
        out += "\nNo suggestion saves enough gas in the measured calls.\n";
    }
    for row in list(&report["suggestions"]) {
        suggestion(&mut out, row);
    }
    if !report["together"].is_null() {
        together(&mut out, &report["together"]);
    }
    if !list(&report["skipped"]).is_empty() {
        out += "\nNot suggested, because it may be unsafe or is not known:\n";
    }
    for row in list(&report["skipped"]) {
        let _ = writeln!(
            out,
            "   {}:{}  {} ({} gas): {}",
            word(&row["file"]),
            row["line"],
            word(&row["what"]),
            gas(&row["gas"]),
            word(&row["reason"])
        );
    }
    if report["not_shown"] != json!(0) {
        let _ = writeln!(out, "\n{} more suggestions (--limit, --min-saving)", report["not_shown"]);
    }
    if report["not_run"] != json!(0) {
        let _ =
            writeln!(out, "\n{} other places were not run by a measured call", report["not_run"]);
    }
    let mut reasons: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (entry, reason) in report["unknown"].as_object().into_iter().flatten() {
        reasons.entry(word(reason)).or_default().push(entry);
    }
    for (reason, entries) in reasons {
        let more = match entries.len() {
            0..=3 => String::new(),
            count => format!(" and {} more", count - 3),
        };
        let shown = &entries[..entries.len().min(3)];
        let _ = writeln!(out, "unknown: {}{more}: {reason}", shown.join(", "));
    }
    for row in list(&report["untraced"]) {
        let _ = writeln!(out, "unknown: test {}: {}", word(&row["test"]), word(&row["reason"]));
    }
    if let Some(line) = crate::gas::report::not_measured(report) {
        let _ = writeln!(out, "{line}");
    }
    for file in list(&report["broken_files"]) {
        let _ = writeln!(out, "unknown: {}: the parser reports an error", word(file));
    }
    let _ = writeln!(
        out,
        "\nEach patch is for the source as it is now. It applies in {} with `git apply` or `patch -p1`.\n\
         After one of them, another may not apply.",
        word(&report["patch_directory"])
    );
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_slots_need_data_gas() {
        assert_eq!(new_slots(803_000, 402_000, 192), 2);
        assert_eq!(new_slots(-401_000, 402_000, -96), -1);
        // An estimate can be off by more than the price of a slot.
        assert_eq!(new_slots(1_900_000, 402_000, 0), 0);
        assert_eq!(new_slots(1_900_000, 0, 96), 0);
        assert_eq!((gas(&json!(1_234_567)), gas(&json!(-50))), ("1 234 567".into(), "-50".into()));
    }
}
