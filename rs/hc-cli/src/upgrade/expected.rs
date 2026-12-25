//! Findings that somebody has reviewed.
//!
//! One line is `Contract kind name = result mark # reason`, for example
//! `Vault storage balances[ContractAddress] = removed 1f0c5a27b3e4 # the function migrate copies them`. The mark is a
//! fingerprint of the finding with all that it rests on, `mod.rs seal`. So a line accepts what somebody has read, and
//! nothing that came later under the same name.

use std::path::Path;

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

/// The length of a mark in hexadecimal digits.
pub(super) const MARK: usize = 12;
/// The answers of `hc upgrade-check` that a line can accept.
pub(crate) const RESULTS: [&str; 3] = ["changed", "removed", "unknown"];

#[derive(Debug, PartialEq, Eq)]
struct Line {
    number: usize,
    contract: String,
    kind: String,
    name: String,
    result: String,
    mark: String,
    reason: String,
}

#[derive(Debug)]
pub(crate) struct Expected {
    pub(crate) file: String,
    lines: Vec<Line>,
}

fn line(number: usize, text: &str, results: &[&str]) -> Result<Option<Line>> {
    let (text, reason) = text.split_once('#').unwrap_or((text, ""));
    let (text, reason) = (text.trim(), reason.trim());
    if text.is_empty() {
        return Ok(None);
    }
    let form = "write `Contract kind name = result mark # reason`. The report has each line without its reason";
    let (what, result) = text.rsplit_once('=').with_context(|| form)?;
    let mut words = what.trim().splitn(3, char::is_whitespace);
    let (Some(contract), Some(kind)) = (words.next(), words.next()) else { anyhow::bail!(form) };
    let (result, mark) =
        result.trim().rsplit_once(char::is_whitespace).unwrap_or((result.trim(), ""));
    let result = result.trim();
    ensure!(results.contains(&result), "`{result}` is no result that needs a review: {form}");
    ensure!(
        kind != "source",
        "a source without an answer cannot be accepted, because nothing was compared. Correct it, or choose other \
         contracts with --only or --package"
    );
    ensure!(
        mark.len() == MARK && mark.chars().all(|c| c.is_ascii_hexdigit()),
        "the line has no mark of the finding: {form}"
    );
    ensure!(!reason.is_empty(), "the line has no reason: {form}");
    Ok(Some(Line {
        number,
        contract: contract.to_owned(),
        kind: kind.to_owned(),
        name: words.next().unwrap_or_default().trim().to_owned(),
        result: result.to_owned(),
        mark: mark.to_owned(),
        reason: reason.to_owned(),
    }))
}

impl Expected {
    /// `results` are the answers that a line of this command can accept.
    pub(crate) fn read(path: &Path, results: &[&str]) -> Result<Self> {
        let text =
            std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
        let lines = text.lines().enumerate().filter_map(|(at, text)| {
            let place = || format!("{}:{}", path.display(), at + 1);
            line(at + 1, text, results).with_context(place).transpose()
        });
        Ok(Self { file: path.display().to_string(), lines: lines.collect::<Result<_>>()? })
    }

    /// Mark the findings that a line names. The answer has the lines that no finding needs.
    pub(crate) fn accept(&self, contracts: &mut [Value]) -> Vec<Value> {
        let mut used = vec![false; self.lines.len()];
        // Lines for a finding that has another mark now, so somebody has to read it again.
        let mut old = vec![false; self.lines.len()];
        for contract in contracts {
            let names = [&contract["name"], &contract["path"]["new"], &contract["path"]["old"]];
            let names = names.map(|name| name.as_str().unwrap_or_default().to_owned());
            for finding in contract["findings"].as_array_mut().into_iter().flatten() {
                for (at, line) in self.lines.iter().enumerate() {
                    let here = names.contains(&line.contract)
                        && finding["kind"] == *line.kind
                        && finding["name"] == *line.name;
                    old[at] |= here;
                    if here && finding["result"] == *line.result && finding["mark"] == *line.mark {
                        used[at] = true;
                        finding["accepted"] = json!({ "line": line.number, "reason": line.reason });
                    }
                }
            }
        }
        let unused = self.lines.iter().zip(used).zip(old).filter(|((_, used), _)| !used);
        let row = |((line, _), old): ((&Line, bool), bool)| json!({ "line": line.number, "name": line.name, "changed": old });
        unused.map(row).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_line_needs_a_result_and_a_reason() {
        let read = |text| line(1, text, &RESULTS);
        assert!(read("").expect("empty").is_none());
        assert!(read("  # only a comment").expect("a comment").is_none());
        let one =
            read("Vault storage a.b[(u8, u8)] = removed 0123456789ab # migrate()").expect("a line");
        let one = one.expect("a line");
        assert_eq!((one.name.as_str(), one.result.as_str()), ("a.b[(u8, u8)]", "removed"));
        assert_eq!(
            read("Vault upgrade = changed 0123456789ab # last one").expect("x").expect("y").name,
            ""
        );
        for bad in [
            "Vault storage x = removed 0123456789ab",
            "Vault storage x = removed # y",
            "Vault storage x = removed 0123 # y",
            "Vault storage x # y",
            "x = new 0123456789ab # y",
            "Vault a b = same 0123456789ab # y",
            "Vault source new = unknown 0123456789ab # y",
        ] {
            assert!(read(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn a_line_accepts_one_finding_only() {
        let text = "Vault storage x = removed aaaaaaaaaaaa # moved\nVault storage y = changed aaaaaaaaaaaa # no\n";
        let lines =
            text.lines().map(|text| line(1, text, &RESULTS).expect("a line").expect("a line"));
        let list = Expected { file: String::new(), lines: lines.collect() };
        let row = |name: &str, result: &str, mark: &str| json!({ "kind": "storage", "name": name, "result": result, "mark": mark, "accepted": null });
        let (a, b) = ("aaaaaaaaaaaa", "bbbbbbbbbbbb");
        let mut contracts = [json!({
            "name": "Vault", "path": {},
            "findings": [row("x", "changed", a), row("x", "removed", b), row("x", "removed", a), row("y", "changed", b)],
        })];
        let unused = list.accept(&mut contracts);
        assert_eq!(unused, [json!({ "line": 1, "name": "y", "changed": true })]);
        let findings = &contracts[0]["findings"];
        assert!([0, 1, 3].iter().all(|at| findings[*at]["accepted"].is_null()));
        assert_eq!(findings[2]["accepted"]["reason"], "moved");
    }
}
