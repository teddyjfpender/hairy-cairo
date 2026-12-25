//! Findings that somebody has reviewed.
//!
//! One line is `Contract kind name = result # reason`, for example
//! `Vault storage balances[ContractAddress] = removed # the function migrate copies them`. A line accepts only
//! this result, so another change of the same variable is a finding again.

use std::path::Path;

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

#[derive(Debug, PartialEq, Eq)]
struct Line {
    number: usize,
    contract: String,
    kind: String,
    name: String,
    result: String,
    reason: String,
}

#[derive(Debug)]
pub(super) struct Expected {
    pub(super) file: String,
    lines: Vec<Line>,
}

fn line(number: usize, text: &str) -> Result<Option<Line>> {
    let (text, reason) = text.split_once('#').unwrap_or((text, ""));
    let (text, reason) = (text.trim(), reason.trim());
    if text.is_empty() {
        return Ok(None);
    }
    let form = "write `Contract kind name = result # reason`, as the report shows it";
    let (what, result) = text.rsplit_once('=').with_context(|| form)?;
    let mut words = what.trim().splitn(3, char::is_whitespace);
    let (Some(contract), Some(kind)) = (words.next(), words.next()) else { anyhow::bail!(form) };
    let result = result.trim();
    ensure!(
        ["changed", "removed", "unknown"].contains(&result),
        "`{result}` is no result that needs a review: {form}"
    );
    ensure!(!reason.is_empty(), "the line has no reason: {form}");
    Ok(Some(Line {
        number,
        contract: contract.to_owned(),
        kind: kind.to_owned(),
        name: words.next().unwrap_or_default().trim().to_owned(),
        result: result.to_owned(),
        reason: reason.to_owned(),
    }))
}

impl Expected {
    pub(super) fn read(path: &Path) -> Result<Self> {
        let text =
            std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
        let lines = text.lines().enumerate().filter_map(|(at, text)| {
            let place = || format!("{}:{}", path.display(), at + 1);
            line(at + 1, text).with_context(place).transpose()
        });
        Ok(Self { file: path.display().to_string(), lines: lines.collect::<Result<_>>()? })
    }

    /// Mark the findings that a line names. The answer has the lines that no finding needs.
    pub(super) fn accept(&self, contracts: &mut [Value]) -> Vec<Value> {
        let mut used = vec![false; self.lines.len()];
        for contract in contracts {
            let names = [&contract["name"], &contract["path"]["new"], &contract["path"]["old"]];
            let names = names.map(|name| name.as_str().unwrap_or_default().to_owned());
            for finding in contract["findings"].as_array_mut().into_iter().flatten() {
                for (at, line) in self.lines.iter().enumerate() {
                    if names.contains(&line.contract)
                        && finding["kind"] == *line.kind
                        && finding["name"] == *line.name
                        && finding["result"] == *line.result
                    {
                        used[at] = true;
                        finding["accepted"] = json!({ "line": line.number, "reason": line.reason });
                    }
                }
            }
        }
        let unused = self.lines.iter().zip(used).filter(|(_, used)| !used);
        unused.map(|(line, _)| json!({ "line": line.number, "name": line.name })).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_line_needs_a_result_and_a_reason() {
        let read = |text| line(1, text);
        assert!(read("").expect("empty").is_none());
        assert!(read("  # only a comment").expect("a comment").is_none());
        let one = read("Vault storage a.b[(u8, u8)] = removed # migrate()").expect("a line");
        let one = one.expect("a line");
        assert_eq!((one.name.as_str(), one.result.as_str()), ("a.b[(u8, u8)]", "removed"));
        assert_eq!(read("Vault upgrade = changed # last one").expect("x").expect("y").name, "");
        for bad in [
            "Vault storage x = removed",
            "Vault storage x # y",
            "x = new # y",
            "Vault a b = same # y",
        ] {
            assert!(read(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn a_line_accepts_one_result_only() {
        let text = "Vault storage x = removed # moved\nVault storage y = changed # no\n";
        let lines = text.lines().map(|text| line(1, text).expect("a line").expect("a line"));
        let list = Expected { file: String::new(), lines: lines.collect() };
        let row = |name: &str, result: &str| json!({ "kind": "storage", "name": name, "result": result, "accepted": null });
        let mut contracts = [json!({
            "name": "Vault", "path": {}, "findings": [row("x", "changed"), row("x", "removed")],
        })];
        assert_eq!(list.accept(&mut contracts).len(), 1);
        assert!(contracts[0]["findings"][0]["accepted"].is_null());
        assert_eq!(contracts[0]["findings"][1]["accepted"]["reason"], "moved");
    }
}
