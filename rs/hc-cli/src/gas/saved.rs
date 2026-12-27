//! A report that `hc gas --report` saved, as the old version of `hc gas diff`. It has the total of each
//! call. It has no source, so nothing here says why a total changed.

use std::path::Path;

use anyhow::{Context, Result, anyhow, bail};
use serde_json::{Value, json};

use super::Made;
use super::class::Unsupported;
use super::diff::{Options, Side, finish, gone, pairs, profiles_differ, rows, shifted, turned};
use super::limit::Limit;
use super::project::{Call, Filter, Key, Project, means};
use super::report::{FORMAT, list};
use super::walk::Gas;
use crate::problem::{Code, Problem};

struct Saved {
    calls: Vec<Call>,
    failed: Vec<String>,
    untraced: Vec<Value>,
    fuzzed: Vec<String>,
    warnings: Vec<String>,
    profiles: Value,
    /// The Starknet version of its prices.
    starknet: String,
}

fn text(row: &Value, key: &str) -> Result<String> {
    Ok(row[key].as_str().with_context(|| format!("`{key}` is no text"))?.to_owned())
}

/// A call of the report. A damaged number is an error, because a gate would take it for a cheap call.
fn call(entry: &str, row: &Value) -> Result<Call> {
    let (contract, function) = entry.rsplit_once('.').context("an entry point has no contract")?;
    let gas = match &row["unknown"] {
        Value::Null => Ok(Gas::default()),
        why => Err(why.as_str().context("`unknown` is no text")?.to_owned()),
    };
    Ok(Call {
        key: Key {
            test: text(row, "test")?,
            contract: contract.into(),
            function: function.into(),
            number: row["number"].as_u64().context("`number` is no number")?.try_into()?,
        },
        class: None,
        total: row["total"].as_i64().filter(|gas| *gas >= 0).context("`total` is no gas")?,
        callees: std::collections::BTreeMap::new(),
        gas,
        failed: row["failed"].as_bool(),
    })
}

impl Saved {
    fn read(path: &Path, filter: &Filter) -> Result<Self> {
        let data = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
        let report: Value = serde_json::from_slice(&data).unwrap_or_default();
        if report["format"] != FORMAT {
            let found = report["format"].as_str().map_or("none".into(), |name| format!("`{name}`"));
            return Err(Problem::new(
                Code::Other,
                format!("{} is no report of `hc gas`: its format is {found}", path.display()),
                "save a report of the old version with `hc gas --report FILE`",
            )
            .into());
        }
        Self::parse(&report, filter).with_context(|| format!("{} is damaged", path.display()))
    }

    fn parse(report: &Value, filter: &Filter) -> Result<Self> {
        let selected = |test: &str| filter.test.as_ref().is_none_or(|text| test.contains(text));
        let mut calls = Vec::new();
        for entry in report["entries"].as_array().context("`entries` is no list")? {
            let name = text(entry, "entry")?;
            for row in entry["calls"].as_array().context("`calls` is no list")? {
                let call = call(&name, row).with_context(|| format!("a call of {name}"))?;
                if selected(&call.key.test)
                    && filter.selects(&call.key.contract, &call.key.function)
                {
                    calls.push(call);
                }
            }
        }
        calls.sort_by(|a, b| a.key.cmp(&b.key));
        if let Some(two) = calls.windows(2).find(|two| two[0].key == two[1].key) {
            bail!("it has a call of {} twice", two[0].key.entry());
        }
        // A report of an older version can miss these lists.
        let named = |key| -> Result<Vec<Value>> {
            let rows = list(report, key).iter();
            let rows: Result<Vec<_>> = rows.map(|row| Ok((text(row, "test")?, row))).collect();
            Ok(rows?
                .iter()
                .filter(|(test, _)| selected(test))
                .map(|(_, row)| (*row).clone())
                .collect())
        };
        let texts = |key| list(report, key).iter().filter_map(Value::as_str).map(str::to_owned);
        Ok(Self {
            calls,
            failed: named("failed_tests")?
                .iter()
                .map(|r| text(r, "test"))
                .collect::<Result<_>>()?,
            untraced: named("untraced")?,
            fuzzed: texts("fuzz_tests").filter(|test| selected(test)).collect(),
            warnings: texts("warnings").collect(),
            profiles: json!(list(report, "profiles")),
            starknet: text(&report["prices"], "starknet")?,
        })
    }
}

pub(super) fn run(options: &Options) -> Made {
    let filter = &options.filter;
    // Before the tests run, a wrong file is an error at once.
    let old = Saved::read(&options.old, filter).context("the old version")?;
    let Some(new) = &options.new else {
        let reason = "--replace runs the tests of a package, and OLD is a file";
        let next = "give the directory of the package";
        return Err(Problem::new(Code::Usage, reason, next).into());
    };
    let new = Project::read(new, filter).context("the new version")?;
    if let Some(name) = filter.unused(&new)
        && old.calls.iter().any(|call| means(name, &call.key.contract, &call.key.function))
    {
        return Err(gone(name));
    }
    filter.require_used(&new)?;
    let prices = new.prices.iter().find(|prices| prices.starknet == old.starknet);
    let prices = prices.cloned().ok_or_else(|| {
        anyhow!(Unsupported(format!(
            "the saved report has prices of Starknet {}, and the gas report of the new version has others. \
             Save the report again with the same Starknet Foundry",
            old.starknet
        )))
    })?;
    let calls = new.calls(&prices)?;
    let limits = &options.max_increase;
    let pairs = pairs(&old.calls, &calls);
    Limit::check(limits, &pairs.keys().map(String::as_str).collect::<Vec<_>>())?;
    let entries: Vec<Value> =
        pairs.iter().map(|(name, pairs)| rows(name, pairs, limits, &[])).collect();
    let mut warnings = turned(&entries);
    for (side, texts) in [("old", &old.warnings), ("new", &new.warnings)] {
        warnings.extend(texts.iter().map(|text| format!("{side} version: {text}")));
    }
    warnings.extend(shifted(&old.calls, &calls));
    let new = Side::of(&new, &calls);
    let old = Side {
        calls: &old.calls,
        failed: &old.failed,
        untraced: json!(old.untraced),
        fuzzed: &old.fuzzed,
        profiles: old.profiles,
    };
    warnings.extend(profiles_differ(&old.profiles, &new.profiles));
    Ok(finish([old, new], &entries, warnings, &prices, None))
}
