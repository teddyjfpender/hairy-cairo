//! Where the premises of the complete check are.
//!
//! The checker gives the statement of each premise, and it proves some of them closed: then the
//! program itself makes sure of them. The function, the operation and the calls come from Sierra. The
//! lines and names come from the debug data, which nothing checks.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, ensure};
use hc_sierra::SierraProgram;
use serde_json::{Map, Value, json};

use super::unit::{CLASS, Unit};
use crate::calls::Calls;
use crate::lines::Places;
use crate::names::plain;

const FORMAT: &str = "hc-check/sierra-casm-places/v1";

/// A premise at a statement. The checker lists it once more for each use.
type Site = (usize, String);

pub(super) struct Premises {
    all: Vec<Site>,
    closed: BTreeSet<Site>,
}

fn sites(value: &Value, program: &SierraProgram) -> Result<Vec<Site>> {
    let row = |row: &Value| {
        let at = usize::try_from(row[0].as_u64()?).ok()?;
        (at < program.statements.len()).then_some(())?;
        Some((at, row[1].as_str()?.to_owned()))
    };
    let rows = value.as_array().context("no list of premises")?;
    rows.iter().map(|r| row(r).context("a premise without a statement")).collect()
}

impl Premises {
    /// Read the answer to `--places`. It must agree with the counts in its receipt.
    pub(super) fn read(answer: &Value, program: &SierraProgram) -> Result<Self> {
        let all = sites(&answer["premises"], program)?;
        let closed = sites(&answer["closed"], program)?;
        let mut counts: BTreeMap<&str, u64> = BTreeMap::new();
        for (_, name) in &all {
            *counts.entry(name).or_default() += 1;
        }
        ensure!(
            answer["backend"]["proof_scopes"] == json!(counts),
            "the list of premises does not agree with their counts"
        );
        let expected = json!({"format": FORMAT, "backend": answer["backend"],
            "premises": all, "closed": closed});
        ensure!(*answer == expected, "the list of premises has another form");
        let closed: BTreeSet<Site> = closed.into_iter().collect();
        ensure!(
            closed.iter().all(|site| all.contains(site)),
            "a closed premise is not in the list"
        );
        Ok(Self { all, closed })
    }

    /// Add the places to the assumptions, and to each entry point what it can reach.
    pub(super) fn add(&self, unit: &Unit, assumptions: &mut [Value], entries: &mut [Value]) {
        let calls = Calls::of(&unit.program);
        let class: Value =
            unit.bytes(CLASS).and_then(|b| serde_json::from_slice(b).ok()).unwrap_or_default();
        let book = Book { unit, calls: &calls, lines: Places::of(&class), labels: labels(&class) };
        for row in assumptions {
            let name = row["name"].as_str().unwrap_or_default().to_owned();
            let own: Vec<&Site> = self.all.iter().filter(|site| site.1 == name).collect();
            if !own.is_empty() {
                let closed = own.iter().filter(|site| self.closed.contains(site)).count();
                row["closed"] = json!(closed);
                row["places"] = book.places(&own, &self.closed);
            }
        }
        for (row, entry) in entries.iter_mut().zip(&unit.entries) {
            let reached = calls.reached(entry.function);
            let inside: BTreeSet<_> = reached.iter().flat_map(|at| &calls.bodies[*at]).collect();
            let mut open: BTreeMap<&str, u64> = BTreeMap::new();
            for site in self.all.iter().filter(|site| !self.closed.contains(site)) {
                if inside.contains(&site.0) {
                    *open.entry(&site.1).or_default() += 1;
                }
            }
            row["open_assumptions"] = json!(open);
        }
    }
}

/// The names that the class gives its functions, by position.
fn labels(class: &Value) -> BTreeMap<u64, String> {
    let rows = class["sierra_program_debug_info"]["user_func_names"].as_array();
    let rows = rows.into_iter().flatten();
    rows.filter_map(|row| Some((row[0].as_u64()?, plain(row[1].as_str()?)))).collect()
}

/// What is known about a statement.
struct Book<'a> {
    unit: &'a Unit,
    calls: &'a Calls<'a>,
    lines: Places,
    labels: BTreeMap<u64, String>,
}

impl Book<'_> {
    fn name(&self, position: usize) -> Option<String> {
        let id = self.unit.program.functions[position].id;
        let own = self.unit.program.function_names.get(&id).map(|name| plain(name));
        own.or_else(|| self.labels.get(&id.0).cloned())
    }

    fn line(&self, function: usize, at: usize) -> Option<(String, u64)> {
        if let Some(place) = self.unit.map.direct(&self.unit.program, at) {
            return Some((place.file?, u64::try_from(place.line).ok()?));
        }
        let body = &self.calls.bodies[function];
        let range = *body.first()?..body.last()? + 1;
        self.lines.near(&range, at).map(|place| (place.file.clone(), place.line))
    }

    /// One row for each function, file and operation, with the lines.
    fn places(&self, sites: &[&Site], closed: &BTreeSet<Site>) -> Value {
        #[derive(Default)]
        struct Row {
            count: u64,
            closed: u64,
            lines: BTreeSet<u64>,
            statements: BTreeSet<usize>,
        }
        let mut rows: BTreeMap<_, Row> = BTreeMap::new();
        for site in sites {
            let function = self.calls.bodies.iter().position(|body| body.contains(&site.0));
            let place = function.and_then(|function| self.line(function, site.0));
            let (file, line) = place.map_or((None, None), |(file, line)| (Some(file), Some(line)));
            let operation = self.calls.operation(&self.unit.program.statements[site.0]);
            let row = rows.entry((function, file, operation)).or_default();
            row.count += 1;
            row.closed += u64::from(closed.contains(site));
            row.lines.extend(line);
            row.statements.insert(site.0);
        }
        let show = |((function, file, operation), row): (_, Row)| -> Value {
            let function: Option<usize> = function;
            let (file, operation): (Option<String>, &str) = (file, operation);
            Map::from_iter([
                ("function".to_owned(), json!(function.and_then(|at| self.name(at)))),
                ("function_index".to_owned(), json!(function)),
                ("operation".to_owned(), json!(operation)),
                ("file".to_owned(), json!(file)),
                ("lines".to_owned(), json!(row.lines)),
                ("statements".to_owned(), json!(row.statements)),
                ("count".to_owned(), json!(row.count)),
                ("closed".to_owned(), json!(row.closed)),
            ])
            .into()
        };
        rows.into_iter().map(show).collect()
    }
}
