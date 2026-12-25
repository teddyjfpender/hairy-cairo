//! What one contract class does in many runs, for the test of a tool that says what it can do.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::sync::Arc;

use anyhow::{Context, Result};
use cairo_vm::Felt252;
use serde_json::{Value, json};

use super::draw::{Pool, Random};
use super::host::{Effect, Host};
use super::{Form, Limits, Outcome, Search, Side, felts, hex};

/// Format of the report.
pub const OBSERVED: &str = "hc-test/class-observe/v1";
/// Most different things of one sort in the report.
const MOST: usize = 500;

/// What the runs did, also those that failed in the end.
#[derive(Debug, Default)]
pub(super) struct Log {
    reads: BTreeSet<Felt252>,
    writes: BTreeSet<Felt252>,
    /// Kind, target and selector.
    calls: BTreeSet<(&'static str, Felt252, Felt252)>,
    events: BTreeSet<Vec<Felt252>>,
    messages: BTreeSet<Felt252>,
    panics: BTreeSet<Vec<Felt252>>,
}

fn note<T: Ord>(set: &mut BTreeSet<T>, item: T) {
    if set.len() < MOST {
        set.insert(item);
    }
}

impl Log {
    pub(super) fn add(&mut self, host: &Host<'_>) {
        host.asked.iter().for_each(|key| note(&mut self.reads, *key));
        host.written.keys().for_each(|key| note(&mut self.writes, *key));
        for effect in &host.effects {
            match effect {
                Effect::Event(keys, _) => note(&mut self.events, keys.clone()),
                Effect::Message(to, _) => note(&mut self.messages, *to),
                Effect::Call(call, _) => {
                    note(&mut self.calls, (call.kind, call.target, call.selector));
                }
            }
        }
    }

    pub(super) fn end(&mut self, outcome: &Outcome) {
        if let Outcome::Panicked(data) = outcome {
            note(&mut self.panics, data.clone());
        }
    }

    fn report(&self) -> Value {
        let all = |set: &BTreeSet<Felt252>| set.iter().map(hex).collect::<Vec<_>>();
        let calls = self.calls.iter().map(|(kind, target, selector)| {
            json!({ "kind": kind, "target": hex(target), "selector": hex(selector) })
        });
        json!({
            "reads": all(&self.reads), "writes": all(&self.writes), "messages": all(&self.messages),
            "calls": calls.collect::<Vec<_>>(),
            "events": self.events.iter().map(|keys| felts(keys)).collect::<Vec<_>>(),
            "panics": self.panics.iter().map(|data| felts(data)).collect::<Vec<_>>(),
        })
    }
}

/// Run every entry point of a class on many inputs, and list what the runs did.
pub fn observe(class: &[u8], limits: Limits) -> Result<Value> {
    let side = Side::read(class)?;
    let mut rows = Vec::new();
    for (kind, selector) in side.entries.keys() {
        let entry = || side.entry(kind, selector).context("an entry point that is not there");
        let mut old = entry()?;
        old.log = Some(RefCell::default());
        let constants = old.reach.constants.iter().copied().collect();
        let mut forms = Vec::new();
        if let Some((_, params)) = side.abi.function(selector) {
            forms.push(Form { from: "the ABI", params: Some((&side.abi, params.clone())) });
        }
        forms.push(Form { from: "no ABI", params: None });
        let mut search = Search {
            old,
            new: entry()?,
            kind,
            selector: *selector,
            near: (None, None),
            forms,
            pool: Arc::new(Pool { constants, changed: vec![] }),
            random: Random(limits.seed),
        };
        let searched = search.search(limits);
        let mut row = search.old.log.take().unwrap_or_default().into_inner().report();
        row["kind"] = json!(kind);
        row["selector"] = json!(hex(selector));
        row["inputs"] = searched["inputs"].clone();
        row["returned"] = searched["returned"].clone();
        rows.push(row);
    }
    Ok(json!({ "format": OBSERVED, "entry_points": rows }))
}
