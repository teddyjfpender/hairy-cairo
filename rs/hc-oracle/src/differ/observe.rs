//! What one contract class does in many runs, for the test of a tool that says what it can do.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::Arc;

use anyhow::Result;
use cairo_vm::Felt252;
use serde_json::{Value, json};

use super::draw::{Pool, Random};
use super::host::Effect;
use super::run::{Outcome, Run, Side, felts, hex};
use super::state::{Calls, Maker};
use super::{Form, Limits, Search};

/// Format of the report.
pub const OBSERVED: &str = "hc-test/class-observe/v1";
/// Most different things of one sort in the report.
const MOST: usize = 500;

/// What the runs did, also those that failed in the end.
#[derive(Debug, Default)]
pub(super) struct Log {
    /// Addresses, with the map and the keys if a hash made them.
    reads: BTreeMap<Felt252, Value>,
    writes: BTreeMap<Felt252, Value>,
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
    pub(super) fn add(&mut self, run: &Run) {
        for (places, addresses) in [(&mut self.reads, &run.reads), (&mut self.writes, &run.writes)]
        {
            for at in addresses {
                if places.len() < MOST && !places.contains_key(at) {
                    places.insert(*at, run.hashes.places(std::iter::once(at))[hex(at)].clone());
                }
            }
        }
        for effect in &run.effects {
            match effect {
                Effect::Event(keys, _) => note(&mut self.events, keys.clone()),
                Effect::Message(to, _) => note(&mut self.messages, *to),
                Effect::Call(call, _) => {
                    note(&mut self.calls, (call.kind, call.target, call.selector));
                }
            }
        }
        if let Outcome::Panicked(data) = &run.outcome {
            note(&mut self.panics, data.clone());
        }
    }

    fn report(&self) -> Value {
        let places = |all: &BTreeMap<Felt252, Value>| {
            let row = |(at, place)| json!({ "address": hex(at), "place": place });
            all.iter().map(row).collect::<Vec<_>>()
        };
        let calls = self.calls.iter().map(|(kind, target, selector)| {
            json!({ "kind": kind, "target": hex(target), "selector": hex(selector) })
        });
        json!({
            "reads": places(&self.reads), "writes": places(&self.writes),
            "messages": self.messages.iter().map(hex).collect::<Vec<_>>(),
            "calls": calls.collect::<Vec<_>>(),
            "events": self.events.iter().map(|keys| felts(keys)).collect::<Vec<_>>(),
            "panics": self.panics.iter().map(|data| felts(data)).collect::<Vec<_>>(),
        })
    }
}

/// Run every entry point of a class on many inputs, and list what the runs did.
pub fn observe(class: &[u8], limits: Limits) -> Result<Value> {
    let side = Side::read(class)?;
    let calls = Calls::of(&side);
    let mut rows = Vec::new();
    for (kind, selector) in side.entries.keys() {
        let log = Rc::new(RefCell::new(Log::default()));
        let mut old = side.entry(kind, selector)?;
        old.log = Some(Rc::clone(&log));
        let mut forms = Vec::new();
        if let Some((_, params)) = side.abi.function(selector) {
            forms.push(Form { from: "the ABI", params: Some((&side.abi, params.clone())) });
        }
        forms.push(Form { from: "no ABI", params: None });
        let constants = old.reach.constants.iter().copied().collect();
        let maker = Maker::new(&calls, kind, &old.reach.constants, &[]);
        let search = Search {
            old,
            new: side.entry(kind, selector)?,
            kind,
            selector: *selector,
            near: (None, None),
            forms,
            pool: Arc::new(Pool { constants, changed: vec![] }),
            random: Random(limits.seed),
            calls: &calls,
            maker,
            signer: RefCell::default(),
            quiet: limits.quiet,
        };
        let searched = search.run(limits);
        let mut row = log.borrow().report();
        row["kind"] = json!(kind);
        row["selector"] = json!(hex(selector));
        row["inputs"] = searched["inputs"].clone();
        row["returned"] = searched["returned"].clone();
        rows.push(row);
    }
    Ok(json!({ "format": OBSERVED, "entry_points": rows }))
}
