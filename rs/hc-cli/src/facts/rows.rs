//! The effects of one entry point as rows of a report.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::{Value, json};

use super::flow::{Before, Flow, Id};
use super::place::{Place, Speech, json as place_json, text};
use super::step::Effect;
use super::value::{Fact, Facts, Term, Test, Val};
use crate::diff::class::Class;

/// The first felt of panic data that holds a text of any length.
const LONG_TEXT: &str = "46a6158a16a947e5916b2a2ca68501a45e93d7110e81aa2d6438b1c57c879a3";
/// Most places in the source for one row.
const SPOTS: usize = 8;

/// What one row stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
enum What {
    Place(Place),
    /// Fields of the JSON row.
    Other(Value),
}

struct Row {
    list: &'static str,
    what: What,
    /// What holds at all sites.
    facts: Facts,
    /// Whether another contract can have been called before one of them.
    called: bool,
    values: BTreeSet<String>,
    sites: BTreeSet<(Id, usize)>,
}

/// One entry point with all that it can reach.
pub(super) struct Entry<'a> {
    pub(super) class: &'a Class,
    pub(super) flow: &'a Flow<'a>,
    pub(super) reach: &'a BTreeMap<Id, Before>,
    pub(super) speech: &'a Speech<'a>,
    pub(super) handler: bool,
}

/// The lists of a report in their order.
const LISTS: [&str; 7] =
    ["writes", "reads", "calls", "replaces_class", "events", "messages", "panics"];

impl Entry<'_> {
    /// Whether a fact says something about who called.
    fn about_caller(&self, fact: &Fact) -> bool {
        fact.iter().all(|test| test.checks_caller() || self.handler && test.checks_sender())
    }

    /// The lines of a statement. Code of the core library has the lines of its callers.
    fn spots(&self, node: Id, statement: usize) -> Vec<Value> {
        let mut out = vec![];
        let (mut todo, mut seen) = (vec![(node, statement)], BTreeSet::new());
        let mut own = None;
        while let Some((node, statement)) = todo.pop() {
            if !seen.insert((node, statement)) || out.len() >= SPOTS {
                continue;
            }
            let place = self.class.place(self.flow.nodes[node].function, statement);
            own.get_or_insert_with(|| place.clone());
            if place["file"].is_null() {
                let callers = self.reach.keys().flat_map(|from| {
                    let calls = self.flow.nodes[*from].calls.iter();
                    calls.filter(|call| call.to == node).map(|call| (*from, call.statement))
                });
                todo.extend(callers);
            } else if !out.contains(&place) {
                out.push(place);
            }
        }
        if out.is_empty() { own.into_iter().collect() } else { out }
    }

    fn row(&self, list: &'static str, what: What) -> Row {
        let _ = self;
        Row {
            list,
            what,
            facts: Facts::default(),
            called: false,
            values: BTreeSet::new(),
            sites: BTreeSet::new(),
        }
    }

    /// The rows that an effect belongs to.
    fn rows_of(&self, effect: &Effect) -> Vec<Row> {
        let speech = self.speech;
        let places = |list, at: &Val| {
            let all = Place::all(at, speech.words).into_iter();
            all.map(|place| self.row(list, What::Place(place))).collect()
        };
        let other = |list, value| vec![self.row(list, What::Other(value))];
        match effect {
            Effect::Read { at } => places("reads", at),
            Effect::Write { at, value } => {
                let mut rows: Vec<Row> = places("writes", at);
                for row in &mut rows {
                    row.values.insert(speech.value(value));
                }
                rows
            }
            Effect::Call { kind, target, selector } => other(
                "calls",
                json!({ "kind": kind, "target": speech.value(target),
                        "entry_point": selector.as_ref().map(|name| speech.named(name)) }),
            ),
            Effect::ReplaceClass { class } => {
                other("replaces_class", json!({ "class": speech.value(class) }))
            }
            Effect::Event { keys } => other("events", json!({ "event": self.event(keys) })),
            Effect::Message { to } => other("messages", json!({ "to": speech.value(to) })),
            Effect::Panic { data } => other("panics", self.panic(data)),
            Effect::Unknown { name } => other("unknown", json!({ "operation": name })),
            Effect::Question { .. }
            | Effect::Computation { .. }
            | Effect::Uses { .. }
            | Effect::Gas => vec![],
        }
    }

    /// The name of an event is in its first keys, from the outside in.
    fn event(&self, keys: &Val) -> Option<String> {
        let Val::Struct(parts) = keys else { return None };
        let list = parts.first()?.elements()?;
        let names = list.items.iter().map_while(|key| match key {
            Val::Num(n) => self.speech.words.word(n),
            _ => None,
        });
        let names: Vec<&str> = names.collect();
        match (&names[..], list.items.first()) {
            ([], Some(first @ Val::Num(_))) => Some(self.speech.named(first)),
            ([], _) => None,
            (names, _) => Some(names.join(".")),
        }
    }

    /// The data of a panic in words.
    fn panic(&self, data: &Val) -> Value {
        let list = match data {
            Val::Struct(parts) => parts.last().and_then(Val::elements),
            other => other.elements(),
        };
        let Some(list) = list else {
            return json!({ "text": null, "data": self.speech.value(data), "known": false });
        };
        if let Some(text) = long_text(&list.items) {
            let known = list.rest.is_none();
            return json!({ "text": text, "data": null, "known": known });
        }
        if let (Some(Val::Term(term)), []) = (&list.rest, &list.items[..])
            && let Term::Failure(kind) = &**term
        {
            return json!({ "text": null, "data": null, "failed_call": &**kind, "known": false });
        }
        let parts: Vec<String> = list
            .items
            .iter()
            .map(|item| match item {
                Val::Num(n) => text(n).unwrap_or_else(|| self.speech.value(item)),
                item => self.speech.value(item),
            })
            .collect();
        let known = list.rest.is_none() && list.items.iter().all(|v| matches!(v, Val::Num(_)));
        let text = parts.join(", ") + if list.rest.is_some() { ", .." } else { "" };
        json!({ "text": text, "data": null, "known": known })
    }

    /// The addresses that the entry point can read after it wrote to them.
    fn read_back(&self) -> BTreeSet<Val> {
        let mut out = BTreeSet::new();
        for (id, before) in self.reach {
            for site in &self.flow.nodes[*id].sites {
                let Effect::Read { at } = &site.effect else { continue };
                let read = Place::all(at, self.speech.words);
                let mut wrote = before.past.wrote.iter().chain(&*site.past.wrote);
                let same = |at: &Val| {
                    let wrote = Place::all(at, self.speech.words);
                    wrote.iter().any(|a| read.iter().any(|b| a.meets(b)))
                };
                if wrote.any(same) {
                    out.insert(at.clone());
                }
            }
        }
        out
    }

    /// The conditions in words. One about the caller is weak if the entry point can have written the
    /// value that it compares with.
    fn conditions(&self, facts: &Facts, read_back: &BTreeSet<Val>) -> Vec<Value> {
        let row = |fact: &Fact| {
            let own = |test: &Test| test.left.is_from(read_back) || test.right.is_from(read_back);
            let own = fact.iter().any(own);
            (!self.about_caller(fact), self.speech.fact(fact), own)
        };
        let rows: BTreeSet<(bool, BTreeSet<String>, bool)> = facts.iter().map(row).collect();
        // `a or b` says nothing more next to `a`.
        let news = |(_, tests, _): &&(bool, BTreeSet<String>, bool)| {
            !rows.iter().any(|(_, other, _)| other.len() < tests.len() && other.is_subset(tests))
        };
        let row = |(other, tests, own): &(bool, BTreeSet<String>, bool)| {
            let text = tests.iter().map(String::as_str).collect::<Vec<_>>().join(" or ");
            json!({ "text": text, "caller": !other, "own_write": own })
        };
        rows.iter().filter(news).map(row).collect()
    }

    /// The report on this entry point, as lists of rows.
    pub(super) fn report(&self) -> Value {
        let mut rows: Vec<Row> = vec![];
        let mut fields = BTreeSet::new();
        let mut computations = BTreeSet::new();
        let mut questions = BTreeSet::new();
        let mut gas = false;
        for (id, before) in self.reach {
            for site in &self.flow.nodes[*id].sites {
                match &site.effect {
                    Effect::Uses { field } => {
                        fields.insert(*field);
                    }
                    Effect::Computation { name } => {
                        computations.insert(name.clone());
                    }
                    Effect::Question { kind } => {
                        questions.insert(*kind);
                    }
                    Effect::Gas => gas = true,
                    _ => {}
                }
                let facts = before.facts.and(&site.facts);
                let called = before.past.called || site.past.called;
                for mut new in self.rows_of(&site.effect) {
                    new.facts = facts.clone();
                    new.called = called;
                    new.sites.insert((*id, site.statement));
                    merge(&mut rows, new);
                }
            }
        }
        let mut out = json!({
            "uses": fields, "questions": questions, "computations": computations,
            "reads_gas": gas, "unknown": [],
        });
        for list in LISTS {
            out[list] = json!([]);
        }
        let read_back = self.read_back();
        let mut made: BTreeMap<&str, Vec<(String, Value)>> = BTreeMap::new();
        for row in &rows {
            let mut value = match &row.what {
                What::Place(place) => place_json(self.speech, place),
                What::Other(value) => value.clone(),
            };
            if row.list == "writes" {
                value["values"] = json!(row.values);
            }
            let mut spots: Vec<Value> = vec![];
            for (node, statement) in &row.sites {
                for spot in self.spots(*node, *statement) {
                    if !spots.contains(&spot) && spots.len() < SPOTS {
                        spots.push(spot);
                    }
                }
            }
            value["conditions"] = json!(self.conditions(&row.facts, &read_back));
            value["after_call"] = json!(row.called);
            value["sites"] = json!(row.sites.len());
            value["places"] = json!(spots);
            let first = ["place", "kind", "class", "event", "to", "text"]
                .iter()
                .find_map(|key| value[*key].as_str());
            made.entry(row.list).or_default().push((format!("{first:?}{value}"), value));
        }
        for (list, mut rows) in made {
            rows.sort_by(|a, b| a.0.cmp(&b.0));
            out[list] = rows.into_iter().map(|(_, value)| value).collect();
        }
        out
    }
}

/// Put a row to those that say the same. A row for all entries of a map covers one for a single entry.
fn merge(rows: &mut Vec<Row>, mut new: Row) {
    let mut at = 0;
    while at < rows.len() {
        let old = &rows[at];
        let same = old.list == new.list
            && match (&old.what, &new.what) {
                (What::Place(a), What::Place(b)) => a.covers(b) || b.covers(a),
                (a, b) => a == b,
            };
        if !same {
            at += 1;
            continue;
        }
        let old = rows.remove(at);
        if let (What::Place(a), What::Place(b)) = (&old.what, &mut new.what) {
            if !b.covers(a) {
                let own = std::mem::replace(b, a.clone());
                b.add(&own);
            }
            b.add(a);
        }
        new.facts = new.facts.or(&old.facts);
        new.called |= old.called;
        new.values.extend(old.values);
        new.sites.extend(old.sites);
        // It can cover more rows now.
        at = 0;
    }
    rows.push(new);
}

/// The text in the data of a panic by `panic!` or `assert!`, if the data says so.
fn long_text(items: &[Val]) -> Option<String> {
    let number = |v: &Val| match v {
        Val::Num(n) => Some(n.clone()),
        _ => None,
    };
    let [mark, rest @ ..] = items else { return None };
    if format!("{:x}", *number(mark)?) != LONG_TEXT {
        return None;
    }
    let count = rest.first().and_then(number).and_then(|n| usize::try_from(&*n).ok());
    let mut out = String::new();
    for (at, item) in rest.iter().skip(1).enumerate() {
        // After the full words come the last bytes and their number.
        if count.is_some_and(|count| at > count) {
            break;
        }
        match number(item) {
            Some(word) if count != Some(at) || *word != num_bigint::BigUint::ZERO => {
                out += &String::from_utf8_lossy(&word.to_bytes_be());
            }
            Some(_) => {}
            None => out += "..",
        }
    }
    Some(out)
}
