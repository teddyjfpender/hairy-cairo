//! What changed between two ABIs, and what it means for somebody who still uses the old one.
//!
//! The ABI is a list that the compiler writes. Nothing here checks that the program follows it.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::{Value, json};

use super::program::{last, short};
use super::shape::{Effect, Fit, Types, fit, mentions};

/// A change of one item.
#[derive(Clone, Debug)]
pub(super) struct Change {
    /// `function`, `constructor`, `l1_handler` or `event`.
    pub(super) item: &'static str,
    pub(super) name: String,
    /// `added`, `removed`, or the part that differs.
    pub(super) what: &'static str,
    pub(super) texts: (Option<String>, Option<String>),
    /// Who uses the old form.
    pub(super) affects: &'static str,
    pub(super) fit: Fit,
}

impl Change {
    fn json(&self) -> Value {
        json!({
            "item": self.item, "name": self.name, "what": self.what,
            "old": self.texts.0, "new": self.texts.1, "affects": self.affects,
            "effect": self.fit.effect.word(), "why": self.fit.why,
        })
    }
}

fn list(value: &Value) -> impl Iterator<Item = &Value> + Clone {
    value.as_array().into_iter().flatten()
}

fn text<'a>(value: &'a Value, key: &str) -> &'a str {
    value[key].as_str().unwrap_or_default()
}

/// One ABI with an index.
pub(super) struct Abi<'a> {
    types: Types<'a>,
    calls: BTreeMap<(&'static str, &'a str), &'a Value>,
    interfaces: BTreeSet<&'a str>,
    events: BTreeMap<&'a str, &'a Value>,
}

/// An event as an indexer sees it.
struct Event<'a> {
    /// The struct with its members.
    name: &'a str,
    keys: Vec<Value>,
    data: Vec<Value>,
}

impl<'a> Abi<'a> {
    /// No answer if the value is not the ABI of a contract.
    pub(super) fn new(abi: &'a Value) -> Option<Self> {
        let items = abi.as_array()?;
        let mut out = Self {
            types: Types::new(items.iter()),
            calls: BTreeMap::new(),
            interfaces: BTreeSet::new(),
            events: BTreeMap::new(),
        };
        for item in items {
            match text(item, "type") {
                "interface" => {
                    out.interfaces.insert(text(item, "name"));
                    list(&item["items"]).for_each(|item| out.call(item));
                }
                "event" => {
                    out.events.insert(text(item, "name"), item);
                }
                _ => out.call(item),
            }
        }
        Some(out)
    }

    fn call(&mut self, item: &'a Value) {
        for kind in ["function", "constructor", "l1_handler"] {
            if item["type"] == kind {
                self.calls.insert((kind, text(item, "name")), item);
            }
        }
    }

    /// All events that the contract can emit by their names in the keys, from the outside in.
    fn emitted(&self) -> BTreeMap<Vec<&'a str>, Event<'a>> {
        let named = |item: &'a Value| list(&item["variants"]).chain(list(&item["members"]));
        let inner: BTreeSet<&str> = self
            .events
            .values()
            .flat_map(|item| named(item))
            .map(|row| text(row, "type"))
            .collect();
        // The event of the contract is the one that no other event contains.
        let roots = self.events.iter().filter(|(name, _)| !inner.contains(**name));
        let mut todo: Vec<(Vec<&str>, &str)> = roots.map(|(name, _)| (vec![], *name)).collect();
        let mut out = BTreeMap::new();
        let mut steps = 0;
        while let Some((path, name)) = todo.pop() {
            let Some(item) = self.events.get(name) else { continue };
            steps += 1;
            // An enum in itself is not valid Cairo. Do not go round in circles for a damaged file.
            if path.len() > 32 || steps > 10_000 {
                break;
            }
            for row in list(&item["variants"]) {
                let mut path = path.clone();
                if row["kind"] != "flat" {
                    path.push(text(row, "name"));
                }
                todo.push((path, text(row, "type")));
            }
            if item["kind"] == "struct" {
                let of = |key: bool| {
                    list(&item["members"])
                        .filter(|m| (m["kind"] == "key") == key)
                        .cloned()
                        .collect()
                };
                out.insert(path, Event { name, keys: of(true), data: of(false) });
            }
        }
        out
    }

    /// The structs and enums that these rows mention.
    fn mentioned<'r>(&self, rows: impl Iterator<Item = &'r Value>) -> BTreeSet<&'a str> {
        rows.flat_map(|row| self.types.mentioned(text(row, "type"))).collect()
    }
}

/// `(to: ContractAddress, amount: u256)`
fn signature<'r>(rows: impl Iterator<Item = &'r Value>) -> String {
    let rows = rows.map(|row| match row["name"].as_str() {
        Some(name) => format!("{name}: {}", short(text(row, "type"))),
        None => short(text(row, "type")),
    });
    format!("({})", rows.collect::<Vec<_>>().join(", "))
}

/// Which side writes the values that the other side reads.
#[derive(Clone, Copy)]
enum Writer {
    /// A caller with the old ABI writes arguments.
    Old,
    /// The new contract writes results and events.
    New,
}

pub(super) struct Comparison<'a> {
    old: Abi<'a>,
    new: Abi<'a>,
    pub(super) changes: Vec<Change>,
}

impl<'a> Comparison<'a> {
    pub(super) fn new(old: Abi<'a>, new: Abi<'a>) -> Self {
        let mut out = Self { old, new, changes: vec![] };
        out.changes = [out.calls(), out.events()].concat();
        out
    }

    /// Whether a type has the same text and the same parts in both ABIs.
    fn same(&self, old: &str, new: &str) -> bool {
        let part = |abi: &Abi<'a>, name: &str| abi.types.get(name).cloned();
        old == new
            && self
                .old
                .types
                .mentioned(old)
                .iter()
                .chain(&self.new.types.mentioned(new))
                .all(|name| part(&self.old, name) == part(&self.new, name))
    }

    /// Compare values that one side writes and the other one reads. No answer means that nothing differs.
    fn values(&self, old: &[Value], new: &[Value], writer: Writer) -> Option<Fit> {
        let equal = |(a, b): (&Value, &Value)| {
            a["name"] == b["name"] && self.same(text(a, "type"), text(b, "type"))
        };
        if old.len() == new.len() && old.iter().zip(new).all(equal) {
            return None;
        }
        let shape = |abi: &Abi<'a>, rows: &[Value], skip: &dyn Fn(usize) -> bool| {
            // An unchanged argument cannot spoil the answer for the others, also if it is unknown.
            let fields = rows.iter().enumerate().map(|(i, row)| {
                let name = row["name"].as_str().map_or_else(|| "result".to_owned(), str::to_owned);
                let of = text(row, "type");
                (name, if skip(i) { super::shape::Shape::Felt } else { abi.types.shape(of) })
            });
            super::shape::Shape::Fields(fields.collect())
        };
        let same = |i: usize| {
            old.len() == new.len() && self.same(text(&old[i], "type"), text(&new[i], "type"))
        };
        let (a, b) = (shape(&self.old, old, &same), shape(&self.new, new, &same));
        let found = match writer {
            Writer::Old => fit(&a, &b, ""),
            Writer::New => fit(&b, &a, ""),
        };
        Some(if found == Fit::fine() {
            Fit::new(Effect::Compatible, "all values are written as before")
        } else {
            found
        })
    }

    fn calls(&self) -> Vec<Change> {
        let mut out = vec![];
        let keys: BTreeSet<_> =
            self.old.calls.keys().chain(self.new.calls.keys()).copied().collect();
        for (item, name) in keys {
            let affects = match item {
                "constructor" => "deployments",
                "l1_handler" => "senders on L1",
                _ => "callers",
            };
            let mut push = |what, texts, fit| {
                out.push(Change { item, name: name.to_owned(), what, texts, affects, fit });
            };
            let whole = |call: &Value| {
                let results = signature(list(&call["outputs"]));
                let inputs = signature(list(&call["inputs"]));
                if results == "()" { inputs } else { format!("{inputs} -> {results}") }
            };
            let (old, new) =
                match (self.old.calls.get(&(item, name)), self.new.calls.get(&(item, name))) {
                    (Some(old), Some(new)) => (*old, *new),
                    (Some(old), None) => {
                        let gone = Fit::new(Effect::Breaking, "it is gone");
                        push("removed", (Some(whole(old)), None), gone);
                        continue;
                    }
                    (None, Some(new)) => {
                        let fit = if item == "constructor" {
                            Fit::new(Effect::Breaking, "a deployment needs its arguments")
                        } else {
                            Fit::fine()
                        };
                        push("added", (None, Some(whole(new))), fit);
                        continue;
                    }
                    (None, None) => continue,
                };
            let mut found = vec![];
            for (what, key, writer) in
                [("arguments", "inputs", Writer::Old), ("results", "outputs", Writer::New)]
            {
                let rows = |call: &Value| list(&call[key]).cloned().collect::<Vec<_>>();
                let (a, b) = (rows(old), rows(new));
                if let Some(fit) = self.values(&a, &b, writer) {
                    let texts = (Some(signature(a.iter())), Some(signature(b.iter())));
                    found.push((what, texts, fit));
                }
            }
            let (a, b) = (text(old, "state_mutability"), text(new, "state_mutability"));
            if a != b {
                let why = "the call has the same form, but tools can treat it as a view or as a transaction";
                let texts = (Some(a.to_owned()), Some(b.to_owned()));
                found.push(("mutability", texts, Fit::new(Effect::Compatible, why)));
            }
            for (what, texts, fit) in found {
                push(what, texts, fit);
            }
        }
        out
    }

    fn events(&self) -> Vec<Change> {
        let mut out = vec![];
        let (old, new) = (self.old.emitted(), self.new.emitted());
        let keys: BTreeSet<_> = old.keys().chain(new.keys()).cloned().collect();
        let whole = |event: &Event<'_>| {
            let (keys, data) = (signature(event.keys.iter()), signature(event.data.iter()));
            format!("keys {keys}, data {data}")
        };
        for path in keys {
            let name =
                if path.is_empty() { "event of the contract".into() } else { path.join(".") };
            let mut push = |what, texts, fit| {
                let affects = "readers of events";
                out.push(Change { item: "event", name: name.clone(), what, texts, affects, fit });
            };
            // The same struct under another name in the keys is one event that moved.
            let elsewhere = |event: &Event<'_>, others: &BTreeMap<Vec<&str>, Event<'_>>| {
                let mut others = others.iter().filter(|(_, other)| other.name == event.name);
                others.next().map(|(path, _)| path.join("."))
            };
            match (old.get(&path), new.get(&path)) {
                (Some(a), Some(b)) => {
                    let rows = [("keys", &a.keys, &b.keys), ("data", &a.data, &b.data)];
                    let mut found = vec![];
                    for (what, a, b) in rows {
                        if let Some(fit) = self.values(a, b, Writer::New) {
                            let texts = (Some(signature(a.iter())), Some(signature(b.iter())));
                            found.push((what, texts, fit));
                        }
                    }
                    for (what, texts, fit) in found {
                        push(what, texts, fit);
                    }
                }
                (Some(a), None) => {
                    let why = elsewhere(a, &new).map_or_else(
                        || "nobody finds it any more".to_owned(),
                        |other| format!("its struct now has the first keys of {other}"),
                    );
                    push("removed", (Some(whole(a)), None), Fit::new(Effect::Breaking, why));
                }
                (None, Some(b)) => push("added", (None, Some(whole(b))), Fit::fine()),
                (None, None) => {}
            }
        }
        out
    }

    /// Structs and enums of both ABIs with other parts. `stored` has names from the debug data that
    /// say how the contract uses its storage.
    fn types(&self, stored: &BTreeSet<&str>) -> Vec<Value> {
        let mut out = vec![];
        for (name, old) in self.old.types.all() {
            let Some(new) = self.new.types.get(name).filter(|new| *new != old) else { continue };
            if self.old.types.shape(name) == self.new.types.shape(name)
                && name.starts_with("core::")
            {
                continue;
            }
            let key = if new["type"] == "enum" { "variants" } else { "members" };
            let uses =
                |rows: &mut dyn Iterator<Item = &'a Value>| self.new.mentioned(rows).contains(name);
            let calls =
                self.new.calls.iter().filter(|(_, call)| {
                    uses(&mut list(&call["inputs"]).chain(list(&call["outputs"])))
                });
            let events =
                self.new.events.iter().filter(|(_, event)| uses(&mut list(&event["members"])));
            let callers: Vec<&str> =
                calls.map(|((_, name), _)| *name).chain(events.map(|(name, _)| *name)).collect();
            let stored = stored.iter().any(|text| mentions(text, name));
            out.push(json!({
                "name": name, "kind": new["type"], "parts": parts(&old[key], &new[key]),
                "used_by": callers,
                // A name that is not there proves nothing: a release build can leave all names out.
                "stored": if stored { json!(true) } else { Value::Null },
            }));
        }
        out
    }

    pub(super) fn json(&self, stored: &BTreeSet<&str>) -> Value {
        let interfaces = |a: &Abi<'a>, b: &Abi<'a>| -> Vec<&str> {
            a.interfaces.difference(&b.interfaces).copied().collect()
        };
        json!({
            "changes": self.changes.iter().map(Change::json).collect::<Vec<_>>(),
            "types": self.types(stored),
            "interfaces": {
                "only_old": interfaces(&self.old, &self.new),
                "only_new": interfaces(&self.new, &self.old),
            },
        })
    }
}

/// The members or variants of a type that are not the same on both sides.
fn parts(old: &Value, new: &Value) -> Vec<Value> {
    let find = |rows: &Value, name: &str| list(rows).position(|row| text(row, "name") == name);
    // The place among the parts that both sides have. A new part in front moves nothing.
    let shared = |rows: &Value, others: &Value, name: &str| {
        let mut both = list(rows).filter(|row| find(others, text(row, "name")).is_some());
        both.position(|row| text(row, "name") == name)
    };
    let mut out = vec![];
    for (i, row) in list(old).enumerate() {
        let name = text(row, "name");
        let (was, place) = (short(text(row, "type")), |at: usize| format!("place {}", at + 1));
        let (what, from, to) = match find(new, name) {
            None => ("removed", was, None),
            Some(j) if new[j]["type"] != row["type"] => {
                ("type", was, Some(short(text(&new[j], "type"))))
            }
            Some(j) if shared(old, new, name) != shared(new, old, name) => {
                ("place", place(i), Some(place(j)))
            }
            Some(_) => continue,
        };
        out.push(json!({ "name": name, "what": what, "old": from, "new": to }));
    }
    for row in list(new).filter(|row| find(old, text(row, "name")).is_none()) {
        let ty = short(text(row, "type"));
        out.push(json!({ "name": text(row, "name"), "what": "added", "old": null, "new": ty }));
    }
    out
}

/// The names in the debug data that say what the contract keeps in storage.
pub(super) fn stored<'n>(names: impl Iterator<Item = &'n str>) -> BTreeSet<&'n str> {
    let storage = [
        "storage::StoragePath::<",
        "storage::StoragePointer",
        "storage::storage_base::StorageBase::<",
    ];
    names.filter(|name| storage.iter().any(|part| name.contains(part))).collect()
}

/// The last part of the path of a type or an event.
pub(super) fn simple(name: &str) -> String {
    if name.contains('<') { short(name) } else { last(name) }
}
