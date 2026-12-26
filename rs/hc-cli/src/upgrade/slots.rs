//! The variables of two versions, matched by their addresses.
//!
//! A name in the source does not matter for this, only the address does. So a variable that moves into a
//! component is the same, and one with another name is not.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::{Value, json};

use super::fit::{Findings, Fit, keys, stored};
use super::layout::{KeyPart, Kind, Layout, Number, Part, Variable, title};
use super::renamed::{Name, Names, exchanged};
use super::space::clash;

/// A value in storage, or one for each entry of a map.
#[derive(Clone, Debug)]
pub(super) struct Slot {
    /// How the address is made: the variable, then members and keys.
    pub(super) chain: Vec<String>,
    pub(super) title: String,
    /// The names in the source on the way to it.
    pub(super) names: Vec<Name>,
    pub(super) keys: Vec<KeyPart>,
    /// For each key, whether it is a place in a `Vec`.
    places: Vec<bool>,
    pub(super) value: Layout,
    line: Value,
}

pub(super) const KEY: &str = "[]";
pub(super) const LENGTH: &str = "len";

fn count() -> Layout {
    let high = u64::MAX.to_string();
    let number = Number { family: "integer".into(), low: "0".into(), high };
    Layout { ty: "core::integer::u64".into(), spare: vec![], kind: Kind::Value(number) }
}

impl Slot {
    pub(super) fn all(variable: &Variable) -> Vec<Self> {
        let start = Self {
            chain: vec![variable.address.clone()],
            title: variable.field.clone(),
            names: vec![Name::new(&[], std::slice::from_ref(&variable.address), &variable.field)],
            keys: vec![],
            places: vec![],
            value: variable.layout.clone(),
            line: variable.place.clone(),
        };
        let mut out = vec![];
        start.open(&mut out);
        out
    }

    /// Follow maps, vectors and storage nodes to the values.
    fn open(self, out: &mut Vec<Self>) {
        match self.value.kind.clone() {
            Kind::Map { key, value } => {
                let mut next = self;
                next.title = format!("{}[{}]", next.title, title(&key.ty));
                next.chain.extend(key.parts.iter().map(|_| KEY.to_owned()));
                next.places.extend(key.parts.iter().map(|_| false));
                next.keys.extend(key.parts);
                next.value = *value;
                next.open(out);
            }
            Kind::Vec { element } => {
                let mut size = self.clone();
                size.value = count();
                size.title += ".len()";
                // It is in the cell where a plain variable has its value, and it means something else.
                size.chain.push(LENGTH.into());
                out.push(size);
                let Kind::Value(number) = count().kind else { return };
                let mut next = self;
                next.title += "[u64]";
                next.chain.push(KEY.into());
                next.places.push(true);
                next.keys.push(KeyPart { name: String::new(), part: Part::Value(number) });
                next.value = *element;
                next.open(out);
            }
            Kind::Node { members } => {
                for member in members {
                    let mut next = self.clone();
                    next.title = format!("{}.{}", next.title, member.field);
                    next.chain.extend(member.name.map(|name| format!(".{name}")));
                    next.names.push(Name::new(&self.chain, &next.chain, &member.field));
                    next.value = member.layout;
                    if !member.place.is_null() {
                        next.line = member.place;
                    }
                    next.open(out);
                }
            }
            _ => out.push(self),
        }
    }

    /// Whether the number of keys in the address is not sure.
    fn loose(&self) -> bool {
        self.keys.iter().any(|key| !matches!(key.part, Part::Value(_)))
            || matches!(self.value.kind, Kind::Unknown { .. })
    }

    fn fit(&self, new: &Self) -> Findings {
        let mut out = keys(&self.keys, &new.keys);
        if self.places.iter().zip(&new.places).any(|(old, new)| !old && *new) {
            // Its length is a new cell.
            out.0.push((
                Fit::Changed,
                "it was a map and is a Vec now: its length is 0, so no old entry can be reached"
                    .into(),
            ));
        }
        out.0.extend(stored(&self.value, &new.value).0);
        out
    }

    /// All that the comparison knows about it, apart from its place in the source.
    pub(super) fn print(&self) -> String {
        // The title has the names.
        let Self { chain, title, names: _, keys, places, value, line: _ } = self;
        format!("{chain:?} {title} {keys:?} {places:?} {value:?}")
    }

    /// Whether this says all about how the value is stored.
    fn is_clear(&self) -> bool {
        let clear = |key: &KeyPart| match &key.part {
            Part::Value(_) => true,
            Part::Custom(code) => code.digest.is_some(),
            Part::Unknown { .. } => false,
        };
        self.keys.iter().all(clear) && self.value.is_clear()
    }

    fn json(&self) -> Value {
        json!({
            "name": self.title, "type": self.value.title(), "full_type": self.value.ty,
            "place": self.line,
        })
    }
}

/// One variable by its address.
#[derive(Debug, Default)]
struct Root {
    names: BTreeSet<String>,
    fields: Vec<String>,
    slots: Vec<Slot>,
}

fn roots(variables: &[Variable]) -> BTreeMap<String, Root> {
    let mut out: BTreeMap<String, Root> = BTreeMap::new();
    for variable in variables {
        let root = out.entry(variable.address.clone()).or_default();
        root.names.insert(variable.name.clone());
        root.fields.push(variable.field.clone());
        root.slots.extend(Slot::all(variable));
    }
    out
}

fn by_chain(slots: &[Slot]) -> BTreeMap<&[String], Vec<&Slot>> {
    let mut out: BTreeMap<&[String], Vec<&Slot>> = BTreeMap::new();
    for slot in slots {
        out.entry(&slot.chain).or_default().push(slot);
    }
    out
}

/// A row of the report, and what its answer rests on.
pub(super) struct Row {
    pub(super) value: Value,
    /// The storage of both versions here, apart from places in the source.
    pub(super) about: String,
    /// Whether `about` says all. If not, only the two classes do.
    pub(super) clear: bool,
}

fn row(result: &str, old: &[&Slot], new: &[&Slot], why: &[(Fit, String)]) -> Row {
    let slots = |list: &[&Slot]| list.iter().map(|slot| slot.json()).collect::<Vec<_>>();
    let print =
        |list: &[&Slot]| list.iter().map(|slot| slot.print()).collect::<Vec<_>>().join(" and ");
    let first = new.first().or(old.first());
    let why = why.iter().map(|(fit, text)| json!({ "result": fit.word(), "text": text }));
    let value = json!({
        "name": first.map(|slot| &slot.title), "result": result,
        "address": first.map(|slot| &slot.chain[0]),
        "old": slots(old), "new": slots(new), "reasons": why.collect::<Vec<_>>(),
    });
    let clear = old.iter().chain(new).all(|slot| slot.is_clear());
    Row { value, about: print(old) + " is now " + &print(new), clear }
}

/// Several variables of one version at one address.
fn shared(old: &[&Slot], new: &[&Slot]) -> Row {
    let names =
        |list: &[&Slot]| -> BTreeSet<String> { list.iter().map(|s| s.title.clone()).collect() };
    let all = names(new).union(&names(old)).cloned().collect::<Vec<_>>().join(" and ");
    let pairs = old.iter().flat_map(|a| new.iter().map(|b| a.fit(b).fit()));
    let worst = pairs.max().unwrap_or(Fit::Same);
    if worst == Fit::Same && old.len() == new.len() && names(old) == names(new) {
        let why = format!("{all} have one address, in both versions");
        return row("same", old, new, &[(Fit::Same, why)]);
    }
    let why = format!("{all} have one address. The command cannot tell whose value it is");
    row("unknown", old, new, &[(Fit::Unknown, why)])
}

/// A value that no variable of the old version has. It is in cells that nobody has written, or so it seems.
fn fresh(slot: &Slot, old: &[Slot]) -> Row {
    let found = |fit: Fit, why: String| row(fit.word(), &[], &[slot], &[(fit, why)]);
    let shared: BTreeSet<&str> =
        old.iter().filter(|one| clash(slot, one)).map(|one| one.title.as_str()).collect();
    if !shared.is_empty() {
        let names = shared.into_iter().collect::<Vec<_>>().join(" and ");
        let why = format!(
            "the old version has {names} at its address, so it can read as something else than 0"
        );
        return found(Fit::Unknown, why);
    }
    let hidden = slot.keys.iter().find_map(|key| match &key.part {
        Part::Unknown { reason } => Some(reason),
        _ => None,
    });
    if let (Some(reason), _) | (None, Kind::Unknown { reason }) = (hidden, &slot.value.kind) {
        return found(Fit::Unknown, reason.clone());
    }
    if slot.value.is_too_long() {
        let why = "it is new, and can have more than 256 cells. The code for such a value fails";
        return found(Fit::Changed, why.into());
    }
    match (slot.keys.is_empty(), slot.value.reads_empty()) {
        (true, Some(false)) => found(
            Fit::Changed,
            "it is new, and its type cannot be read from an empty cell. So a read fails until something writes it".into(),
        ),
        (true, None) => found(
            Fit::Unknown,
            "it is new, and it is not known how its type reads an empty cell".into(),
        ),
        // The contract has to write an entry first, also if somebody deploys it without an upgrade.
        (false, Some(false)) => row(
            "new",
            &[],
            &[slot],
            &[(Fit::Same, "a read of an entry that nobody wrote fails, because its type cannot be read from an empty cell".into())],
        ),
        _ => row("new", &[], &[slot], &[]),
    }
}

/// Compare the variables of one address.
fn root(old: &Root, new: &Root, names: [&Names; 2], out: &mut Vec<Row>) {
    let (olds, news) = (by_chain(&old.slots), by_chain(&new.slots));
    let mut left: (Vec<&Slot>, Vec<&Slot>) = (vec![], vec![]);
    for chain in olds.keys().chain(news.keys()).collect::<BTreeSet<_>>() {
        match (olds.get(chain).map(Vec::as_slice), news.get(chain).map(Vec::as_slice)) {
            (Some([a]), Some([b])) => {
                let mut found = a.fit(b);
                found.0.extend(exchanged(&a.names, &b.names, names));
                let mut value = row(found.fit().word(), &[a], &[b], &found.0);
                if a.title != b.title {
                    value.value["moved"] = json!({ "old": a.title, "new": b.title });
                }
                out.push(value);
            }
            (Some(a), Some(b)) => out.push(shared(a, b)),
            (Some(a), None) => left.0.extend(a),
            (None, Some(b)) => left.1.extend(b),
            (None, None) => {}
        }
    }
    match left {
        (a, b) if !a.is_empty() && !b.is_empty() => {
            let loose = a.iter().chain(&b).any(|slot| slot.loose());
            let fit = if loose { Fit::Unknown } else { Fit::Changed };
            let why = "other keys or members lead to its values now";
            out.push(row(fit.word(), &a, &b, &[(fit, why.into())]));
        }
        (a, b) => {
            out.extend(a.iter().map(|slot| row("removed", &[slot], &[], &[])));
            out.extend(b.iter().map(|slot| fresh(slot, &old.slots)));
        }
    }
}

/// Whether a variable that is gone can be this new one.
fn alike(old: &Root, new: &Root) -> bool {
    let tail = |slot: &Slot| slot.chain[1..].to_vec();
    old.slots.len() == new.slots.len()
        && old
            .slots
            .iter()
            .zip(&new.slots)
            .all(|(a, b)| tail(a) == tail(b) && a.fit(b).fit() <= Fit::Compatible)
}

/// How much two names have in common: the number of common pairs of letters.
fn likeness(a: &str, b: &str) -> usize {
    let pairs = |text: &str| -> BTreeSet<Vec<char>> {
        text.to_lowercase().chars().collect::<Vec<_>>().windows(2).map(<[char]>::to_vec).collect()
    };
    pairs(a).intersection(&pairs(b)).count()
}

/// All rows, in the order of the names.
pub(super) fn compare(old: &[Variable], new: &[Variable]) -> Vec<Row> {
    let (olds, news) = (roots(old), roots(new));
    let names = [&olds, &news]
        .map(|side| Names::new(side.values().flat_map(|root| &root.slots).flat_map(|s| &s.names)));
    let names = names.each_ref();
    let mut rows = vec![];
    let nothing = Root::default();
    for address in olds.keys().chain(news.keys()).collect::<BTreeSet<_>>() {
        let (a, b) = (olds.get(address), news.get(address));
        let start = rows.len();
        root(a.unwrap_or(&nothing), b.unwrap_or(&nothing), names, &mut rows);
        let names: BTreeSet<&String> = a.iter().chain(&b).flat_map(|root| &root.names).collect();
        let mut hints: Vec<(usize, &Root)> = vec![];
        if let (Some(a), None) = (a, b) {
            let own = names.first().map_or("", |name| name.as_str());
            let free = news.iter().filter(|(address, _)| !olds.contains_key(*address));
            hints = free
                .filter(|(_, root)| alike(a, root))
                .map(|(_, root)| {
                    (root.names.iter().map(|n| likeness(own, n)).max().unwrap_or(0), root)
                })
                .collect();
            hints.sort_by_key(|(like, _)| usize::MAX - like);
        }
        let hints: Vec<&String> =
            hints.iter().take(3).filter_map(|(_, root)| root.fields.first()).collect();
        for Row { value: row, .. } in &mut rows[start..] {
            row["variable"] = json!(names);
            if row["result"] == "removed" {
                row["possible_new_names"] = json!(hints);
            }
        }
    }
    rows.sort_by_key(|row| row.value["name"].as_str().unwrap_or_default().to_owned());
    rows
}
