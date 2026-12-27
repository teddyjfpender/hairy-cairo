//! Storage addresses and other values in words.
//!
//! An address is a hash of the name of a variable, and for an entry of a map a hash of that and of the key. The
//! analysis keeps how an address was made, so the root and the keys can be read off.

use std::collections::BTreeSet;
use std::fmt::Write;

use num_bigint::BigUint;
use serde_json::{Value, json};

use super::value::{Fact, Relation, Sources, Term, Test, Val};
use crate::words::Words;

/// The number that the core library hashes into the addresses of a stored text: `ByteArray`.
const TEXT: &[u8] = b"ByteArray";

/// A longer key is shown by what it was made of. The field `keys` has all of it.
const KEY: usize = 80;

/// The felt cells of a value in storage.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Cells {
    These(BTreeSet<u32>),
    /// Any of them.
    Any,
}

/// A variable in storage, or an entry of a map.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Place {
    /// The address of the variable. Without it, the address was computed from other values and can be any.
    pub(super) root: Option<BigUint>,
    pub(super) keys: Vec<Val>,
    pub(super) cells: Cells,
    /// The same without the parts of a text, which are at other addresses.
    pub(super) own: Cells,
    /// Whether this is about a text of any length. The core library puts its parts at addresses of their own, which
    /// are Poseidon hashes of the address of the variable.
    pub(super) text: bool,
    /// The address as the analysis knows it.
    pub(super) at: Val,
}

fn cell(n: u32) -> Cells {
    Cells::These(BTreeSet::from([n]))
}

fn small(v: &Val) -> Option<u32> {
    match v {
        Val::Num(n) => u32::try_from(&**n).ok().filter(|n| *n < 256),
        _ => None,
    }
}

impl Place {
    /// All places that an address can be.
    pub(super) fn all(at: &Val, words: &Words) -> Vec<Self> {
        let mut out: Vec<Val> = vec![];
        for at in at.choices() {
            match at {
                Val::Term(term) => match &**term {
                    Term::Offset(base, by) if matches!(base, Val::OneOf(_)) => {
                        let one = |base: &Val| Val::term(Term::Offset(base.clone(), by.clone()));
                        out.extend(base.choices().iter().map(one));
                    }
                    _ => out.push(at.clone()),
                },
                at => out.push(at.clone()),
            }
        }
        out.iter().map(|at| Self::one(at, words)).collect()
    }

    fn one(at: &Val, words: &Words) -> Self {
        Self::known(at, words).unwrap_or_else(|| Self {
            root: None,
            keys: vec![],
            cells: Cells::Any,
            own: Cells::Any,
            text: false,
            at: at.clone(),
        })
    }

    fn known(at: &Val, words: &Words) -> Option<Self> {
        let place = |place: Self| Some(Self { at: at.clone(), ..place });
        match at {
            Val::Num(n) => {
                let offset = words.variable(n).map_or(0, |(_, offset)| offset);
                let root = Some(&**n - offset);
                let cells = cell(offset);
                let own = cells.clone();
                place(Self { root, keys: vec![], cells, own, text: false, at: at.clone() })
            }
            Val::Term(term) => match &**term {
                Term::Hash(map, key) => {
                    let mut out = Self::known(map, words)?;
                    if out.cells != cell(0) || out.text {
                        // A hash of something inside of a value. No variable has such an address.
                        out.keys.push(map.clone());
                    }
                    out.keys.push(key.clone());
                    place(Self { cells: cell(0), own: cell(0), ..out })
                }
                Term::Offset(base, by) => {
                    let mut out = Self::known(base, words)?;
                    out.cells = match (out.cells, small(by)) {
                        (Cells::These(all), Some(by)) => {
                            Cells::These(all.into_iter().map(|n| n + by).collect())
                        }
                        _ => Cells::Any,
                    };
                    if !out.text {
                        out.own = out.cells.clone();
                    }
                    place(out)
                }
                Term::Sponge(0, [base, _, Val::Num(mark)]) if mark.to_bytes_be() == TEXT => {
                    let out = Self::known(base, words)?;
                    let own = Cells::These(BTreeSet::new());
                    place(Self { cells: Cells::Any, own, text: true, ..out })
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether this stands for the other one too, apart from the cells.
    pub(super) fn covers(&self, other: &Self) -> bool {
        match (&self.root, &other.root) {
            (Some(a), Some(b)) => {
                a == b
                    && self.keys.len() == other.keys.len()
                    && self.keys.iter().zip(&other.keys).all(|(a, b)| a.covers(b))
            }
            (None, None) => self.at.covers(&other.at),
            _ => false,
        }
    }

    /// Whether the two can be the same cell. Different names and keys have different hashes.
    pub(super) fn meets(&self, other: &Self) -> bool {
        let (Some(a), Some(b)) = (&self.root, &other.root) else { return true };
        let apart = |(a, b): (&Val, &Val)| matches!((a, b), (Val::Num(a), Val::Num(b)) if a != b);
        let cells = match (&self.cells, &other.cells) {
            (Cells::These(a), Cells::These(b)) => !a.is_disjoint(b),
            _ => true,
        };
        a == b
            && cells
            && self.keys.len() == other.keys.len()
            && !self.keys.iter().zip(&other.keys).any(apart)
    }

    /// Makes this stand for the cells of another place of the same variable too.
    pub(super) fn add(&mut self, other: &Self) {
        self.text |= other.text;
        for (cells, more) in [(&mut self.cells, &other.cells), (&mut self.own, &other.own)] {
            match (cells, more) {
                (Cells::These(all), Cells::These(more)) => all.extend(more),
                (cells, _) => *cells = Cells::Any,
            }
        }
    }
}

/// Words for values. The arguments and the kind belong to an entry point.
pub(super) struct Speech<'a> {
    pub(super) words: &'a Words,
    /// The names of the arguments by their position in the call data, as far as the ABI fixes it.
    pub(super) arguments: Vec<String>,
}

/// A number, and the text that it holds if it looks like a short string.
pub(super) fn number(n: &BigUint) -> String {
    match text(n) {
        Some(text) => format!("'{text}'"),
        _ if n.bits() > 64 => format!("{n:#x}"),
        _ => n.to_string(),
    }
}

/// The short string that a number holds.
pub(super) fn text(n: &BigUint) -> Option<String> {
    let bytes = n.to_bytes_be();
    let readable = bytes.len() >= 3 && bytes.iter().all(|b| *b == b' ' || b.is_ascii_graphic());
    String::from_utf8(bytes).ok().filter(|_| readable)
}

impl Speech<'_> {
    /// The name of a place, with its keys.
    pub(super) fn place(&self, place: &Place) -> String {
        let Some(root) = &place.root else { return self.value(&place.at) };
        let mut out = match self.words.variable(root) {
            Some((name, 0)) => name.to_owned(),
            Some((name, offset)) => format!("{name}+{offset}"),
            None => format!("slot {root:#x}"),
        };
        let mut keys = &place.keys[..];
        while let [key, rest @ ..] = keys {
            if let Some((name, count)) = self.whole(keys) {
                let _ = write!(out, "[{name}]");
                keys = &keys[count..];
                continue;
            }
            match key {
                // A member of a storage node. The compiler hashes its name like a key.
                Val::Num(n) if self.words.word(n).is_some() => {
                    let word = self.words.word(n).unwrap_or_default();
                    // The names of roles and other constants are keys.
                    let constant = !word.contains(|c: char| c.is_ascii_lowercase());
                    let _ = if constant { write!(out, "[{word}]") } else { write!(out, ".{word}") };
                }
                key => {
                    let text = self.value(key);
                    let short = if text.len() > KEY { mixed(key.sources()) } else { text };
                    let _ = write!(out, "[{short}]");
                }
            }
            keys = rest;
        }
        out
    }

    /// The argument whose members are the first of these keys, all of them and in their order.
    fn whole(&self, keys: &[Val]) -> Option<(&str, usize)> {
        let position = |v: &Val| match v {
            Val::Term(term) => match **term {
                Term::Argument(at) => Some(at),
                _ => None,
            },
            _ => None,
        };
        let first = position(keys.first()?)?;
        let (name, _) = self.arguments.get(first)?.split_once('.')?;
        let inside = |label: &String| label.split_once('.').is_some_and(|(head, _)| head == name);
        if first > 0 && inside(&self.arguments[first - 1]) {
            return None;
        }
        let count = self.arguments[first..].iter().take_while(|label| inside(label)).count();
        let all = (0..count).all(|at| keys.get(at).and_then(position) == Some(first + at));
        all.then_some((name, count))
    }

    /// A number that can be the hash of a name.
    pub(super) fn named(&self, v: &Val) -> String {
        match v {
            Val::Num(n) => {
                self.words.word(n).map_or_else(|| format!("{:#x}", **n), ToOwned::to_owned)
            }
            v => self.value(v),
        }
    }

    pub(super) fn value(&self, v: &Val) -> String {
        self.at_depth(v, 0)
    }

    fn at_depth(&self, v: &Val, depth: usize) -> String {
        let inner = |v: &Val| self.at_depth(v, depth + 1);
        let list = |vs: &[Val]| vs.iter().map(inner).collect::<Vec<_>>().join(", ");
        if depth > 5 {
            return "..".into();
        }
        match v {
            Val::Mix(sources) => mixed(*sources),
            Val::System => "the system pointer".into(),
            Val::Num(n) => match self.words.word(n) {
                Some(word) => format!("selector!(\"{word}\")"),
                None => number(n),
            },
            Val::OneOf(vs) => vs.iter().map(inner).collect::<Vec<_>>().join(" or "),
            Val::Struct(vs) => match &**vs {
                [one] => inner(one),
                vs => format!("({})", list(vs)),
            },
            Val::Enum(cases) => {
                let one = |(index, _): (&usize, _)| format!("variant {index}");
                cases.iter().map(one).collect::<Vec<_>>().join(" or ")
            }
            Val::Array(array) => {
                let more = if array.rest.is_some() { ", .." } else { "" };
                format!("[{}{more}]", list(&array.items))
            }
            Val::Term(term) => match &**term {
                Term::Argument(at) => self
                    .arguments
                    .get(*at)
                    .cloned()
                    .unwrap_or_else(|| format!("argument felt {at}")),
                Term::ArgumentsFrom(_) => mixed(Sources::ARGUMENTS),
                Term::Raised => "the error of a called function".into(),
                Term::Field("contract") => "this contract".into(),
                Term::Field(name) => name.replace('_', " "),
                Term::Stored(at) => {
                    let places = Place::all(at, self.words);
                    let names = places.iter().map(|place| match place.root {
                        Some(_) => format!("self.{}", self.place(place)),
                        None => mixed(at.sources().with(Sources::STORAGE)),
                    });
                    names.collect::<BTreeSet<_>>().into_iter().collect::<Vec<_>>().join(" or ")
                }
                Term::Failure(kind) => format!("the error of {kind}"),
                Term::From(v) => format!("a value from {}", inner(v)),
                Term::Hash(a, b) => match Place::known(v, self.words) {
                    Some(place) => self.place(&place),
                    None => format!("pedersen({}, {})", inner(a), inner(b)),
                },
                Term::Sponge(_, vs) => format!("poseidon({})", list(vs)),
                Term::Offset(a, b) => format!("{} + {}", inner(a), inner(b)),
                Term::Minus(a, b) => format!("{} - {}", inner(a), inner(b)),
            },
        }
    }

    fn test(&self, test: &Test) -> String {
        // How such a value was computed is not known, so neither is what the number says about it.
        if let (Val::Term(term), Val::Num(_)) | (Val::Num(_), Val::Term(term)) =
            (&test.left, &test.right)
            && let Term::From(of) = &**term
        {
            return format!("{} passes a check", self.value(of));
        }
        let relation = match test.relation {
            Relation::Equal => "==",
            Relation::Differ => "!=",
            Relation::Below => "<",
            Relation::AtLeast => ">=",
        };
        // The caller comes first, as in most sources.
        let first = |v: &Val| matches!(v, Val::Term(term) if matches!(**term, Term::Field(_)));
        let turned = matches!(test.relation, Relation::Equal | Relation::Differ)
            && first(&test.right)
            && !first(&test.left);
        let (a, b) = if turned { (&test.right, &test.left) } else { (&test.left, &test.right) };
        format!("{} {relation} {}", self.value(a), self.value(b))
    }

    /// The tests of a fact, of which at least one holds.
    pub(super) fn fact(&self, fact: &Fact) -> BTreeSet<String> {
        fact.iter().map(|test| self.test(test)).collect()
    }
}

/// An unknown value in the form `<caller, storage>`: it can be any, and it was computed from these.
fn mixed(sources: Sources) -> String {
    match &sources.words()[..] {
        [] => "<unknown>".into(),
        words => format!("<{}>", words.join(", ")),
    }
}

/// The names of the arguments of an entry point by their position in the call data. The list ends at
/// the first one whose length depends on its value.
pub(super) fn arguments(abi: &Value, kind: &str, name: &str) -> Vec<String> {
    let items = abi.as_array().into_iter().flatten();
    let nested = items.clone().flat_map(|item| item["items"].as_array().into_iter().flatten());
    let wanted = match kind {
        "external" => "function",
        kind => kind,
    };
    let found = items.chain(nested).find(|item| item["type"] == wanted && item["name"] == name);
    let mut out = vec![];
    for input in found.and_then(|item| item["inputs"].as_array()).into_iter().flatten() {
        let (Some(name), Some(of)) = (input["name"].as_str(), input["type"].as_str()) else {
            break;
        };
        let Some(cells) = cells(abi, name, of, 0) else { break };
        out.extend(cells);
    }
    out
}

/// The names of the cells of a type with a fixed length.
fn cells(abi: &Value, name: &str, of: &str, depth: usize) -> Option<Vec<String>> {
    const ONE: [&str; 9] = [
        "core::felt252",
        "core::bool",
        "core::starknet::contract_address::ContractAddress",
        "core::starknet::class_hash::ClassHash",
        "core::starknet::storage_access::StorageAddress",
        "core::starknet::eth_address::EthAddress",
        "core::bytes_31::bytes31",
        "core::integer::u128",
        "core::integer::i128",
    ];
    if of == "core::integer::u256" {
        return Some(vec![format!("{name}.low"), format!("{name}.high")]);
    }
    let integer = of.strip_prefix("core::integer::").and_then(|rest| rest.get(1..));
    if ONE.contains(&of) || integer.is_some_and(|bits| bits.parse::<u32>().is_ok()) {
        return Some(vec![name.to_owned()]);
    }
    if of == "()" {
        return Some(vec![]);
    }
    let item =
        abi.as_array()?.iter().find(|item| item["type"] == "struct" && item["name"] == of)?;
    if depth > 8 || of.contains("::Span::<") || of.ends_with("::ByteArray") {
        return None;
    }
    let mut out = vec![];
    for member in item["members"].as_array()? {
        let path = format!("{name}.{}", member["name"].as_str()?);
        out.extend(cells(abi, &path, member["type"].as_str()?, depth + 1)?);
    }
    Some(out)
}

/// A place for the report.
pub(super) fn json(speech: &Speech<'_>, place: &Place) -> Value {
    let cells = |cells: &Cells| match cells {
        Cells::These(all) => json!(all),
        Cells::Any => Value::Null,
    };
    json!({
        "place": speech.place(place),
        "variable": place.root.as_ref().and_then(|root| speech.words.variable(root)).map(|v| v.0),
        "address": place.root.as_ref().map(|root| format!("{root:#x}")),
        "keys": place.keys.iter().map(|key| speech.value(key)).collect::<Vec<_>>(),
        "cells": cells(&place.cells),
        "own_cells": cells(&place.own),
        "text": place.text,
    })
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    fn words() -> Words {
        let abi = json!([{ "name": "shares" }, { "name": "owner" }, { "name": "limit" }]);
        Words::of([&abi], std::iter::empty(), &BTreeSet::new())
    }

    fn hash(name: &str) -> Val {
        let hash = crate::names::selector(name);
        Val::number(BigUint::parse_bytes(&hash.as_bytes()[2..], 16).expect("a hash"))
    }

    #[test]
    fn an_address_shows_its_variable_and_keys() {
        let words = words();
        let speech = Speech { words: &words, arguments: vec!["who".into()] };
        let entry = Val::term(Term::Hash(hash("shares"), Val::field("caller")));
        let second = Val::term(Term::Offset(entry.clone(), Val::number(1u8)));
        let place = Place::one(&second, &words);
        assert_eq!(speech.place(&place), "shares[caller]");
        assert_eq!(place.cells, cell(1));
        let member = Val::term(Term::Hash(entry, hash("limit")));
        assert_eq!(speech.place(&Place::one(&member, &words)), "shares[caller].limit");
        let argument = Val::term(Term::Argument(0));
        let free = Place::one(&argument, &words);
        assert!(free.root.is_none() && speech.place(&free) == "who");
        let any = Val::term(Term::Hash(hash("shares"), Val::Mix(Sources::ARGUMENTS)));
        let any = Place::one(&any, &words);
        assert_eq!(speech.place(&any), "shares[<arguments>]");
        let who = Place::one(&Val::term(Term::Hash(hash("shares"), argument)), &words);
        assert!(any.covers(&who) && !who.covers(&any) && !any.covers(&place));
    }

    #[test]
    fn arguments_have_names_until_one_has_no_fixed_length() {
        let input = |name: &str, of: &str| json!({ "name": name, "type": of });
        let abi = json!([
            { "type": "struct", "name": "a::P", "members": [input("x", "core::integer::u64"), input("y", "core::felt252")] },
            { "type": "interface", "name": "I", "items": [{ "type": "function", "name": "f", "inputs": [
                input("p", "a::P"), input("n", "core::integer::u256"), input("list", "core::array::Array::<core::felt252>"),
                input("late", "core::felt252")] }] }]);
        assert_eq!(arguments(&abi, "external", "f"), ["p.x", "p.y", "n.low", "n.high"]);
        assert!(arguments(&abi, "constructor", "f").is_empty());
    }
}
