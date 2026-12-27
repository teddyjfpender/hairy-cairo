//! What the classes of two versions add to the comparison of their sources: entry points, the way to the next
//! upgrade, addresses that no variable has, and variables that only a constructor sets.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result};
use num_bigint::BigUint;
use serde_json::{Value, json};

use super::layout::Variable;
use super::side::Contract;
use super::space::{Access, Owner, Space, felt};
use super::{code, finding};
use crate::diff;
use crate::diff::class::Class as Program;
use crate::facts;
use crate::report::Basis;

/// By kind, kind of entry point and selector: the name and the reasons.
type Hidden = BTreeMap<(&'static str, String, String), (String, BTreeSet<String>)>;
type Found<'a> = (&'a Contract, &'a [Variable]);

fn list(value: &Value) -> impl Iterator<Item = &Value> {
    value.as_array().into_iter().flatten()
}

fn text(value: &Value) -> &str {
    value.as_str().unwrap_or_default()
}

/// The names of the variables of one version by their addresses, for the text of the report.
struct Words(BTreeMap<BigUint, (String, Option<u32>)>);

impl Words {
    fn new(variables: &[Variable]) -> Self {
        let mut out = BTreeMap::new();
        for variable in variables {
            let Some(address) = felt(&variable.address) else { continue };
            let size = variable.layout.cells().and_then(|cells| cells.known());
            let first = out.entry(address).or_insert_with(|| (variable.field.clone(), size));
            // With two variables at one address, the larger one.
            first.1 = first.1.and_then(|one| Some(one.max(size?)));
        }
        Self(out)
    }

    /// The variable that has a cell, its size and the place of the cell in it.
    fn find(&self, address: &str) -> Option<(&str, Option<u32>, u64)> {
        let address = felt(address)?;
        let (start, (name, size)) = self.0.range(..=&address).next_back()?;
        // A value has at most 256 cells after its address.
        let at = u64::try_from(address - start).ok().filter(|at| *at < 256)?;
        (at == 0 || size.is_none_or(|size| at < size.into())).then_some((name, *size, at))
    }

    /// Put the names of variables in the place of their addresses.
    fn named(&self, text: &str) -> String {
        let mut parts = text.split("slot 0x");
        let mut out = parts.next().unwrap_or_default().to_owned();
        for part in parts {
            let end = part.find(|c: char| !c.is_ascii_hexdigit()).unwrap_or(part.len());
            let address = format!("0x{}", &part[..end]);
            match self.find(&address) {
                Some((name, _, at)) => {
                    out += name;
                    if at > 0 {
                        out = out + "+" + &at.to_string();
                    }
                }
                None => out = out + "slot " + &address,
            }
            out += &part[end..];
        }
        out
    }
}

/// The class of one version with all that its entry points can do.
struct Class {
    abi: Value,
    effects: Value,
    program: Program,
    words: Words,
    space: Space,
}

/// The alternatives of a condition.
fn tests(condition: &Value) -> Vec<String> {
    const RELATIONS: [&str; 5] = [" == ", " != ", " passes a check", " < ", " >= "];
    let mut tests: Vec<String> = vec![];
    for part in text(&condition["text"]).split(" or ") {
        // A value in a test can have alternatives too.
        match tests.last_mut() {
            Some(last) if !RELATIONS.iter().any(|word| part.contains(word)) => {
                *last = format!("{last} or {part}");
            }
            _ => tests.push(part.to_owned()),
        }
    }
    tests
}

/// Whether this is a value in storage and nothing that is computed from one. Its keys can be anything.
fn is_place(side: &str) -> bool {
    let mut depth = 0;
    let outside = side.chars().filter(|c| {
        depth += i32::from(*c == '[');
        let out = depth == 0;
        depth -= i32::from(*c == ']');
        out
    });
    // An address without a known name is `slot 0x..`.
    let outside: String = outside.collect();
    let name = outside.strip_prefix("self.").map(|name| name.strip_prefix("slot ").unwrap_or(name));
    name.is_some_and(|name| !name.contains(' '))
}

/// Whether a test has this place in storage, and not only one whose name starts in the same way.
fn names(test: &str, place: &str) -> bool {
    let place = format!("self.{place}");
    let ends = |c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '['));
    test.match_indices(&place)
        .any(|(at, _)| test[at + place.len()..].chars().next().is_none_or(ends))
}

/// Whether a condition on the caller lets only some callers through. Each alternative in it has to do so.
///
/// `hc facts` names a condition with the caller in it. Here it has to compare with something that the contract has: its
/// storage, a constant or itself. `caller != 0` holds for everybody, and a caller can choose an argument. A list of
/// callers that are not allowed lets everybody else through: `self.bans[caller] == 0`, or `caller != self.banned`.
fn restricts(condition: &Value) -> bool {
    // The entry point can have written the value with which it compares.
    if condition["caller"] != true || condition["own_write"] == true {
        return false;
    }
    let tests = tests(condition);
    let stored = |side: &str| side.contains("self.") || side.contains("storage");
    let constant = |side: &str| {
        side.starts_with(|c: char| c.is_ascii_digit() || c == '\'')
            || side.starts_with("selector!(")
            || side == "this contract"
    };
    let one = |test: &String| match (test.split_once(" == "), test.split_once(" != ")) {
        (Some((a, b)), _) => {
            let known = |side: &str| stored(side) || constant(side);
            let caller = |side: &str| {
                let mixed = side.starts_with('<') && !side.contains("arguments");
                ["caller", "account"].contains(&side) || mixed
            };
            // A value that nobody wrote is 0, so then a comparison with 0 holds.
            let empty = |a: &str, b: &str| a == "0" && stored(b);
            [a, b].into_iter().all(|side| known(side) || caller(side))
                && [a, b].into_iter().any(known)
                && !empty(a, b)
                && !empty(b, a)
        }
        (None, Some((a, b))) => {
            let place = |side: &str| side.split(" or ").all(is_place);
            let set = |a: &str, b: &str| a == "0" && (place(b) || b.starts_with('<') && stored(b));
            set(a, b) || set(b, a)
        }
        (None, None) => test.ends_with(" passes a check") && stored(test),
    };
    !tests.is_empty() && tests.iter().all(one)
}

/// The parts of an ABI that an item with this name leads to.
pub(crate) fn form(abi: &Value, name: &str) -> String {
    let items = || list(abi);
    let mut rest: Vec<&Value> =
        items().chain(items().flat_map(|item| list(&item["items"]))).collect();
    let quoted = format!("\"{name}\"");
    let mut out = quoted.clone();
    loop {
        let named = |item: &&Value| {
            out.contains(&format!("\"{}\"", text(&item["name"])))
                || item["type"] != "function" && out.contains(text(&item["name"]))
                // The name of an event is that of a variant in another event.
                || item["type"] == "event" && item.to_string().contains(&quoted)
        };
        let (found, others): (Vec<&Value>, Vec<&Value>) = rest.into_iter().partition(named);
        if found.is_empty() {
            return out;
        }
        for item in &found {
            out += &item.to_string();
        }
        rest = others;
    }
}

impl Class {
    fn read(contract: &Contract, variables: &[Variable]) -> Result<Option<Self>> {
        let Some(path) = contract.class() else { return Ok(None) };
        let class: Value = serde_json::from_slice(&std::fs::read(path)?)?;
        let effects =
            facts::effects(path).with_context(|| format!("the class of {}", contract.path))?;
        Ok(Some(Self {
            abi: class["abi"].clone(),
            effects,
            program: Program::read(path)?,
            words: Words::new(variables),
            space: Space::new(variables),
        }))
    }

    fn entries(&self) -> impl Iterator<Item = &Value> {
        list(&self.effects["entry_points"])
    }

    /// A fingerprint of the code of an entry point, for a finding that is about this code.
    fn code(&self, kind: &str, selector: &str) -> String {
        code::entry(&self.program, kind, selector).unwrap_or_else(|| "no code".into())
    }

    fn form(&self, name: &str) -> String {
        form(&self.abi, name)
    }

    /// Who can replace the class, with the checks of the caller.
    fn upgrades(&self) -> Vec<Value> {
        let words = &self.words;
        let mut out = vec![];
        for entry in self.entries().filter(|entry| entry["kind"] != "constructor") {
            let sites: Vec<&Value> = list(&entry["replaces_class"]).collect();
            if sites.is_empty() {
                continue;
            }
            let checks = |site: &&Value| -> BTreeSet<String> {
                let known = list(&site["conditions"]).filter(|c| restricts(c));
                known.map(|c| words.named(text(&c["text"]))).collect()
            };
            let open = sites.iter().any(|site| checks(site).is_empty());
            let all: BTreeSet<String> = sites.iter().flat_map(checks).collect();
            out.push(json!({
                "entry_point": entry["name"], "kind": entry["kind"], "selector": entry["selector"],
                "checks": all, "open": open,
            }));
        }
        out
    }

    /// The new variables without which nobody passes the checks of the caller in an entry point that replaces the class.
    /// They are 0 after the upgrade.
    fn locks(&self, old: &Self, kind: &Value, selector: &Value) -> BTreeSet<String> {
        let grown = self.space.grown(&old.space);
        let mut entries =
            self.entries().filter(|e| e["kind"] == *kind && e["selector"] == *selector);
        let Some(entry) = entries.next() else { return BTreeSet::new() };
        // By the words that a condition has for this place.
        let mut read: BTreeMap<&str, &str> = BTreeMap::new();
        for place in list(&entry["reads"]) {
            let Some(access) = Access::read(place) else { continue };
            let found = grown.iter().find(|one| one.is_new() && one.meets(&access));
            read.extend(found.map(|one| (text(&place["place"]), one.slot.title.as_str())));
        }
        let new = |test: &String| {
            let vague = test.contains('<') && test.contains("storage") && !read.is_empty();
            vague || read.keys().any(|place| names(test, place))
        };
        let locked = |site: &Value| {
            let mut known = list(&site["conditions"]).filter(|c| restricts(c));
            known.any(|c| tests(c).iter().all(new))
        };
        let all = list(&entry["replaces_class"]).all(locked);
        read.into_values().filter(|_| all).map(str::to_owned).collect()
    }

    /// What each entry point does that the storage struct does not show, by kind, entry point and selector. For the
    /// `latest` version also each use of a value whose size nobody knows. What only the old one did with its cells
    /// matters when the new one reads them.
    fn hidden(&self, latest: bool) -> Hidden {
        let words = &self.words;
        let mut out = Hidden::new();
        for entry in self.entries() {
            let mut add = |kind, why| {
                let key =
                    (kind, text(&entry["kind"]).to_owned(), text(&entry["selector"]).to_owned());
                let new = || (text(&entry["name"]).to_owned(), BTreeSet::new());
                out.entry(key).or_insert_with(new).1.insert(why);
            };
            for row in list(&entry["unknown"]) {
                let kind = if row["computed_address"] == true { "address" } else { "code" };
                add(kind, words.named(text(&row["text"])));
            }
            for place in ["reads", "writes"].iter().flat_map(|key| list(&entry[*key])) {
                // An address that it computes is in the list of what is unknown.
                let Some(access) = Access::read(place) else { continue };
                let shown = words.named(text(&place["place"]));
                match self.space.owner(&access) {
                    Owner::Variable => {}
                    Owner::Nobody => add("address", format!("uses {shown}, which no variable has")),
                    Owner::Somewhere => {
                        add("address", format!("uses a cell of {shown} that it computes"));
                    }
                    Owner::Unsized if !latest => {}
                    Owner::Unsized => add(
                        "address",
                        format!(
                            "uses {shown}, and only code of its type knows how many cells it has"
                        ),
                    ),
                    Owner::Beyond(cell, size) => add(
                        "address",
                        format!("uses cell {cell} of {shown}, which has only {size}"),
                    ),
                }
            }
        }
        out
    }
}

/// What a finding about the code of an entry point rests on: this code, and the variables of both versions.
fn about(old: &Class, new: &Class, kind: &str, selector: &str) -> String {
    let code = [old, new].map(|class| class.code(kind, selector) + &class.space.print());
    format!("{kind} {selector} {}", code.join(" is now "))
}

/// Findings about cells that are new for the variables, and that the old class can have written without a variable. An
/// entry point that did not change is no excuse here, because its old writes are still there.
fn earlier(
    old: &Class,
    new: &Class,
    rows: &[Value],
    equal: &BTreeSet<(String, String)>,
    findings: &mut Vec<Value>,
) {
    let cells = new.space.grown(&old.space);
    // Also a variable with a finding. Somebody can accept that one, and it does not say this.
    let grown: BTreeSet<&str> = rows
        .iter()
        .filter(|row| !matches!(text(&row["result"]), "same" | "removed"))
        .map(|row| text(&row["name"]))
        .collect();
    if grown.is_empty() {
        return;
    }
    let names = grown.iter().copied().collect::<Vec<_>>().join(", ");
    let inside: BTreeSet<&str> =
        cells.iter().filter(|one| one.is_inside()).map(|one| one.slot.title.as_str()).collect();
    let inside = inside.into_iter().collect::<Vec<_>>().join(", ");
    for entry in old.entries() {
        let name = text(&entry["name"]);
        let about = || about(old, new, text(&entry["kind"]), text(&entry["selector"]));
        let mut hits = BTreeSet::new();
        let mut computed = false;
        let mut constant = false;
        for place in list(&entry["writes"]) {
            let Some(access) = Access::read(place) else {
                computed = true;
                continue;
            };
            // Somebody can have computed the hash of a variable and a key before, so it looks like any other number.
            constant |= !old.space.is_near(&access.root) && !new.space.is_near(&access.root);
            let found = cells.iter().filter(|one| one.meets(&access));
            hits.extend(found.map(|one| (one.slot.title.as_str(), one.is_new())));
        }
        for (variable, new) in hits {
            let why = if new {
                format!(
                    "the old version writes at the address of {variable} without a variable, so it does not read as 0"
                )
            } else {
                format!(
                    "the old version writes at new cells of {variable} without a variable, so they do not read as 0"
                )
            };
            findings.push(finding("address", name, "unknown", &why, &about()));
        }
        // For another entry point there is a line already.
        if !equal.contains(&(text(&entry["kind"]).to_owned(), text(&entry["selector"]).to_owned()))
        {
            continue;
        }
        let foreign = list(&entry["unknown"]).any(|row| row["computed_address"] != true);
        let constant = constant && !inside.is_empty();
        let all = [
            (computed, "address", "writes at an address that it computes", &names),
            (constant, "address", "writes at a constant address that no variable has", &inside),
            (foreign, "code", "runs code that this command does not know", &names),
        ];
        for (_, kind, what, names) in all.into_iter().filter(|(found, ..)| *found) {
            let why = format!("the old version {what}. Did it write where {names} is now?");
            findings.push(finding(kind, name, "unknown", &why, &about()));
        }
    }
}

/// Findings about storage that the variables do not show. An entry point that reaches the same code in both versions
/// uses it in the same way as before.
fn hidden(
    one: &Class,
    two: &Class,
    equal: &BTreeSet<(String, String)>,
    rows: &[Value],
    findings: &mut Vec<Value>,
) {
    earlier(one, two, rows, equal, findings);
    let about = |key: &(&str, String, String)| about(one, two, &key.1, &key.2);
    let same = |key: &(&str, String, String)| equal.contains(&(key.1.clone(), key.2.clone()));
    let (mut before, after) = (one.hidden(false), two.hidden(true));
    // An upgrade runs no constructor, so only what the old one did counts.
    for (key, (name, whys)) in after.into_iter().filter(|(key, _)| key.1 != "constructor") {
        let old = before.remove(&key);
        if same(&key) {
            continue;
        }
        let side = if old.is_some_and(|(_, old)| old == whys) {
            "both versions"
        } else {
            "the new version"
        };
        let whys = whys.into_iter().collect::<Vec<_>>().join("; ");
        findings.push(finding(key.0, &name, "unknown", &format!("{side}: {whys}"), &about(&key)));
    }
    for (key, (name, whys)) in before.into_iter().filter(|(key, _)| !same(key)) {
        let whys = whys.into_iter().collect::<Vec<_>>().join("; ");
        let why = format!("the old version: {whys}");
        findings.push(finding(key.0, &name, "unknown", &why, &about(&key)));
    }
}

/// Findings about the entry points and the ABI.
fn entry_points(old: &Class, new: &Class, findings: &mut Vec<Value>) -> Value {
    let keys = |class: &Class| -> BTreeMap<(String, String), String> {
        let rows = class.entries().filter(|entry| entry["kind"] != "constructor");
        rows.map(|e| {
            ((text(&e["kind"]).into(), text(&e["selector"]).into()), text(&e["name"]).into())
        })
        .collect()
    };
    let (olds, news) = (keys(old), keys(new));
    let abi = diff::abis(&old.abi, &new.abi, &BTreeSet::new(), None);
    let change = |what: &str| -> Vec<&Value> {
        list(&abi["changes"]).filter(|row| row["what"] == what && row["item"] != "event").collect()
    };
    let signature = |row: &Value, side: &str| {
        let full = text(&row[side]);
        full.replacen(text(&row["name"]), "", 1)
    };
    let added = change("added");
    let gone = change("removed");
    for (key, name) in olds.iter().filter(|(key, _)| !news.contains_key(*key)) {
        let row = gone.iter().find(|row| row["name"] == **name);
        let other = row.and_then(|row| {
            let same = added.iter().filter(|new| signature(new, "new") == signature(row, "old"));
            let same: Vec<&&Value> = same.collect();
            if let [one] = same[..] { one["name"].as_str() } else { None }
        });
        let mut why = if key.0 == "l1_handler" {
            "messages from L1 to it fail from now on, also those on their way".to_owned()
        } else {
            "calls to it fail from now on".to_owned()
        };
        if let Some(other) = other {
            why = format!("{why}. {other} has the same form, and another selector");
        }
        findings.push(finding(
            "entry",
            name,
            "removed",
            &why,
            &format!("{key:?} {}", old.form(name)),
        ));
    }
    for row in list(&abi["changes"]) {
        let (effect, item) = (text(&row["effect"]), text(&row["item"]));
        // An upgrade does not run the constructor, and an entry point that is gone has its own line.
        let listed = row["what"] == "removed" && item != "event";
        if item == "constructor" || listed || !matches!(effect, "breaking" | "unknown") {
            continue;
        }
        let result = if effect == "breaking" { "changed" } else { "unknown" };
        let kind = if item == "event" { "event" } else { "entry" };
        let forms: Vec<String> = [("old", &row["old"]), ("new", &row["new"])]
            .iter()
            .filter_map(|(side, form)| Some(format!("{side}: {}", form.as_str()?)))
            .collect();
        let why = format!("{}. {}. {}", text(&row["what"]), text(&row["why"]), forms.join(", "));
        // The name of an event is the way to it, and its last part is in the ABI.
        let name = text(&row["name"]);
        let part = name.rsplit('.').next().unwrap_or(name);
        let about = format!("{row} {} is now {}", old.form(part), new.form(part));
        findings.push(finding(kind, name, result, &why, &about));
    }
    if abi["result"] == "unknown" {
        let about = format!("{} is now {}", old.abi, new.abi);
        findings.push(finding("entry", "ABI", "unknown", text(&abi["reason"]), &about));
    }
    let added: Vec<&String> =
        news.iter().filter(|(key, _)| !olds.contains_key(*key)).map(|(_, name)| name).collect();
    json!({ "added": added, "abi": abi["result"], "basis": Basis::Compared.word() })
}

/// Findings about the next upgrade.
fn way(old: &Class, new: &Class, findings: &mut Vec<Value>) -> Value {
    let (olds, news) = (old.upgrades(), new.upgrades());
    let code = |row: &Value| new.code(text(&row["kind"]), text(&row["selector"]));
    let foreign = new.entries().any(|entry| entry["own_code_only"] == true);
    if !olds.is_empty() && news.is_empty() {
        let (result, why) = if foreign {
            ("unknown", "only code of another class could replace the class of the new version")
        } else {
            (
                "changed",
                "no entry point of the new version can replace the class, so this upgrade is the last one",
            )
        };
        let about: Vec<String> = new.entries().map(code).collect();
        findings.push(finding("upgrade", "", result, why, &about.join(" ")));
    }
    for row in &news {
        let name = &row["entry_point"];
        // Also if it was so before: the next upgrade is open to everybody, and somebody has to know.
        if row["open"] == true {
            let why = "it replaces the class, and no check of the caller is known for it";
            findings.push(finding("upgrade", text(name), "unknown", why, &code(row)));
        }
        let locks = new.locks(old, &row["kind"], &row["selector"]);
        if !locks.is_empty() {
            let names = locks.into_iter().collect::<Vec<_>>().join(", ");
            let why = format!(
                "its check of the caller needs {names}, which is new and reads as 0 after this upgrade. If nobody can \
                 set it, this upgrade is the last one"
            );
            let about: Vec<String> = new.entries().map(code).collect();
            let about = about.join(" ") + &new.space.print();
            findings.push(finding("upgrade", text(name), "unknown", &why, &about));
        }
    }
    json!({ "old": olds, "new": news, "basis": Basis::Estimated.word() })
}

/// Findings about new variables that nothing sets after an upgrade.
fn unset(old: &Class, new: &Class, findings: &mut Vec<Value>) {
    let mut seen = BTreeSet::new();
    for one in new.space.grown(&old.space).iter().filter(|one| one.is_new()) {
        let uses = |key: &str, constructor: bool| -> Vec<&Value> {
            let entries = new.entries().filter(|e| (e["kind"] == "constructor") == constructor);
            let here = |place| Access::read(place).is_some_and(|access| one.meets(&access));
            entries.filter(|e| list(&e[key]).any(here)).collect()
        };
        let (first, reads) = (uses("writes", true), uses("reads", false));
        if !first.is_empty()
            && uses("writes", false).is_empty()
            && !reads.is_empty()
            && seen.insert(&one.slot.title)
        {
            let why =
                "only the constructor sets it, and an upgrade does not run that. So it reads as 0";
            let code = first.iter().chain(&reads);
            let code = code.map(|e| new.code(text(&e["kind"]), text(&e["selector"])));
            let about = one.slot.print() + " " + &code.collect::<Vec<_>>().join(" ");
            findings.push(finding("unset", &one.slot.title, "unknown", why, &about));
        }
    }
}

pub(super) fn compare(
    (a, x): Found<'_>,
    (b, y): Found<'_>,
    rows: &[Value],
    findings: &mut Vec<Value>,
) -> Result<Value> {
    let (one, two) = (Class::read(a, x)?, Class::read(b, y)?);
    let (Some(one), Some(two)) = (one, two) else { return Ok(Value::Null) };
    // The same class at both ends uses its storage in one way, whatever that is.
    let hash = |class: &Class| class.effects["identity"]["class_hash"].as_str().map(str::to_owned);
    let equal = hash(&one).is_some() && hash(&one) == hash(&two);
    if !equal {
        if let (Some(a), Some(b)) = (a.class(), b.class()) {
            hidden(&one, &two, &diff::equal_entries(a, b)?, rows, findings);
        }
        unset(&one, &two, findings);
    }
    Ok(json!({
        "equal": equal,
        "identity": { "old": one.effects["identity"], "new": two.effects["identity"] },
        "entry_points": entry_points(&one, &two, findings),
        "upgrade": way(&one, &two, findings),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_check_of_the_caller_leaves_somebody_out() {
        let check = |text: &str, own: bool| {
            restricts(&json!({ "text": text, "caller": true, "own_write": own }))
        };
        for good in [
            "caller == self.owner",
            "caller == self.owner or caller == self.admin",
            "caller == self.a or self.b",
            "self.roles[ADMIN][caller] != 0",
            "caller == 0x123",
            "caller == this contract",
            "<caller, storage> == 1",
            "<caller, storage> != 0",
            "self.slot 0x12ab['ADMIN'][caller] != 0",
            "self.roles[caller] == 2",
            "0 != self.members[a - 1][caller]",
        ] {
            assert!(check(good, false), "{good}");
            assert!(!check(good, true), "{good}");
        }
        for bad in [
            "",
            "caller != 0",
            "caller != self",
            "caller == next_owner",
            "caller == argument felt 1",
            "caller == <arguments>",
            "caller == self.owner or caller != 0",
            "self.nonces[caller] == nonce",
            "self.nonces[caller] == caller_nonce",
            "caller passes a check",
            "caller == caller",
            "self.bans[caller] == 0",
            "self.slot 0x12ab[caller] == 0",
            "0 == self.bans[caller]",
            "<caller, storage> == 0",
            "self.level[caller] != 1",
            "caller != self.banned",
            "1 - self.bans[caller] != 0",
            "self.roles[caller] != 0 or self.bans[caller] == 0",
        ] {
            assert!(!check(bad, false), "{bad}");
        }
        assert!(!restricts(&json!({ "text": "self.a == 1", "caller": false })));
    }

    #[test]
    fn a_test_names_a_place_and_no_longer_one() {
        assert!(names("caller == self.admin", "admin"));
        assert!(names("self.roles['A'][caller] != 0", "roles['A'][caller]"));
        assert!(!names("caller == self.admins", "admin"));
        assert!(!names("self.roles[caller] != 0", "roles"));
        assert!(!names("caller == admin", "admin"));
    }

    #[test]
    fn an_address_gets_the_name_of_its_variable() {
        let words = Words(BTreeMap::from([
            (0x100u32.into(), ("pair".into(), Some(2))),
            (0x200u32.into(), ("map".into(), None)),
        ]));
        assert_eq!(words.find("0x101"), Some(("pair", Some(2), 1)));
        assert_eq!(words.find("0x102"), None);
        assert_eq!(words.find("0xff"), None);
        assert_eq!(
            words.named("self.slot 0x200[slot 0x101] of slot 0x7"),
            "self.map[pair+1] of slot 0x7"
        );
    }
}
