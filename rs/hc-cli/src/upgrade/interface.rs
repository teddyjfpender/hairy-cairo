//! What the classes of two versions add to the comparison of their sources: entry points, the way to the next
//! upgrade, addresses that no variable has, and variables that only a constructor sets.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result};
use num_bigint::BigUint;
use serde_json::{Value, json};

use super::finding;
use super::layout::Variable;
use super::side::Contract;
use crate::diff;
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

/// The variables of one version by their addresses.
struct Words(BTreeMap<BigUint, (String, Option<u32>)>);

fn felt(text: &str) -> Option<BigUint> {
    BigUint::parse_bytes(text.strip_prefix("0x")?.as_bytes(), 16)
}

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
}

impl Class {
    fn read(contract: &Contract) -> Result<Option<Self>> {
        let Some(path) = contract.class() else { return Ok(None) };
        let class: Value = serde_json::from_slice(&std::fs::read(path)?)?;
        let effects =
            facts::effects(path).with_context(|| format!("the class of {}", contract.path))?;
        Ok(Some(Self { abi: class["abi"].clone(), effects }))
    }

    fn entries(&self) -> impl Iterator<Item = &Value> {
        list(&self.effects["entry_points"])
    }

    /// Who can replace the class, with the checks of the caller.
    fn upgrades(&self, words: &Words) -> Vec<Value> {
        let mut out = vec![];
        for entry in self.entries().filter(|entry| entry["kind"] != "constructor") {
            let sites: Vec<&Value> = list(&entry["replaces_class"]).collect();
            if sites.is_empty() {
                continue;
            }
            let checks = |site: &&Value| -> BTreeSet<String> {
                let known = list(&site["conditions"]).filter(|c| c["caller"] == true);
                known.map(|c| words.named(text(&c["text"]))).collect()
            };
            let open = sites.iter().any(|site| checks(site).is_empty());
            let all: BTreeSet<String> = sites.iter().flat_map(checks).collect();
            out.push(json!({ "entry_point": entry["name"], "checks": all, "open": open }));
        }
        out
    }

    /// The variables that some entry points read or write.
    fn used<'a>(&self, words: &'a Words, key: &str, constructor: bool) -> BTreeSet<&'a str> {
        let entries = self.entries().filter(|e| (e["kind"] == "constructor") == constructor);
        let places = entries.flat_map(|e| list(&e[key]));
        places.filter_map(|place| Some(words.find(place["address"].as_str()?)?.0)).collect()
    }

    /// What each entry point does that the storage struct does not show, by kind, entry point and selector.
    fn hidden(&self, words: &Words) -> Hidden {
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
                let Some(address) = place["address"].as_str() else { continue };
                let shown = words.named(place["place"].as_str().unwrap_or(address));
                let Some((_, size, first)) = words.find(address) else {
                    add("address", format!("uses {shown}, which no variable has"));
                    continue;
                };
                // The comparison of the layouts knows the entries of a map, and where the parts of a text are.
                let plain = list(&place["keys"]).next().is_none() && place["text"] != true;
                let last = list(&place["cells"]).filter_map(Value::as_u64).max().map(|n| n + first);
                if let (true, Some(size), Some(last)) = (plain, size, last)
                    && last >= u64::from(size)
                {
                    add("address", format!("uses cell {last} of {shown}, which has only {size}"));
                }
            }
        }
        out
    }
}

/// Findings about cells that are new for the variables, and that the old class can have written without a variable. An
/// entry point that did not change is no excuse here, because its old writes are still there.
fn earlier(
    old: &Class,
    (x, y): (&Words, &Words),
    rows: &[Value],
    equal: &BTreeSet<(String, String)>,
    findings: &mut Vec<Value>,
) {
    let grown: BTreeSet<&str> = rows
        .iter()
        .filter(|row| matches!(text(&row["result"]), "new" | "compatible"))
        .map(|row| text(&row["name"]))
        .collect();
    if grown.is_empty() {
        return;
    }
    let names = grown.iter().copied().collect::<Vec<_>>().join(", ");
    for entry in old.entries() {
        let name = text(&entry["name"]);
        let mut hits = BTreeSet::new();
        let mut computed = false;
        for place in list(&entry["writes"]) {
            let Some(address) = place["address"].as_str() else {
                computed = true;
                continue;
            };
            if x.find(address).is_none()
                && let Some((variable, ..)) = y.find(address)
            {
                hits.insert(variable);
            }
        }
        for variable in hits {
            let why = format!(
                "the old version writes at the address of {variable} without a variable, so it does not read as 0"
            );
            findings.push(finding("address", name, "unknown", &why));
        }
        // For another entry point there is a line already.
        if !equal.contains(&(text(&entry["kind"]).to_owned(), text(&entry["selector"]).to_owned()))
        {
            continue;
        }
        let foreign = list(&entry["unknown"]).any(|row| row["computed_address"] != true);
        let both = [
            (computed, "address", "writes at an address that it computes"),
            (foreign, "code", "runs code that this command does not know"),
        ];
        for (_, kind, what) in both.into_iter().filter(|(found, ..)| *found) {
            let why = format!("the old version {what}. Did it write where {names} is now?");
            findings.push(finding(kind, name, "unknown", &why));
        }
    }
}

/// Findings about storage that the variables do not show. An entry point that reaches the same code in both versions
/// uses it in the same way as before.
fn hidden(
    (one, x): (&Class, &Words),
    (two, y): (&Class, &Words),
    equal: &BTreeSet<(String, String)>,
    rows: &[Value],
    findings: &mut Vec<Value>,
) {
    earlier(one, (x, y), rows, equal, findings);
    let same = |key: &(&str, String, String)| equal.contains(&(key.1.clone(), key.2.clone()));
    let (mut before, after) = (one.hidden(x), two.hidden(y));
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
        findings.push(finding(key.0, &name, "unknown", &format!("{side}: {whys}")));
    }
    for (key, (name, whys)) in before.into_iter().filter(|(key, _)| !same(key)) {
        let whys = whys.into_iter().collect::<Vec<_>>().join("; ");
        findings.push(finding(key.0, &name, "unknown", &format!("the old version: {whys}")));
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
        findings.push(finding("entry", name, "removed", &why));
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
        findings.push(finding(kind, text(&row["name"]), result, &why));
    }
    if abi["result"] == "unknown" {
        findings.push(finding("entry", "ABI", "unknown", text(&abi["reason"])));
    }
    let added: Vec<&String> =
        news.iter().filter(|(key, _)| !olds.contains_key(*key)).map(|(_, name)| name).collect();
    json!({ "added": added, "abi": abi["result"], "basis": Basis::Compared.word() })
}

/// Findings about the next upgrade.
fn way((old, x): (&Class, &Words), (new, y): (&Class, &Words), findings: &mut Vec<Value>) -> Value {
    let (olds, news) = (old.upgrades(x), new.upgrades(y));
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
        findings.push(finding("upgrade", "", result, why));
    }
    for row in &news {
        let name = &row["entry_point"];
        let before = olds.iter().find(|old| old["entry_point"] == *name);
        if row["open"] == true && before.is_none_or(|old| old["open"] != true) {
            let why = "it replaces the class, and no check of the caller is known for it";
            findings.push(finding("upgrade", text(name), "unknown", why));
        }
    }
    json!({ "old": olds, "new": news, "basis": Basis::Estimated.word() })
}

/// Findings about new variables that nothing sets after an upgrade.
fn unset(new: &Class, words: &Words, rows: &[Value], findings: &mut Vec<Value>) {
    let (first, later) = (new.used(words, "writes", true), new.used(words, "writes", false));
    let reads = new.used(words, "reads", false);
    let mut seen = BTreeSet::new();
    for row in rows.iter().filter(|row| row["result"] == "new") {
        let Some((name, ..)) = words.find(text(&row["address"])) else { continue };
        if first.contains(name)
            && !later.contains(name)
            && reads.contains(name)
            && seen.insert(name)
        {
            let why =
                "only the constructor sets it, and an upgrade does not run that. So it reads as 0";
            findings.push(finding("unset", text(&row["name"]), "unknown", why));
        }
    }
}

pub(super) fn compare(
    (a, x): Found<'_>,
    (b, y): Found<'_>,
    rows: &[Value],
    findings: &mut Vec<Value>,
) -> Result<Value> {
    let (one, two) = (Class::read(a)?, Class::read(b)?);
    let (Some(one), Some(two)) = (one, two) else { return Ok(Value::Null) };
    let (x, y) = (Words::new(x), Words::new(y));
    // The same class at both ends uses its storage in one way, whatever that is.
    let hash = |class: &Class| class.effects["identity"]["class_hash"].as_str().map(str::to_owned);
    let equal = hash(&one).is_some() && hash(&one) == hash(&two);
    if !equal {
        if let (Some(a), Some(b)) = (a.class(), b.class()) {
            hidden((&one, &x), (&two, &y), &diff::equal_entries(a, b)?, rows, findings);
        }
        unset(&two, &y, rows, findings);
    }
    Ok(json!({
        "equal": equal,
        "identity": { "old": one.effects["identity"], "new": two.effects["identity"] },
        "entry_points": entry_points(&one, &two, findings),
        "upgrade": way((&one, &x), (&two, &y), findings),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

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
