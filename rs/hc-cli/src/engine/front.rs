//! Versions of a Cairo program from its front end. A contract arrives as Sierra, so its front end is
//! not ours to choose. A program that arrives as Cairo source is compiled here with many settings:
//! how much to inline, and which passes to run in which order.
//!
//! The version that the front end writes by default is the original. Its Sierra has the ranges and
//! recursion limits of `hc-facts/v1` next to it. The official compiler prices each version, and the
//! cheapest one that never costs more than the original, by the comparison of gas, is where the
//! rules for Sierra start.
//!
//! Nothing here is trusted. `align` gives a version the declarations and names of the original, and
//! the comparison would refuse a wrong match.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, bail, ensure};
use hc_sierra::FunctionId;
use serde_json::{Value, json};

use super::inline::Costs;
use super::price::{self, Price};
use super::store::{Store, encode};
use crate::{Failure, tool};

pub(super) const NAME: &str = "front";
/// Functions with fewer words than this are inlined. The first is the default.
const INLINE: [u32; 6] = [120, 0, 40, 250, 600, 2000];
const PASSES: [&str; 3] = ["cse", "dedup", "params"];
/// A bound on the versions that the checker is asked about.
const REFUSED: usize = 16;
/// A recursion limit says something about a typical run only if it is small. The limit of a counter
/// with 32 bits does not.
const LIMIT: u64 = 4096;

/// How often a recursive function calls itself at most, by function.
pub(super) type Loops = BTreeMap<FunctionId, f64>;

/// The original version of a program from Cairo source.
pub(super) struct Origin<'a> {
    pub(super) path: &'a Path,
    pub(super) sierra: Vec<u8>,
    pub(super) facts: Vec<u8>,
}

/// One version, with the settings that made it.
pub(super) struct Candidate {
    pub(super) doc: Value,
    pub(super) prices: Costs,
    pub(super) cert: Value,
    pub(super) price: Price,
    pub(super) settings: String,
}

pub(super) fn loops(facts: &[u8]) -> Result<Loops> {
    let facts: Value = serde_json::from_slice(facts)?;
    let mut out = Loops::new();
    for f in facts["functions"].as_array().context("missing functions")? {
        if let Some(limit) = f["loop"]["limit"].as_u64().filter(|n| *n <= LIMIT) {
            let limit = f64::from(u32::try_from(limit)?);
            out.insert(FunctionId(f["id"].as_u64().context("missing function")?), limit);
        }
    }
    Ok(out)
}

fn read(path: &Path) -> Result<Vec<u8>> {
    fs::read(path).with_context(|| format!("reading {}", path.display()))
}

/// The Sierra, the facts and the warnings of one version.
fn run(
    store: &Store,
    source: &Path,
    settings: &[String],
) -> Result<(Vec<u8>, Vec<u8>, String), Failure> {
    let [out, facts] = ["front.next.json", "front.facts.json"].map(|f| store.path(f));
    let done = crate::process::output(
        Command::new(tool("HC_HS", "hc-hs"))
            .arg("compile-cairo")
            .arg(std::path::absolute(source).context("finding the source")?)
            .arg("-o")
            .arg(&out)
            .arg("--facts")
            .arg(&facts)
            .arg("--allow-warnings")
            .args(settings),
    )
    .context("cannot run hc-hs (set HC_HS)")?;
    if !done.status.success() {
        return Err(crate::refused("hc-hs", &done));
    }
    let warnings = String::from_utf8_lossy(&done.stderr).into_owned();
    Ok((read(&out)?, read(&facts)?, warnings))
}

pub(super) fn origin<'a>(store: &Store, path: &'a Path) -> Result<Origin<'a>> {
    let (sierra, facts, warnings) =
        run(store, path, &[]).map_err(|e| crate::certify::advise(path, true, e, None))?;
    // The other versions of the program have the same ones.
    eprint!("{warnings}");
    Ok(Origin { path, sierra, facts })
}

/// The entry points and what the original needs at each of them. A caller of the new program pays the
/// same. The comparison has no price for a builtin at an entry point, so a function that needs one
/// before its first withdrawal is left out. Then the checker refuses a change of that function, unless
/// another entry point calls it. The second result has the names of these functions.
pub(super) fn entries(store: &Store, origin: &Origin<'_>) -> Result<(Costs, Vec<String>)> {
    let facts: Value = serde_json::from_slice(&origin.facts)?;
    let ids: BTreeSet<_> = facts["entries"]
        .as_array()
        .context("missing entries")?
        .iter()
        .map(|id| id.as_u64().map(FunctionId).context("invalid entry"))
        .collect::<Result<_>>()?;
    let program = hc_sierra::parse_json(&origin.sierra)?;
    let needs = price::needs(&store.path("base.sierra.json"), &store.path("price.cert.json"))?;
    let (mut out, mut left) = (Costs::new(), Vec::new());
    for f in program.functions.iter().filter(|f| ids.contains(&f.id)) {
        let need = needs.get(&f.entry).context("an entry point without a price")?;
        if need.builtins == 0 {
            out.insert(f.entry, need.gas);
        } else {
            let name = program.function_names.get(&f.id).map_or("an entry point", String::as_str);
            eprintln!("note: {NAME}: not compared: {name} uses a builtin before it withdraws gas");
            left.push(name.to_owned());
        }
    }
    ensure!(!out.is_empty(), "each entry point uses a builtin before it withdraws gas");
    Ok((out, left))
}

/// Everything that the front end writes for one program, without repetition.
struct Search<'a> {
    store: &'a Store,
    path: &'a Path,
    /// Digests of the programs so far.
    seen: BTreeSet<String>,
    made: Vec<(Value, u32, Vec<&'static str>)>,
    tried: usize,
}

impl Search<'_> {
    /// Compile with these settings, and then with one more pass each. A pass that changed nothing
    /// cannot make work for the next one, and equal programs have equal versions.
    fn visit(&mut self, below: u32, passes: &[&'static str], before: &str) -> Result<()> {
        let mut args = vec!["--inline-below".to_owned(), below.to_string()];
        if !passes.is_empty() {
            args.extend(["--passes".into(), passes.join(",")]);
        }
        self.tried += 1;
        let bytes = match run(self.store, self.path, &args) {
            Ok((bytes, ..)) => bytes,
            Err(why) => {
                super::detail(format_args!(
                    "{NAME}: skipped {}: {}",
                    settings(below, passes),
                    first_line(&why.error())
                ));
                return Ok(());
            }
        };
        let digest = hc_core::sha256_hex(&bytes);
        if digest == before {
            return Ok(());
        }
        let new = self.seen.insert(digest.clone());
        if new {
            self.made.push((serde_json::from_slice(&bytes)?, below, passes.to_vec()));
        } else if passes.is_empty() {
            return Ok(());
        }
        for pass in PASSES.iter().filter(|p| !passes.contains(p)) {
            self.visit(below, &[passes, &[pass]].concat(), &digest)?;
        }
        Ok(())
    }
}

fn settings(below: u32, passes: &[&str]) -> String {
    let passes = if passes.is_empty() { "no passes".into() } else { passes.join(", ") };
    format!("inlining below {below} words with {passes}")
}

fn first_line(why: &anyhow::Error) -> String {
    format!("{why:#}").lines().next().unwrap_or_default().to_owned()
}

/// The versions that the official compiler finds cheaper than the original, the cheapest first.
pub(super) fn versions(
    store: &Store,
    origin: &Origin<'_>,
    prices: &Costs,
    loops: &Loops,
    now: Price,
) -> Result<Vec<Candidate>> {
    let old: Value = serde_json::from_slice(&origin.sierra)?;
    let mut search =
        Search { store, path: origin.path, seen: BTreeSet::new(), made: vec![], tried: 0 };
    for below in INLINE {
        search.visit(below, &[], "")?;
    }
    let (tried, different) = (search.tried, search.made.len());
    let mut out: Vec<Candidate> = Vec::new();
    // The first one is the original.
    for (new, below, passes) in search.made.into_iter().skip(1) {
        let made = align(&old, new, prices).and_then(|(doc, prices, sites)| {
            fs::write(store.path("front.next.json"), encode(&doc)?)?;
            fs::write(store.path("front.entries.json"), encode(&json!(prices))?)?;
            let price =
                price::contract(store, "front.next.json", "front.entries.json", loops, true)?;
            let cert = json!({
                "format": "hc-front/v1", "inline_below": below, "passes": passes, "sites": sites,
            });
            let settings = settings(below, &passes);
            Ok(Candidate { doc, prices, cert, price, settings })
        });
        match made {
            Ok(made) => out.extend((made.price < now).then_some(made)),
            Err(why) => {
                super::detail(format_args!(
                    "{NAME}: skipped {}: {}",
                    settings(below, &passes),
                    first_line(&why)
                ));
            }
        }
    }
    let cheaper = out.len();
    super::detail(format_args!(
        "{NAME}: {tried} settings, {different} different programs, {cheaper} cheaper by the estimate"
    ));
    out.sort_by_key(|c| c.price);
    out.truncate(REFUSED);
    Ok(out)
}

/// How the declarations of a version are called in the original.
#[derive(Default)]
struct Names {
    types: BTreeMap<u64, u64>,
    libs: BTreeMap<u64, u64>,
    funcs: BTreeMap<u64, u64>,
}

impl Names {
    fn argument(&self, arg: &mut Value) -> Result<()> {
        for (kind, table) in
            [("Type", &self.types), ("Libfunc", &self.libs), ("UserFunc", &self.funcs)]
        {
            if let Some(id) = arg.get_mut(kind) {
                let n = id["id"].as_u64().context("invalid argument")?;
                id["id"] = json!(table.get(&n).context("undeclared argument")?);
            }
        }
        Ok(())
    }
}

/// The meaning of a declaration without the optional debug names.
fn meaning(decl: &Value) -> String {
    let args = decl["long_id"]["generic_args"].as_array().map_or(&[][..], Vec::as_slice);
    let args: Vec<_> = args
        .iter()
        .map(|arg| match arg.as_object().and_then(|o| o.iter().next()) {
            Some((kind, value)) => format!("{kind}:{}", value.get("id").unwrap_or(value)),
            None => arg.to_string(),
        })
        .collect();
    format!("{}<{}>", decl["long_id"]["generic_id"], args.join(","))
}

fn number(decl: &Value) -> Result<u64> {
    decl["id"]["id"].as_u64().context("missing ID")
}

fn rows<'a>(doc: &'a Value, key: &str) -> Result<&'a Vec<Value>> {
    doc[key].as_array().with_context(|| format!("missing {key}"))
}

/// Keep the old declarations, add the new ones after them, and return the merged table.
fn merge(old: &Value, new: &Value, key: &str, names: &mut Names) -> Result<Vec<Value>> {
    let mut table = rows(old, key)?.clone();
    let mut known = BTreeMap::new();
    let mut last = 0;
    for d in &table {
        known.entry(meaning(d)).or_insert(number(d)?);
        last = last.max(number(d)?);
    }
    // A declaration can come before the types that it names.
    let mut todo: VecDeque<_> = rows(new, key)?.iter().collect();
    let mut waiting = 0;
    while let Some(declared) = todo.pop_front() {
        let was = number(declared)?;
        let mut d = declared.clone();
        let args = d["long_id"]["generic_args"].as_array_mut().context("missing arguments")?;
        if let Some(why) = args.iter_mut().find_map(|arg| names.argument(arg).err()) {
            waiting += 1;
            ensure!(waiting <= todo.len(), why);
            todo.push_back(declared);
            continue;
        }
        waiting = 0;
        let now = if let Some(&n) = known.get(&meaning(&d)) {
            n
        } else {
            last += 1;
            d["id"]["id"] = json!(last);
            known.insert(meaning(&d), last);
            table.push(d);
            last
        };
        let into = if key == "type_declarations" { &mut names.types } else { &mut names.libs };
        into.insert(was, now);
    }
    Ok(table)
}

/// Write `new` with the declarations and function ids of `old`, and with the entry points of `old`
/// at their places. Also return their prices and the changed functions.
fn align(old: &Value, new: Value, prices: &Costs) -> Result<(Value, Costs, Vec<Value>)> {
    let mut names = Names::default();
    let label = |f: &Value| f["id"]["debug_name"].as_str().map(str::to_owned);
    let before = rows(old, "funcs")?;
    let mut ids = BTreeMap::new();
    let mut last = 0;
    for f in before {
        ids.insert(label(f).context("a function without a name")?, number(f)?);
        last = last.max(number(f)?);
    }
    let after = rows(&new, "funcs")?;
    for f in after {
        let name = label(f).context("a function without a name")?;
        let id = ids.get(&name).copied().unwrap_or_else(|| {
            last += 1;
            last
        });
        ensure!(names.funcs.insert(number(f)?, id).is_none(), "repeated function");
    }
    let types = merge(old, &new, "type_declarations", &mut names)?;
    let libs = merge(old, &new, "libfunc_declarations", &mut names)?;

    let entry = |f: &Value| {
        usize::try_from(f["entry_point"].as_u64().context("missing entry")?).map_err(Into::into)
    };
    let starts = after.iter().map(entry).collect::<Result<Vec<usize>>>()?;
    let code = rows(&new, "statements")?;
    ensure!(
        starts.first() == Some(&0) && starts.windows(2).all(|a| a[0] < a[1]),
        "the functions are not in order"
    );
    // Entry points keep their places. The others fill the rest in order.
    let mut fixed = BTreeMap::new();
    for (place, f) in before.iter().enumerate() {
        if let Some(&price) = prices.get(&entry(f)?) {
            let id = number(f)?;
            let at = after.iter().position(|g| number(g).is_ok_and(|n| names.funcs[&n] == id));
            fixed.insert(place, (at.context("a version without an entry point")?, price));
        }
    }
    let taken: BTreeSet<_> = fixed.values().map(|x| x.0).collect();
    let mut others = (0..after.len()).filter(|i| !taken.contains(i));
    let mut funcs = Vec::new();
    let mut statements = Vec::new();
    let mut costs = Costs::new();
    let mut sites = Vec::new();
    for place in 0..after.len() {
        let (at, price) = match fixed.get(&place) {
            Some(&(at, price)) => (at, Some(price)),
            None => (others.next().context("no function for a place")?, None),
        };
        let (start, end) = (starts[at], starts.get(at + 1).copied().unwrap_or(code.len()));
        let here = statements.len();
        if let Some(price) = price {
            costs.insert(here, price);
        }
        for row in &code[start..end] {
            let mut row = row.clone();
            if let Some(call) = row.get_mut("Invocation") {
                let lib = call["libfunc_id"]["id"].as_u64().context("missing libfunc")?;
                call["libfunc_id"]["id"] = json!(names.libs.get(&lib).context("unknown libfunc")?);
                for b in call["branches"].as_array_mut().context("missing branches")? {
                    if let Some(to) = b["target"].get_mut("Statement") {
                        let q = usize::try_from(to.as_u64().context("invalid target")?)?;
                        ensure!((start..end).contains(&q), "a branch leaves its function");
                        *to = json!(q - start + here);
                    }
                }
            }
            statements.push(row);
        }
        let mut f = after[at].clone();
        f["id"]["id"] = json!(names.funcs[&number(&f)?]);
        f["entry_point"] = json!(here);
        for list in ["param_types", "ret_types"] {
            for t in f["signature"][list].as_array_mut().context("missing signature")? {
                let n = t["id"].as_u64().context("invalid type")?;
                t["id"] = json!(names.types.get(&n).context("unknown type")?);
            }
        }
        for param in f["params"].as_array_mut().context("missing parameters")? {
            let n = param["ty"]["id"].as_u64().context("invalid type")?;
            param["ty"]["id"] = json!(names.types.get(&n).context("unknown type")?);
        }
        if !same(old, before, &f, &statements[here..])? {
            sites.push(json!({"first": here}));
        }
        funcs.push(f);
    }
    ensure!(costs.len() == prices.len(), "an entry point has no place");
    let mut doc = new;
    doc["type_declarations"] = json!(types);
    doc["libfunc_declarations"] = json!(libs);
    doc["statements"] = json!(statements);
    doc["funcs"] = json!(funcs);
    if sites.is_empty() {
        bail!("the version differs only in its declarations");
    }
    Ok((doc, costs, sites))
}

/// Whether the original has this function with the same code. This only counts changes for a report.
fn same(old: &Value, before: &[Value], f: &Value, code: &[Value]) -> Result<bool> {
    let Some(at) = before.iter().position(|g| g["id"]["id"] == f["id"]["id"]) else {
        return Ok(false);
    };
    let start = |f: &Value| f["entry_point"].as_u64().and_then(|n| usize::try_from(n).ok());
    let rows = rows(old, "statements")?;
    let from = start(&before[at]).context("missing entry")?;
    let end = before.get(at + 1).and_then(start).unwrap_or(rows.len());
    let here = start(f).context("missing entry")?;
    let shifted = |row: &Value, base: usize| {
        let mut row = row.clone();
        for b in row["Invocation"]["branches"].as_array_mut().into_iter().flatten() {
            if let Some(to) = b["target"].get_mut("Statement") {
                *to = json!(to.as_u64().map(|n| n - base as u64));
            }
        }
        row
    };
    Ok(end - from == code.len()
        && rows[from..end].iter().zip(code).all(|(a, b)| shifted(a, from) == shifted(b, here)))
}
