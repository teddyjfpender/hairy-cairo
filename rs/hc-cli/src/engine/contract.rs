//! The pipeline for contracts: Sierra in, Sierra out. The network compiles a contract from its
//! Sierra with the stock compiler, so nothing below Sierra can change. A changed class has a new
//! hash and new gas charges.
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use hc_core::CairoTarget;
use hc_sierra::{BranchTarget, SierraProgram, Statement};
use serde_json::{Value, json};

use super::certificate::{self, COMPARISON, Step};
use super::front::{self, Loops, Origin};
use super::inline::{Costs, Product};
use super::joins;
use super::keep::{Keep, calls};
use super::price::{self, Price};
use super::refund;
use super::rules::{self, CONTRACT, Contract, Sites};
use super::search::{self, Choice, Limits, Open, Space};
use super::store::{Store, encode};
use crate::exit::No;
use crate::problem::{Code, Problem};

/// What the command line says about a contract.
pub(super) struct Options<'a> {
    pub(super) entry_costs: Option<&'a PathBuf>,
    /// The Cairo source, if the Sierra comes from there.
    pub(super) source: Option<&'a Path>,
    /// The rules to use, or the default set.
    pub(super) rules: Option<&'a [String]>,
    /// Rules that the user wrote. They run after the others, but for the refunds.
    pub(super) written: &'a [Contract],
    /// Skip the comparison of gas.
    pub(super) allow_dearer: bool,
    pub(super) refund_yield: u32,
    pub(super) require_rewrite: bool,
    /// Do not report progress.
    pub(super) quiet: bool,
    pub(super) payer: Payer,
}

/// Who pays for an entry point.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Payer {
    /// The host charges the costs of the entry points.
    Host,
    /// The callers of the program pay what it needs, so that is a part of its price.
    Caller,
}

fn falls(s: &Statement) -> bool {
    matches!(s, Statement::Invoke(inv) if inv.branches.iter().any(|b| b.target == BranchTarget::Fallthrough))
}

/// Assign every old statement either a new position or a checked omission.
/// Each run ends immediately before an instruction with no preceding
/// fallthrough. Joining two runs never duplicates an operation.
fn trace_order(p: &SierraProgram) -> Result<Vec<usize>> {
    let mut functions = p.functions.iter().map(|f| f.entry).collect::<Vec<_>>();
    functions.push(p.statements.len());
    ensure!(
        functions.first() == Some(&0) && functions.windows(2).all(|a| a[0] < a[1]),
        "expected sorted, non-overlapping function entries"
    );
    let mut incoming = vec![false; p.statements.len()];
    for statement in &p.statements {
        if let Statement::Invoke(call) = statement {
            for b in &call.branches {
                if let BranchTarget::Statement(q) = b.target {
                    *incoming.get_mut(q).context("branch outside program")? = true;
                }
            }
        }
    }
    let mut jumps = BTreeSet::new();
    for d in &p.libfuncs {
        let name = d.long.generic.as_str();
        ensure!(
            !name.contains("gas")
                || matches!(name, "withdraw_gas" | "withdraw_gas_all" | "redeposit_gas"),
            "explicit gas observation or unsupported gas operation {name}"
        );
        if name == "jump" && d.long.args.is_empty() {
            jumps.insert(d.id);
        }
    }

    let mut order = Vec::with_capacity(p.statements.len());
    let mut ends = vec![None; p.statements.len()];
    for f in functions.windows(2) {
        let (entry, end) = (f[0], f[1]);
        let mut start = entry;
        for i in entry..end {
            if !falls(&p.statements[i]) {
                ends[start] = Some(i);
                start = i + 1;
            }
        }
        ensure!(start == end, "fallthrough across function boundary");
        for root in entry..end {
            let mut head = root;
            while let Some(last) = ends[head].take() {
                order.extend(head..last);
                if head < last
                    && !incoming[last]
                    && let Statement::Invoke(inv) = &p.statements[last]
                    && jumps.contains(&inv.libfunc)
                    && inv.args.is_empty()
                    && let [branch] = inv.branches.as_slice()
                    && branch.results.is_empty()
                    && let BranchTarget::Statement(target) = branch.target
                    && entry < target
                    && target < end
                    && ends[target].is_some()
                {
                    head = target;
                } else {
                    order.push(last);
                    break;
                }
            }
        }
    }
    Ok(order)
}

pub(super) fn relocate(
    input: &[u8],
    old: &SierraProgram,
    order: &[usize],
    entries: &BTreeMap<usize, i64>,
) -> Result<(Value, BTreeMap<usize, i64>)> {
    let mut image = vec![None; old.statements.len()];
    for (new, &i) in order.iter().enumerate() {
        image[i] = Some(new);
    }
    let locate = |i: usize| image.get(i).copied().flatten().context("missing Sierra destination");
    let mut doc: Value = serde_json::from_slice(input)?;
    let rows = doc["statements"].as_array_mut().context("missing statements")?;
    let mut new_rows = Vec::with_capacity(order.len());
    for &i in order {
        let mut row = rows[i].take();
        if let Statement::Invoke(call) = &old.statements[i] {
            for (j, b) in call.branches.iter().enumerate() {
                if let BranchTarget::Statement(q) = b.target {
                    row["Invocation"]["branches"][j]["target"]["Statement"] = json!(locate(q)?);
                }
            }
        }
        new_rows.push(row);
    }
    *rows = new_rows;
    for (i, f) in old.functions.iter().enumerate() {
        doc["funcs"][i]["entry_point"] = json!(locate(f.entry)?);
    }
    let relocated = entries
        .iter()
        .map(|(&i, &price)| Ok((locate(i)?, price)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    Ok((doc, relocated))
}

/// The last step: remove jumps. It also runs when it finds none.
pub(super) fn jumps(input: &[u8], prices: &Costs) -> Result<Product> {
    let p = hc_sierra::parse_json(input)?;
    let order = trace_order(&p)?;
    let (doc, moved) = relocate(input, &p, &order, prices)?;
    Ok((doc, moved, json!({"format":"hc-cert/sierra-traces/v1","order":order})))
}

/// The prices of the entry points after a rewrite. Functions keep their place in the list.
fn moved(old: &SierraProgram, new: &SierraProgram, prices: &Costs) -> Result<Costs> {
    prices
        .iter()
        .map(|(entry, price)| {
            let at = old.functions.iter().position(|f| f.entry == *entry);
            let at = at.context("invalid entry cost or statement")?;
            let f = new.functions.get(at).context("a rewrite dropped an entry point")?;
            ensure!(f.id == old.functions[at].id, "a rewrite moved an entry point");
            Ok((f.entry, *price))
        })
        .collect()
}

/// The sites of one rule in one program. Each candidate is compared with the original program, or,
/// without that comparison, the checker of the rule looks at the one step.
struct Program<'a> {
    store: &'a Store,
    rule: &'a Contract,
    input: &'a Value,
    before: &'a str,
    prices: &'a Costs,
    refunds: Option<refund::Sites>,
    loops: &'a Loops,
    compare: bool,
    /// The last rewrite and its sites. The search often asks for it again.
    last: Option<(BTreeSet<usize>, Product)>,
    /// Sites that were tried and refused, with the reasons.
    lost: RefCell<Vec<(usize, String)>>,
}

impl Program<'_> {
    fn apply(&self, keep: &Keep) -> Result<Product> {
        match &self.refunds {
            Some(sites) => refund::apply(sites, self.input, self.prices, keep),
            None if self.rule.name == "joins" => {
                joins::ranked(self.input, self.prices, self.loops, keep)
            }
            None => self.rule.apply(self.input, self.prices, keep),
        }
    }
}

impl Space for Program<'_> {
    type Key = usize;
    type Made = Product;

    fn open(&mut self, _: &Choice<usize>) -> Result<Open<usize>> {
        Ok(match &self.refunds {
            Some(sites) => sites.propose(),
            None if self.rule.makes_all() => {
                let made = self.apply(&Keep::default())?;
                let sites = calls(&made.2)?;
                self.last = Some((sites.iter().copied().collect(), made));
                Open::together(sites)
            }
            None => Open::together(self.rule.offer(self.input, self.prices)?),
        })
    }

    fn make(&mut self, choice: &Choice<usize>) -> Result<Result<Product, String>> {
        // A rewrite may decline a set of sites that it accepts in part.
        let wanted: BTreeSet<_> = choice.keys().copied().collect();
        if let Some((_, made)) = self.last.as_ref().filter(|(sites, _)| *sites == wanted) {
            return Ok(Ok(made.clone()));
        }
        let made = self.apply(&Keep::only(wanted.clone())).and_then(|made| {
            let sites: BTreeSet<_> = calls(&made.2)?.into_iter().collect();
            ensure!(sites == wanted, "the rewrite declines this set of sites");
            Ok(made)
        });
        if let Ok(made) = &made {
            self.last = Some((wanted, made.clone()));
        }
        Ok(made.map_err(|why| format!("{why:#}")))
    }

    fn refuses(&mut self, (doc, prices, cert): &Product) -> Result<Option<String>> {
        let next = ["next.sierra.json", "next.entries.json", "next.charges.json"];
        let [sierra, entries, charges] = next.map(|f| self.store.path(f));
        fs::write(&sierra, encode(doc)?)?;
        if self.compare {
            fs::write(&entries, encode(&json!(prices))?)?;
            price::oracle("gas-costs", &sierra, &entries, &charges)?;
            let base = ["base.sierra.json", "base.charges.json"].map(|f| self.store.path(f));
            certificate::improves([&base[0], &sierra], [&base[1], &charges])
        } else {
            let proof = self.store.path("next.cert.json");
            fs::write(&proof, encode(cert)?)?;
            let checker = self.rule.checker.context("a rule without a checker")?;
            certificate::step(checker, &[self.store.path(self.before), sierra, proof], None)
        }
    }

    fn lost(&self, row: &usize, why: &str) {
        self.lost.borrow_mut().push((*row, why.to_owned()));
    }

    fn stopped(&self, left: usize, checks: usize) {
        super::detail(format_args!(
            "{}: {left} sites left untried after {checks} checks",
            self.rule.name
        ));
    }
}

/// A whole program that the search reached, with its price.
struct Version {
    program: String,
    doc: Value,
    prices: Costs,
    sites: BTreeMap<&'static str, usize>,
    steps: usize,
    price: Price,
}

/// Options that do not go together, which is not an answer about the program.
fn usage(reason: String, next: &str) -> Problem {
    Problem::new(Code::Usage, reason, next)
}

/// The rules to run. The checker of each has to cover it.
fn enabled(options: &Options<'_>) -> Result<Vec<Contract>> {
    let names: Vec<_> = CONTRACT.iter().map(|r| r.name).chain([front::NAME]).collect();
    if let Some(list) = options.rules {
        rules::known(list, &names)?;
    }
    let compare = !options.allow_dearer;
    let mut out = Vec::new();
    for rule in &CONTRACT {
        if !options.rules.map_or(rule.stock && (compare || rule.checker.is_some()), |list| {
            list.iter().any(|n| n == rule.name)
        }) {
            continue;
        }
        if !rule.compared && compare {
            let next = "add --allow-dearer, which skips the comparison of gas";
            bail!(usage(format!("{} needs --allow-dearer", rule.name), next));
        }
        if rule.checker.is_none() && !compare {
            let reason = "has no checker of its own, so it cannot be used with --allow-dearer";
            bail!(usage(
                format!("{} {reason}", rule.name),
                "leave out this rule or --allow-dearer"
            ));
        }
        out.push(*rule);
    }
    if !compare && !options.written.is_empty() {
        let reason = "a written rule needs the comparison of gas";
        bail!(usage(reason.into(), "leave out --pattern or --allow-dearer"));
    }
    let last = out.iter().position(|r| r.sites == Sites::Refunds).unwrap_or(out.len());
    out.splice(last..last, options.written.iter().copied());
    Ok(out)
}

/// Whether to look for a better version of the Cairo source. The comparison of gas has to cover it.
fn wants_front(options: &Options<'_>) -> bool {
    let named = options.rules.is_none_or(|list| list.iter().any(|n| n == front::NAME));
    options.source.is_some() && !options.allow_dearer && named
}

/// The cheapest version from the front end that never costs more than the original.
fn first_version(
    store: &mut Store,
    origin: &Origin<'_>,
    base: &Version,
    loops: &Loops,
) -> Result<Option<Version>> {
    for made in front::versions(store, origin, &base.prices, loops, base.price)? {
        let next = ["next.sierra.json", "next.entries.json", "next.charges.json"];
        let [sierra, entries, charges] = next.map(|f| store.path(f));
        fs::write(&sierra, encode(&made.doc)?)?;
        fs::write(&entries, encode(&json!(made.prices))?)?;
        price::oracle("gas-costs", &sierra, &entries, &charges)?;
        let old = ["base.sierra.json", "base.charges.json"].map(|f| store.path(f));
        if let Some(why) = certificate::improves([&old[0], &sierra], [&old[1], &charges])? {
            super::detail(format_args!("{}: refused {}: {why}", front::NAME, made.settings));
            continue;
        }
        super::detail(format_args!("{}: kept {}", front::NAME, made.settings));
        let program = "front.sierra.json".to_owned();
        store.json(&program, &made.doc)?;
        store.json("front.cert.json", &made.cert)?;
        let sites = BTreeMap::from([(front::NAME, calls(&made.cert)?.len())]);
        let (doc, prices, price) = (made.doc, made.prices, made.price);
        return Ok(Some(Version { program, doc, prices, sites, steps: 1, price }));
    }
    Ok(None)
}

fn front_step() -> Step {
    Step {
        rule: front::NAME,
        file: front::NAME,
        checker: COMPARISON,
        sierra: None,
        old: "base.sierra.json".into(),
        new: "front.sierra.json".into(),
    }
}

/// Search for rewrites. Return the steps, the sites of each and the final prices of the entries.
fn build(
    store: &mut Store,
    options: &Options<'_>,
    origin: &Origin<'_>,
    entries: Costs,
    loops: &Loops,
) -> Result<(Vec<Step>, BTreeMap<&'static str, usize>)> {
    let open = options.payer == Payer::Caller || options.source.is_some();
    let compare = !options.allow_dearer;
    let mut steps = Vec::new();
    let mut versions = vec![Version {
        program: "base.sierra.json".into(),
        doc: serde_json::from_slice(&origin.sierra)?,
        prices: entries,
        sites: BTreeMap::new(),
        steps: 0,
        price: price::contract(store, "base.sierra.json", "base.entries.json", loops, open)?,
    }];
    if wants_front(options)
        && let Some(version) = first_version(store, origin, &versions[0], loops)?
    {
        steps.push(front_step());
        versions.push(version);
    }
    for rule in enabled(options)? {
        let now = versions.last().context("no version")?;
        let refunds = (rule.sites == Sites::Refunds)
            .then(|| refund::Sites::find(&now.doc, &now.prices, options.refund_yield))
            .transpose()?;
        let limits = if refunds.is_some() { refund::LIMITS } else { Limits::ONCE };
        let mut space = Program {
            store,
            rule: &rule,
            input: &now.doc,
            before: &now.program,
            prices: &now.prices,
            refunds,
            loops,
            compare,
            last: None,
            lost: RefCell::default(),
        };
        let kept = search::run(&mut space, limits)?;
        for (row, why) in space.lost.take().iter().filter(|_| !options.quiet) {
            super::detail(format_args!("{}: refused the call at row {row}: {why}", rule.name));
        }
        if kept.is_empty() {
            continue;
        }
        let (doc, prices, cert) = space.make(&kept)?.map_err(anyhow::Error::msg)?;
        let (program, entries) =
            (format!("{}.sierra.json", rule.name), format!("{}.entries.json", rule.name));
        let mut sites = now.sites.clone();
        sites.insert(rule.name, kept.len());
        steps.push(Step {
            rule: rule.name,
            file: rule.name,
            checker: rule.checker.unwrap_or(COMPARISON),
            sierra: None,
            old: now.program.clone(),
            new: program.clone(),
        });
        store.json(&program, &doc)?;
        store.json(&format!("{}.cert.json", rule.name), &cert)?;
        fs::write(store.path(&entries), encode(&json!(prices))?)?;
        let price = price::contract(store, &program, &entries, loops, open)?;
        versions.push(Version { program, doc, prices, sites, steps: steps.len(), price });
    }
    // Each version was accepted against the original, but not against the others. The cheapest
    // wins, and an equal price goes to the later one.
    for v in versions.iter().filter(|_| !options.quiet) {
        super::detail(format_args!(
            "{}: {} gas by the estimate, {} words",
            v.program, v.price.cost, v.price.words
        ));
    }
    // Without the comparison of gas the last one is kept, whatever its price.
    let all = versions.into_iter().rev();
    let best = if compare { all.min_by_key(|v| v.price) } else { all.take(1).next() };
    let best = best.context("no version")?;
    for step in steps.drain(best.steps..) {
        store.remove_stage(step.file);
    }
    let (doc, prices, cert) = jumps(store.bytes(&best.program)?, &best.prices)?;
    store.json("program.sierra.json", &doc)?;
    store.json("program.entries.json", &json!(prices))?;
    store.json("traces.cert.json", &cert)?;
    steps.push(traces(&best.program));
    Ok((steps, best.sites))
}

fn traces(old: &str) -> Step {
    Step {
        rule: "traces",
        file: "traces",
        checker: "sierra-traces",
        sierra: None,
        old: old.to_owned(),
        new: "program.sierra.json".into(),
    }
}

/// What one rule does to one program by itself.
pub(super) struct Trial {
    pub(super) kept: BTreeSet<usize>,
    pub(super) refused: Vec<(usize, String)>,
    /// Before and after.
    pub(super) prices: [Price; 2],
}

/// Try every site of a rule on a program. The store has to be empty.
pub(super) fn trial(
    store: &mut Store,
    rule: &Contract,
    source: &[u8],
    entries: &Costs,
    open: bool,
) -> Result<Trial> {
    store.put("base.sierra.json", source.to_vec())?;
    start(store, entries, true)?;
    let loops = Loops::new();
    let doc = serde_json::from_slice(source)?;
    let mut space = Program {
        store,
        rule,
        input: &doc,
        before: "base.sierra.json",
        prices: entries,
        refunds: None,
        loops: &loops,
        compare: true,
        last: None,
        lost: RefCell::default(),
    };
    let kept = search::run(&mut space, Limits::ONCE)?;
    let refused = space.lost.take();
    let old = price::contract(store, "base.sierra.json", "base.entries.json", &loops, open)?;
    let mut prices = [old; 2];
    if !kept.is_empty() {
        let (doc, moved, _) = space.make(&kept)?.map_err(anyhow::Error::msg)?;
        store.json("trial.sierra.json", &doc)?;
        store.json("trial.entries.json", &json!(moved))?;
        prices[1] =
            price::contract(store, "trial.sierra.json", "trial.entries.json", &loops, open)?;
    }
    Ok(Trial { kept: kept.into_keys().collect(), refused, prices })
}

/// Write the prices of the original program and, for the comparison, its charges.
fn start(store: &mut Store, entries: &Costs, compare: bool) -> Result<()> {
    store.json("base.entries.json", &json!(entries))?;
    if compare {
        let base = ["base.sierra.json", "base.entries.json"].map(|f| store.path(f));
        price::oracle("gas-costs", &base[0], &base[1], &store.path("base.charges.json"))?;
    }
    Ok(())
}

/// Take the steps and their files from a bundle. The checker decides about them afterwards.
fn replay(
    store: &mut Store,
    options: &Options<'_>,
) -> Result<(Vec<Step>, BTreeMap<&'static str, usize>)> {
    let mut steps = Vec::new();
    let mut sites = BTreeMap::new();
    let mut before = String::from("base.sierra.json");
    if wants_front(options)
        && let Some(bytes) = store.supplied("front.sierra.json")
    {
        let bytes = bytes.to_vec();
        let cert = store.supplied("front.cert.json").context("missing rewrite evidence")?.to_vec();
        sites.insert(front::NAME, calls(&serde_json::from_slice(&cert)?)?.len());
        store.put("front.sierra.json", bytes)?;
        store.put("front.cert.json", cert)?;
        steps.push(front_step());
        before = "front.sierra.json".into();
    }
    for rule in enabled(options)? {
        let (program, proof) =
            (format!("{}.sierra.json", rule.name), format!("{}.cert.json", rule.name));
        let Some(bytes) = store.supplied(&program) else { continue };
        let bytes = bytes.to_vec();
        let cert = store.supplied(&proof).context("missing rewrite evidence")?.to_vec();
        sites.insert(rule.name, calls(&serde_json::from_slice(&cert)?)?.len());
        store.put(&program, bytes)?;
        store.put(&proof, cert)?;
        let old = std::mem::replace(&mut before, program.clone());
        steps.push(Step {
            rule: rule.name,
            file: rule.name,
            checker: rule.checker.unwrap_or(COMPARISON),
            sierra: None,
            old,
            new: program,
        });
    }
    for name in ["program.sierra.json", "traces.cert.json"] {
        let bytes = store.supplied(name).with_context(|| format!("missing {name}"))?.to_vec();
        store.put(name, bytes)?;
    }
    steps.push(traces(&before));
    Ok((steps, sites))
}

/// Optimize the Sierra of a contract, or replay a bundle. Return the manifest.
pub(super) fn run(store: &mut Store, origin: &Origin<'_>, options: &Options<'_>) -> Result<Value> {
    let old = hc_sierra::parse_json(&origin.sierra)?;
    store.put("base.sierra.json", origin.sierra.clone())?;
    let entries = options
        .entry_costs
        .map(|f| hc_core::entry::parse(&fs::read_to_string(f)?).map_err(anyhow::Error::msg))
        .transpose()?
        .unwrap_or_default();
    let mut loops = Loops::new();
    // The caller lists the entry points of a Sierra program. For Cairo source, name the ones left out.
    let mut not_compared = Value::Null;
    let entries = if options.source.is_some() {
        ensure!(entries.is_empty(), "the prices for Cairo source follow from the program");
        store.put("base.facts.json", origin.facts.clone())?;
        loops = front::loops(&origin.facts)?;
        let (entries, left) = front::entries(store, origin)?;
        not_compared = json!(left);
        entries
    } else {
        entries
    };
    if !options.allow_dearer && entries.is_empty() {
        let reason = "the comparison of gas needs --entry-costs with the price of each entry point";
        let next = "add --entry-costs FILE, or --allow-dearer to skip the comparison";
        bail!(usage(reason.into(), next));
    }
    hc_compile::compile_with_entry_costs(&old, &entries)?;
    start(store, &entries, !options.allow_dearer)?;
    let charges = ["base.charges.json", "program.charges.json"].map(|f| store.path(f));
    let (steps, mut sites) = if store.verifying() {
        replay(store, options)?
    } else {
        build(store, options, origin, entries.clone(), &loops)?
    };
    let new = hc_sierra::parse_json(store.bytes("program.sierra.json")?)?;
    // Derived again from the two programs, so a bundle cannot redirect a price.
    let prices = json!(moved(&old, &new, &entries)?);
    if store.verifying() {
        store.json("program.entries.json", &prices)?;
    } else {
        ensure!(
            store.bytes("program.entries.json")? == encode(&prices)?,
            "a rewrite changed the price of an entry point"
        );
    }
    let source = ["base.sierra.json"; 2];
    certificate::write(store, "contract", CairoTarget::V2_22_0, source, &steps)?;
    let compared = if options.allow_dearer {
        None
    } else {
        let last = ["program.sierra.json", "program.entries.json"].map(|f| store.path(f));
        price::oracle("gas-costs", &last[0], &last[1], &charges[1])?;
        Some([charges[0].as_path(), charges[1].as_path()])
    };
    let basis = certificate::verify(store, steps.len(), compared)?;
    let open = options.payer == Payer::Caller || options.source.is_some();
    let ends = [
        price::contract(store, "base.sierra.json", "base.entries.json", &loops, open)?,
        price::contract(store, "program.sierra.json", "program.entries.json", &loops, open)?,
    ];
    let last = steps.last().context("no steps")?;
    let before = hc_sierra::parse_json(store.bytes(&last.old)?)?.statements.len();
    let removed = before - new.statements.len();
    if removed > 0 {
        sites.insert("traces", removed);
    }
    if options.require_rewrite && sites.is_empty() {
        return Err(No::because("no supported Sierra rewrite"));
    }
    let mut report = json!({
        "format": "hc-optimization/contract/v1", "gas": "repriced",
        "never_dearer": basis["comparison"], "not_compared": not_compared,
        "steps": basis["steps"],
        "rewrites": sites, "removed_jumps": removed,
        "statements": [old.statements.len(), new.statements.len()],
        "words": ends.map(|p| p.words), "estimated_gas": ends.map(|p| p.cost),
    });
    report["sha256"] = json!(store.hashes());
    Ok(report)
}
