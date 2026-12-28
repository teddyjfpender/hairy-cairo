//! The off-chain rules: CASM that a prover runs directly, outside a contract. `hc-opt` proposes
//! each candidate, `hc-check` accepts or refuses it, and a replay needs only the checker.

use std::fs;
use std::process::Command;

use anyhow::{Context, Result, bail, ensure};
use hc_compile::ir;
use hc_core::CairoTarget;
use hc_sierra::SierraProgram;
use serde_json::{Value, json};

use super::certificate::{self, Step};
use super::price::{self, Price};
use super::rules::{self, OFFCHAIN, Offchain};
use super::search::{self, Choice, Open, Site, Space};
use super::store::{Store, encode};
use super::{Lowering, PRODUCER};
use crate::tool;

/// Lowers a rewritten Sierra program and puts its files into the store.
pub(super) type Lower<'a> = dyn Fn(&mut Store, &[u8]) -> Result<Lowering> + 'a;

pub(super) struct Options<'a> {
    /// The rules to use, or all.
    pub(super) rules: Option<&'a [String]>,
    pub(super) target: CairoTarget,
    /// Inputs to run each version on. The one with the fewest steps wins.
    pub(super) samples: &'a [String],
}

/// A program between two rules.
#[derive(Clone)]
pub(super) struct State {
    /// The file with the Sierra that the code comes from.
    pub(super) sierra: String,
    /// The file with the code.
    pub(super) code: String,
    pub(super) doc: Value,
    /// The scope of the lowering proof if a rule lowered new Sierra.
    pub(super) scope: Option<String>,
}

/// Run `hc-opt`. Exit status 3 means that the rule declines.
fn propose(args: impl FnOnce(&mut Command)) -> Result<Result<Value, String>> {
    let mut cmd = Command::new(tool("HC_OPT", "hc-opt"));
    args(&mut cmd);
    let output = crate::process::output(&mut cmd).context("cannot run hc-opt (set HC_OPT)")?;
    match output.status.code() {
        Some(0) => Ok(Ok(serde_json::from_slice(&output.stdout).context("invalid proposal")?)),
        Some(3) => Ok(Err(String::from_utf8_lossy(&output.stderr).trim().to_owned())),
        _ => bail!(
            "hc-opt failed ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        ),
    }
}

/// Conditions on new code that hold for every rule. They do not replace the checker.
fn admit(rule: &Offchain, old: &Value, new: &Value, cert: &Value) -> Result<()> {
    let metered = old["gas"] == true;
    ensure!(new.get("constant_words") == old.get("constant_words"), "changed constant segment");
    ensure!(new["instructions"] != old["instructions"], "empty rewrite");
    ensure!(new.get("statements").is_none(), "stale statement map on rewrite");
    if metered {
        let format = cert["format"].as_str().unwrap_or_default();
        ensure!(
            new["gas"] == true && format.starts_with("hc-cert/casm-metered-pack/"),
            "missing gas-preserving evidence"
        );
    } else {
        ensure!(new.get("gas").is_none(), "unexpected gas metadata on rewrite");
    }
    if rule.checker == "casm-superopt" {
        let size = |doc: &Value| doc["code_size"].as_u64().context("missing code size");
        ensure!(size(new)? <= size(old)?, "more bytecode");
    }
    ir::assemble_o2(new, PRODUCER).map_err(anyhow::Error::msg)?;
    let entries = |doc: &Value| -> Result<Vec<Value>> {
        let all = doc["functions"].as_array().context("missing functions")?;
        Ok(all.iter().map(|f| f["entry_statement"].clone()).collect())
    };
    ensure!(entries(old)? == entries(new)?, "changed a Sierra entry");
    Ok(())
}

/// A rewrite of an algebra block names the version of Cairo and the digests of its inputs.
fn bound(cert: &Value) -> bool {
    cert["format"] == "hc-cert/algebra/v1"
        || cert["loops"].as_array().is_some_and(|x| x.iter().any(|l| l["kind"] == "cyclic"))
}

/// The witness as the checker reads it, without logs of the proposer.
fn witness(
    store: &Store,
    rule: &Offchain,
    state: &State,
    code: &[u8],
    target: CairoTarget,
    raw: Value,
) -> Result<Value> {
    Ok(match rule.name {
        "o2" => json!({"format": raw["format"], "loops": raw["loops"], "pc_map": raw["pc_map"]}),
        "power" if bound(&raw) => json!({
            "format": "hc-cert/algebra/v1", "field": "felt252", "gas": false,
            "target": target.version(),
            "source": hc_core::sha256_hex(store.bytes(&state.sierra)?),
            "old": hc_core::sha256_hex(store.bytes(&state.code)?),
            "new": hc_core::sha256_hex(code), "witness": raw,
        }),
        _ => raw,
    })
}

/// The sites of one rule in one program.
struct Program<'a> {
    store: &'a mut Store,
    rule: &'static Offchain,
    state: &'a State,
    lower: &'a Lower<'a>,
    target: CairoTarget,
    /// A file with the plan of the checker.
    planned: bool,
    /// The names of the variants of each site.
    names: std::collections::BTreeMap<String, Vec<String>>,
}

impl Program<'_> {
    fn call(&self, verb: &str, choice: &Choice<String>) -> Result<Result<Value, String>> {
        let sites: std::collections::BTreeMap<_, _> =
            choice.iter().map(|(site, variant)| (site, &self.names[site][*variant])).collect();
        propose(|cmd| {
            cmd.args([verb, self.rule.name]).arg(self.store.path(&self.state.sierra));
            if self.rule.sierra {
                cmd.arg("--no-gas");
            } else {
                cmd.arg(self.store.path(&self.state.code));
            }
            if self.planned {
                cmd.arg("--plan").arg(self.store.path("rule.plan"));
            }
            cmd.arg("--sites").arg(json!(sites).to_string());
        })
    }

    /// Replace the files of this rule by those of a candidate.
    fn put(&mut self, proposal: &Value) -> Result<State> {
        self.store.remove_stage(self.rule.file);
        let file = |kind: &str| format!("{}.{kind}.json", self.rule.file);
        if self.rule.sierra {
            let (sierra, code) = (file("sierra"), file("ir"));
            let lowered = (self.lower)(self.store, &encode(&proposal["program"])?)?;
            let doc = lowered.ir.context("no structured CASM for the rewritten Sierra")?;
            ensure!(doc["instructions"] != self.state.doc["instructions"], "empty rewrite");
            return Ok(State { sierra, code, doc, scope: Some(lowered.scope) });
        }
        let mut doc = proposal["program"].clone();
        ensure!(doc.is_object(), "malformed proposed CASM");
        doc["producer"] = json!(format!("hc-opt {}", self.rule.name));
        let raw = proposal["witness"].clone();
        let bytes = encode(&doc)?;
        let cert = witness(self.store, self.rule, self.state, &bytes, self.target, raw)?;
        admit(self.rule, &self.state.doc, &doc, &cert)?;
        self.store.put(&file("ir"), bytes)?;
        self.store.json(&file("cert"), &cert)?;
        Ok(State {
            sierra: self.state.sierra.clone(),
            code: file("ir"),
            doc,
            scope: self.state.scope.clone(),
        })
    }
}

impl Space for Program<'_> {
    type Key = String;
    type Made = State;

    fn open(&mut self, kept: &Choice<String>) -> Result<Open<String>> {
        let Ok(offer) = self.call("offer", kept)? else {
            return Ok(Open::together(Vec::new()));
        };
        let mut group = Vec::new();
        for site in offer["sites"].as_array().context("missing sites")? {
            let key = site["site"].as_str().context("missing site name")?.to_owned();
            let names: Vec<String> = serde_json::from_value(site["variants"].clone())?;
            ensure!(!kept.contains_key(&key), "hc-opt offers a site twice");
            group.push(Site { key: key.clone(), variants: names.len() });
            self.names.insert(key, names);
        }
        Ok(Open { groups: vec![group], ..Open::together(Vec::new()) })
    }

    fn make(&mut self, choice: &Choice<String>) -> Result<Result<State, String>> {
        let proposal = match self.call("make", choice)? {
            Ok(proposal) => proposal,
            Err(why) => return Ok(Err(why)),
        };
        Ok(self.put(&proposal).map_err(|why| format!("{why:#}")))
    }

    fn refuses(&mut self, made: &State) -> Result<Option<String>> {
        let path = |name: &str| self.store.path(name);
        let (old, new) = (path(&self.state.code), path(&made.code));
        if self.rule.sierra {
            return certificate::step(self.rule.checker, &[old, new], None);
        }
        let proof = path(&format!("{}.cert.json", self.rule.file));
        let target = (self.rule.name == "power")
            .then(|| -> Result<_> { Ok(bound(&serde_json::from_slice(&fs::read(&proof)?)?)) })
            .transpose()?
            .unwrap_or_default()
            .then_some(self.target);
        let mut files = vec![path(&self.state.sierra), old, new, proof];
        if self.rule.checker == "casm-o2" {
            files.remove(0);
        }
        certificate::step(self.rule.checker, &files, target)
    }

    fn digest(&self, made: &State) -> Option<String> {
        Some(hc_core::sha256_hex(made.doc["instructions"].to_string().as_bytes()))
    }

    fn lost(&self, site: &String, why: &str) {
        // Each step of a sequence ends with candidates that did not help.
        if self.rule.limits.rounds == 1 {
            super::detail(format_args!("{}: refused {site}: {why}", self.rule.name));
        }
    }

    fn stopped(&self, left: usize, checks: usize) {
        super::detail(format_args!(
            "{}: {left} sites left untried after {checks} checks",
            self.rule.name
        ));
    }
}

fn wanted(rule: &Offchain, p: &SierraProgram) -> bool {
    rule.wants.is_empty()
        || p.libfuncs.iter().any(|d| rule.wants.contains(&d.long.generic.as_str()))
}

/// Ask the checker for a plan. Status 3 means that there is none.
fn plan(store: &Store, rule: &Offchain, state: &State) -> Result<bool> {
    let Some(command) = rule.plan else { return Ok(true) };
    let mut cmd = Command::new(tool("HC_CHECK", "hc-check"));
    cmd.arg(command).arg(store.path(&state.sierra));
    if rule.name == "product" {
        cmd.arg(store.path(&state.code));
    }
    let output = crate::process::output(&mut cmd).context("cannot run hc-check (set HC_CHECK)")?;
    match output.status.code() {
        Some(0) => {
            fs::write(store.path("rule.plan"), output.stdout)?;
            Ok(true)
        }
        Some(3) => {
            super::detail(format_args!(
                "{}: {}",
                rule.name,
                String::from_utf8_lossy(&output.stderr).trim()
            ));
            Ok(false)
        }
        _ => bail!("hc-check {command}: {}", String::from_utf8_lossy(&output.stderr).trim()),
    }
}

/// Take the output of a rule from a bundle.
fn supplied(
    store: &mut Store,
    rule: &Offchain,
    state: &State,
    lower: &Lower<'_>,
) -> Result<Option<State>> {
    let file = |kind: &str| format!("{}.{kind}.json", rule.file);
    let Some(code) = store.supplied(&file("ir")) else { return Ok(None) };
    let code = code.to_vec();
    if rule.sierra {
        let sierra = store.supplied(&file("sierra")).context("missing rewritten Sierra")?.to_vec();
        let lowered = lower(store, &sierra)?;
        let doc = lowered.ir.context("no structured CASM for the rewritten Sierra")?;
        return Ok(Some(State {
            sierra: file("sierra"),
            code: file("ir"),
            doc,
            scope: Some(lowered.scope),
        }));
    }
    let proof = store.supplied(&file("cert")).context("missing rewrite evidence")?.to_vec();
    let doc: Value = serde_json::from_slice(&code)?;
    admit(rule, &state.doc, &doc, &serde_json::from_slice(&proof)?)
        .with_context(|| format!("rule {}", rule.name))?;
    store.put(&file("ir"), code)?;
    store.put(&file("cert"), proof)?;
    Ok(Some(State {
        sierra: state.sierra.clone(),
        code: file("ir"),
        doc,
        scope: state.scope.clone(),
    }))
}

/// Run the rules on `state`, or take their results from a bundle. Return the steps and the end.
pub(super) fn run(
    store: &mut Store,
    p: &SierraProgram,
    state: State,
    options: &Options<'_>,
    lower: &Lower<'_>,
) -> Result<(Vec<Step>, State)> {
    if let Some(list) = options.rules {
        rules::known(list, &OFFCHAIN.iter().map(|r| r.name).collect::<Vec<_>>())?;
    }
    let mut steps: Vec<Step> = Vec::new();
    let mut versions = vec![state];
    for rule in &OFFCHAIN {
        let now = versions.last().context("no version")?.clone();
        if options.rules.is_some_and(|list| !list.iter().any(|n| n == rule.name))
            || (now.doc["gas"] == true && !rule.metered)
            || !wanted(rule, p)
        {
            continue;
        }
        let next = if store.verifying() {
            supplied(store, rule, &now, lower)?
        } else if plan(store, rule, &now)? {
            let mut space = Program {
                store: &mut *store,
                rule,
                state: &now,
                lower,
                target: options.target,
                planned: rule.plan.is_some(),
                names: std::collections::BTreeMap::new(),
            };
            let kept = search::run(&mut space, rule.limits)?;
            if kept.is_empty() {
                store.remove_stage(rule.file);
                None
            } else {
                // The files are those of the last candidate, which may have been refused.
                Some(space.make(&kept)?.map_err(anyhow::Error::msg)?)
            }
        } else {
            None
        };
        let Some(next) = next else { continue };
        steps.push(Step {
            rule: rule.name,
            file: rule.file,
            checker: rule.checker,
            sierra: rule.sierra.then(|| next.sierra.clone()),
            old: now.code,
            new: next.code.clone(),
        });
        versions.push(next);
        if rule.last {
            break;
        }
    }
    let end = if options.samples.is_empty() || store.verifying() {
        versions.len() - 1
    } else {
        cheapest(store, options, &versions)?
    };
    for step in steps.drain(end..) {
        store.remove_stage(step.file);
    }
    Ok((steps, versions.swap_remove(end)))
}

/// The version with the fewest steps on the samples, and then the shortest code. All have to agree.
fn cheapest(store: &Store, options: &Options<'_>, versions: &[State]) -> Result<usize> {
    let mut expected = None;
    let mut best: Option<(Price, usize)> = None;
    for (at, v) in versions.iter().enumerate() {
        let (sierra, code) = (store.path(&versions[0].sierra), store.path(&v.code));
        let (results, cost) = price::sampled(&sierra, &code, options.samples)?;
        ensure!(*expected.get_or_insert_with(|| results.clone()) == results, "a sample differs");
        let words = usize::try_from(v.doc["code_size"].as_u64().context("missing code size")?)?;
        let price = Price { cost, words };
        super::detail(format_args!("{}: {cost} steps, {words} words", v.code));
        if best.is_none_or(|(least, _)| price < least) {
            best = Some((price, at));
        }
    }
    Ok(best.context("no version")?.1)
}
