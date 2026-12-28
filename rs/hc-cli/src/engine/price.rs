//! What a whole program costs. For contracts the answers come from the official compiler: its gas
//! solver fixes the amount of every withdrawal and refund, and its CASM fixes the length of the
//! code. It cannot price CASM that it did not write, so the off-chain rules are priced by running
//! the code on inputs that the user supplies, in the official VM.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, ensure};
use hc_sierra::{Function, GenericArg, SierraProgram};
use serde_json::Value;

use super::front::Loops;
use super::inline::Costs;
use super::refund;
use super::store::Store;
use crate::tool;

/// A price, compared by its first part and then by the length of the code.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Price {
    /// For contracts, the solved amounts of the withdrawals less those of the refunds, each times an
    /// estimate of how often it runs. That ranks versions and predicts no call. Off-chain, the steps
    /// of the samples.
    pub(super) cost: i64,
    pub(super) words: usize,
}

/// About what the use of one builtin costs. It only ranks versions.
const BUILTIN: i64 = 1000;

/// Run a command of the oracle that writes one file.
pub(super) fn oracle(command: &str, sierra: &Path, entries: &Path, out: &Path) -> Result<()> {
    ask(command, &[], sierra, Some(entries), out)
}

fn ask(
    command: &str,
    flags: &[&str],
    sierra: &Path,
    entries: Option<&Path>,
    out: &Path,
) -> Result<()> {
    let run = crate::process::output(
        Command::new(tool("HC_ORACLE", "hc-oracle"))
            .arg(command)
            .arg(sierra)
            .args(flags)
            .args(entries.into_iter().flat_map(|f| [Path::new("--entry-costs"), f]))
            .arg("-o")
            .arg(out),
    )
    .context("cannot run hc-oracle (set HC_ORACLE)")?;
    ensure!(
        run.status.success(),
        "hc-oracle {command}: {}",
        String::from_utf8_lossy(&run.stderr).trim()
    );
    Ok(())
}

/// What a function needs when it is called.
pub(super) struct Need {
    pub(super) gas: i64,
    /// Uses of builtins, which are charged by their own prices.
    pub(super) builtins: i64,
}

/// What the official compiler finds that each function needs at least, by its first statement.
pub(super) fn needs(sierra: &Path, out: &Path) -> Result<BTreeMap<usize, Need>> {
    ask("cert", &["--draft"], sierra, None, out)?;
    let cert: Value = serde_json::from_slice(&std::fs::read(out)?)?;
    cert["functions"]
        .as_array()
        .context("missing functions")?
        .iter()
        .map(|f| {
            let at = usize::try_from(f["entry_statement"].as_u64().context("missing entry")?)?;
            let mut need = Need { gas: 0, builtins: 0 };
            for (token, n) in f["gas"].as_object().context("missing gas")? {
                let n = n.as_i64().context("invalid amount")?;
                *(if token == "const" { &mut need.gas } else { &mut need.builtins }) += n;
            }
            Ok((at, need))
        })
        .collect()
}

/// The price of a program by the official compiler. The price of an entry point of a contract is
/// fixed. The caller of any other program pays what the entry point needs, so with `open` that is
/// a part of the price. Without any prices, each function that no other one calls is an entry point.
pub(super) fn contract(
    store: &Store,
    sierra: &str,
    entries: &str,
    loops: &Loops,
    open: bool,
) -> Result<Price> {
    let (program, prices) = (store.path(sierra), store.path(entries));
    let (meta, casm) = (store.path("price.meta.json"), store.path("price.casm.json"));
    oracle("gas-meta", &program, &prices, &meta)?;
    oracle("casm", &program, &prices, &casm)?;
    let parsed = hc_sierra::parse_json(&std::fs::read(&program)?)?;
    let refund = parsed.libfuncs.iter().filter(|d| d.long.generic == "redeposit_gas");
    let returns: Vec<_> = refund.map(|d| d.id).collect();
    let prices: Costs = serde_json::from_slice(&std::fs::read(&prices)?)?;
    let runs = refund::frequencies(&parsed, &prices, loops)?;
    let mut cost = 0.0;
    if open {
        // The entry points get what they need, and then the solver has nothing left to give away.
        let needs = needs(&program, &store.path("price.cert.json"))?;
        let uncalled = uncalled(&parsed).into_iter().map(|f| f.entry);
        let entries: Vec<usize> =
            if prices.is_empty() { uncalled.collect() } else { prices.keys().copied().collect() };
        for entry in &entries {
            let need = needs.get(entry).context("missing entry point")?;
            cost += f64::from(i32::try_from(need.gas + need.builtins * BUILTIN)?);
        }
        ask("gas-meta", &[], &program, None, &meta)?;
    }
    let meta: Value = serde_json::from_slice(&std::fs::read(&meta)?)?;
    for row in meta["gas"].as_array().context("missing solved gas")? {
        let at = usize::try_from(row["statement"].as_u64().context("missing statement")?)?;
        let amount = row["amount"].as_f64().context("missing amount")?;
        let back = matches!(parsed.statements.get(at), Some(hc_sierra::Statement::Invoke(call))
            if returns.contains(&call.libfunc));
        cost += runs[at] * if back { -amount } else { amount };
    }
    #[expect(clippy::cast_possible_truncation, reason = "a rank, rounded to whole gas")]
    let cost = cost.round() as i64;
    let casm: Value = serde_json::from_slice(&std::fs::read(&casm)?)?;
    let words = casm["bytecode"].as_array().context("missing bytecode")?.len();
    Ok(Price { cost, words })
}

/// The functions that no other one calls.
pub(super) fn uncalled(p: &SierraProgram) -> Vec<&Function> {
    let called: BTreeSet<_> = p
        .libfuncs
        .iter()
        .flat_map(|d| &d.long.args)
        .filter_map(|a| if let GenericArg::UserFunc(f) = a { Some(*f) } else { None })
        .collect();
    p.functions.iter().filter(|f| !called.contains(&f.id)).collect()
}

/// Results and total steps of off-chain code on each sample. A sample is a list of arguments.
pub(super) fn sampled(sierra: &Path, code: &Path, samples: &[String]) -> Result<(Vec<Value>, i64)> {
    let mut results = Vec::new();
    let mut steps = 0;
    for sample in samples {
        let mut cmd = Command::new(tool("O2_RUN", "o2-run"));
        cmd.arg("run").arg(sierra).arg("--casm").arg(code);
        for arg in sample.split(',').filter(|a| !a.is_empty()) {
            cmd.args(["--arg", arg]);
        }
        let run = crate::process::output(&mut cmd).context("cannot run o2-run (set O2_RUN)")?;
        ensure!(
            run.status.success(),
            "o2-run failed on sample {sample}: {}",
            String::from_utf8_lossy(&run.stderr).trim()
        );
        let row: Value = serde_json::from_slice(&run.stdout)?;
        steps += row["steps"].as_i64().context("missing steps")?;
        results.push(serde_json::json!([row["status"], row["values"]]));
    }
    Ok((results, steps))
}
