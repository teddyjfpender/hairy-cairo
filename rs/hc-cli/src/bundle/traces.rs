//! Gas-repriced Sierra control flow. This path never enters a gas-preserving
//! bundle. A changed class requires a new cost table and new lowering proof.
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;

use anyhow::{Context, Result, bail, ensure};
use hc_sierra::{BranchTarget, SierraProgram, Statement};
use serde_json::{Value, json};

use super::improve::{self, Judge, Keep, Search};
use super::{
    branches, check, divisions, hash_cse, inline, narrow, products, refund, reuse, share,
    store::Store, tail,
};

type Transform = fn(&Value, &inline::Costs, &Keep) -> Result<inline::Product>;

#[expect(
    clippy::struct_excessive_bools,
    reason = "Each independent rewrite has a separate CLI switch"
)]
#[derive(Debug, clap::Args)]
pub(crate) struct Options {
    /// Trusted versioned Sierra JSON. Debug annotations keyed by statement are unsupported.
    source: PathBuf,
    /// A fresh directory, or a previously generated one with --verify.
    #[arg(short = 'o')]
    out: PathBuf,
    /// Accept recomputed charges and possible changes in withdrawal thresholds.
    #[arg(long, required = true)]
    reprice_gas: bool,
    /// Preserve each fixed entry price while renumbering its statement.
    #[arg(long)]
    entry_costs: Option<PathBuf>,
    /// Reuse a checked computation of a storage address, including its Pedersen hash.
    #[arg(long)]
    reuse_addresses: bool,
    /// Append verified two-limb multiplication helpers when call-site facts suffice.
    /// May increase code size and change gas, AP and range-check use.
    #[arg(long)]
    specialize_products: bool,
    /// Materialize one copy of a repeated typed divisor per straight-line region.
    #[arg(long)]
    share_stores: bool,
    /// Keep large invariant arguments in place through paid tail recursion.
    #[arg(long)]
    tail_loops: bool,
    /// Inline eligible single-use, straight-line callees. May increase bytecode size.
    #[arg(long)]
    inline: bool,
    /// Inline eligible single-use callees with multiple exits. May increase bytecode size.
    #[arg(long)]
    inline_branches: bool,
    /// Refuse each site that can cost more gas on some path. The program has to pass a checker
    /// with a Lean soundness theorem about the values of Sierra. Not available for the rewrites
    /// that it does not cover yet.
    #[arg(long, requires = "entry_costs", conflicts_with = "tail_loops")]
    never_dearer: bool,
    /// Pass the gas counter through helpers that lack it and give back what a cheaper branch did
    /// not use. Has no structural certificate, so it needs the improvement checker.
    #[arg(long, requires = "never_dearer")]
    refund_branches: bool,
    /// Leave out a refund site that saves less gas than this for each new statement, by an estimate,
    /// unless the others need it. If it only helps calls that panic, it has to save fifty times that.
    #[arg(long, default_value_t = 100, requires = "refund_branches")]
    refund_yield: u32,
    /// Compute wide products in the field where range facts allow it. Has no structural
    /// certificate, so it needs the improvement checker.
    #[arg(long, requires = "never_dearer")]
    field_products: bool,
    /// Divide by constants of one limb with short divisions. Has no structural certificate, so it
    /// needs the improvement checker.
    #[arg(long, requires = "never_dearer")]
    constant_divisions: bool,
    /// Carry a hash or a storage address to later computations of the same value. Has no
    /// structural certificate, so it needs the improvement checker.
    #[arg(long, requires = "never_dearer")]
    reuse_hashes: bool,
    /// Reject an unchanged candidate.
    #[arg(long)]
    require_rewrite: bool,
    /// Replay the structural certificate and both lowerings without publishing.
    #[arg(long)]
    verify: bool,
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

pub(super) fn rewrite(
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

/// The report on a finished pipeline. Sizes are before and after.
fn summary(
    store: &Store,
    options: &Options,
    edits: &BTreeMap<&str, usize>,
    statements: [usize; 2],
    words: [usize; 2],
) -> Result<Value> {
    ensure!(
        options.inline
            || options.inline_branches
            || options.refund_branches
            || options.tail_loops
            || options.specialize_products
            || options.field_products
            || options.constant_divisions
            || options.reuse_hashes
            || words[1] <= words[0],
        "unexpected bytecode growth"
    );
    let mut report = json!({
        "format":"hc-sierra-traces/v1", "gas":"repriced",
        "removed_jumps":edits.get("traces").unwrap_or(&0), "rewrites":edits,
        "specialize_products":options.specialize_products,
        "reuse_addresses":options.reuse_addresses, "inline":options.inline, "inline_branches":options.inline_branches,
        "statements":statements,
        "words":words,
        "sha256":store.hashes()
    });
    if options.tail_loops {
        report["tail_loops"] = json!(true);
    }
    if options.refund_branches {
        report["refund_branches"] = json!(true);
    }
    if options.field_products {
        report["field_products"] = json!(true);
    }
    if options.constant_divisions {
        report["constant_divisions"] = json!(true);
    }
    if options.reuse_hashes {
        report["reuse_hashes"] = json!(true);
    }
    if options.never_dearer {
        report["never_dearer"] = json!("value-level Sierra");
    }
    if options.share_stores {
        report["share_stores"] = json!(true);
    }
    Ok(report)
}

/// The sites that a stage may try.
fn search(
    stage: &str,
    refunds: Option<&refund::Sites>,
    input: &Value,
    prices: &inline::Costs,
    apply: impl Fn(&Keep) -> Result<inline::Product>,
) -> Result<Search> {
    if let Some(sites) = refunds {
        return Ok(sites.propose());
    }
    if stage == "reuse" {
        return reuse::propose(input, prices);
    }
    let all = improve::calls(&apply(&Keep::default())?.2)?;
    Ok(Search::new(vec![all], usize::MAX))
}

/// A stage at the sites that the improvement checker accepts.
fn select(
    judge: &Judge,
    store: &Store,
    options: &Options,
    stage: &str,
    (input, prices): (&Value, &inline::Costs),
    apply: Transform,
) -> Result<inline::Product> {
    let refunds = (stage == "refund")
        .then(|| refund::Sites::find(input, prices, options.refund_yield))
        .transpose()?;
    let apply = |keep: &Keep| match &refunds {
        Some(sites) => refund::apply(sites, input, prices, keep),
        None => apply(input, prices, keep),
    };
    let open = || search(stage, refunds.as_ref(), input, prices, apply);
    judge.select(store, stage, open, apply)
}

pub(crate) fn run(options: &Options) -> Result<()> {
    ensure!(options.reprice_gas, "requires explicit gas repricing");
    let mut store = Store::open(&options.out, options.verify)?;
    let src = fs::read(&options.source)?;
    let old = hc_sierra::parse_json(&src)?;
    let entries = options
        .entry_costs
        .as_ref()
        .map(|f| hc_core::entry::parse(&fs::read_to_string(f)?).map_err(anyhow::Error::msg))
        .transpose()?
        .unwrap_or_default();
    let base = hc_compile::compile_with_entry_costs(&old, &entries)?;
    let mut current: Value = serde_json::from_slice(&src)?;
    store.put("base.sierra.json", src)?;
    store.json("base.entries.json", &json!(entries))?;
    let mut before = String::from("base.sierra.json");
    let mut prices = entries;
    let mut edits = BTreeMap::new();
    let stages: [(bool, &str, Transform); 10] = [
        (options.field_products, "products", products::apply),
        (options.specialize_products, "narrow", narrow::apply),
        (options.constant_divisions, "divisions", divisions::apply),
        (options.reuse_addresses, "hash", hash_cse::apply),
        (options.share_stores, "share", share::apply),
        (options.tail_loops, "tail", |v, c, _| tail::apply(v, c)),
        (options.inline, "inline", inline::apply),
        (options.inline_branches, "branches", branches::apply),
        (options.reuse_hashes, "reuse", reuse::apply),
        // Last, so that the savings of the others can pay for its stores.
        (options.refund_branches, "refund", |v, c, _| {
            Ok((v.clone(), c.clone(), json!({"sites": []})))
        }),
    ];
    let judge = options.never_dearer.then(|| Judge::new(&store)).transpose()?;
    for (enabled, stage, apply) in stages {
        if !enabled {
            continue;
        }
        let (doc, updated, cert) = match &judge {
            Some(judge) => select(judge, &store, options, stage, (&current, &prices), apply)?,
            None => apply(&current, &prices, &Keep::default())?,
        };
        let n = cert["sites"].as_array().context("missing sites")?.len();
        if n == 0 {
            ensure!(doc == current && prices == updated, "uncertified program change");
            continue;
        }
        let (after, proof) = (format!("{stage}.sierra.json"), format!("{stage}.cert.json"));
        store.json(&after, &doc)?;
        store.json(&proof, &cert)?;
        // The comparison of the final program with the original is the only check of these.
        if !matches!(stage, "products" | "divisions" | "reuse" | "refund") {
            check(
                &store,
                &format!("sierra-{stage}"),
                &[&before, &after, &proof],
                &format!("sierra-{stage}, "),
            )?;
        }
        before = after;
        current = doc;
        prices = updated;
        edits.insert(stage, n);
    }
    let input = store.bytes(&before)?;
    let p = hc_sierra::parse_json(input)?;
    let order = trace_order(&p)?;
    let (out, moved) = rewrite(input, &p, &order, &prices)?;
    store.json("program.sierra.json", &out)?;
    store.json("program.entries.json", &json!(moved))?;
    store.json("traces.cert.json", &json!({"format":"hc-cert/sierra-traces/v1","order":order}))?;
    check(
        &store,
        "sierra-traces",
        &[&before, "program.sierra.json", "traces.cert.json"],
        "sierra-traces, ",
    )?;
    if let Some(judge) = &judge
        && let Some(reason) = judge.refuses(&store, &out, &moved)?
    {
        bail!("the improvement checker refuses the final program: {reason}");
    }
    let optimized = hc_sierra::parse_json(store.bytes("program.sierra.json")?)?;
    let compiled = hc_compile::compile_with_entry_costs(&optimized, &moved)?;
    let removed = p.statements.len() - order.len();
    if removed > 0 {
        edits.insert("traces", removed);
    }
    ensure!(!options.require_rewrite || !edits.is_empty(), "no supported Sierra rewrite");
    let report = summary(
        &store,
        options,
        &edits,
        [old.statements.len(), order.len()],
        [base.bytecode.len(), compiled.bytecode.len()],
    )?;
    store.json("manifest.json", &report)?;
    store.finish(&options.out)?;
    println!("{report}");
    Ok(())
}
