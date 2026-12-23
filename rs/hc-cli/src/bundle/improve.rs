//! Keep only the sites of a rewrite that the improvement checker accepts.
//! `hc-check sierra-improves` has a Lean soundness theorem for its verdict, so
//! the search here is untrusted. It refuses a site that can cost more gas on
//! some path and never weighs it against the savings of another site.

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, ensure};
use serde_json::Value;

use super::inline::{Costs, Product};
use super::store::{Store, encode};
use crate::tool;

/// The call sites that a rewrite may change.
#[derive(Clone, Default)]
pub(super) struct Keep(Option<BTreeSet<usize>>);

impl Keep {
    pub(super) fn allows(&self, call: usize) -> bool {
        self.0.as_ref().is_none_or(|calls| calls.contains(&call))
    }
}

/// Sites to try, in groups that are checked together. The search ends after `limit` candidates.
pub(super) struct Search {
    pub(super) groups: Vec<Vec<usize>>,
    pub(super) limit: usize,
    /// Sites that are not worth their code by themselves. They stay only where the program is
    /// refused without them.
    pub(super) spare: BTreeSet<usize>,
}

impl Search {
    pub(super) fn new(groups: Vec<Vec<usize>>, limit: usize) -> Self {
        Self { groups, limit, spare: BTreeSet::new() }
    }
}

/// How many times the search tries to leave spare sites out.
const TRIMS: usize = 48;

/// The sites of a certificate, each by the row that a rewrite changes.
pub(super) fn calls(cert: &Value) -> Result<Vec<usize>> {
    cert["sites"]
        .as_array()
        .context("missing sites")?
        .iter()
        .map(|site| {
            let row = ["call", "second", "first"].iter().find_map(|key| site[key].as_u64());
            usize::try_from(row.context("missing call")?).map_err(Into::into)
        })
        .collect()
}

fn charges(sierra: &Path, entries: &Path, out: &Path) -> Result<()> {
    let run = Command::new(tool("HC_ORACLE", "hc-oracle"))
        .arg("gas-costs")
        .arg(sierra)
        .arg("--entry-costs")
        .arg(entries)
        .arg("-o")
        .arg(out)
        .output()
        .context("cannot run hc-oracle (set HC_ORACLE)")?;
    ensure!(
        run.status.success(),
        "hc-oracle gas-costs: {}",
        String::from_utf8_lossy(&run.stderr).trim()
    );
    Ok(())
}

/// Compares candidates with the program at the start of the pipeline.
pub(super) struct Judge;

impl Judge {
    pub(super) fn new(store: &Store) -> Result<Self> {
        charges(
            &store.path("base.sierra.json"),
            &store.path("base.entries.json"),
            &store.path("base.charges.json"),
        )?;
        Ok(Self)
    }

    /// The reason for a refusal, or nothing. A checker that fails in another way is an error.
    #[allow(clippy::unused_self)] // The base charges exist once a judge does.
    pub(super) fn refuses(
        &self,
        store: &Store,
        doc: &Value,
        entries: &Costs,
    ) -> Result<Option<String>> {
        let [sierra, prices, table] =
            ["next.sierra.json", "next.entries.json", "next.charges.json"].map(|f| store.path(f));
        fs::write(&sierra, encode(doc)?)?;
        fs::write(&prices, encode(&serde_json::json!(entries))?)?;
        charges(&sierra, &prices, &table)?;
        let run = Command::new(tool("HC_CHECK", "hc-check"))
            .arg("sierra-improves")
            .arg(store.path("base.sierra.json"))
            .arg(&sierra)
            .arg(store.path("base.charges.json"))
            .arg(&table)
            .output()
            .context("cannot run hc-check (set HC_CHECK)")?;
        let accepted = format!("{}: never costs more in value-level Sierra (", sierra.display());
        if run.status.success() && run.stdout.starts_with(accepted.as_bytes()) {
            return Ok(None);
        }
        let text = String::from_utf8_lossy(&run.stderr);
        let rejected = format!("{}: rejected: ", sierra.display());
        let reason = text.trim().strip_prefix(&rejected);
        ensure!(run.status.code() == Some(1), "hc-check sierra-improves failed: {}", text.trim());
        Ok(Some(reason.context("unexpected answer from hc-check sierra-improves")?.to_owned()))
    }

    /// Apply a rewrite at as many of the sites in `open` as the checker accepts, by halving. A replay uses the
    /// sites of the supplied certificate. The caller checks the final program again.
    pub(super) fn select(
        &self,
        store: &Store,
        stage: &str,
        open: impl FnOnce() -> Result<Search>,
        apply: impl Fn(&Keep) -> Result<Product>,
    ) -> Result<Product> {
        let only = |set: BTreeSet<usize>| apply(&Keep(Some(set)));
        if store.verifying() {
            let sites = store
                .supplied(&format!("{stage}.cert.json"))
                .map(|cert| calls(&serde_json::from_slice(cert)?))
                .transpose()?;
            return only(sites.unwrap_or_default().into_iter().collect());
        }
        let mut best = only(BTreeSet::new())?;
        let mut kept = BTreeSet::new();
        let Search { groups: mut open, limit, spare } = open()?;
        open.reverse();
        let mut checks = 0;
        while let Some(group) = open.pop() {
            if group.is_empty() {
                continue;
            }
            if checks == limit {
                let left = group.len() + open.iter().map(Vec::len).sum::<usize>();
                eprintln!("{stage}: {left} sites left untried after {checks} checks");
                break;
            }
            checks += 1;
            let wanted: BTreeSet<_> = kept.iter().chain(&group).copied().collect();
            // A rewrite may decline a set of sites that it accepts in part.
            let next = only(wanted.clone()).and_then(|next| {
                let made: BTreeSet<_> = calls(&next.2)?.into_iter().collect();
                ensure!(made == wanted, "the rewrite declines this set of sites");
                Ok(next)
            });
            let (next, reason) = match next {
                Ok(next) => {
                    let reason = self.refuses(store, &next.0, &next.1)?;
                    (Some(next), reason)
                }
                Err(why) => (None, Some(format!("{why:#}"))),
            };
            match reason {
                None => {
                    best = next.context("a verdict without a program")?;
                    kept = wanted;
                }
                Some(why) if group.len() == 1 => {
                    eprintln!("{stage}: refused the call at row {}: {why}", group[0]);
                }
                Some(_) => {
                    let (left, right) = group.split_at(group.len() / 2);
                    open.push(right.to_vec());
                    open.push(left.to_vec());
                }
            }
        }
        self.trim(store, best, kept, &spare, only)
    }

    /// Leave out the spare sites that the others do not need, by halving.
    fn trim(
        &self,
        store: &Store,
        mut best: Product,
        mut kept: BTreeSet<usize>,
        spare: &BTreeSet<usize>,
        only: impl Fn(BTreeSet<usize>) -> Result<Product>,
    ) -> Result<Product> {
        let extra: Vec<_> = kept.intersection(spare).copied().collect();
        if extra.is_empty() {
            return Ok(best);
        }
        if extra.len() == kept.len() {
            return only(BTreeSet::new());
        }
        let mut open = vec![extra];
        for _ in 0..TRIMS {
            let Some(group) = open.pop() else { break };
            let wanted: BTreeSet<_> = kept.iter().filter(|x| !group.contains(x)).copied().collect();
            let accepted = match only(wanted.clone()) {
                Ok(next) if calls(&next.2)?.len() == wanted.len() => {
                    self.refuses(store, &next.0, &next.1)?.is_none().then_some(next)
                }
                _ => None,
            };
            if let Some(next) = accepted {
                (best, kept) = (next, wanted);
            } else if group.len() > 1 {
                let (left, right) = group.split_at(group.len() / 2);
                open.insert(0, left.to_vec());
                open.insert(0, right.to_vec());
            }
        }
        Ok(best)
    }
}
