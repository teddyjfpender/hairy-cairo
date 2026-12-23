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
}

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
        let Search { groups: mut open, limit } = open()?;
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
            let next = only(wanted.clone())?;
            // A rewrite may decline a set of sites that it accepts in part.
            let made: BTreeSet<_> = calls(&next.2)?.into_iter().collect();
            let reason = if made == wanted {
                self.refuses(store, &next.0, &next.1)?
            } else {
                Some("the rewrite declines this set of sites".into())
            };
            match reason {
                None => (best, kept) = (next, wanted),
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
        Ok(best)
    }
}
