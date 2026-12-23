//! Which sites of a rewrite to change, and the sites that a certificate names.

use std::collections::BTreeSet;

use anyhow::{Context, Result};
use serde_json::Value;

/// The call sites that a rewrite may change. The default allows all.
#[derive(Clone, Default)]
pub(super) struct Keep(Option<BTreeSet<usize>>);

impl Keep {
    pub(super) fn only(calls: BTreeSet<usize>) -> Self {
        Self(Some(calls))
    }

    pub(super) fn allows(&self, call: usize) -> bool {
        self.0.as_ref().is_none_or(|calls| calls.contains(&call))
    }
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
