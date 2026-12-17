//! Versioned cost tables (`bench/cost-tables/*.json`).

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context, Result};
use hc_core::ResourceReport;
use serde::{Deserialize, Serialize};

/// Calibration status of a weight.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum Status {
    /// Derived from a measurement whose provenance is recorded.
    Calibrated,
    /// A placeholder. Estimates that use it are flagged.
    Uncalibrated,
}

/// Trace cells charged per unit of one resource.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Weight {
    /// Cells per unit.
    pub cells_per_unit: u64,
    /// Calibration status.
    pub status: Status,
    /// Where the number comes from.
    pub source: String,
}

/// A cost table.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CostTable {
    /// Table name, e.g. `stwo-cairo-v0`.
    pub name: String,
    /// Weight per VM step.
    pub step: Weight,
    /// Weight per memory hole.
    pub memory_hole: Weight,
    /// Weight per builtin instance, keyed by the runner's builtin name.
    pub builtins: BTreeMap<String, Weight>,
}

/// An estimate with its honesty flags.
#[derive(Debug, Clone, Serialize)]
pub struct Estimate {
    /// Table used.
    pub table: String,
    /// Estimated trace cells.
    pub cells: u64,
    /// False if any weight used was uncalibrated or any builtin was missing from the table.
    pub calibrated: bool,
    /// Builtins in the run that the table does not price (charged zero).
    pub unpriced_builtins: Vec<String>,
}

impl CostTable {
    /// Loads a table.
    pub fn load(path: &Path) -> Result<Self> {
        let text =
            std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
        serde_json::from_str(&text).with_context(|| format!("parsing {}", path.display()))
    }

    /// Estimates the trace cells of a run.
    pub fn estimate(&self, report: &ResourceReport) -> Estimate {
        let mut cells = report.steps * self.step.cells_per_unit
            + report.memory_holes * self.memory_hole.cells_per_unit;
        let mut calibrated =
            self.step.status == Status::Calibrated && self.memory_hole.status == Status::Calibrated;
        let mut unpriced = Vec::new();
        for (name, count) in &report.builtins {
            if let Some(weight) = self.builtins.get(name) {
                cells += count * weight.cells_per_unit;
                calibrated &= weight.status == Status::Calibrated;
            } else {
                unpriced.push(name.clone());
                calibrated = false;
            }
        }
        Estimate { table: self.name.clone(), cells, calibrated, unpriced_builtins: unpriced }
    }
}
